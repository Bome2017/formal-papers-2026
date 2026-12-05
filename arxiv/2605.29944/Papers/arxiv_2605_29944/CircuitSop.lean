module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexis de Colnet, Floris Geerts, Rihan Hai,
   Alfons Laarman, Joon Hyung Lee, Guillermo A. Pérez, "Quadratic Sums-of-Powers for
   Fixed-Parameter Tractable Quantum-Circuit Simulation", arXiv:2605.29944,
   https://arxiv.org/abs/2605.29944. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_29944.CircuitDefs

/-!
# Quadratic Sum-of-Powers Amplitude Identity and Running Example

This module formalizes Section 3.1 (`sec:sop`), Section 6.2 (`sec:clifford-t`), and the running
3-qubit example (Examples `ex:circuit` and `ex:gc`) of arXiv:2605.29944:

## Main results

* `rawPhasePoly_eq_pinnedSop_phasePoly`: collecting terms in the raw Feynman path polynomial
  yields `(pinnedSop C y z).phasePoly` on the SOP variable graph `G_C`.
* `amplitude_eq_zero_of_not_boundaryCompatible` and `amplitude_eq_pinnedSop_sopValue`: exact
  strong-simulation identity `⟨z | C | y⟩ = (pinnedSop C y z).sopValue` for every circuit `C`
  over `{H, D_{α,β}, CZ}` with commensurate phases modulo even `r > 0` (and in particular over
  `{H, T, CZ}` and Clifford`+T` at `r = 8`).
* `runningExampleCircuit`, `runningExampleSopGraphIso`, `runningExampleCircuit_amplitude`:
  concrete verification of Examples 1–4 (`G_C ≃g P_3`, `⟨000 | C | 000⟩ = 1 / 2`).
-/

public section

namespace Papers.arxiv_2605_29944

/-! ### 1. Raw Phase Polynomial and Collecting Terms -/

/-- Raw local phase exponent contributed by gate `i` under segment assignment `evalSegmentVar`. -/
def rawGatePhase {r n : ℕ} (C : HDiagCZCircuit r n) (y z : Fin n → Bool)
    (x : FreeSegmentVar C → Bool) (i : Fin C.length) : ZMod r :=
  match C.get i with
  | .hadamard a =>
    if evalSegmentVar y z x (segBeforeGate C a i) &&
        evalSegmentVar y z x (segAfterGate C a i) then ((r / 2 : ℕ) : ZMod r) else 0
  | .diag a _ _ d =>
    if evalSegmentVar y z x (segBeforeGate C a i) then d else 0
  | .cz a b _ =>
    if evalSegmentVar y z x (segBeforeGate C a i) &&
        evalSegmentVar y z x (segBeforeGate C b i) then ((r / 2 : ℕ) : ZMod r) else 0

/-- Raw phase polynomial `f|_{y,z}(x)` obtained by summing all local gate phases. -/
def rawPhasePoly {r n : ℕ} (C : HDiagCZCircuit r n) (y z : Fin n → Bool)
    (x : FreeSegmentVar C → Bool) : ZMod r :=
  ∑ i : Fin C.length, rawGatePhase C y z x i

/-- Helper decomposing a single quadratic sign term `η * (ev s₁ ∧ ev s₂)` into constant, linear,
and free-free quadratic pieces. -/
private theorem quad_term_decomp {r n : ℕ} {C : HDiagCZCircuit r n}
    (y z : Fin n → Bool) (x : FreeSegmentVar C → Bool)
    (s₁ s₂ : SegmentVar C) :
    let η : ZMod r := ((r / 2 : ℕ) : ZMod r)
    (if evalSegmentVar y z x s₁ && evalSegmentVar y z x s₂ then η else 0) =
      (match pinnedBit y z s₁, pinnedBit y z s₂ with
        | some true, some true => η | _, _ => 0) +
      (∑ v : FreeSegmentVar C,
        if x v then
          (if s₁ = v.toSegmentVar ∧ pinnedBit y z s₂ = some true then η else 0) +
          (if s₂ = v.toSegmentVar ∧ pinnedBit y z s₁ = some true then η else 0)
        else 0) +
      (if ∃ u v : FreeSegmentVar C, s₁ = u.toSegmentVar ∧ s₂ = v.toSegmentVar ∧
          x u = true ∧ x v = true then η else 0) := by
  classical
  intro η
  cases hp1 : pinnedBit y z s₁ with
  | some b₁ =>
    have hev1 : evalSegmentVar y z x s₁ = b₁ := evalSegmentVar_of_pinnedBit_some hp1
    have hnot1 : ∀ v : FreeSegmentVar C, s₁ ≠ v.toSegmentVar := fun v hv ↦ by
      rw [hv, pinnedBit_toSegmentVar] at hp1; cases hp1
    cases hp2 : pinnedBit y z s₂ with
    | some b₂ =>
      have hev2 : evalSegmentVar y z x s₂ = b₂ := evalSegmentVar_of_pinnedBit_some hp2
      have hnot2 : ∀ v : FreeSegmentVar C, s₂ ≠ v.toSegmentVar := fun v hv ↦ by
        rw [hv, pinnedBit_toSegmentVar] at hp2; cases hp2
      simp only [hev1, hev2, hnot1, hnot2, false_and, ↓reduceIte, add_zero, ite_self,
        Finset.sum_const_zero, exists_false]
      cases b₁ <;> cases b₂ <;> simp
    | none =>
      obtain ⟨v₂, hv₂, hev2⟩ := evalSegmentVar_of_pinnedBit_none (x := x) hp2
      have hlin : (∑ v : FreeSegmentVar C,
          if x v then
            (if s₁ = v.toSegmentVar ∧ pinnedBit y z s₂ = some true then η else 0) +
            (if s₂ = v.toSegmentVar ∧ pinnedBit y z s₁ = some true then η else 0)
          else 0) =
          if x v₂ && b₁ then η else 0 := by
        rw [Finset.sum_eq_single v₂]
        · simp only [hnot1, hv₂, hp1, false_and, true_and, ↓reduceIte, zero_add]
          cases x v₂ <;> cases b₁ <;> simp
        · intro v _ hvv2
          have hns2 : s₂ ≠ v.toSegmentVar := fun h ↦
            hvv2 (FreeSegmentVar.toSegmentVar_injective C (h.symm.trans hv₂))
          simp [hnot1, hns2]
        · intro h; exact (h (Finset.mem_univ v₂)).elim
      rw [hp1, hp2] at hlin
      rw [hev1, hev2, hlin]
      simp only [hnot1, false_and, exists_false, ↓reduceIte, add_zero]
      cases b₁ <;> cases x v₂ <;> simp
  | none =>
    obtain ⟨v₁, hv₁, hev1⟩ := evalSegmentVar_of_pinnedBit_none (x := x) hp1
    cases hp2 : pinnedBit y z s₂ with
    | some b₂ =>
      have hev2 : evalSegmentVar y z x s₂ = b₂ := evalSegmentVar_of_pinnedBit_some hp2
      have hnot2 : ∀ v : FreeSegmentVar C, s₂ ≠ v.toSegmentVar := fun v hv ↦ by
        rw [hv, pinnedBit_toSegmentVar] at hp2; cases hp2
      have hlin : (∑ v : FreeSegmentVar C,
          if x v then
            (if s₁ = v.toSegmentVar ∧ pinnedBit y z s₂ = some true then η else 0) +
            (if s₂ = v.toSegmentVar ∧ pinnedBit y z s₁ = some true then η else 0)
          else 0) =
          if x v₁ && b₂ then η else 0 := by
        rw [Finset.sum_eq_single v₁]
        · simp only [hv₁, hnot2, hp2, false_and, true_and, ↓reduceIte, add_zero]
          cases x v₁ <;> cases b₂ <;> simp
        · intro v _ hvv1
          have hns1 : s₁ ≠ v.toSegmentVar := fun h ↦
            hvv1 (FreeSegmentVar.toSegmentVar_injective C (h.symm.trans hv₁))
          simp [hns1, hnot2]
        · intro h; exact (h (Finset.mem_univ v₁)).elim
      rw [hp1, hp2] at hlin
      rw [hev1, hev2, hlin]
      simp only [hnot2, false_and, and_false, exists_false, ↓reduceIte, add_zero, zero_add]
    | none =>
      obtain ⟨v₂, hv₂, hev2⟩ := evalSegmentVar_of_pinnedBit_none (x := x) hp2
      have hlin : (∑ v : FreeSegmentVar C,
          if x v then
            (if s₁ = v.toSegmentVar ∧ pinnedBit y z s₂ = some true then η else 0) +
            (if s₂ = v.toSegmentVar ∧ pinnedBit y z s₁ = some true then η else 0)
          else 0) = 0 := by
        simp [hp1, hp2]
      rw [hp1, hp2] at hlin
      rw [hev1, hev2, hlin]
      simp only [zero_add]
      have hex : (∃ u v : FreeSegmentVar C, s₁ = u.toSegmentVar ∧ s₂ = v.toSegmentVar ∧
          x u = true ∧ x v = true) ↔ (x v₁ && x v₂) = true := by
        constructor
        · rintro ⟨u, v, hu, hv, hxu, hxv⟩
          have hu1 : u = v₁ := FreeSegmentVar.toSegmentVar_injective C (hu.symm.trans hv₁)
          have hv2 : v = v₂ := FreeSegmentVar.toSegmentVar_injective C (hv.symm.trans hv₂)
          simp [← hu1, ← hv2, hxu, hxv]
        · intro h
          rw [Bool.and_eq_true] at h
          exact ⟨v₁, v₂, hv₁, hv₂, h.1, h.2⟩
      exact if_congr hex.symm rfl rfl

/-- Collecting terms in the raw phase polynomial produces `(pinnedSop ...).phasePoly` exactly
(Section 3.1). -/
theorem rawPhasePoly_eq_pinnedSop_phasePoly {r n : ℕ} (hr_pos : 0 < r) (hr_even : Even r)
    (C : HDiagCZCircuit r n) (y z : Fin n → Bool) (x : FreeSegmentVar C → Bool) :
    rawPhasePoly C y z x = (pinnedSop hr_pos hr_even C y z).phasePoly x := by
  classical
  let I := pinnedSop hr_pos hr_even C y z
  let η : ZMod r := ((r / 2 : ℕ) : ZMod r)
  let P : Fin C.length → Sym2 (FreeSegmentVar C) → Prop := fun i ↦
    Sym2.lift ⟨fun u v ↦ gateCrosses C i u v ∧ x u = true ∧ x v = true,
      fun u v ↦ propext (by dsimp only; rw [gateCrosses_comm, and_comm (a := x u = true)])⟩
  have hgate : ∀ i : Fin C.length,
      rawGatePhase C y z x i =
        gateConstTerm C y z i +
        (∑ v : FreeSegmentVar C, if x v then gateLinearCoeff C y z i v else 0) +
        (if ∃ e : Sym2 (FreeSegmentVar C), P i e then η else 0) := by
    intro i
    unfold rawGatePhase
    cases hget : C.get i with
    | hadamard a =>
      rw [gateConstTerm_of_hadamard C y z hget]
      simp_rw [gateLinearCoeff_of_hadamard C y z hget]
      have hq := quad_term_decomp y z x (segBeforeGate C a i) (segAfterGate C a i)
      dsimp only at hq
      rw [hq]
      congr 1
      refine if_congr ?_ rfl rfl
      constructor
      · rintro ⟨u, v, hu, hv, hxu, hxv⟩
        refine ⟨s(u, v), ?_⟩
        simp only [P, Sym2.lift_mk, gateCrosses_of_hadamard hget]
        exact ⟨Or.inl ⟨hu, hv⟩, hxu, hxv⟩
      · rintro ⟨e, he⟩
        refine Sym2.ind (fun u v h ↦ ?_) e he
        simp only [P, Sym2.lift_mk, gateCrosses_of_hadamard hget] at h
        rcases h with ⟨⟨hu, hv⟩ | ⟨hv, hu⟩, hxu, hxv⟩
        · exact ⟨u, v, hu, hv, hxu, hxv⟩
        · exact ⟨v, u, hv, hu, hxv, hxu⟩
    | diag a α hα d =>
      rw [gateConstTerm_of_diag C y z hget]
      simp_rw [gateLinearCoeff_of_diag C y z hget]
      have hno : ¬ ∃ e : Sym2 (FreeSegmentVar C), P i e := by
        rintro ⟨e, he⟩
        exact Sym2.ind (fun u v h ↦
          not_gateCrosses_of_diag hget u v h.1) e he
      simp only [hno, ↓reduceIte, add_zero]
      cases hp : pinnedBit y z (segBeforeGate C a i) with
      | some b =>
        have hev := evalSegmentVar_of_pinnedBit_some (x := x) hp
        have hnot : ∀ v : FreeSegmentVar C, segBeforeGate C a i ≠ v.toSegmentVar := fun v hv ↦ by
          rw [hv, pinnedBit_toSegmentVar] at hp; cases hp
        rw [hev]
        simp only [hnot, ↓reduceIte, ite_self, Finset.sum_const_zero, add_zero]
        cases b <;> simp
      | none =>
        obtain ⟨v₀, hv₀, hev⟩ := evalSegmentVar_of_pinnedBit_none (x := x) hp
        rw [hev, zero_add, Finset.sum_eq_single v₀]
        · simp [hv₀]
        · intro v _ hvv0
          have hns : segBeforeGate C a i ≠ v.toSegmentVar := fun h ↦
            hvv0 (FreeSegmentVar.toSegmentVar_injective C (h.symm.trans hv₀))
          simp [hns]
        · intro h; exact (h (Finset.mem_univ v₀)).elim
    | cz a b hne_ab =>
      rw [gateConstTerm_of_cz C y z hget]
      simp_rw [gateLinearCoeff_of_cz C y z hget]
      have hq := quad_term_decomp y z x (segBeforeGate C a i) (segBeforeGate C b i)
      dsimp only at hq
      rw [hq]
      congr 1
      refine if_congr ?_ rfl rfl
      constructor
      · rintro ⟨u, v, hu, hv, hxu, hxv⟩
        refine ⟨s(u, v), ?_⟩
        simp only [P, Sym2.lift_mk, gateCrosses_of_cz hget]
        exact ⟨Or.inl ⟨hu, hv⟩, hxu, hxv⟩
      · rintro ⟨e, he⟩
        refine Sym2.ind (fun u v h ↦ ?_) e he
        simp only [P, Sym2.lift_mk, gateCrosses_of_cz hget] at h
        rcases h with ⟨⟨hu, hv⟩ | ⟨hv, hu⟩, hxu, hxv⟩
        · exact ⟨u, v, hu, hv, hxu, hxv⟩
        · exact ⟨v, u, hv, hu, hxv, hxu⟩
  have huniq : ∀ (i : Fin C.length) (e₁ e₂ : Sym2 (FreeSegmentVar C)),
      P i e₁ → P i e₂ → e₁ = e₂ := by
    intro i e₁ e₂
    refine Sym2.ind (fun u₁ v₁ h₁ ↦ Sym2.ind (fun u₂ v₂ h₂ ↦ ?_) e₂) e₁
    simp only [P, Sym2.lift_mk] at h₁ h₂
    have hg1 := h₁.1
    have hg2 := h₂.1
    cases hget : C.get i with
    | hadamard a =>
      rw [gateCrosses_of_hadamard hget] at hg1 hg2
      rcases hg1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;> rcases hg2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
      · rw [FreeSegmentVar.toSegmentVar_injective C (h1a.symm.trans h2a),
          FreeSegmentVar.toSegmentVar_injective C (h1b.symm.trans h2b)]
      · rw [FreeSegmentVar.toSegmentVar_injective C (h1a.symm.trans h2a),
          FreeSegmentVar.toSegmentVar_injective C (h1b.symm.trans h2b), Sym2.eq_swap]
      · rw [FreeSegmentVar.toSegmentVar_injective C (h1a.symm.trans h2a),
          FreeSegmentVar.toSegmentVar_injective C (h1b.symm.trans h2b), Sym2.eq_swap]
      · rw [FreeSegmentVar.toSegmentVar_injective C (h1a.symm.trans h2a),
          FreeSegmentVar.toSegmentVar_injective C (h1b.symm.trans h2b)]
    | diag _ _ _ _ =>
      exact (not_gateCrosses_of_diag hget u₁ v₁ hg1).elim
    | cz a b _ =>
      rw [gateCrosses_of_cz hget] at hg1 hg2
      rcases hg1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;> rcases hg2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
      · rw [FreeSegmentVar.toSegmentVar_injective C (h1a.symm.trans h2a),
          FreeSegmentVar.toSegmentVar_injective C (h1b.symm.trans h2b)]
      · rw [FreeSegmentVar.toSegmentVar_injective C (h1a.symm.trans h2a),
          FreeSegmentVar.toSegmentVar_injective C (h1b.symm.trans h2b), Sym2.eq_swap]
      · rw [FreeSegmentVar.toSegmentVar_injective C (h1a.symm.trans h2a),
          FreeSegmentVar.toSegmentVar_injective C (h1b.symm.trans h2b), Sym2.eq_swap]
      · rw [FreeSegmentVar.toSegmentVar_injective C (h1a.symm.trans h2a),
          FreeSegmentVar.toSegmentVar_injective C (h1b.symm.trans h2b)]
  unfold rawPhasePoly
  simp_rw [hgate, Finset.sum_add_distrib]
  rw [I.phasePoly_eq]
  simp only [I, pinnedSop_constTerm, pinnedSop_linearCoeff]
  have hlin_swap :
      (∑ i : Fin C.length, ∑ v : FreeSegmentVar C,
        if x v then gateLinearCoeff C y z i v else 0) =
      ∑ v : FreeSegmentVar C,
        if x v then ∑ i : Fin C.length, gateLinearCoeff C y z i v else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    cases x v <;> simp
  have hquad_eq :
      (∑ i : Fin C.length, if ∃ e : Sym2 (FreeSegmentVar C), P i e then η else 0) =
      (pinnedSop hr_pos hr_even C y z).edgeCoeff *
        (((sopVariableGraph C).edgeFinset.filter fun e ↦ Sym2.lift ⟨fun u v ↦ x u && x v,
          fun _ _ ↦ Bool.and_comm _ _⟩ e).card : ZMod r) := by
    have hstep1 : ∀ i : Fin C.length,
        (if ∃ e, P i e then η else 0) = ∑ e : Sym2 (FreeSegmentVar C), if P i e then η else 0 := by
      intro i
      by_cases hex : ∃ e, P i e
      · obtain ⟨e₀, he₀⟩ := hex
        simp only [show ∃ e, P i e from ⟨e₀, he₀⟩, ↓reduceIte]
        rw [Finset.sum_eq_single e₀]
        · simp only [he₀, ↓reduceIte]
        · intro e _ hee₀
          simp only [show ¬ P i e from fun he ↦ hee₀ (huniq i e e₀ he he₀), ↓reduceIte]
        · intro h; exact (h (Finset.mem_univ e₀)).elim
      · simp only [hex, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun e _ ↦ by
          simp only [show ¬ P i e from fun he ↦ hex ⟨e, he⟩, ↓reduceIte]
    simp_rw [hstep1]
    rw [Finset.sum_comm]
    have hpair : ∀ e : Sym2 (FreeSegmentVar C),
        (∑ i : Fin C.length, if P i e then η else 0) =
        if e ∈ (sopVariableGraph C).edgeFinset.filter (fun e ↦ Sym2.lift ⟨fun u v ↦ x u && x v,
          fun _ _ ↦ Bool.and_comm _ _⟩ e) then η else 0 := by
      intro e
      refine Sym2.ind (fun u v ↦ ?_) e
      simp only [P, Sym2.lift_mk, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
        SimpleGraph.mem_edgeSet, sopVariableGraph_adj_iff]
      by_cases hxy : x u = true ∧ x v = true
      · simp only [hxy, and_true, Bool.and_self]
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
          mul_comm]
        dsimp only [η]
        rw [← crossMultiplicity_eq_card,
          ← QuadraticSop.edgeCoeff_eq (pinnedSop hr_pos hr_even C y z),
          QuadraticSop.edgeCoeff_mul_natCast_mod_two]
        by_cases hodd : Odd (crossMultiplicity C u v)
        · simp only [hodd, ↓reduceIte, Nat.odd_iff.mp hodd, Nat.cast_one, mul_one,
            QuadraticSop.edgeCoeff_eq]
        · simp only [hodd, ↓reduceIte, Nat.not_odd_iff.mp hodd, Nat.cast_zero, mul_zero]
      · have hxyb : (x u && x v) = false := by
          cases hxu : x u <;> cases hxv : x v <;> simp_all
        simp [hxy, hxyb]
    simp_rw [hpair]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      mul_comm, QuadraticSop.edgeCoeff_eq]
    congr 3
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_edgeFinset]
  rw [hlin_swap, hquad_eq, pinnedSop_graph]
  congr 4
  ext e
  simp

/-! ### 2. Inductive Feynman Path-Sum Identity -/

/-- When `g` is NOT a Hadamard gate, `FreeSegmentVar (g :: C)` is in bijection with
`FreeSegmentVar C`. -/
private def freeSegmentVarEquivOfNotHadamard {r n : ℕ} {g : HDiagCZGate r n}
    (hg : ∀ a, ¬ g.isHadamardOn a) (C : HDiagCZCircuit r n) :
    FreeSegmentVar (g :: C) ≃ FreeSegmentVar C where
  toFun v := ⟨v.wire, v.seg, v.one_le_seg, by
    have hlt := v.seg_lt
    rw [HDiagCZCircuit.hadamardDepth_cons] at hlt
    simp only [hg v.wire, ↓reduceIte, zero_add] at hlt
    exact hlt⟩
  invFun v := ⟨v.wire, v.seg, v.one_le_seg, by
    rw [HDiagCZCircuit.hadamardDepth_cons]
    simp only [hg v.wire, ↓reduceIte, zero_add]
    exact v.seg_lt⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- When `g = .hadamard a` and `C.hadamardDepth a = 0`,
`FreeSegmentVar (g :: C) ≃ FreeSegmentVar C`. -/
private def freeSegmentVarEquivOfHadamardDepthZero {r n : ℕ} {a : Fin n}
    (C : HDiagCZCircuit r n) (h0 : C.hadamardDepth a = 0) :
    FreeSegmentVar (HDiagCZGate.hadamard a :: C) ≃ FreeSegmentVar C where
  toFun v := ⟨v.wire, v.seg, v.one_le_seg, by
    have hlt := v.seg_lt
    rw [HDiagCZCircuit.hadamardDepth_cons] at hlt
    by_cases hwa : v.wire = a
    · simp only [hwa, HDiagCZGate.isHadamardOn_hadamard, ↓reduceIte, h0] at hlt
      have := v.one_le_seg; omega
    · simp only [HDiagCZGate.isHadamardOn_hadamard, Ne.symm hwa, ↓reduceIte, zero_add] at hlt
      exact hlt⟩
  invFun v := ⟨v.wire, v.seg, v.one_le_seg, by
    have hlt := v.seg_lt
    by_cases hwa : v.wire = a
    · rw [hwa, h0] at hlt; omega
    · rw [HDiagCZCircuit.hadamardDepth_cons]
      simp only [HDiagCZGate.isHadamardOn_hadamard, Ne.symm hwa, ↓reduceIte, zero_add]
      exact hlt⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- When `g = .hadamard a` and `1 ≤ C.hadamardDepth a`, `FreeSegmentVar (g :: C)` splits into the
new variable `(a, 1)` plus `FreeSegmentVar C` (shifted by `+1` on wire `a`). -/
private def freeSegmentVarEquivOfHadamardDepthPos {r n : ℕ} {a : Fin n}
    (C : HDiagCZCircuit r n) (hpos : 1 ≤ C.hadamardDepth a) :
    FreeSegmentVar (HDiagCZGate.hadamard a :: C) ≃ Option (FreeSegmentVar C) where
  toFun v :=
    if h : v.wire = a ∧ v.seg = 1 then none
    else some ⟨v.wire, if v.wire = a then v.seg - 1 else v.seg, by
      split_ifs with hwa
      · have hne1 : v.seg ≠ 1 := fun h1 ↦ h ⟨hwa, h1⟩
        have := v.one_le_seg; omega
      · exact v.one_le_seg, by
      have hlt := v.seg_lt
      rw [HDiagCZCircuit.hadamardDepth_cons] at hlt
      by_cases hwa : v.wire = a
      · simp only [hwa, ↓reduceIte]
        simp only [hwa, HDiagCZGate.isHadamardOn_hadamard, ↓reduceIte] at hlt
        omega
      · simp only [hwa, ↓reduceIte]
        simp only [HDiagCZGate.isHadamardOn_hadamard, Ne.symm hwa, ↓reduceIte, zero_add] at hlt
        exact hlt⟩
  invFun
    | none => ⟨a, 1, le_rfl, by rw [HDiagCZCircuit.hadamardDepth_cons]; simp; omega⟩
    | some v => ⟨v.wire, if v.wire = a then v.seg + 1 else v.seg, by
      split_ifs
      · omega
      · exact v.one_le_seg, by
      have hlt := v.seg_lt
      rw [HDiagCZCircuit.hadamardDepth_cons]
      by_cases hwa : v.wire = a
      · simp only [hwa, HDiagCZGate.isHadamardOn_hadamard, ↓reduceIte]
        rw [hwa] at hlt
        omega
      · simp only [hwa, HDiagCZGate.isHadamardOn_hadamard, Ne.symm hwa, ↓reduceIte, zero_add]
        exact hlt⟩
  left_inv v := by
    dsimp only
    by_cases h : v.wire = a ∧ v.seg = 1
    · simp only [h]
      exact FreeSegmentVar.ext h.1.symm h.2.symm
    · simp only [h, ↓reduceDIte]
      ext
      · rfl
      · dsimp only
        split_ifs with hwa
        · have := v.one_le_seg; omega
        · rfl
  right_inv o := by
    cases o with
    | none => simp
    | some v =>
      dsimp only
      have hnot : ¬ (v.wire = a ∧ (if v.wire = a then v.seg + 1 else v.seg) = 1) := by
        rintro ⟨hwa, h1⟩
        simp only [hwa, ↓reduceIte] at h1
        have := v.one_le_seg; omega
      simp only [hnot, ↓reduceDIte]
      congr 1
      ext
      · rfl
      · dsimp only
        split_ifs with hwa <;> omega

/-- Helper: transporting `evalSegmentVar` across a non-Hadamard prepended gate `g`. -/
private theorem evalSegmentVar_cons_of_notHadamard {r n : ℕ} {g : HDiagCZGate r n}
    (hg : ∀ a, ¬ g.isHadamardOn a) (C : HDiagCZCircuit r n) (y z : Fin n → Bool)
    (x : FreeSegmentVar (g :: C) → Bool) (c : Fin n) (k : ℕ)
    (hk : C.hadamardDepthBefore c k ≤ C.hadamardDepth c)
    (hk' : HDiagCZCircuit.hadamardDepthBefore (g :: C) c (k + 1) ≤
      HDiagCZCircuit.hadamardDepth (g :: C) c) :
    evalSegmentVar y z (x ∘ (freeSegmentVarEquivOfNotHadamard hg C).symm)
      ⟨c, C.hadamardDepthBefore c k, hk⟩ =
    evalSegmentVar y z x
      ⟨c, HDiagCZCircuit.hadamardDepthBefore (g :: C) c (k + 1), hk'⟩ := by
  have hdb : HDiagCZCircuit.hadamardDepthBefore (g :: C) c (k + 1) = C.hadamardDepthBefore c k := by
    rw [HDiagCZCircuit.hadamardDepthBefore_cons_succ]
    simp only [hg c, ↓reduceIte, zero_add]
  have hd : HDiagCZCircuit.hadamardDepth (g :: C) c = C.hadamardDepth c := by
    rw [HDiagCZCircuit.hadamardDepth_cons]
    simp only [hg c, ↓reduceIte, zero_add]
  by_cases h0 : C.hadamardDepthBefore c k = 0
  · rw [evalSegmentVar_of_zero y z _ h0, evalSegmentVar_of_zero y z _ (by simpa [hdb] using h0)]
  · by_cases hkd : C.hadamardDepthBefore c k = C.hadamardDepth c
    · rw [evalSegmentVar_of_depth y z _ h0 hkd,
        evalSegmentVar_of_depth y z _ (by simpa [hdb] using h0) (by simpa [hdb, hd] using hkd)]
    · let v : FreeSegmentVar C := ⟨c, C.hadamardDepthBefore c k, by omega, by omega⟩
      have h1 : (⟨c, C.hadamardDepthBefore c k, hk⟩ : SegmentVar C) = v.toSegmentVar :=
        SegmentVar.ext (by simp [v]) (by simp [v])
      have h2 : (⟨c, HDiagCZCircuit.hadamardDepthBefore (g :: C) c (k + 1), hk'⟩ :
          SegmentVar (g :: C)) = ((freeSegmentVarEquivOfNotHadamard hg C).symm v).toSegmentVar :=
        SegmentVar.ext (by simp [v, freeSegmentVarEquivOfNotHadamard])
          (by simp [hdb, v, freeSegmentVarEquivOfNotHadamard])
      rw [h1, h2, evalSegmentVar_toSegmentVar, evalSegmentVar_toSegmentVar]
      rfl

/-- Helper: transporting `evalSegmentVar` on `segBeforeGate` across a non-Hadamard gate. -/
private theorem evalSegmentVar_segBeforeGate_cons_of_notHadamard {r n : ℕ} {g : HDiagCZGate r n}
    (hg : ∀ a, ¬ g.isHadamardOn a) (C : HDiagCZCircuit r n) (y z : Fin n → Bool)
    (x : FreeSegmentVar (g :: C) → Bool) (c : Fin n) (i : Fin C.length) :
    evalSegmentVar y z (x ∘ (freeSegmentVarEquivOfNotHadamard hg C).symm)
      (segBeforeGate C c i) =
    evalSegmentVar y z x (segBeforeGate (g :: C) c i.succ) := by
  have hk : HDiagCZCircuit.hadamardDepthBefore C c i.val ≤ HDiagCZCircuit.hadamardDepth C c := by
    rw [HDiagCZCircuit.hadamardDepth_eq]
    exact HDiagCZCircuit.hadamardDepthBefore_mono C c (Nat.le_of_lt i.isLt)
  have hk' : HDiagCZCircuit.hadamardDepthBefore (g :: C) c (i.val + 1) ≤
      HDiagCZCircuit.hadamardDepth (g :: C) c := by
    rw [HDiagCZCircuit.hadamardDepth_eq]
    exact HDiagCZCircuit.hadamardDepthBefore_mono (g :: C) c (Nat.le_of_lt i.succ.isLt)
  have hs1 : segBeforeGate C c i = ⟨c, HDiagCZCircuit.hadamardDepthBefore C c i.val, hk⟩ :=
    SegmentVar.ext (by simp) (by simp)
  have hs2 : segBeforeGate (g :: C) c i.succ =
      ⟨c, HDiagCZCircuit.hadamardDepthBefore (g :: C) c (i.val + 1), hk'⟩ :=
    SegmentVar.ext (by simp) (by simp)
  rw [hs1, hs2]
  exact evalSegmentVar_cons_of_notHadamard hg C y z x c i.val hk hk'

/-- Helper: transporting `evalSegmentVar` on `segAfterGate` across a non-Hadamard gate. -/
private theorem evalSegmentVar_segAfterGate_cons_of_notHadamard {r n : ℕ} {g : HDiagCZGate r n}
    (hg : ∀ a, ¬ g.isHadamardOn a) (C : HDiagCZCircuit r n) (y z : Fin n → Bool)
    (x : FreeSegmentVar (g :: C) → Bool) (c : Fin n) (i : Fin C.length) :
    evalSegmentVar y z (x ∘ (freeSegmentVarEquivOfNotHadamard hg C).symm)
      (segAfterGate C c i) =
    evalSegmentVar y z x (segAfterGate (g :: C) c i.succ) := by
  have hk : HDiagCZCircuit.hadamardDepthBefore C c (i.val + 1) ≤
      HDiagCZCircuit.hadamardDepth C c := by
    rw [HDiagCZCircuit.hadamardDepth_eq]
    exact HDiagCZCircuit.hadamardDepthBefore_mono C c i.isLt
  have hk' : HDiagCZCircuit.hadamardDepthBefore (g :: C) c (i.val + 1 + 1) ≤
      HDiagCZCircuit.hadamardDepth (g :: C) c := by
    rw [HDiagCZCircuit.hadamardDepth_eq]
    exact HDiagCZCircuit.hadamardDepthBefore_mono (g :: C) c i.succ.isLt
  have hs1 : segAfterGate C c i = ⟨c, HDiagCZCircuit.hadamardDepthBefore C c (i.val + 1), hk⟩ :=
    SegmentVar.ext (by simp) (by simp)
  have hs2 : segAfterGate (g :: C) c i.succ =
      ⟨c, HDiagCZCircuit.hadamardDepthBefore (g :: C) c (i.val + 1 + 1), hk'⟩ :=
    SegmentVar.ext (by simp) (by simp)
  rw [hs1, hs2]
  exact evalSegmentVar_cons_of_notHadamard hg C y z x c (i.val + 1) hk hk'

/-- Inductive Feynman path-sum formula for `C.amplitude y z` in terms of `rawPhasePoly`. -/
private theorem amplitude_eq_rawPhaseSum {r n : ℕ} [NeZero r] (hr_even : Even r)
    (C : HDiagCZCircuit r n) (y z : Fin n → Bool) :
    HDiagCZCircuit.amplitude C y z =
      if BoundaryCompatible C y z then
        (HDiagCZCircuit.normFactor C)⁻¹ *
          ∑ x : FreeSegmentVar C → Bool, ZMod.stdAddChar (rawPhasePoly C y z x)
      else 0 := by
  induction C generalizing y with
  | nil =>
    have hcomp : BoundaryCompatible ([] : HDiagCZCircuit r n) y z ↔ y = z := by
      simp [boundaryCompatible_iff, funext_iff]
    rw [HDiagCZCircuit.amplitude_nil]
    by_cases hyz : y = z
    · subst hyz
      simp only [hcomp.mpr rfl, ↓reduceIte]
      have huniq : Unique (FreeSegmentVar ([] : HDiagCZCircuit r n) → Bool) :=
        ⟨⟨fun v ↦ (Nat.not_lt_zero v.seg (by simpa using v.seg_lt)).elim⟩, fun f ↦ funext fun v ↦
          (Nat.not_lt_zero v.seg (by simpa using v.seg_lt)).elim⟩
      simp [HDiagCZCircuit.normFactor_nil, rawPhasePoly]
    · simp only [hyz, ↓reduceIte, mt hcomp.mp hyz]
  | cons g C ih =>
    rw [HDiagCZCircuit.amplitude_cons]
    cases g with
    | diag a α hα d =>
      have hnotH : ∀ b : Fin n, ¬ (HDiagCZGate.diag a α hα d).isHadamardOn b :=
        fun b ↦ HDiagCZGate.isHadamardOn_diag a b α hα d
      have hcomp_iff : BoundaryCompatible (HDiagCZGate.diag a α hα d :: C) y z ↔
          BoundaryCompatible C y z := by
        simp [boundaryCompatible_iff, HDiagCZCircuit.hadamardDepth_cons, hnotH]
      have hsum_single :
          (∑ w : Fin n → Bool, HDiagCZCircuit.amplitude C w z *
            ((HDiagCZGate.diag a α hα d).toPlacedGate.matrix : Matrix _ _ ℂ) w y) =
          HDiagCZCircuit.amplitude C y z * (α * ZMod.stdAddChar (if y a then d else 0)) := by
        rw [Finset.sum_eq_single y]
        · rw [HDiagCZGate.toPlacedGate_matrix_apply hr_even]; simp
        · intro w _ hwy
          rw [HDiagCZGate.toPlacedGate_matrix_apply hr_even]; simp [hwy]
        · intro h; exact (h (Finset.mem_univ y)).elim
      rw [hsum_single, ih y]
      by_cases hc : BoundaryCompatible C y z
      · simp only [hc, hcomp_iff.mpr hc, ↓reduceIte]
        let e := freeSegmentVarEquivOfNotHadamard hnotH C
        have hnorm : (HDiagCZCircuit.normFactor (HDiagCZGate.diag a α hα d :: C))⁻¹ =
            (HDiagCZCircuit.normFactor C)⁻¹ * α := by
          rw [HDiagCZCircuit.normFactor_inv_cons]
          simp
        rw [hnorm]
        have hrearr :
            (HDiagCZCircuit.normFactor C)⁻¹ *
              (∑ x : FreeSegmentVar C → Bool, ZMod.stdAddChar (rawPhasePoly C y z x)) *
              (α * ZMod.stdAddChar (if y a then d else 0)) =
            (HDiagCZCircuit.normFactor C)⁻¹ * α *
              ((∑ x : FreeSegmentVar C → Bool, ZMod.stdAddChar (rawPhasePoly C y z x)) *
                ZMod.stdAddChar (if y a then d else 0)) := by ring
        rw [hrearr]
        congr 1
        rw [Finset.sum_mul]
        symm
        refine Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl Bool)) _ _ fun x ↦ ?_
        rw [← AddChar.map_add_eq_mul]
        congr 1
        unfold rawPhasePoly
        change ∑ i : Fin (C.length + 1),
          rawGatePhase (HDiagCZGate.diag a α hα d :: C) y z x i = _
        rw [Fin.sum_univ_succ, add_comm]
        congr 1
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          unfold rawGatePhase
          have hget : (HDiagCZGate.diag a α hα d :: C).get i.succ = C.get i := rfl
          rw [hget]
          cases C.get i with
          | hadamard b =>
            dsimp only
            rw [← evalSegmentVar_segBeforeGate_cons_of_notHadamard hnotH C y z x b i,
              ← evalSegmentVar_segAfterGate_cons_of_notHadamard hnotH C y z x b i]
            rfl
          | diag b _ _ _ =>
            dsimp only
            rw [← evalSegmentVar_segBeforeGate_cons_of_notHadamard hnotH C y z x b i]
            rfl
          | cz b c _ =>
            dsimp only
            rw [← evalSegmentVar_segBeforeGate_cons_of_notHadamard hnotH C y z x b i,
              ← evalSegmentVar_segBeforeGate_cons_of_notHadamard hnotH C y z x c i]
            rfl
        · unfold rawGatePhase
          have hget0 : (HDiagCZGate.diag a α hα d :: C).get 0 = .diag a α hα d := rfl
          rw [hget0]
          dsimp only
          rw [evalSegmentVar_of_zero y z x (by simp)]
          simp
      · simp only [hc, mt hcomp_iff.mp hc, ↓reduceIte, zero_mul]
    | cz a b hne =>
      have hnotH : ∀ c : Fin n, ¬ (HDiagCZGate.cz a b hne : HDiagCZGate r n).isHadamardOn c :=
        fun c ↦ HDiagCZGate.isHadamardOn_cz a b c hne
      have hcomp_iff : BoundaryCompatible (HDiagCZGate.cz a b hne :: C) y z ↔
          BoundaryCompatible C y z := by
        simp [boundaryCompatible_iff, HDiagCZCircuit.hadamardDepth_cons, hnotH]
      have hsum_single :
          (∑ w : Fin n → Bool, HDiagCZCircuit.amplitude C w z *
            ((HDiagCZGate.cz a b hne : HDiagCZGate r n).toPlacedGate.matrix : Matrix _ _ ℂ) w y) =
          HDiagCZCircuit.amplitude C y z *
            ZMod.stdAddChar (if y a && y b then ((r / 2 : ℕ) : ZMod r) else 0) := by
        rw [Finset.sum_eq_single y]
        · rw [HDiagCZGate.toPlacedGate_matrix_apply hr_even]; simp
        · intro w _ hwy
          rw [HDiagCZGate.toPlacedGate_matrix_apply hr_even]; simp [hwy]
        · intro h; exact (h (Finset.mem_univ y)).elim
      rw [hsum_single, ih y]
      by_cases hc : BoundaryCompatible C y z
      · simp only [hc, hcomp_iff.mpr hc, ↓reduceIte]
        let e := freeSegmentVarEquivOfNotHadamard hnotH C
        have hnorm : (HDiagCZCircuit.normFactor (HDiagCZGate.cz a b hne :: C))⁻¹ =
            (HDiagCZCircuit.normFactor C)⁻¹ := by
          rw [HDiagCZCircuit.normFactor_inv_cons]
          simp
        rw [hnorm, mul_assoc, Finset.sum_mul]
        congr 1
        symm
        refine Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl Bool)) _ _ fun x ↦ ?_
        rw [← AddChar.map_add_eq_mul]
        congr 1
        unfold rawPhasePoly
        change ∑ i : Fin (C.length + 1),
          rawGatePhase (HDiagCZGate.cz a b hne :: C) y z x i = _
        rw [Fin.sum_univ_succ, add_comm]
        congr 1
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          unfold rawGatePhase
          have hget : (HDiagCZGate.cz a b hne :: C).get i.succ = C.get i := rfl
          rw [hget]
          cases C.get i with
          | hadamard c =>
            dsimp only
            rw [← evalSegmentVar_segBeforeGate_cons_of_notHadamard hnotH C y z x c i,
              ← evalSegmentVar_segAfterGate_cons_of_notHadamard hnotH C y z x c i]
            rfl
          | diag c _ _ _ =>
            dsimp only
            rw [← evalSegmentVar_segBeforeGate_cons_of_notHadamard hnotH C y z x c i]
            rfl
          | cz c d _ =>
            dsimp only
            rw [← evalSegmentVar_segBeforeGate_cons_of_notHadamard hnotH C y z x c i,
              ← evalSegmentVar_segBeforeGate_cons_of_notHadamard hnotH C y z x d i]
            rfl
        · unfold rawGatePhase
          have hget0 : (HDiagCZGate.cz a b hne :: C).get 0 = .cz a b hne := rfl
          rw [hget0]
          dsimp only
          rw [evalSegmentVar_of_zero y z x (by simp), evalSegmentVar_of_zero y z x (by simp)]
          simp
      · simp only [hc, mt hcomp_iff.mp hc, ↓reduceIte, zero_mul]
    | hadamard a =>
      have hsum_bool :
          (∑ w : Fin n → Bool, HDiagCZCircuit.amplitude C w z *
            ((HDiagCZGate.hadamard a : HDiagCZGate r n).toPlacedGate.matrix :
              Matrix _ _ ℂ) w y) =
          ∑ b : Bool, HDiagCZCircuit.amplitude C (Function.update y a b) z *
            ((((Real.sqrt 2 : ℝ) : ℂ)⁻¹) *
              ZMod.stdAddChar (if b && y a then ((r / 2 : ℕ) : ZMod r) else 0)) := by
        let S : Finset (Fin n → Bool) :=
          (Finset.univ : Finset Bool).image (Function.update y a)
        have hzero : ∀ w ∈ (Finset.univ : Finset (Fin n → Bool)), w ∉ S →
            HDiagCZCircuit.amplitude C w z *
              ((HDiagCZGate.hadamard a : HDiagCZGate r n).toPlacedGate.matrix :
                Matrix _ _ ℂ) w y = 0 := by
          intro w _ hw
          rw [HDiagCZGate.toPlacedGate_matrix_apply hr_even]
          have hnot : ¬ ∀ j, j ≠ a → w j = y j := by
            intro hall
            apply hw
            rw [Finset.mem_image]
            refine ⟨w a, Finset.mem_univ _, ?_⟩
            ext j
            by_cases hja : j = a
            · subst hja; simp
            · simp [Function.update_of_ne hja, hall j hja]
          simp [hnot]
        rw [← Finset.sum_subset (Finset.subset_univ S) hzero]
        have hinj : Set.InjOn (Function.update y a) (Finset.univ : Finset Bool) := by
          intro b₁ _ b₂ _ heq
          simpa using congrFun heq a
        rw [Finset.sum_image hinj]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [HDiagCZGate.toPlacedGate_matrix_apply hr_even]
        have hoff : ∀ j, j ≠ a → Function.update y a b j = y j :=
          fun j hj ↦ Function.update_of_ne hj b y
        dsimp only
        rw [ite_eq_left_of_eq_true _ _ (eq_true hoff), Function.update_self]
      rw [hsum_bool]
      have hnorm : (HDiagCZCircuit.normFactor (HDiagCZGate.hadamard a :: C))⁻¹ =
          (HDiagCZCircuit.normFactor C)⁻¹ * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) := by
        rw [HDiagCZCircuit.normFactor_inv_cons]
        simp
      by_cases hd0 : HDiagCZCircuit.hadamardDepth C a = 0
      · have hcomp_b : ∀ b : Bool,
            BoundaryCompatible C (Function.update y a b) z ↔
              BoundaryCompatible (HDiagCZGate.hadamard a :: C) y z ∧ b = z a := by
          intro b
          rw [boundaryCompatible_iff, boundaryCompatible_iff]
          constructor
          · intro hbc
            refine ⟨fun c hc ↦ ?_, by simpa using hbc a hd0⟩
            have hca : c ≠ a := by
              intro h; subst h; rw [HDiagCZCircuit.hadamardDepth_cons] at hc; simp at hc
            have hc0 : HDiagCZCircuit.hadamardDepth C c = 0 := by
              rw [HDiagCZCircuit.hadamardDepth_cons] at hc
              simp only [HDiagCZGate.isHadamardOn_hadamard, Ne.symm hca, ↓reduceIte,
                zero_add] at hc
              exact hc
            simpa [Function.update_of_ne hca] using hbc c hc0
          · rintro ⟨hgc, rfl⟩ c hc
            by_cases hca : c = a
            · subst hca; simp
            · have hc' : HDiagCZCircuit.hadamardDepth (HDiagCZGate.hadamard a :: C) c = 0 := by
                rw [HDiagCZCircuit.hadamardDepth_cons]
                simp only [HDiagCZGate.isHadamardOn_hadamard, Ne.symm hca, ↓reduceIte, zero_add]
                exact hc
              simpa [Function.update_of_ne hca] using hgc c hc'
        by_cases hgc : BoundaryCompatible (HDiagCZGate.hadamard a :: C) y z
        · simp only [hgc, ↓reduceIte]
          rw [Finset.sum_eq_single (z a)]
          · rw [ih, hnorm]
            simp only [(hcomp_b (z a)).mpr ⟨hgc, rfl⟩, ↓reduceIte]
            let e := freeSegmentVarEquivOfHadamardDepthZero C hd0
            rw [mul_assoc,
              show (∑ x : FreeSegmentVar C → Bool,
                  ZMod.stdAddChar (rawPhasePoly C (Function.update y a (z a)) z x)) *
                ((((Real.sqrt 2 : ℝ) : ℂ)⁻¹) *
                  ZMod.stdAddChar (if z a && y a then ((r / 2 : ℕ) : ZMod r) else 0)) =
                (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) *
                  ((∑ x : FreeSegmentVar C → Bool,
                    ZMod.stdAddChar (rawPhasePoly C (Function.update y a (z a)) z x)) *
                    ZMod.stdAddChar (if z a && y a then ((r / 2 : ℕ) : ZMod r) else 0)) by ring,
              ← mul_assoc, Finset.sum_mul]
            congr 1
            symm
            refine Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl Bool)) _ _ fun x ↦ ?_
            rw [← AddChar.map_add_eq_mul]
            congr 1
            unfold rawPhasePoly
            change ∑ i : Fin (C.length + 1),
              rawGatePhase (HDiagCZGate.hadamard a :: C) y z x i = _
            rw [Fin.sum_univ_succ, add_comm]
            congr 1
            · refine Finset.sum_congr rfl fun i _ ↦ ?_
              have hev : ∀ (c : Fin n) (k : ℕ)
                  (hk : HDiagCZCircuit.hadamardDepthBefore C c k ≤ HDiagCZCircuit.hadamardDepth C c)
                  (hk' : HDiagCZCircuit.hadamardDepthBefore
                      (HDiagCZGate.hadamard a :: C) c (k + 1) ≤
                    HDiagCZCircuit.hadamardDepth (HDiagCZGate.hadamard a :: C) c),
                  evalSegmentVar (Function.update y a (z a)) z (x ∘ e.symm)
                    ⟨c, HDiagCZCircuit.hadamardDepthBefore C c k, hk⟩ =
                  evalSegmentVar y z x
                    ⟨c, HDiagCZCircuit.hadamardDepthBefore (HDiagCZGate.hadamard a :: C) c (k + 1),
                      hk'⟩ := by
                intro c k hk hk'
                by_cases hca : c = a
                · subst hca
                  have hk0 : HDiagCZCircuit.hadamardDepthBefore C c k = 0 := by omega
                  have hdb : HDiagCZCircuit.hadamardDepthBefore
                      (HDiagCZGate.hadamard c :: C) c (k + 1) = 1 := by
                    rw [HDiagCZCircuit.hadamardDepthBefore_cons_succ]; simp [hk0]
                  have hd : HDiagCZCircuit.hadamardDepth (HDiagCZGate.hadamard c :: C) c = 1 := by
                    rw [HDiagCZCircuit.hadamardDepth_cons]; simp [hd0]
                  rw [evalSegmentVar_of_zero _ _ _ hk0,
                    evalSegmentVar_of_depth _ _ _ (by simp [hdb]) (by simp [hdb, hd])]
                  simp
                · have hdb : HDiagCZCircuit.hadamardDepthBefore
                      (HDiagCZGate.hadamard a :: C) c (k + 1) =
                      HDiagCZCircuit.hadamardDepthBefore C c k := by
                    rw [HDiagCZCircuit.hadamardDepthBefore_cons_succ]
                    simp [Ne.symm hca]
                  have hd : HDiagCZCircuit.hadamardDepth (HDiagCZGate.hadamard a :: C) c =
                      HDiagCZCircuit.hadamardDepth C c := by
                    rw [HDiagCZCircuit.hadamardDepth_cons]
                    simp [Ne.symm hca]
                  by_cases h0 : HDiagCZCircuit.hadamardDepthBefore C c k = 0
                  · rw [evalSegmentVar_of_zero _ _ _ h0,
                      evalSegmentVar_of_zero _ _ _ (by simpa [hdb] using h0)]
                    exact Function.update_of_ne hca _ _
                  · by_cases hkd : HDiagCZCircuit.hadamardDepthBefore C c k =
                        HDiagCZCircuit.hadamardDepth C c
                    · rw [evalSegmentVar_of_depth _ _ _ h0 hkd,
                        evalSegmentVar_of_depth _ _ _ (by simpa [hdb] using h0)
                          (by simpa [hdb, hd] using hkd)]
                    · let v : FreeSegmentVar C :=
                        ⟨c, HDiagCZCircuit.hadamardDepthBefore C c k, by omega, by omega⟩
                      have h1 : (⟨c, HDiagCZCircuit.hadamardDepthBefore C c k, hk⟩ : SegmentVar C) =
                          v.toSegmentVar := SegmentVar.ext (by simp [v]) (by simp [v])
                      have h2 : (⟨c, HDiagCZCircuit.hadamardDepthBefore
                          (HDiagCZGate.hadamard a :: C) c (k + 1), hk'⟩ :
                          SegmentVar (HDiagCZGate.hadamard a :: C)) = (e.symm v).toSegmentVar :=
                        SegmentVar.ext (by simp [e, freeSegmentVarEquivOfHadamardDepthZero, v])
                          (by simp [hdb, e, freeSegmentVarEquivOfHadamardDepthZero, v])
                      rw [h1, h2, evalSegmentVar_toSegmentVar, evalSegmentVar_toSegmentVar]
                      rfl
              have hev_bef : ∀ c : Fin n,
                  evalSegmentVar (Function.update y a (z a)) z (x ∘ e.symm)
                    (segBeforeGate C c i) =
                  evalSegmentVar y z x
                    (segBeforeGate (HDiagCZGate.hadamard a :: C) c i.succ) := fun c ↦ by
                have hk : HDiagCZCircuit.hadamardDepthBefore C c i.val ≤
                    HDiagCZCircuit.hadamardDepth C c := by
                  rw [HDiagCZCircuit.hadamardDepth_eq]
                  exact HDiagCZCircuit.hadamardDepthBefore_mono C c (Nat.le_of_lt i.isLt)
                have hk' : HDiagCZCircuit.hadamardDepthBefore (HDiagCZGate.hadamard a :: C) c
                    (i.val + 1) ≤ HDiagCZCircuit.hadamardDepth (HDiagCZGate.hadamard a :: C) c := by
                  rw [HDiagCZCircuit.hadamardDepth_eq]
                  exact HDiagCZCircuit.hadamardDepthBefore_mono _ c (Nat.le_of_lt i.succ.isLt)
                have hs1 : segBeforeGate C c i =
                    ⟨c, HDiagCZCircuit.hadamardDepthBefore C c i.val, hk⟩ :=
                  SegmentVar.ext (by simp) (by simp)
                have hs2 : segBeforeGate (HDiagCZGate.hadamard a :: C) c i.succ =
                    ⟨c, HDiagCZCircuit.hadamardDepthBefore _ c (i.val + 1), hk'⟩ :=
                  SegmentVar.ext (by simp) (by simp)
                rw [hs1, hs2]; exact hev c i.val hk hk'
              have hev_aft : ∀ c : Fin n,
                  evalSegmentVar (Function.update y a (z a)) z (x ∘ e.symm)
                    (segAfterGate C c i) =
                  evalSegmentVar y z x
                    (segAfterGate (HDiagCZGate.hadamard a :: C) c i.succ) := fun c ↦ by
                have hk : HDiagCZCircuit.hadamardDepthBefore C c (i.val + 1) ≤
                    HDiagCZCircuit.hadamardDepth C c := by
                  rw [HDiagCZCircuit.hadamardDepth_eq]
                  exact HDiagCZCircuit.hadamardDepthBefore_mono C c i.isLt
                have hk' : HDiagCZCircuit.hadamardDepthBefore (HDiagCZGate.hadamard a :: C) c
                    (i.val + 1 + 1) ≤
                    HDiagCZCircuit.hadamardDepth (HDiagCZGate.hadamard a :: C) c := by
                  rw [HDiagCZCircuit.hadamardDepth_eq]
                  exact HDiagCZCircuit.hadamardDepthBefore_mono _ c i.succ.isLt
                have hs1 : segAfterGate C c i =
                    ⟨c, HDiagCZCircuit.hadamardDepthBefore C c (i.val + 1), hk⟩ :=
                  SegmentVar.ext (by simp) (by simp)
                have hs2 : segAfterGate (HDiagCZGate.hadamard a :: C) c i.succ =
                    ⟨c, HDiagCZCircuit.hadamardDepthBefore _ c (i.val + 1 + 1), hk'⟩ :=
                  SegmentVar.ext (by simp) (by simp)
                rw [hs1, hs2]; exact hev c (i.val + 1) hk hk'
              unfold rawGatePhase
              have hget : (HDiagCZGate.hadamard a :: C).get i.succ = C.get i := rfl
              rw [hget]
              cases C.get i with
              | hadamard c =>
                dsimp only; rw [← hev_bef c, ← hev_aft c]; rfl
              | diag c _ _ _ =>
                dsimp only; rw [← hev_bef c]; rfl
              | cz c d _ =>
                dsimp only; rw [← hev_bef c, ← hev_bef d]; rfl
            · unfold rawGatePhase
              have hget0 : (HDiagCZGate.hadamard a :: C).get 0 = .hadamard a := rfl
              rw [hget0]
              dsimp only
              have hbef : evalSegmentVar y z x
                  (segBeforeGate (HDiagCZGate.hadamard a :: C) a 0) = y a := by
                simpa using evalSegmentVar_of_zero y z x
                  (s := segBeforeGate (HDiagCZGate.hadamard a :: C) a 0) (by simp)
              have h1 :
                  HDiagCZCircuit.hadamardDepthBefore (HDiagCZGate.hadamard a :: C) a 1 = 1 := by
                rw [HDiagCZCircuit.hadamardDepthBefore_cons_succ]; simp
              have hd : HDiagCZCircuit.hadamardDepth (HDiagCZGate.hadamard a :: C) a = 1 := by
                rw [HDiagCZCircuit.hadamardDepth_cons]; simp [hd0]
              have haft : evalSegmentVar y z x
                  (segAfterGate (HDiagCZGate.hadamard a :: C) a 0) = z a := by
                simpa using evalSegmentVar_of_depth y z x
                  (s := segAfterGate (HDiagCZGate.hadamard a :: C) a 0)
                  (by simp [h1]) (by simp [h1, hd])
              rw [hbef, haft, Bool.and_comm]
          · intro b _ hbne
            rw [ih]
            simp only [show ¬ BoundaryCompatible C (Function.update y a b) z from by
              rw [hcomp_b]; exact fun h ↦ hbne h.2, ↓reduceIte, zero_mul]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · simp only [hgc, ↓reduceIte]
          refine Finset.sum_eq_zero fun b _ ↦ ?_
          rw [ih]
          simp only [show ¬ BoundaryCompatible C (Function.update y a b) z from by
            rw [hcomp_b]; exact fun h ↦ hgc h.1, ↓reduceIte, zero_mul]
      · have hpos : 1 ≤ HDiagCZCircuit.hadamardDepth C a := Nat.pos_of_ne_zero hd0
        have hcomp_b : ∀ b : Bool,
            BoundaryCompatible C (Function.update y a b) z ↔
              BoundaryCompatible (HDiagCZGate.hadamard a :: C) y z := by
          intro b
          rw [boundaryCompatible_iff, boundaryCompatible_iff]
          constructor
          · intro hbc c hc
            have hca : c ≠ a := by
              intro h; subst h; rw [HDiagCZCircuit.hadamardDepth_cons] at hc; simp at hc
            have hc0 : HDiagCZCircuit.hadamardDepth C c = 0 := by
              rw [HDiagCZCircuit.hadamardDepth_cons] at hc
              simp only [HDiagCZGate.isHadamardOn_hadamard, Ne.symm hca, ↓reduceIte,
                zero_add] at hc
              exact hc
            simpa [Function.update_of_ne hca] using hbc c hc0
          · intro hgc c hc
            have hca : c ≠ a := by intro h; subst h; omega
            have hc' : HDiagCZCircuit.hadamardDepth (HDiagCZGate.hadamard a :: C) c = 0 := by
              rw [HDiagCZCircuit.hadamardDepth_cons]
              simp only [HDiagCZGate.isHadamardOn_hadamard, Ne.symm hca, ↓reduceIte, zero_add]
              exact hc
            simpa [Function.update_of_ne hca] using hgc c hc'
        by_cases hgc : BoundaryCompatible (HDiagCZGate.hadamard a :: C) y z
        · simp only [hgc, ↓reduceIte]
          simp only [ih, show ∀ b, BoundaryCompatible C (Function.update y a b) z from
            fun b ↦ (hcomp_b b).mpr hgc, ↓reduceIte]
          let e := freeSegmentVarEquivOfHadamardDepthPos C hpos
          let eFun : (FreeSegmentVar (HDiagCZGate.hadamard a :: C) → Bool) ≃
              Bool × (FreeSegmentVar C → Bool) :=
            (Equiv.arrowCongr e (Equiv.refl Bool)).trans
              { toFun := fun f ↦ (f none, fun v ↦ f (some v))
                invFun := fun p o ↦ match o with | none => p.1 | some v => p.2 v
                left_inv := fun f ↦ by ext o; cases o <;> rfl
                right_inv := fun ⟨_, _⟩ ↦ rfl }
          rw [hnorm, ← eFun.symm.sum_comp, Fintype.sum_prod_type, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [mul_assoc,
            show (∑ x' : FreeSegmentVar C → Bool,
                ZMod.stdAddChar (rawPhasePoly C (Function.update y a b) z x')) *
              ((((Real.sqrt 2 : ℝ) : ℂ)⁻¹) *
                ZMod.stdAddChar (if b && y a then ((r / 2 : ℕ) : ZMod r) else 0)) =
              (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) *
                ((∑ x' : FreeSegmentVar C → Bool,
                  ZMod.stdAddChar (rawPhasePoly C (Function.update y a b) z x')) *
                  ZMod.stdAddChar (if b && y a then ((r / 2 : ℕ) : ZMod r) else 0)) by ring,
            ← mul_assoc]
          congr 1
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x' _ ↦ ?_
          rw [← AddChar.map_add_eq_mul]
          congr 1
          let x : FreeSegmentVar (HDiagCZGate.hadamard a :: C) → Bool := eFun.symm (b, x')
          have hx_none : x (e.symm none) = b := by
            simp [x, eFun, Equiv.symm_trans_apply, Equiv.arrowCongr_symm]
          have hx_some : ∀ v : FreeSegmentVar C, x (e.symm (some v)) = x' v := fun v ↦ by
            simp [x, eFun, Equiv.symm_trans_apply, Equiv.arrowCongr_symm]
          change rawPhasePoly C (Function.update y a b) z x' + _ = rawPhasePoly _ y z x
          symm
          unfold rawPhasePoly
          change ∑ i : Fin (C.length + 1),
            rawGatePhase (HDiagCZGate.hadamard a :: C) y z x i = _
          rw [Fin.sum_univ_succ, add_comm]
          congr 1
          · refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hev : ∀ (c : Fin n) (k : ℕ)
                (hk : HDiagCZCircuit.hadamardDepthBefore C c k ≤ HDiagCZCircuit.hadamardDepth C c)
                (hk' : HDiagCZCircuit.hadamardDepthBefore (HDiagCZGate.hadamard a :: C) c (k + 1) ≤
                  HDiagCZCircuit.hadamardDepth (HDiagCZGate.hadamard a :: C) c),
                evalSegmentVar (Function.update y a b) z x'
                  ⟨c, HDiagCZCircuit.hadamardDepthBefore C c k, hk⟩ =
                evalSegmentVar y z x
                  ⟨c, HDiagCZCircuit.hadamardDepthBefore (HDiagCZGate.hadamard a :: C) c (k + 1),
                    hk'⟩ := by
              intro c k hk hk'
              by_cases hca : c = a
              · subst hca
                have hdb : HDiagCZCircuit.hadamardDepthBefore
                    (HDiagCZGate.hadamard c :: C) c (k + 1) =
                    HDiagCZCircuit.hadamardDepthBefore C c k + 1 := by
                  rw [HDiagCZCircuit.hadamardDepthBefore_cons_succ]; simp [add_comm]
                have hd : HDiagCZCircuit.hadamardDepth (HDiagCZGate.hadamard c :: C) c =
                    HDiagCZCircuit.hadamardDepth C c + 1 := by
                  rw [HDiagCZCircuit.hadamardDepth_cons]; simp [add_comm]
                by_cases h0 : HDiagCZCircuit.hadamardDepthBefore C c k = 0
                · rw [evalSegmentVar_of_zero _ _ _ h0]
                  simp only [Function.update_self]
                  have hs : (⟨c, HDiagCZCircuit.hadamardDepthBefore
                      (HDiagCZGate.hadamard c :: C) c (k + 1), hk'⟩ :
                      SegmentVar (HDiagCZGate.hadamard c :: C)) = (e.symm none).toSegmentVar :=
                    SegmentVar.ext (by simp [e, freeSegmentVarEquivOfHadamardDepthPos])
                      (by simp [hdb, h0, e, freeSegmentVarEquivOfHadamardDepthPos])
                  rw [hs, evalSegmentVar_toSegmentVar, hx_none]
                · by_cases hkd : HDiagCZCircuit.hadamardDepthBefore C c k =
                      HDiagCZCircuit.hadamardDepth C c
                  · rw [evalSegmentVar_of_depth _ _ _ h0 hkd,
                      evalSegmentVar_of_depth _ _ _ (by simp [hdb]) (by simp [hdb, hd, hkd])]
                  · let v : FreeSegmentVar C :=
                      ⟨c, HDiagCZCircuit.hadamardDepthBefore C c k, by omega, by omega⟩
                    have h1 : (⟨c, HDiagCZCircuit.hadamardDepthBefore C c k, hk⟩ : SegmentVar C) =
                        v.toSegmentVar := SegmentVar.ext (by simp [v]) (by simp [v])
                    have h2 : (⟨c, HDiagCZCircuit.hadamardDepthBefore
                        (HDiagCZGate.hadamard c :: C) c (k + 1), hk'⟩ :
                        SegmentVar (HDiagCZGate.hadamard c :: C)) =
                        (e.symm (some v)).toSegmentVar :=
                      SegmentVar.ext (by simp [e, freeSegmentVarEquivOfHadamardDepthPos, v])
                        (by simp [hdb, v, e, freeSegmentVarEquivOfHadamardDepthPos])
                    rw [h1, h2, evalSegmentVar_toSegmentVar, evalSegmentVar_toSegmentVar, hx_some]
              · have hdb : HDiagCZCircuit.hadamardDepthBefore
                    (HDiagCZGate.hadamard a :: C) c (k + 1) =
                    HDiagCZCircuit.hadamardDepthBefore C c k := by
                  rw [HDiagCZCircuit.hadamardDepthBefore_cons_succ]; simp [Ne.symm hca]
                have hd : HDiagCZCircuit.hadamardDepth (HDiagCZGate.hadamard a :: C) c =
                    HDiagCZCircuit.hadamardDepth C c := by
                  rw [HDiagCZCircuit.hadamardDepth_cons]; simp [Ne.symm hca]
                by_cases h0 : HDiagCZCircuit.hadamardDepthBefore C c k = 0
                · rw [evalSegmentVar_of_zero _ _ _ h0,
                    evalSegmentVar_of_zero _ _ _ (by simpa [hdb] using h0)]
                  exact Function.update_of_ne hca _ _
                · by_cases hkd : HDiagCZCircuit.hadamardDepthBefore C c k =
                      HDiagCZCircuit.hadamardDepth C c
                  · rw [evalSegmentVar_of_depth _ _ _ h0 hkd,
                      evalSegmentVar_of_depth _ _ _ (by simpa [hdb] using h0)
                        (by simpa [hdb, hd] using hkd)]
                  · let v : FreeSegmentVar C :=
                      ⟨c, HDiagCZCircuit.hadamardDepthBefore C c k, by omega, by omega⟩
                    have h1 : (⟨c, HDiagCZCircuit.hadamardDepthBefore C c k, hk⟩ : SegmentVar C) =
                        v.toSegmentVar := SegmentVar.ext (by simp [v]) (by simp [v])
                    have h2 : (⟨c, HDiagCZCircuit.hadamardDepthBefore
                        (HDiagCZGate.hadamard a :: C) c (k + 1), hk'⟩ :
                        SegmentVar (HDiagCZGate.hadamard a :: C)) =
                        (e.symm (some v)).toSegmentVar :=
                      SegmentVar.ext (by simp [e, freeSegmentVarEquivOfHadamardDepthPos, v])
                        (by simp [hdb, hca, v, e, freeSegmentVarEquivOfHadamardDepthPos])
                    rw [h1, h2, evalSegmentVar_toSegmentVar, evalSegmentVar_toSegmentVar, hx_some]
            have hev_bef : ∀ c : Fin n,
                evalSegmentVar (Function.update y a b) z x' (segBeforeGate C c i) =
                evalSegmentVar y z x (segBeforeGate (HDiagCZGate.hadamard a :: C) c i.succ) :=
              fun c ↦ by
                have hk : HDiagCZCircuit.hadamardDepthBefore C c i.val ≤
                    HDiagCZCircuit.hadamardDepth C c := by
                  rw [HDiagCZCircuit.hadamardDepth_eq]
                  exact HDiagCZCircuit.hadamardDepthBefore_mono C c (Nat.le_of_lt i.isLt)
                have hk' : HDiagCZCircuit.hadamardDepthBefore (HDiagCZGate.hadamard a :: C) c
                    (i.val + 1) ≤ HDiagCZCircuit.hadamardDepth (HDiagCZGate.hadamard a :: C) c := by
                  rw [HDiagCZCircuit.hadamardDepth_eq]
                  exact HDiagCZCircuit.hadamardDepthBefore_mono _ c (Nat.le_of_lt i.succ.isLt)
                have hs1 : segBeforeGate C c i =
                    ⟨c, HDiagCZCircuit.hadamardDepthBefore C c i.val, hk⟩ :=
                  SegmentVar.ext (by simp) (by simp)
                have hs2 : segBeforeGate (HDiagCZGate.hadamard a :: C) c i.succ =
                    ⟨c, HDiagCZCircuit.hadamardDepthBefore _ c (i.val + 1), hk'⟩ :=
                  SegmentVar.ext (by simp) (by simp)
                rw [hs1, hs2]; exact hev c i.val hk hk'
            have hev_aft : ∀ c : Fin n,
                evalSegmentVar (Function.update y a b) z x' (segAfterGate C c i) =
                evalSegmentVar y z x (segAfterGate (HDiagCZGate.hadamard a :: C) c i.succ) :=
              fun c ↦ by
                have hk : HDiagCZCircuit.hadamardDepthBefore C c (i.val + 1) ≤
                    HDiagCZCircuit.hadamardDepth C c := by
                  rw [HDiagCZCircuit.hadamardDepth_eq]
                  exact HDiagCZCircuit.hadamardDepthBefore_mono C c i.isLt
                have hk' : HDiagCZCircuit.hadamardDepthBefore (HDiagCZGate.hadamard a :: C) c
                    (i.val + 1 + 1) ≤
                    HDiagCZCircuit.hadamardDepth (HDiagCZGate.hadamard a :: C) c := by
                  rw [HDiagCZCircuit.hadamardDepth_eq]
                  exact HDiagCZCircuit.hadamardDepthBefore_mono _ c i.succ.isLt
                have hs1 : segAfterGate C c i =
                    ⟨c, HDiagCZCircuit.hadamardDepthBefore C c (i.val + 1), hk⟩ :=
                  SegmentVar.ext (by simp) (by simp)
                have hs2 : segAfterGate (HDiagCZGate.hadamard a :: C) c i.succ =
                    ⟨c, HDiagCZCircuit.hadamardDepthBefore _ c (i.val + 1 + 1), hk'⟩ :=
                  SegmentVar.ext (by simp) (by simp)
                rw [hs1, hs2]; exact hev c (i.val + 1) hk hk'
            unfold rawGatePhase
            have hget : (HDiagCZGate.hadamard a :: C).get i.succ = C.get i := rfl
            rw [hget]
            cases C.get i with
            | hadamard c =>
              dsimp only; rw [← hev_bef c, ← hev_aft c]
            | diag c _ _ _ =>
              dsimp only; rw [← hev_bef c]
            | cz c d _ =>
              dsimp only; rw [← hev_bef c, ← hev_bef d]
          · unfold rawGatePhase
            have hget0 : (HDiagCZGate.hadamard a :: C).get 0 = .hadamard a := rfl
            rw [hget0]
            dsimp only
            have hbef : evalSegmentVar y z x
                (segBeforeGate (HDiagCZGate.hadamard a :: C) a 0) = y a := by
              simpa using evalSegmentVar_of_zero y z x
                (s := segBeforeGate (HDiagCZGate.hadamard a :: C) a 0) (by simp)
            have h1 : HDiagCZCircuit.hadamardDepthBefore (HDiagCZGate.hadamard a :: C) a 1 = 1 := by
              rw [HDiagCZCircuit.hadamardDepthBefore_cons_succ]; simp
            have hs : segAfterGate (HDiagCZGate.hadamard a :: C) a 0 = (e.symm none).toSegmentVar :=
              SegmentVar.ext (by simp [e, freeSegmentVarEquivOfHadamardDepthPos])
                (by simp [h1, e, freeSegmentVarEquivOfHadamardDepthPos])
            have haft : evalSegmentVar y z x
                (segAfterGate (HDiagCZGate.hadamard a :: C) a 0) = b := by
              rw [hs, evalSegmentVar_toSegmentVar, hx_none]
            rw [hbef, haft, Bool.and_comm]
        · simp only [hgc, ↓reduceIte]
          refine Finset.sum_eq_zero fun b _ ↦ ?_
          rw [ih]
          simp only [show ¬ BoundaryCompatible C (Function.update y a b) z from by
            rw [hcomp_b]; exact hgc, ↓reduceIte, zero_mul]

/-- Incompatible boundary assignments yield amplitude `0` (Section 3.1). -/
theorem amplitude_eq_zero_of_not_boundaryCompatible {r n : ℕ} [NeZero r] (hr_even : Even r)
    (C : HDiagCZCircuit r n) (y z : Fin n → Bool) (h : ¬ BoundaryCompatible C y z) :
    C.amplitude y z = 0 := by
  rw [amplitude_eq_rawPhaseSum hr_even]
  simp only [h, ↓reduceIte]

/-- **Amplitude = Quadratic SOP Value** (Sections 3.1 and 6.2): for every circuit `C` over
`{H, D_{α,β}, CZ}` with commensurate phases modulo an even positive integer `r`, and any
boundary-compatible basis states `y, z`, the amplitude `⟨z | C | y⟩` equals the SOP value `Z` of
`pinnedSop C y z`. -/
theorem amplitude_eq_pinnedSop_sopValue {r n : ℕ} (hr_pos : 0 < r) (hr_even : Even r)
    [NeZero r] (C : HDiagCZCircuit r n) (y z : Fin n → Bool)
    (hcomp : BoundaryCompatible C y z) :
    C.amplitude y z = (pinnedSop hr_pos hr_even C y z).sopValue := by
  rw [amplitude_eq_rawPhaseSum hr_even]
  simp only [hcomp, ↓reduceIte]
  rw [QuadraticSop.sopValue_eq, pinnedSop_normFactor, QuadraticSop.sopSum_eq_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [rawPhasePoly_eq_pinnedSop_phasePoly hr_pos hr_even C y z x]

/-- Specialization to `{H, T, CZ}` circuits (`r = 8`, `R = (√2)^{m_H}`). -/
theorem amplitude_eq_sopValue_of_isHTCZ {n : ℕ} (C : HDiagCZCircuit 8 n) (hC : C.IsHTCZ)
    (y z : Fin n → Bool) (hcomp : BoundaryCompatible C y z) :
    C.amplitude y z =
      (((Real.sqrt 2 : ℝ) : ℂ) ^ C.hadamardCount)⁻¹ *
        (pinnedSop (by decide) ⟨4, rfl⟩ C y z).sopSum := by
  have h8pos : (0 : ℕ) < 8 := by decide
  have h8even : Even (8 : ℕ) := ⟨4, rfl⟩
  rw [amplitude_eq_pinnedSop_sopValue h8pos h8even C y z hcomp,
    QuadraticSop.sopValue_eq, pinnedSop_normFactor,
    HDiagCZCircuit.normFactor_eq_sqrt_two_pow_of_isHTCZ hC]

/-! ### 3. Running 3-Qubit Example (Examples `ex:circuit` and `ex:gc`) -/

/-- The 3-qubit, 9-gate running example circuit `C` of Figure 1 / Example 1 (`ex:circuit`):
`H_0, H_1, H_2, CZ_{0,1}, CZ_{1,2}, T_1, H_0, H_1, H_2`. -/
noncomputable def runningExampleCircuit : HDiagCZCircuit 8 3 :=
  [ .hadamard 0, .hadamard 1, .hadamard 2,
    .cz 0 1 (by decide), .cz 1 2 (by decide),
    HDiagCZGate.tGate 1,
    .hadamard 0, .hadamard 1, .hadamard 2 ]

/-- `runningExampleCircuit` is over `{H, T, CZ}`. -/
theorem runningExampleCircuit_isHTCZ : runningExampleCircuit.IsHTCZ := by
  rw [HDiagCZCircuit.isHTCZ_iff]
  intro g hg
  simp only [runningExampleCircuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- `runningExampleCircuit` has 9 gates and 6 Hadamard gates (Example 1). -/
theorem runningExampleCircuit_counts :
    runningExampleCircuit.length = 9 ∧ runningExampleCircuit.hadamardCount = 6 := by
  constructor
  · rfl
  · simp [runningExampleCircuit]

/-- Every wire of `runningExampleCircuit` has Hadamard depth `2` (Example 4). -/
theorem runningExampleCircuit_hadamardDepth (a : Fin 3) :
    runningExampleCircuit.hadamardDepth a = 2 := by
  fin_cases a <;>
    simp [runningExampleCircuit, HDiagCZCircuit.hadamardDepth_cons]

/-- Pinning `|000⟩ → |000⟩` is boundary-compatible for `runningExampleCircuit`. -/
theorem runningExampleCircuit_boundaryCompatible :
    BoundaryCompatible runningExampleCircuit (fun _ ↦ false) (fun _ ↦ false) := by
  rw [boundaryCompatible_iff]
  intro a h0
  rw [runningExampleCircuit_hadamardDepth a] at h0

/-- The SOP variable graph of `runningExampleCircuit` is isomorphic to the 3-vertex path `P_3`
(Example 4, `ex:gc`, Figure 3). -/
noncomputable def runningExampleSopGraphIso :
    sopVariableGraph runningExampleCircuit ≃g SimpleGraph.pathGraph 3 where
  toFun v := v.wire
  invFun a := ⟨a, 1, le_rfl, by rw [runningExampleCircuit_hadamardDepth a]; omega⟩
  left_inv v := by
    have hlt := v.seg_lt
    rw [runningExampleCircuit_hadamardDepth v.wire] at hlt
    have h1 := v.one_le_seg
    exact FreeSegmentVar.ext rfl (by dsimp only; omega)
  right_inv _ := rfl
  map_rel_iff' {u v} := by
    have hu : u.seg = 1 := by
      have h1 := u.one_le_seg; have h2 := u.seg_lt
      rw [runningExampleCircuit_hadamardDepth u.wire] at h2; omega
    have hv : v.seg = 1 := by
      have h1 := v.one_le_seg; have h2 := v.seg_lt
      rw [runningExampleCircuit_hadamardDepth v.wire] at h2; omega
    have hmult : ∀ a b : Fin 3,
        crossMultiplicity runningExampleCircuit
          ⟨a, 1, le_rfl, by rw [runningExampleCircuit_hadamardDepth a]; omega⟩
          ⟨b, 1, le_rfl, by rw [runningExampleCircuit_hadamardDepth b]; omega⟩ =
        if (SimpleGraph.pathGraph 3).Adj a b then 1 else 0 := by
      intro a b
      have hcr : ∀ i : Fin runningExampleCircuit.length,
          gateCrosses runningExampleCircuit i
            ⟨a, 1, le_rfl, by rw [runningExampleCircuit_hadamardDepth a]; omega⟩
            ⟨b, 1, le_rfl, by rw [runningExampleCircuit_hadamardDepth b]; omega⟩ ↔
          (i.val = 3 ∧ ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0))) ∨
          (i.val = 4 ∧ ((a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1))) := by
        rintro ⟨k, hk⟩
        have hk9 : k < 9 := runningExampleCircuit_counts.1 ▸ hk
        cases hget : runningExampleCircuit.get ⟨k, hk⟩ with
        | hadamard w =>
          rw [gateCrosses_of_hadamard hget]
          interval_cases k <;>
            simp only [runningExampleCircuit, List.get_eq_getElem, List.getElem_cons_zero,
              List.getElem_cons_succ, HDiagCZGate.hadamard.injEq, reduceCtorEq] at hget <;>
            (subst hget; simp only [runningExampleCircuit, SegmentVar.ext_iff,
              segBeforeGate_wire, segBeforeGate_seg, segAfterGate_wire, segAfterGate_seg,
              FreeSegmentVar.toSegmentVar_wire, FreeSegmentVar.toSegmentVar_seg,
              HDiagCZCircuit.hadamardDepthBefore_zero,
              HDiagCZCircuit.hadamardDepthBefore_cons_succ, HDiagCZGate.isHadamardOn_hadamard,
              HDiagCZGate.isHadamardOn_diag, HDiagCZGate.isHadamardOn_cz,
              Fin.isValue, Fin.reduceEq];
              fin_cases a <;> fin_cases b <;> decide)
        | diag w α hα d =>
          have hnot := not_gateCrosses_of_diag hget
            ⟨a, 1, le_rfl, by rw [runningExampleCircuit_hadamardDepth a]; omega⟩
            ⟨b, 1, le_rfl, by rw [runningExampleCircuit_hadamardDepth b]; omega⟩
          interval_cases k <;>
            simp only [runningExampleCircuit, List.get_eq_getElem, List.getElem_cons_zero,
              List.getElem_cons_succ, reduceCtorEq] at hget
          simpa using hnot
        | cz w₁ w₂ hne =>
          rw [gateCrosses_of_cz hget]
          interval_cases k <;>
            simp only [runningExampleCircuit, List.get_eq_getElem, List.getElem_cons_zero,
              List.getElem_cons_succ, HDiagCZGate.cz.injEq, reduceCtorEq] at hget <;>
            (rcases hget with ⟨rfl, rfl⟩; simp only [runningExampleCircuit, SegmentVar.ext_iff,
              segBeforeGate_wire, segBeforeGate_seg, FreeSegmentVar.toSegmentVar_wire,
              FreeSegmentVar.toSegmentVar_seg, HDiagCZCircuit.hadamardDepthBefore_zero,
              HDiagCZCircuit.hadamardDepthBefore_cons_succ, HDiagCZGate.isHadamardOn_hadamard,
              HDiagCZGate.isHadamardOn_cz, Fin.isValue, Fin.reduceEq];
              fin_cases a <;> fin_cases b <;> decide)
      rw [crossMultiplicity_eq_card]
      have heq : (Finset.univ.filter fun i : Fin runningExampleCircuit.length ↦
          gateCrosses runningExampleCircuit i
            ⟨a, 1, le_rfl, by rw [runningExampleCircuit_hadamardDepth a]; omega⟩
            ⟨b, 1, le_rfl, by rw [runningExampleCircuit_hadamardDepth b]; omega⟩) =
          Finset.univ.filter fun i : Fin runningExampleCircuit.length ↦
            (i.val = 3 ∧ ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0))) ∨
            (i.val = 4 ∧ ((a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1))) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hcr i
      rw [heq]
      have hcard9 : (Finset.univ.filter fun i : Fin runningExampleCircuit.length ↦
            (i.val = 3 ∧ ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0))) ∨
            (i.val = 4 ∧ ((a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1)))).card =
          (Finset.univ.filter fun i : Fin 9 ↦
            (i.val = 3 ∧ ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0))) ∨
            (i.val = 4 ∧ ((a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1)))).card := by
        refine Finset.card_bij (fun i _ ↦ Fin.cast runningExampleCircuit_counts.1 i)
          (fun i hi ↦ by simpa using hi)
          (fun _ _ _ _ h ↦ Fin.ext (congrArg Fin.val h))
          (fun j hj ↦ ⟨Fin.cast runningExampleCircuit_counts.1.symm j, by simpa using hj, rfl⟩)
      rw [hcard9]
      fin_cases a <;> fin_cases b <;> decide
    have hu' : u = ⟨u.wire, 1, le_rfl, by rw [runningExampleCircuit_hadamardDepth u.wire]; omega⟩ :=
      FreeSegmentVar.ext rfl hu
    have hv' : v = ⟨v.wire, 1, le_rfl, by rw [runningExampleCircuit_hadamardDepth v.wire]; omega⟩ :=
      FreeSegmentVar.ext rfl hv
    rw [sopVariableGraph_adj_iff, hu', hv', hmult u.wire v.wire]
    split_ifs with h <;> simp [h]

/-- Exact strong-simulation amplitude `⟨000 | C | 000⟩ = 1 / 2` for the running example circuit
(Example 1, verified via the pinned SOP sum). -/
theorem runningExampleCircuit_amplitude :
    runningExampleCircuit.amplitude (fun _ ↦ false) (fun _ ↦ false) = 1 / 2 := by
  classical
  rw [amplitude_eq_rawPhaseSum ⟨4, rfl⟩]
  simp only [runningExampleCircuit_boundaryCompatible, ↓reduceIte]
  rw [HDiagCZCircuit.normFactor_eq_sqrt_two_pow_of_isHTCZ runningExampleCircuit_isHTCZ,
    runningExampleCircuit_counts.2]
  have hpow : (((Real.sqrt 2 : ℝ) : ℂ) ^ 6) = 8 := by
    have h2 : (((Real.sqrt 2 : ℝ) : ℂ) ^ 2) = 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    calc (((Real.sqrt 2 : ℝ) : ℂ) ^ 6) = ((((Real.sqrt 2 : ℝ) : ℂ) ^ 2) ^ 3) := by ring
      _ = 2 ^ 3 := by rw [h2]
      _ = 8 := by norm_num
  rw [hpow]
  let e : (Fin 3 → Bool) ≃ (FreeSegmentVar runningExampleCircuit → Bool) :=
    Equiv.arrowCongr runningExampleSopGraphIso.symm.toEquiv (Equiv.refl Bool)
  rw [← e.sum_comp]
  have hphase : ∀ x : Fin 3 → Bool,
      rawPhasePoly runningExampleCircuit (fun _ ↦ false) (fun _ ↦ false) (e x) =
        (if x 1 then 1 else 0) +
        (if x 0 && x 1 then 4 else 0) +
        (if x 1 && x 2 then 4 else 0) := by
    intro x
    have hev1 : ∀ a : Fin 3, ∀ hle : 1 ≤ runningExampleCircuit.hadamardDepth a,
        evalSegmentVar (fun _ ↦ false) (fun _ ↦ false) (e x) ⟨a, 1, hle⟩ = x a := by
      intro a hle
      let v : FreeSegmentVar runningExampleCircuit :=
        ⟨a, 1, le_rfl, by rw [runningExampleCircuit_hadamardDepth a]; omega⟩
      have hs : (⟨a, 1, hle⟩ : SegmentVar runningExampleCircuit) = v.toSegmentVar :=
        SegmentVar.ext (by simp [v]) (by simp [v])
      rw [hs, evalSegmentVar_toSegmentVar]
      rfl
    have hgate_val : ∀ i : Fin 9,
        rawGatePhase runningExampleCircuit (fun _ ↦ false) (fun _ ↦ false) (e x)
          (Fin.cast runningExampleCircuit_counts.1.symm i) =
        if i = 3 then (if x 0 && x 1 then 4 else 0)
        else if i = 4 then (if x 1 && x 2 then 4 else 0)
        else if i = 5 then (if x 1 then 1 else 0)
        else 0 := by
      intro i
      fin_cases i <;> dsimp only <;> simp only [Fin.cast_mk]
      · have hg : runningExampleCircuit.get ⟨0, by decide⟩ = .hadamard 0 := rfl
        have ha : evalSegmentVar (fun _ ↦ false) (fun _ ↦ false) (e x)
            (segBeforeGate runningExampleCircuit 0 ⟨0, by decide⟩) = false :=
          evalSegmentVar_of_zero _ _ _ (by simp)
        unfold rawGatePhase; rw [hg]; simp [ha]
      · have hg : runningExampleCircuit.get ⟨1, by decide⟩ = .hadamard 1 := rfl
        have h0 : runningExampleCircuit.hadamardDepthBefore 1 1 = 0 := by
          simp [runningExampleCircuit, HDiagCZCircuit.hadamardDepthBefore_cons_succ]
        have ha : evalSegmentVar (fun _ ↦ false) (fun _ ↦ false) (e x)
            (segBeforeGate runningExampleCircuit 1 ⟨1, by decide⟩) = false :=
          evalSegmentVar_of_zero _ _ _ (by simp [h0])
        unfold rawGatePhase; rw [hg]; simp [ha]
      · have hg : runningExampleCircuit.get ⟨2, by decide⟩ = .hadamard 2 := rfl
        have h0 : runningExampleCircuit.hadamardDepthBefore 2 2 = 0 := by
          simp [runningExampleCircuit, HDiagCZCircuit.hadamardDepthBefore_cons_succ]
        have ha : evalSegmentVar (fun _ ↦ false) (fun _ ↦ false) (e x)
            (segBeforeGate runningExampleCircuit 2 ⟨2, by decide⟩) = false :=
          evalSegmentVar_of_zero _ _ _ (by simp [h0])
        unfold rawGatePhase; rw [hg]; simp [ha]
      · have hg : runningExampleCircuit.get ⟨3, by decide⟩ = .cz 0 1 (by decide) := rfl
        have h0 : runningExampleCircuit.hadamardDepthBefore 0 3 = 1 := by
          simp [runningExampleCircuit, HDiagCZCircuit.hadamardDepthBefore_cons_succ]
        have h1 : runningExampleCircuit.hadamardDepthBefore 1 3 = 1 := by
          simp [runningExampleCircuit, HDiagCZCircuit.hadamardDepthBefore_cons_succ]
        have ha : evalSegmentVar (fun _ ↦ false) (fun _ ↦ false) (e x)
            (segBeforeGate runningExampleCircuit 0 ⟨3, by decide⟩) = x 0 := by
          have : segBeforeGate runningExampleCircuit 0 ⟨3, by decide⟩ =
              ⟨0, 1, by rw [runningExampleCircuit_hadamardDepth]; decide⟩ :=
            SegmentVar.ext (by simp) (by simp [h0])
          rw [this, hev1]
        have hb : evalSegmentVar (fun _ ↦ false) (fun _ ↦ false) (e x)
            (segBeforeGate runningExampleCircuit 1 ⟨3, by decide⟩) = x 1 := by
          have : segBeforeGate runningExampleCircuit 1 ⟨3, by decide⟩ =
              ⟨1, 1, by rw [runningExampleCircuit_hadamardDepth]; decide⟩ :=
            SegmentVar.ext (by simp) (by simp [h1])
          rw [this, hev1]
        unfold rawGatePhase; rw [hg]; dsimp only; rw [ha, hb]; simp
      · have hg : runningExampleCircuit.get ⟨4, by decide⟩ = .cz 1 2 (by decide) := rfl
        have h1 : runningExampleCircuit.hadamardDepthBefore 1 4 = 1 := by
          simp [runningExampleCircuit, HDiagCZCircuit.hadamardDepthBefore_cons_succ]
        have h2 : runningExampleCircuit.hadamardDepthBefore 2 4 = 1 := by
          simp [runningExampleCircuit, HDiagCZCircuit.hadamardDepthBefore_cons_succ]
        have ha : evalSegmentVar (fun _ ↦ false) (fun _ ↦ false) (e x)
            (segBeforeGate runningExampleCircuit 1 ⟨4, by decide⟩) = x 1 := by
          have : segBeforeGate runningExampleCircuit 1 ⟨4, by decide⟩ =
              ⟨1, 1, by rw [runningExampleCircuit_hadamardDepth]; decide⟩ :=
            SegmentVar.ext (by simp) (by simp [h1])
          rw [this, hev1]
        have hb : evalSegmentVar (fun _ ↦ false) (fun _ ↦ false) (e x)
            (segBeforeGate runningExampleCircuit 2 ⟨4, by decide⟩) = x 2 := by
          have : segBeforeGate runningExampleCircuit 2 ⟨4, by decide⟩ =
              ⟨2, 1, by rw [runningExampleCircuit_hadamardDepth]; decide⟩ :=
            SegmentVar.ext (by simp) (by simp [h2])
          rw [this, hev1]
        unfold rawGatePhase; rw [hg]; dsimp only; rw [ha, hb]; simp
      · have hg : runningExampleCircuit.get ⟨5, by decide⟩ = .diag 1 1 (by simp) 1 := rfl
        have h1 : runningExampleCircuit.hadamardDepthBefore 1 5 = 1 := by
          simp [runningExampleCircuit, HDiagCZCircuit.hadamardDepthBefore_cons_succ]
        have ha : evalSegmentVar (fun _ ↦ false) (fun _ ↦ false) (e x)
            (segBeforeGate runningExampleCircuit 1 ⟨5, by decide⟩) = x 1 := by
          have : segBeforeGate runningExampleCircuit 1 ⟨5, by decide⟩ =
              ⟨1, 1, by rw [runningExampleCircuit_hadamardDepth]; decide⟩ :=
            SegmentVar.ext (by simp) (by simp [h1])
          rw [this, hev1]
        unfold rawGatePhase; rw [hg]; dsimp only; rw [ha]; simp
      · have hg : runningExampleCircuit.get ⟨6, by decide⟩ = .hadamard 0 := rfl
        have h0 : runningExampleCircuit.hadamardDepthBefore 0 7 = 2 := by
          simp [runningExampleCircuit, HDiagCZCircuit.hadamardDepthBefore_cons_succ]
        have ha : evalSegmentVar (fun _ ↦ false) (fun _ ↦ false) (e x)
            (segAfterGate runningExampleCircuit 0 ⟨6, by decide⟩) = false :=
          evalSegmentVar_of_depth _ _ _ (by simp [h0])
            (by simp [h0, runningExampleCircuit_hadamardDepth])
        unfold rawGatePhase; rw [hg]; simp [ha]
      · have hg : runningExampleCircuit.get ⟨7, by decide⟩ = .hadamard 1 := rfl
        have h1 : runningExampleCircuit.hadamardDepthBefore 1 8 = 2 := by
          simp [runningExampleCircuit, HDiagCZCircuit.hadamardDepthBefore_cons_succ]
        have ha : evalSegmentVar (fun _ ↦ false) (fun _ ↦ false) (e x)
            (segAfterGate runningExampleCircuit 1 ⟨7, by decide⟩) = false :=
          evalSegmentVar_of_depth _ _ _ (by simp [h1])
            (by simp [h1, runningExampleCircuit_hadamardDepth])
        unfold rawGatePhase; rw [hg]; simp [ha]
      · have hg : runningExampleCircuit.get ⟨8, by decide⟩ = .hadamard 2 := rfl
        have h2 : runningExampleCircuit.hadamardDepthBefore 2 9 = 2 := by
          simp [runningExampleCircuit, HDiagCZCircuit.hadamardDepthBefore_cons_succ]
        have ha : evalSegmentVar (fun _ ↦ false) (fun _ ↦ false) (e x)
            (segAfterGate runningExampleCircuit 2 ⟨8, by decide⟩) = false :=
          evalSegmentVar_of_depth _ _ _ (by simp [h2])
            (by simp [h2, runningExampleCircuit_hadamardDepth])
        unfold rawGatePhase; rw [hg]; simp [ha]
    unfold rawPhasePoly
    rw [← (finCongr runningExampleCircuit_counts.1.symm).sum_comp]
    have hcast : ∀ i : Fin 9,
        finCongr runningExampleCircuit_counts.1.symm i =
          Fin.cast runningExampleCircuit_counts.1.symm i := fun _ ↦ rfl
    simp_rw [hcast, hgate_val]
    rw [Fin.sum_univ_succ, Fin.sum_univ_eight]
    simp only [Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.reduceSucc,
      Fin.reduceEq, ↓reduceIte, zero_add, add_zero]
    ring
  simp_rw [hphase]
  let e3 : Bool × Bool × Bool ≃ (Fin 3 → Bool) :=
    { toFun := fun ⟨b0, b1, b2⟩ i ↦ match i with | 0 => b0 | 1 => b1 | 2 => b2
      invFun := fun f ↦ (f 0, f 1, f 2)
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun f ↦ by ext i; fin_cases i <;> rfl }
  rw [← e3.sum_comp]
  simp_rw [Fintype.sum_prod_type]
  have hneg4 : ZMod.stdAddChar (4 : ZMod 8) = -1 := by
    simpa using stdAddChar_half_eq_neg_one (r := 8) ⟨4, rfl⟩
  have h5 : ZMod.stdAddChar (5 : ZMod 8) = -ZMod.stdAddChar (1 : ZMod 8) := by
    have h14 : (5 : ZMod 8) = 1 + 4 := by decide
    rw [h14, AddChar.map_add_eq_mul, hneg4, mul_neg_one]
  simp only [e3, Equiv.coe_fn_mk, Fintype.univ_bool, Nat.reduceAdd, Fin.isValue, Bool.and_eq_true,
    Finset.mem_singleton, Bool.true_eq_false, not_false_eq_true, Finset.sum_insert,
    Finset.sum_singleton, reduceCtorEq, and_false, and_self, ↓reduceIte, add_zero, false_and,
    AddChar.map_zero_eq_one, one_div]
  rw [show (1 + 4 + 4 : ZMod 8) = 1 by decide, show (1 + 4 : ZMod 8) = 5 by decide, h5]
  ring

end Papers.arxiv_2605_29944

end
