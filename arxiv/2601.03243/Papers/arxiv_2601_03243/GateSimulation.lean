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

public import Papers.arxiv_2601_03243.NekomataParity
public import Papers.arxiv_2601_03243.QTCNekomata
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure

/-!
# Layer-by-Layer Clean Gate Simulation and $\mathsf{QAC}^0_{\mathrm{wf}} \subseteq \mathsf{QTC}^0$

General layer-by-layer clean gate-simulation machinery (`CleanSimulatesGate`,
`simulate_classes_of_gate_sim`) and the first direction of the $\mathsf{QTC}^0$ collapse
(`qacwf_subset_qtc`), supporting `QTCCollapse.lean` (`arXiv:2601.03243`, Corollaries
`cor:exact_qtc0` and `cor:qtc0_exact_intro`).

## Main definitions

* `Papers.arxiv_2601_03243.CleanSimulatesGate`: clean ancilla-preserving simulation of a gate.

## Main results

* `Papers.arxiv_2601_03243.simulate_classes_of_gate_sim`: lifting gate simulations to exact and
  bounded-error constant-depth classes.
* `Papers.arxiv_2601_03243.qtc_clean_parity`: clean exact parity in $\mathsf{QTC}^0$.
* `Papers.arxiv_2601_03243.qacwf_subset_qtc`: $\mathsf{EQAC}^0_{\mathrm{wf}} \subseteq
  \mathsf{EQTC}^0$ and $\mathsf{BQAC}^0_{\mathrm{wf}} \subseteq \mathsf{BQTC}^0$.
-/

public section

namespace Papers.arxiv_2601_03243

open Cslib Cslib.Quantum Cslib.BitString Finset

/-! ### General Layer-by-Layer Clean Gate Simulation -/

/-- `Sim : LayeredCircuit (k + a)` cleanly simulates the `k`-qubit gate `U` using `a` ancillas
that start and finish in `|0^a⟩`. -/
def CleanSimulatesGate {k a : ℕ} (U : Gate k) (Sim : LayeredCircuit (k + a)) : Prop :=
  ∀ x : Fin k → Bool,
    Sim.eval (ket (joinBits x (zeroStr a))) = tensorState (unitaryEquiv U (ket x)) (ket (zeroStr a))

/-- Unfolding characterization of `CleanSimulatesGate`. -/
theorem cleanSimulatesGate_iff {k a : ℕ} {U : Gate k} {Sim : LayeredCircuit (k + a)} :
    CleanSimulatesGate U Sim ↔ ∀ x : Fin k → Bool,
      Sim.eval (ket (joinBits x (zeroStr a))) =
        tensorState (unitaryEquiv U (ket x)) (ket (zeroStr a)) :=
  Iff.rfl

/-- A single gate trivially cleanly simulates itself with zero ancillas. -/
theorem cleanSimulatesGate_self {k : ℕ} (U : Gate k) :
    CleanSimulatesGate (a := 0) U (LayeredCircuit.ofGate ⟨k, U, Function.Embedding.refl _⟩) := by
  intro x
  rw [LayeredCircuit.eval_ofGate]
  ext z
  rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply]
  simp only [tensorState_apply, ket_apply, unitaryEquiv_apply, Matrix.mulVec, dotProduct]
  have h1 : ∀ j : Fin (k + 0), (¬∃ i : Fin k, (Function.Embedding.refl (Fin k)) i = j) →
      z j = joinBits x (zeroStr 0) j := fun j hj => absurd ⟨j, rfl⟩ hj
  rw [ite_eq_left h1]
  have hz2 : (splitBits (n := k) (m := 0) z).2 = zeroStr 0 := funext fun i => Fin.elim0 i
  rw [hz2, ite_eq_left rfl, mul_one]
  rw [Finset.sum_eq_single x]
  · simp only [↓reduceIte, mul_one]
    rw [show z ∘ ⇑(Function.Embedding.refl (Fin k)) = (splitBits z).1 from funext fun i => rfl,
      show joinBits x (zeroStr 0) ∘ ⇑(Function.Embedding.refl (Fin k)) = x from
        funext fun i => by
          rw [Function.comp_apply, Function.Embedding.refl_apply]
          conv_lhs => rw [show i = Fin.castAdd 0 i from rfl, joinBits_castAdd]]
  · intro y _ hy; simp [hy]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Embedding a clean simulator for `g.gate` onto `(g.wires, anc)` inside `M + A` qubits reproduces
`g.eval` on the first `M` qubits while leaving all `A` ancillas in `|0^A⟩`. -/
private theorem cleanSimulatesGate_mapWires {M A a : ℕ} (g : PlacedGate M)
    {Sim : LayeredCircuit (g.arity + a)} (hSim : CleanSimulatesGate g.gate Sim)
    (anc : Fin a ↪ Fin A) :
    let e : Fin (g.arity + a) ↪ Fin (M + A) :=
      ⟨fun s =>
        if h : s.1 < g.arity then Fin.castAdd A (g.wires ⟨s.1, h⟩)
        else Fin.natAdd M (anc ⟨s.1 - g.arity, by omega⟩),
       fun s₁ s₂ heq => by
        have hv := congrArg Fin.val heq; dsimp only at hv
        split_ifs at hv with h1 h2 h2
        · have hw : g.wires ⟨s₁.1, h1⟩ = g.wires ⟨s₂.1, h2⟩ := Fin.ext hv
          have hinj := g.wires.injective hw
          exact Fin.ext (Fin.mk.inj hinj)
        · have := (g.wires ⟨s₁.1, h1⟩).2; simp only [Fin.val_castAdd, Fin.val_natAdd] at hv; omega
        · have := (g.wires ⟨s₂.1, h2⟩).2; simp only [Fin.val_castAdd, Fin.val_natAdd] at hv; omega
        · simp only [Fin.val_natAdd] at hv
          have ha : anc ⟨s₁.1 - g.arity, by omega⟩ = anc ⟨s₂.1 - g.arity, by omega⟩ :=
            Fin.ext (by omega)
          have hinj := anc.injective ha
          have hval : s₁.1 - g.arity = s₂.1 - g.arity := congrArg Fin.val hinj
          exact Fin.ext (by omega)⟩
    ∀ ψ : Qubits M,
      (Sim.mapWires e).eval (tensorState ψ (ket (zeroStr A))) =
        tensorState (g.eval ψ) (ket (zeroStr A)) := by
  intro e ψ
  have he_apply : ∀ s : Fin (g.arity + a), e s =
      if h : s.1 < g.arity then Fin.castAdd A (g.wires ⟨s.1, h⟩)
      else Fin.natAdd M (anc ⟨s.1 - g.arity, by omega⟩) := fun _ => rfl
  have hket : ∀ x : Fin M → Bool,
      (Sim.mapWires e).eval (ket (joinBits x (zeroStr A))) =
        tensorState (g.eval (ket x)) (ket (zeroStr A)) := by
    intro x
    have hcomp : joinBits x (zeroStr A) ∘ e = joinBits (x ∘ g.wires) (zeroStr a) := by
      funext s; rw [Function.comp_apply, he_apply]
      by_cases hs : s.1 < g.arity
      · have hs' : s = Fin.castAdd a ⟨s.1, hs⟩ := Fin.ext rfl
        rw [dite_eq_left hs, joinBits_castAdd]
        conv_rhs => rw [hs', joinBits_castAdd]
        rfl
      · have hs' : s = Fin.natAdd g.arity ⟨s.1 - g.arity, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [dite_eq_right hs, joinBits_natAdd, zeroStr_apply]
        conv_rhs => rw [hs', joinBits_natAdd]
        rfl
    have hk : ket (joinBits x (zeroStr A)) =
        embedState e (joinBits x (zeroStr A)) (ket (joinBits (x ∘ g.wires) (zeroStr a))) := by
      rw [embedState_ket, ← hcomp, glue_comp_of_agreeOff (AgreeOff.refl e _)]
    rw [hk, LayeredCircuit.eval_mapWires_embedState, hSim (x ∘ g.wires)]
    ext z
    simp only [embedState_apply, tensorState_apply, PlacedGate.eval_ket_apply,
      PlacedGate.matrix_apply, ket_apply, unitaryEquiv_apply, Matrix.mulVec, dotProduct]
    have hiff :
        (AgreeOff e z (joinBits x (zeroStr A)) ∧ (splitBits (z ∘ e)).2 = zeroStr a) ↔
        ((∀ j : Fin M, (¬∃ i, g.wires i = j) → (splitBits z).1 j = x j) ∧
          (splitBits z).2 = zeroStr A) := by
      constructor
      · rintro ⟨hag, hza⟩
        constructor
        · intro j hj
          have hnot : ∀ s : Fin (g.arity + a), e s ≠ Fin.castAdd A j := fun s hs => by
            have hv := congrArg Fin.val hs
            rw [he_apply] at hv
            simp only [Fin.val_castAdd] at hv
            split_ifs at hv with h1
            · exact hj ⟨⟨s.1, h1⟩, Fin.ext hv⟩
            · simp only [Fin.val_natAdd] at hv; omega
          have := hag (Fin.castAdd A j) hnot
          simpa only [splitBits_fst, joinBits_castAdd] using this
        · funext r
          by_cases hr : ∃ l : Fin a, anc l = r
          · obtain ⟨l, rfl⟩ := hr
            have := congrFun hza l
            have he : e (Fin.natAdd g.arity l) = Fin.natAdd M (anc l) := by
              rw [he_apply, dite_eq_right (by simp)]
              congr 2; exact Fin.ext (by simp)
            simpa only [splitBits_snd, Function.comp_apply, he, zeroStr_apply] using this
          · have hnot : ∀ s : Fin (g.arity + a), e s ≠ Fin.natAdd M r := fun s hs => by
              have hv := congrArg Fin.val hs
              rw [he_apply] at hv
              simp only [Fin.val_natAdd] at hv
              split_ifs at hv with h1
              · have := (g.wires ⟨s.1, h1⟩).2; simp only [Fin.val_castAdd] at hv; omega
              · simp only [Fin.val_natAdd] at hv; exact hr ⟨⟨s.1 -
                g.arity, by omega⟩, Fin.ext (by omega)⟩
            have := hag (Fin.natAdd M r) hnot
            simpa only [splitBits_snd, joinBits_natAdd, zeroStr_apply] using this
      · rintro ⟨hM, hA⟩
        constructor
        · intro q
          refine Fin.addCases (fun j hq => ?_) (fun r _ => ?_) q
          · rw [joinBits_castAdd]
            refine hM j fun ⟨i, hi⟩ => hq (Fin.castAdd a i) ?_
            rw [he_apply, dite_eq_left (by simp : (Fin.castAdd a i : ℕ) < g.arity)]
            exact congrArg (Fin.castAdd A) hi
          · rw [joinBits_natAdd, zeroStr_apply]
            simpa only [splitBits_snd, zeroStr_apply] using congrFun hA r
        · funext l
          have he : e (Fin.natAdd g.arity l) = Fin.natAdd M (anc l) := by
            rw [he_apply, dite_eq_right (by simp)]
            congr 2; exact Fin.ext (by simp)
          simp only [splitBits_snd, Function.comp_apply, he, zeroStr_apply]
          simpa only [splitBits_snd, zeroStr_apply] using congrFun hA (anc l)
    by_cases hcond : (∀ j : Fin M, (¬∃ i, g.wires i = j) → (splitBits z).1 j = x j) ∧
        (splitBits z).2 = zeroStr A
    · have hl := hiff.mpr hcond
      rw [ite_eq_left hl.1, ite_eq_left hl.2, ite_eq_left hcond.1, ite_eq_left hcond.2,
        mul_one, mul_one, Finset.sum_eq_single (x ∘ g.wires)]
      · simp only [↓reduceIte, mul_one]
        have harg : (splitBits (z ∘ e)).1 = (splitBits z).1 ∘ g.wires := by
          funext i
          have he : e (Fin.castAdd a i) = Fin.castAdd A (g.wires i) := by
            rw [he_apply, dite_eq_left (by simp : (Fin.castAdd a i : ℕ) < g.arity)]; rfl
          simp only [splitBits_fst, Function.comp_apply, he]
        rw [harg]
      · intro y _ hy; simp [hy]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hl : ¬(AgreeOff e z (joinBits x (zeroStr A)) ∧ (splitBits (z ∘ e)).2 = zeroStr a) :=
        fun h => hcond (hiff.mp h)
      by_cases hag : AgreeOff e z (joinBits x (zeroStr A))
      · have hza : (splitBits (z ∘ e)).2 ≠ zeroStr a := fun h => hl ⟨hag, h⟩
        rw [ite_eq_left hag, ite_eq_right hza, mul_zero]
        by_cases hM : ∀ j : Fin M, (¬∃ i, g.wires i = j) → (splitBits z).1 j = x j
        · have hA : (splitBits z).2 ≠ zeroStr A := fun h => hcond ⟨hM, h⟩
          rw [ite_eq_right hA, mul_zero]
        · rw [ite_eq_right hM, zero_mul]
      · rw [ite_eq_right hag]
        by_cases hM : ∀ j : Fin M, (¬∃ i, g.wires i = j) → (splitBits z).1 j = x j
        · have hA : (splitBits z).2 ≠ zeroStr A := fun h => hcond ⟨hM, h⟩
          rw [ite_eq_right hA, mul_zero]
        · rw [ite_eq_right hM, zero_mul]
  have hexp : ψ = ∑ x : Fin M → Bool, ψ.ofLp x • ket x := by
    ext y; simp [WithLp.ofLp_sum, ket_apply]
  have hts : ∀ φ : Qubits M,
      tensorState φ (ket (zeroStr A)) =
        ∑ x : Fin M → Bool, φ.ofLp x • ket (joinBits x (zeroStr A)) := fun φ => by
    ext z
    simp only [tensorState_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, ket_apply]
    by_cases hz2 : (splitBits z).2 = zeroStr A
    · rw [ite_eq_left hz2, mul_one, Finset.sum_eq_single (splitBits z).1]
      · have hj : z = joinBits (splitBits z).1 (zeroStr A) := by rw [← hz2, joinBits_splitBits]
        rw [ite_eq_left hj, mul_one]
      · intro x _ hx
        have hne : z ≠ joinBits x (zeroStr A) := fun h => hx (by rw [h]; simp)
        rw [ite_eq_right hne, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [ite_eq_right hz2, mul_zero]; symm
      refine Finset.sum_eq_zero fun x _ => ?_
      have hne : z ≠ joinBits x (zeroStr A) := fun h => hz2 (by rw [h]; simp)
      rw [ite_eq_right hne, mul_zero]
  rw [hts ψ, map_sum]
  have hstep : ∀ x : Fin M → Bool,
      (Sim.mapWires e).eval (ψ.ofLp x • ket (joinBits x (zeroStr A))) =
        ψ.ofLp x • tensorState (g.eval (ket x)) (ket (zeroStr A)) := fun x => by
    rw [map_smul, hket x]
  simp_rw [hstep]
  conv_rhs => rw [hexp, map_sum]
  ext z
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    tensorState_apply, map_smul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm

/-- **General Gate-Simulation Class Inclusion**: if every gate in `B₁` can be cleanly simulated
over `B₂` in constant depth `≤ D_g` with polynomially bounded ancilla and gate counts, then
`ExactQClass B₁ ⊆ ExactQClass B₂` and `BoundedQClass B₁ ⊆ BoundedQClass B₂`. -/
theorem simulate_classes_of_gate_sim {B₁ B₂ : Set (Σ k, Gate k)} (D_g : ℕ)
    (aBound gBound : ℕ → ℕ)
    (ha_poly : PolynomiallyBounded aBound) (hg_poly : PolynomiallyBounded gBound)
    (ha_mono : Monotone aBound) (hg_mono : Monotone gBound)
    (hsim : ∀ g : Σ k, Gate k, g ∈ B₁ →
      ∃ (a : ℕ) (Sim : LayeredCircuit (g.1 + a)),
        Sim.IsOver B₂ ∧ Sim.depth ≤ D_g ∧ a ≤ aBound g.1 ∧ Sim.gateCount ≤ gBound g.1 ∧
        CleanSimulatesGate g.2 Sim) :
    ExactQClass B₁ ⊆ ExactQClass B₂ ∧ BoundedQClass B₁ ⊆ BoundedQClass B₂ := by
  -- Core circuit-level simulator: given `C : LayeredCircuit M` over `B₁`, produce
  -- `C' : LayeredCircuit (M + A)` over `B₂` cleanly simulating `C`!
  have hcirc_sim : ∀ {M : ℕ} (C : LayeredCircuit M), C.IsOver B₁ →
      ∃ C' : LayeredCircuit (M + C.gateCount * (aBound M + 1)),
        C'.IsOver B₂ ∧ C'.depth ≤ C.depth * D_g ∧
        C'.gateCount ≤ C.gateCount * gBound M ∧
        ∀ ψ : Qubits M,
          C'.eval (tensorState ψ (ket (zeroStr (C.gateCount * (aBound M + 1))))) =
            tensorState (C.eval ψ) (ket (zeroStr (C.gateCount * (aBound M + 1)))) := by
    intro M C hCB
    let aMax : ℕ := aBound M + 1
    let A : ℕ := C.gateCount * aMax
    -- Simulate one disjoint layer `L` of length `≤ C.gateCount`:
    have hlayer : ∀ (L : List (PlacedGate M)),
        L.Pairwise PlacedGateDisjoint →
        L.length ≤ C.gateCount →
        (∀ g ∈ L, (⟨g.arity, g.gate⟩ : Σ k, Gate k) ∈ B₁) →
        ∃ CL : LayeredCircuit (M + A),
          CL.IsOver B₂ ∧ CL.depth ≤ D_g ∧ CL.gateCount ≤ L.length * gBound M ∧
          ∀ ψ : Qubits M, CL.eval (tensorState ψ (ket (zeroStr A))) =
            tensorState (Quantum.Circuit.eval L ψ) (ket (zeroStr A)) := by
      intro L hdisj hlen hLB
      have hgate_sim : ∀ idx : Fin L.length,
          ∃ (a : ℕ) (Sim : LayeredCircuit ((L[idx.1]'idx.2).arity + a)),
            Sim.IsOver B₂ ∧ Sim.depth ≤ D_g ∧ a ≤ aBound M ∧ Sim.gateCount ≤ gBound M ∧
            CleanSimulatesGate (L[idx.1]'idx.2).gate Sim := by
        intro idx
        let g := L[idx.1]'idx.2
        have hgar : g.arity ≤ M := by
          have := Fintype.card_le_of_injective g.wires g.wires.injective
          simpa using this
        obtain ⟨a, Sim, hSB, hSd, ha, hSg, hSc⟩ :=
          hsim ⟨g.arity, g.gate⟩ (hLB g (List.getElem_mem idx.2))
        exact ⟨a, Sim, hSB, hSd, ha.trans (ha_mono hgar), hSg.trans (hg_mono hgar), hSc⟩
      choose aG SimG hSGB hSGd hSGa hSGg hSGc using hgate_sim
      let ancEmb (idx : Fin L.length) : Fin (aG idx) ↪ Fin A :=
        ⟨fun r => ⟨idx.1 * aMax + r.1, by
          have : idx.1 + 1 ≤ C.gateCount := by omega
          have : r.1 < aMax := by have := r.2; have := hSGa idx; dsimp only [aMax]; omega
          dsimp only [A]; nlinarith⟩,
         fun r₁ r₂ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
      let eGate (idx : Fin L.length) : Fin ((L[idx.1]'idx.2).arity + aG idx) ↪ Fin (M + A) :=
        ⟨fun s =>
          if h : s.1 < (L[idx.1]'idx.2).arity then Fin.castAdd A ((L[idx.1]'idx.2).wires ⟨s.1, h⟩)
          else Fin.natAdd M (ancEmb idx ⟨s.1 - (L[idx.1]'idx.2).arity, by omega⟩),
         fun s₁ s₂ heq => by
          have hv := congrArg Fin.val heq; dsimp only at hv
          split_ifs at hv with h1 h2 h2
          · have hw : (L[idx.1]'idx.2).wires ⟨s₁.1, h1⟩ = (L[idx.1]'idx.2).wires ⟨s₂.1, h2⟩ :=
              Fin.ext hv
            have hinj := (L[idx.1]'idx.2).wires.injective hw
            exact Fin.ext (Fin.mk.inj hinj)
          · have := ((L[idx.1]'idx.2).wires ⟨s₁.1, h1⟩).2
            simp only [Fin.val_castAdd, Fin.val_natAdd] at hv; omega
          · have := ((L[idx.1]'idx.2).wires ⟨s₂.1, h2⟩).2
            simp only [Fin.val_castAdd, Fin.val_natAdd] at hv; omega
          · simp only [Fin.val_natAdd] at hv
            have ha : ancEmb idx ⟨s₁.1 - (L[idx.1]'idx.2).arity, by omega⟩ =
                ancEmb idx ⟨s₂.1 - (L[idx.1]'idx.2).arity, by omega⟩ := Fin.ext (by omega)
            have hval : s₁.1 - (L[idx.1]'idx.2).arity = s₂.1 - (L[idx.1]'idx.2).arity :=
              congrArg Fin.val ((ancEmb idx).injective ha)
            exact Fin.ext (by omega)⟩
      have heGate_apply : ∀ (idx : Fin L.length) (s : Fin ((L[idx.1]'idx.2).arity + aG idx)),
          eGate idx s = if h : s.1 < (L[idx.1]'idx.2).arity then
              Fin.castAdd A ((L[idx.1]'idx.2).wires ⟨s.1, h⟩)
            else Fin.natAdd M (ancEmb idx ⟨s.1 - (L[idx.1]'idx.2).arity, by omega⟩) :=
        fun _ _ => rfl
      have hancEmb_val : ∀ (idx : Fin L.length) (r : Fin (aG idx)),
          (ancEmb idx r : ℕ) = idx.1 * aMax + r.1 := fun _ _ => rfl
      have hPar_disj : ((List.finRange L.length).map fun idx =>
          (SimG idx).mapWires (eGate idx)).Pairwise
          (fun C₁ C₂ => ∀ g₁ ∈ C₁.toCircuit, ∀ g₂ ∈ C₂.toCircuit, PlacedGateDisjoint g₁ g₂) := by
        rw [List.pairwise_map]
        exact (List.nodup_finRange L.length).imp fun {i j} hij =>
          LayeredCircuit.disjoint_mapWires_of_disjoint (fun s₁ s₂ heq => by
            have hv := congrArg Fin.val heq
            rw [heGate_apply, heGate_apply] at hv
            split_ifs at hv with h1 h2 h2
            · have hpd : PlacedGateDisjoint (L[i.1]'i.2) (L[j.1]'j.2) := by
                rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
                · exact (List.pairwise_iff_getElem.mp hdisj) i.1 j.1 i.2 j.2 hlt
                · exact ((List.pairwise_iff_getElem.mp hdisj) j.1 i.1 j.2 i.2 hgt).symm
              exact placedGateDisjoint_iff.mp hpd ⟨s₁.1, h1⟩ ⟨s₂.1, h2⟩ (Fin.ext hv)
            · have := ((L[i.1]'i.2).wires ⟨s₁.1, h1⟩).2
              simp only [Fin.val_castAdd, Fin.val_natAdd] at hv; omega
            · have := ((L[j.1]'j.2).wires ⟨s₂.1, h2⟩).2
              simp only [Fin.val_castAdd, Fin.val_natAdd] at hv; omega
            · simp only [Fin.val_natAdd, hancEmb_val] at hv
              have hr1 : s₁.1 - (L[i.1]'i.2).arity < aMax := by
                have := s₁.2; have := hSGa i; dsimp only [aMax]; omega
              have hr2 : s₂.1 - (L[j.1]'j.2).arity < aMax := by
                have := s₂.2; have := hSGa j; dsimp only [aMax]; omega
              have hq := congrArg (· / aMax)
                (show aMax * i.1 + (s₁.1 - (L[i.1]'i.2).arity) =
                    aMax * j.1 + (s₂.1 - (L[j.1]'j.2).arity) by
                  rw [mul_comm aMax i.1, mul_comm aMax j.1]; omega)
              rw [Nat.mul_add_div (Nat.succ_pos _), Nat.mul_add_div (Nat.succ_pos _),
                Nat.div_eq_of_lt hr1, Nat.div_eq_of_lt hr2] at hq
              exact hij (Fin.ext (by omega))) _ _
      let CL : LayeredCircuit (M + A) :=
        LayeredCircuit.parallel ((List.finRange L.length).map fun idx =>
          (SimG idx).mapWires (eGate idx)) hPar_disj
      refine ⟨CL,
        LayeredCircuit.isOver_parallel _ hPar_disj fun D hD => by
          rcases List.mem_map.mp hD with ⟨idx, _, rfl⟩
          exact LayeredCircuit.isOver_mapWires _ (hSGB idx),
        LayeredCircuit.depth_parallel_le _ hPar_disj fun D hD => by
          rcases List.mem_map.mp hD with ⟨idx, _, rfl⟩
          rw [LayeredCircuit.depth_mapWires]; exact hSGd idx, ?_, ?_⟩
      · rw [LayeredCircuit.gateCount_parallel, List.map_map]
        calc ((List.finRange L.length).map (LayeredCircuit.gateCount ∘ fun idx =>
              (SimG idx).mapWires (eGate idx))).sum
            ≤ ((List.finRange L.length).map fun _ => gBound M).sum :=
              List.sum_le_sum fun idx _ => by
                simp only [Function.comp_apply, LayeredCircuit.gateCount_mapWires]; exact hSGg idx
          _ = L.length * gBound M := by simp
      · intro ψ
        dsimp only [CL]
        rw [LayeredCircuit.eval_parallel]
        have hstep : ∀ (k : ℕ) (hk : k ≤ L.length),
            (LayeredCircuit.concat (((List.finRange L.length).take k).map fun idx =>
              (SimG idx).mapWires (eGate idx))).eval (tensorState ψ (ket (zeroStr A))) =
            tensorState (Quantum.Circuit.eval (L.take k) ψ) (ket (zeroStr A)) := by
          intro k hk
          induction k with
          | zero => simp
          | succ k ihk =>
            have hlt : k < (List.finRange L.length).length := by simp; omega
            have hconcat_app : ∀ (Xs Ys : List (LayeredCircuit (M + A))) (φ : Qubits (M + A)),
                (LayeredCircuit.concat (Xs ++ Ys)).eval φ =
                  (LayeredCircuit.concat Ys).eval ((LayeredCircuit.concat Xs).eval φ) := by
              intro Xs Ys; induction Xs with
              | nil => intro φ; simp
              | cons x Xs ih => intro φ; simp [ih]
            rw [List.take_succ_eq_append_getElem hlt, List.map_append, List.map_singleton,
              hconcat_app, ihk (by omega)]
            simp only [LayeredCircuit.concat_cons, LayeredCircuit.concat_nil,
              LayeredCircuit.eval_comp, LayeredCircuit.eval_empty]
            have hget : (List.finRange L.length)[k]'hlt = ⟨k, hk⟩ := by simp
            rw [hget, cleanSimulatesGate_mapWires (L[k]'hk) (hSGc ⟨k, hk⟩) (ancEmb ⟨k, hk⟩),
              List.take_succ_eq_append_getElem (by omega : k < L.length),
              Quantum.Circuit.eval_append, Quantum.Circuit.eval_cons, Quantum.Circuit.eval_nil]
        have h := hstep L.length le_rfl
        rw [List.take_of_length_le (by simp), List.take_of_length_le le_rfl] at h
        exact h
    -- Now iterate `hlayer` over all layers `C.layers`!
    have hall : ∀ idx : Fin C.layers.length,
        ∃ CL : LayeredCircuit (M + A),
          CL.IsOver B₂ ∧ CL.depth ≤ D_g ∧ CL.gateCount ≤ (C.layers[idx.1]'idx.2).length * gBound M ∧
          ∀ ψ : Qubits M, CL.eval (tensorState ψ (ket (zeroStr A))) =
            tensorState (Quantum.Circuit.eval (C.layers[idx.1]'idx.2) ψ) (ket (zeroStr A)) := by
      intro idx
      let L := C.layers[idx.1]'idx.2
      have hLmem : L ∈ C.layers := List.getElem_mem idx.2
      have hLlen : L.length ≤ C.gateCount := by
        rw [LayeredCircuit.gateCount_eq_sum_lengths]
        exact List.le_sum_of_mem (List.mem_map.mpr ⟨L, hLmem, rfl⟩)
      exact hlayer L (C.disjoint L hLmem) hLlen fun g hg =>
        LayeredCircuit.isOver_iff.mp hCB g (List.mem_flatten.mpr ⟨L, hLmem, hg⟩)
    choose CL hCLB hCLd hCLg hCLeval using hall
    let C' : LayeredCircuit (M + A) :=
      LayeredCircuit.concat ((List.finRange C.layers.length).map CL)
    refine ⟨C',
      LayeredCircuit.isOver_concat fun D hD => by
        rcases List.mem_map.mp hD with ⟨idx, _, rfl⟩; exact hCLB idx, ?_, ?_, ?_⟩
    · rw [LayeredCircuit.depth_concat, List.map_map]
      calc ((List.finRange C.layers.length).map (LayeredCircuit.depth ∘ CL)).sum
          ≤ ((List.finRange C.layers.length).map fun _ => D_g).sum :=
            List.sum_le_sum fun idx _ => hCLd idx
        _ = C.depth * D_g := by simp [LayeredCircuit.depth_eq_layers_length]
    · rw [LayeredCircuit.gateCount_concat, List.map_map]
      calc ((List.finRange C.layers.length).map (LayeredCircuit.gateCount ∘ CL)).sum
          ≤ ((List.finRange C.layers.length).map fun idx =>
              (C.layers[idx.1]'idx.2).length * gBound M).sum :=
            List.sum_le_sum fun idx _ => hCLg idx
        _ = ((List.finRange C.layers.length).map fun idx => (C.layers[idx.1]'idx.2).length).sum *
              gBound M := by
            have hmul : ∀ xs : List ℕ, (xs.map (· * gBound M)).sum = xs.sum * gBound M := by
              intro xs; induction xs with
              | nil => simp
              | cons x xs ih => simp [ih, add_mul]
            rw [← hmul, List.map_map]; rfl
        _ = C.gateCount * gBound M := by
            congr 1
            rw [LayeredCircuit.gateCount_eq_sum_lengths]
            congr 1
            refine List.ext_getElem (by simp) fun i h1 h2 => by simp
    · intro ψ
      dsimp only [C']
      have hstep : ∀ (k : ℕ) (hk : k ≤ C.layers.length),
          (LayeredCircuit.concat (((List.finRange C.layers.length).take k).map CL)).eval
            (tensorState ψ (ket (zeroStr A))) =
          tensorState (Quantum.Circuit.eval (C.layers.take k).flatten ψ) (ket (zeroStr A)) := by
        intro k hk
        induction k with
        | zero => simp
        | succ k ihk =>
          have hlt : k < (List.finRange C.layers.length).length := by simp; omega
          have hconcat_app : ∀ (Xs Ys : List (LayeredCircuit (M + A))) (φ : Qubits (M + A)),
              (LayeredCircuit.concat (Xs ++ Ys)).eval φ =
                (LayeredCircuit.concat Ys).eval ((LayeredCircuit.concat Xs).eval φ) := by
            intro Xs Ys; induction Xs with
            | nil => intro φ; simp
            | cons x Xs ih => intro φ; simp [ih]
          rw [List.take_succ_eq_append_getElem hlt, List.map_append, List.map_singleton,
            hconcat_app, ihk (by omega)]
          simp only [LayeredCircuit.concat_cons, LayeredCircuit.concat_nil,
            LayeredCircuit.eval_comp, LayeredCircuit.eval_empty]
          have hget : (List.finRange C.layers.length)[k]'hlt = ⟨k, hk⟩ := by simp
          rw [hget, hCLeval ⟨k, hk⟩,
            List.take_succ_eq_append_getElem (by omega : k < C.layers.length),
            List.flatten_append, List.flatten_singleton, Quantum.Circuit.eval_append]
      have h := hstep C.layers.length le_rfl
      rw [List.take_of_length_le (by simp), List.take_of_length_le le_rfl] at h
      simpa [LayeredCircuit.eval_eq_circuit_eval] using h
  -- Helper: reindex `(n + a₀ + 1) + A` to `n + (a₀ + A) + 1`, preserving `measureProb` on target!
  have hreindex : ∀ {n a₀ : ℕ} (C : LayeredCircuit (n + a₀ + 1)) (hCB : C.IsOver B₁),
      ∃ (a' : ℕ) (C' : LayeredCircuit (n + a' + 1)),
        C'.IsOver B₂ ∧ C'.depth ≤ C.depth * D_g ∧
        C'.size ≤ C.size * (gBound C.size + aBound C.size + 2) + C.size ∧
        ∀ (x : BitString n) (b : Bool),
          measureProb (C'.run (initBasis x)) (lastQubitEvent n a' b) =
            measureProb (C.run (initBasis x)) (lastQubitEvent n a₀ b) := by
    intro n a₀ C hCB
    let M : ℕ := n + a₀ + 1
    let A : ℕ := C.gateCount * (aBound M + 1)
    obtain ⟨C0, hC0B, hC0d, hC0g, hC0eval⟩ := hcirc_sim C hCB
    -- Permute `M + A` wires to `n + (a₀ + A) + 1`, moving wire `n + a₀` to `Fin.last (n + (a₀ +
    -- A))`!
    let σ : Fin (M + A) ≃ Fin (n + (a₀ + A) + 1) :=
      { toFun := fun i =>
          if h1 : i.1 < n + a₀ then ⟨i.1, by omega⟩
          else if h2 : i.1 = n + a₀ then Fin.last (n + (a₀ + A))
          else ⟨i.1 - 1, by dsimp only [M] at i; omega⟩
        invFun := fun j =>
          if h1 : j.1 < n + a₀ then ⟨j.1, by dsimp only [M]; omega⟩
          else if h2 : j.1 < n + (a₀ + A) then ⟨j.1 + 1, by dsimp only [M]; omega⟩
          else ⟨n + a₀, by dsimp only [M]; omega⟩
        left_inv := fun i => by
          apply Fin.ext; dsimp only
          by_cases h1 : i.1 < n + a₀
          · simp [h1]
          · by_cases h2 : i.1 = n + a₀
            · simp only [h2, ↓reduceDIte]
              have ha : ¬(n + (a₀ + A) < n + a₀) := by omega
              simp [ha]
            · simp only [h1, h2, ↓reduceDIte]
              have ha : ¬(i.1 - 1 < n + a₀) := by omega
              have hb : i.1 - 1 < n + (a₀ + A) := by dsimp only [M] at i; omega
              simp only [ha, hb, ↓reduceDIte]; omega
        right_inv := fun j => by
          apply Fin.ext; dsimp only
          by_cases h1 : j.1 < n + a₀
          · simp [h1]
          · by_cases h2 : j.1 < n + (a₀ + A)
            · simp only [h1, h2, ↓reduceDIte]
              have ha : ¬(j.1 + 1 < n + a₀) := by omega
              have hb : ¬(j.1 + 1 = n + a₀) := by omega
              simp only [ha, hb, ↓reduceDIte]; omega
            · simp only [h1, h2, ↓reduceDIte]
              have ha : ¬(n + a₀ < n + a₀) := by omega
              simp only [ha, ↓reduceDIte, Fin.val_last]; omega }
    let e : Fin (M + A) ↪ Fin (n + (a₀ + A) + 1) := σ.toEmbedding
    have he_apply : ∀ i : Fin (M + A), e i =
        if h1 : i.1 < n + a₀ then ⟨i.1, by omega⟩
        else if h2 : i.1 = n + a₀ then Fin.last (n + (a₀ + A))
        else ⟨i.1 - 1, by dsimp only [M] at i; omega⟩ := fun _ => rfl
    let C' : LayeredCircuit (n + (a₀ + A) + 1) := C0.mapWires e
    refine ⟨a₀ + A, C', LayeredCircuit.isOver_mapWires e hC0B,
      by rw [LayeredCircuit.depth_mapWires]; exact hC0d, ?_, ?_⟩
    · have hM_le : M ≤ C.size := by simp [LayeredCircuit.size_eq_gateCount_add, M]
      have hCg_le : C.gateCount ≤ C.size := by simp [LayeredCircuit.size_eq_gateCount_add]
      have ha1 : aBound M ≤ aBound C.size := ha_mono hM_le
      have hg1 : gBound M ≤ gBound C.size := hg_mono hM_le
      rw [LayeredCircuit.size_eq_gateCount_add, LayeredCircuit.gateCount_mapWires]
      have h1 : C0.gateCount ≤ C.size * gBound C.size := hC0g.trans (Nat.mul_le_mul hCg_le hg1)
      have h2 : A ≤ C.size * (aBound C.size + 1) :=
        Nat.mul_le_mul hCg_le (Nat.succ_le_succ ha1)
      have h3 : n + (a₀ + A) + 1 = M + A := by dsimp only [M]; omega
      rw [h3]; nlinarith
    · intro x b
      have hcomp : initBasis (a := a₀ + A) x ∘ e = joinBits (initBasis (a :=
        a₀) x) (zeroStr A) := by
        funext i
        rw [Function.comp_apply, he_apply]
        by_cases h1 : i.1 < n + a₀
        · rw [dite_eq_left h1]
          have hi' : i = Fin.castAdd A ⟨i.1, by dsimp only [M]; omega⟩ := Fin.ext rfl
          conv_rhs => rw [hi', joinBits_castAdd]
          simp only [initBasis_apply]
        · rw [dite_eq_right h1]
          by_cases h2 : i.1 = n + a₀
          · rw [dite_eq_left h2]
            have hi' : i = Fin.castAdd A ⟨n + a₀, by dsimp only [M]; omega⟩ := Fin.ext h2
            conv_rhs => rw [hi', joinBits_castAdd]
            rw [initBasis_apply, initBasis_apply, dite_eq_right (by simp),
              dite_eq_right (by dsimp only; omega)]
          · rw [dite_eq_right h2]
            have hi' : i = Fin.natAdd M ⟨i.1 - M, by dsimp only [M] at i ⊢; omega⟩ :=
              Fin.ext (by simp only [Fin.val_natAdd]; dsimp only [M]; omega)
            conv_rhs => rw [hi', joinBits_natAdd, zeroStr_apply]
            rw [initBasis_apply, dite_eq_right (by dsimp only; omega)]
      have hC'run : C'.run (initBasis x) =
          embedState e (zeroStr (n + (a₀ + A) + 1))
            (tensorState (C.run (initBasis x)) (ket (zeroStr A))) := by
        have hk : ket (initBasis (a := a₀ + A) x) =
            embedState e (zeroStr (n + (a₀ + A) + 1))
              (ket (joinBits (initBasis (a := a₀) x) (zeroStr A))) := by
          rw [embedState_ket]; congr 1; funext j
          have hmem : e (σ.symm j) = j := σ.apply_symm_apply j
          rw [← hmem, glue_apply_emb, ← hcomp, Function.comp_apply, hmem]
        rw [LayeredCircuit.run_eq_eval_ket, hk]
        dsimp only [C']
        rw [LayeredCircuit.eval_mapWires_embedState, ← tensorState_ket, hC0eval,
          LayeredCircuit.run_eq_eval_ket]
      rw [hC'run, measureProb, measureProb]
      have hbij : ∑ z ∈ lastQubitEvent n (a₀ + A) b,
            ‖(embedState e (zeroStr (n + (a₀ + A) + 1))
                (tensorState (C.run (initBasis x)) (ket (zeroStr A)))).ofLp z‖ ^ 2 =
          ∑ w ∈ Finset.univ.filter (fun w : Fin (M + A) →
            Bool => w ⟨n + a₀, by dsimp only [M]; omega⟩ = b),
            ‖(tensorState (C.run (initBasis x)) (ket (zeroStr A))).ofLp w‖ ^ 2 :=
        Finset.sum_bij (fun z _ => z ∘ e)
          (fun z hz => by
            simp only [mem_lastQubitEvent_iff, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
            have heL : e ⟨n + a₀, by dsimp only [M]; omega⟩ = Fin.last (n + (a₀ + A)) := by
              rw [he_apply, dite_eq_right (by dsimp only; omega), dite_eq_left rfl]
            simpa only [Function.comp_apply, heL] using hz)
          (fun z₁ _ z₂ _ h => funext fun q => by
            have := congrFun h (σ.symm q); simpa only [Function.comp_apply, e,
              Equiv.coe_toEmbedding, σ.apply_symm_apply] using this)
          (fun w hw => ⟨w ∘ σ.symm, by
              simp only [mem_lastQubitEvent_iff, Finset.mem_filter, Finset.mem_univ,
                true_and] at hw ⊢
              have hinv : σ.symm (Fin.last (n + (a₀ + A))) =
                ⟨n + a₀, by dsimp only [M]; omega⟩ := by
                apply Fin.ext
                change (if h1 : n + (a₀ + A) < n + a₀ then _
                  else if h2 : n + (a₀ + A) < n + (a₀ + A) then _ else (⟨n + a₀, _⟩ : Fin (M +
                    A))).1 =
                  n + a₀
                have h1 : ¬(n + (a₀ + A) < n + a₀) := by omega
                simp [h1]
              simpa only [Function.comp_apply, hinv] using hw,
            funext fun i => by simp [Function.comp_apply, e]⟩)
          (fun z _ => by
            have hag : AgreeOff e z (zeroStr (n + (a₀ + A) + 1)) := fun j hj => by
              exfalso; exact hj (σ.symm j) (σ.apply_symm_apply j)
            simp only [embedState_apply, hag, ↓reduceIte])
      rw [hbij]
      -- Only `w` with `(splitBits w).2 = zeroStr A` contribute!
      have hfilt : ∑ w ∈ Finset.univ.filter (fun w : Fin (M + A) → Bool =>
              w ⟨n + a₀, by dsimp only [M]; omega⟩ = b),
            ‖(tensorState (C.run (initBasis x)) (ket (zeroStr A))).ofLp w‖ ^ 2 =
          ∑ w ∈ Finset.univ.filter (fun w : Fin (M + A) → Bool =>
              w ⟨n + a₀, by dsimp only [M]; omega⟩ = b ∧ (splitBits w).2 = zeroStr A),
            ‖(tensorState (C.run (initBasis x)) (ket (zeroStr A))).ofLp w‖ ^ 2 := by
        symm
        refine Finset.sum_subset (fun w hw => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢; exact hw.1)
          fun w hw hnot => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw hnot
            have hz2 : (splitBits w).2 ≠ zeroStr A := fun h => hnot ⟨hw, h⟩
            simp [tensorState_apply, ket_apply, hz2]
      rw [hfilt]
      refine Finset.sum_bij (fun w _ => (splitBits w).1)
        (fun w hw => by
          have h := (Finset.mem_filter.mp hw).2.1
          simp only [mem_lastQubitEvent_iff, splitBits_fst]
          exact h)
        (fun w₁ hw₁ w₂ hw₂ h => by
          rw [← joinBits_splitBits w₁, ← joinBits_splitBits w₂, h,
            (Finset.mem_filter.mp hw₁).2.2, (Finset.mem_filter.mp hw₂).2.2])
        (fun u hu => ⟨joinBits u (zeroStr A),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have h := (Finset.mem_filter.mp hu).2
            have hcast : (⟨n + a₀, by dsimp only [M]; omega⟩ : Fin (M + A)) =
                Fin.castAdd A (Fin.last (n + a₀)) := Fin.ext rfl
            rw [hcast, joinBits_castAdd]; exact h, by simp⟩, by simp⟩)
        (fun w hw => by
          simp only [tensorState_apply, ket_apply, (Finset.mem_filter.mp hw).2.2, ↓reduceIte,
            mul_one])
  -- Package both `ExactQClass` and `BoundedQClass` inclusions!
  constructor
  · intro L hL
    obtain ⟨d, s, hs_poly, hC⟩ := mem_exactQClass_iff.mp hL
    let s' (n : ℕ) : ℕ := s n * (gBound (s n) + aBound (s n) + 2) + s n
    have hs'_poly : PolynomiallyBounded s' :=
      (hs_poly.mul (((hg_poly.comp hs_poly).add (ha_poly.comp hs_poly)).add
        (PolynomiallyBounded.const 2))).add hs_poly
    refine mem_exactQClass_iff.mpr ⟨d * D_g, s', hs'_poly, fun n => ?_⟩
    obtain ⟨a₀, C, hCB, hCd, hCs, hCex⟩ := hC n
    obtain ⟨a', C', hC'B, hC'd, hC's, hC'prob⟩ := hreindex C hCB
    refine ⟨a', C', hC'B, hC'd.trans (Nat.mul_le_mul_right D_g hCd), ?_, ?_⟩
    · have h1 : C.size * (gBound C.size + aBound C.size + 2) + C.size ≤ s' n := by
        have hga : gBound C.size + aBound C.size + 2 ≤ gBound (s n) + aBound (s n) + 2 := by
          have := hg_mono hCs; have := ha_mono hCs; omega
        exact Nat.add_le_add (Nat.mul_le_mul hCs hga) hCs
      exact hC's.trans h1
    · rw [exactlyDecides_iff, decidesWithError_iff]
      intro x; rw [hC'prob]
      exact (decidesWithError_iff _ _ _).mp ((exactlyDecides_iff _ _).mp hCex) x
  · intro L hL
    obtain ⟨d, s, hs_poly, hC⟩ := mem_boundedQClass_iff.mp hL
    let s' (n : ℕ) : ℕ := s n * (gBound (s n) + aBound (s n) + 2) + s n
    have hs'_poly : PolynomiallyBounded s' :=
      (hs_poly.mul (((hg_poly.comp hs_poly).add (ha_poly.comp hs_poly)).add
        (PolynomiallyBounded.const 2))).add hs_poly
    refine mem_boundedQClass_iff.mpr ⟨d * D_g, s', hs'_poly, fun n => ?_⟩
    obtain ⟨a₀, C, hCB, hCd, hCs, hCdec⟩ := hC n
    obtain ⟨a', C', hC'B, hC'd, hC's, hC'prob⟩ := hreindex C hCB
    refine ⟨a', C', hC'B, hC'd.trans (Nat.mul_le_mul_right D_g hCd), ?_, ?_⟩
    · have h1 : C.size * (gBound C.size + aBound C.size + 2) + C.size ≤ s' n := by
        have hga : gBound C.size + aBound C.size + 2 ≤ gBound (s n) + aBound (s n) + 2 := by
          have := hg_mono hCs; have := ha_mono hCs; omega
        exact Nat.add_le_add (Nat.mul_le_mul hCs hga) hCs
      exact hC's.trans h1
    · rw [decidesWithError_iff]
      intro x; rw [hC'prob]; exact (decidesWithError_iff _ _ _).mp hCdec x

/-! ### Direction 1: $\mathsf{QAC}^0_{\mathrm{wf}} \subseteq \mathsf{QTC}^0$ -/

/-- `CleanFanout C` implies `CleanSimulatesGate (fanoutGate m) C`. -/
private theorem cleanSimulatesGate_of_cleanFanout {m a : ℕ} {C : LayeredCircuit (m + 1 + a)}
    (hF : CleanFanout C) : CleanSimulatesGate (fanoutGate m) C := by
  intro x
  have hx : x = Fin.cons (x 0) (fun i : Fin m => x i.succ) := by
    funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
  rw [← LayeredCircuit.run_eq_eval_ket, hx, cleanFanout_iff.mp hF (x 0) (fun i => x i.succ),
    ← tensorState_ket]
  congr 1
  have hf : unitaryEquiv (fanoutGate m) (ket (Fin.cons (x 0) fun i : Fin m => x i.succ)) =
      ket (Fin.cons (x 0) fun i : Fin m => x i.succ ^^ x 0) := by
    rw [unitaryEquiv_fanoutGate_ket]; congr 1; funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  exact hf.symm

/-- Clean exact `Parity_n` in constant-depth polynomial-size $\mathsf{QTC}$ (from
`exact_qtc_nekomata` and `parity_of_nekomata`). -/
theorem qtc_clean_parity :
    ∃ (d : ℕ) (s : ℕ → ℕ), PolynomiallyBounded s ∧
      ∀ n : ℕ, ∃ (a : ℕ) (C : LayeredCircuit (n + a + 1)),
        C.IsOver QTCGateSet ∧ C.depth ≤ d ∧ C.size ≤ s n ∧ CleanComputes C (Cslib.parity n) := by
  obtain ⟨dN, sN, hsN_poly, hN⟩ := exact_qtc_nekomata
  let sP (n : ℕ) : ℕ := 5 * sN n + 10 * n + 10
  have hsP_poly : PolynomiallyBounded sP :=
    (((PolynomiallyBounded.const 5).mul hsN_poly).add
      ((PolynomiallyBounded.const 10).mul PolynomiallyBounded.id)).add
      (PolynomiallyBounded.const 10)
  refine ⟨4 * dN + 9, sP, hsP_poly, fun n => ?_⟩
  obtain ⟨m, U, hUB, hUd, hUs, hUnek⟩ := hN n
  obtain ⟨C, hCB, hCd, hCg, hCpar⟩ :=
    parity_of_nekomata QACGateSet_subset_QTCGateSet gateSetInvClosed_QTC U hUB hUnek
  have hUs' : U.gateCount + (n + m) ≤ sN n := by
    have := hUs; rw [LayeredCircuit.size_eq_gateCount_add] at this; exact this
  refine ⟨n + m, C, hCB, by omega, ?_, hCpar⟩
  rw [LayeredCircuit.size_eq_gateCount_add]; dsimp only [sP]; omega

/-- $\mathsf{EQAC}^0_{\mathrm{wf}} \subseteq \mathsf{EQTC}^0$ and
$\mathsf{BQAC}^0_{\mathrm{wf}} \subseteq \mathsf{BQTC}^0$. -/
theorem qacwf_subset_qtc : EQAC0wf ⊆ EQTC0 ∧ BQAC0wf ⊆ BQTC0 := by
  obtain ⟨dP, sP, hsP_poly, hP⟩ := qtc_clean_parity
  obtain ⟨A, B, hAB⟩ := polynomiallyBounded_iff_le.mp hsP_poly
  let bd (k : ℕ) : ℕ := A * (k + 1) ^ B + 2 * k + 4
  have hbd_poly : PolynomiallyBounded bd :=
    (((PolynomiallyBounded.const A).mul
      ((PolynomiallyBounded.id.add (PolynomiallyBounded.const 1)).pow B)).add
      ((PolynomiallyBounded.const 2).mul PolynomiallyBounded.id)).add (PolynomiallyBounded.const 4)
  have hbd_mono : Monotone bd := fun a b hab => by
    dsimp only [bd]
    have hpow : (a + 1) ^ B ≤ (b + 1) ^ B := Nat.pow_le_pow_left (by omega) B
    exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left A hpow) (by omega)) le_rfl
  refine simulate_classes_of_gate_sim (dP + 2) bd bd hbd_poly hbd_poly hbd_mono hbd_mono ?_
  rintro ⟨k, U⟩ hU
  rcases mem_QACwfGateSet_iff.mp hU with hQAC | (hQNC | ⟨m, hm, heq⟩)
  · refine ⟨0, LayeredCircuit.ofGate ⟨k, U, Function.Embedding.refl _⟩,
      LayeredCircuit.isOver_ofGate (QACGateSet_subset_QTCGateSet hQAC), by simp, by simp,
      by simp [bd], cleanSimulatesGate_self U⟩
  · refine ⟨0, LayeredCircuit.ofGate ⟨k, U, Function.Embedding.refl _⟩,
      LayeredCircuit.isOver_ofGate (QNCGateSet_subset_QTCGateSet hQNC), by simp, by simp,
      by simp [bd], cleanSimulatesGate_self U⟩
  · cases heq
    obtain ⟨a, Cpar, hCB, hCd, hCs, hCpar⟩ := hP m
    obtain ⟨Cfan, hFB, hFd, hFg, hFclean⟩ :=
      fanout_of_parity QACGateSet_subset_QTCGateSet Cpar hCB hCpar
    have hCpg : Cpar.gateCount ≤ sP m :=
      le_trans (by simp [LayeredCircuit.size_eq_gateCount_add]) hCs
    have hCpa : a ≤ sP m := le_trans (by simp [LayeredCircuit.size_eq_gateCount_add]; omega) hCs
    have hsPm : sP m ≤ A * (m + 1) ^ B := hAB m
    have hpow : (m + 1) ^ B ≤ (m + 1 + 1) ^ B := Nat.pow_le_pow_left (by omega) B
    have hAm : A * (m + 1) ^ B ≤ A * (m + 1 + 1) ^ B := Nat.mul_le_mul_left A hpow
    refine ⟨a, Cfan, hFB, by omega, ?_, ?_, cleanSimulatesGate_of_cleanFanout hFclean⟩
    · dsimp only [bd]; omega
    · dsimp only [bd]; omega


end Papers.arxiv_2601_03243
