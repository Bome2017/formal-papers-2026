module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengshen Gao, Yongzhen Xu, Shenggen Zheng,
   Lvzhou Li, "Quantum Speedups for Testing Similar Means", arXiv:2608.00741,
   https://arxiv.org/abs/2608.00741. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_00741.AmplitudeAmplification
public import Papers.arxiv_2608_00741.QueryUpperBound

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Upper Bounds in the Quantum Sampling Access Model (Lemma 4.1, Theorem 4.2)

This module formalizes Section 4.1 (`Upper Bound`) of Gao–Xu–Zheng–Li, *"Quantum Speedups for
Testing Similar Means"* (`arXiv:2608.00741`), unconditionally under standard Lean axioms:

- **Coherent oracle simulation (`OracleSim`, `QuantumOracleCircuit.exists_subst_sim`)**:
  any exact `K`-query unitary simulation `U_B ↦ V(U_B)` compiles any `T`-query circuit on `V(U_B)`
  into a `(T * K)`-query circuit on `U_B` with identical acceptance probabilities.
- **Lemma 4.1 (`construct_query_access_from_sampling`, `lem: construct A by B`)**:
  deterministically constructs a valid quantum query access oracle `O_A` from any quantum sampling
  access oracle `O_B` using at most `4 * √m` applications of `O_B` and `O_B†`.
- **Theorem 4.2 (`sampling_access_upper_bound`, `thm: upper bound of Oracle B`)**:
  a quantum sampling-access tester for `γ`-similar means with proximity parameter `ε` achieving
  query complexity `Õ(√m / ε)`.
-/

public section

namespace Papers.arxiv_2608_00741

open scoped BigOperators
open Cslib.Quantum

/-! ### Coherent Parametric Oracle Simulation (`OracleSim`) -/

/-- Inverse oracle mode: swaps `.fwd` and `.inv` while fixing `.id`. -/
def OracleMode.flip : OracleMode → OracleMode
  | .id => .id
  | .fwd => .inv
  | .inv => .fwd

@[simp]
theorem OracleMode.flip_id : OracleMode.id.flip = .id := by rfl

@[simp]
theorem OracleMode.flip_fwd : OracleMode.fwd.flip = .inv := by rfl

@[simp]
theorem OracleMode.flip_inv : OracleMode.inv.flip = .fwd := by rfl

/-- Apply `U` (for `.fwd`), `U†` (for `.inv`), or `I` (for `.id`) to the left factor of
`S_B × Aux`. -/
noncomputable def applyModeOnLeft {S_B Aux : Type*} [Fintype S_B]
    [Fintype Aux]
    (U : EuclideanSpace ℂ S_B ≃ₗᵢ[ℂ] EuclideanSpace ℂ S_B) :
    OracleMode → (EuclideanSpace ℂ (S_B × Aux) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (S_B × Aux))
  | .id => LinearIsometryEquiv.refl ℂ _
  | .fwd => tensorUnitary U (LinearIsometryEquiv.refl ℂ _)
  | .inv => tensorUnitary U.symm (LinearIsometryEquiv.refl ℂ _)

/-- `applyModeOnLeft U m.flip` is the inverse of `applyModeOnLeft U m`. -/
theorem applyModeOnLeft_flip_apply {S_B Aux : Type*} [Fintype S_B]
    [Fintype Aux]
    (U : EuclideanSpace ℂ S_B ≃ₗᵢ[ℂ] EuclideanSpace ℂ S_B)
    (m : OracleMode) (v : EuclideanSpace ℂ (S_B × Aux)) :
    applyModeOnLeft U m.flip (applyModeOnLeft U m v) = v := by
  classical
  cases m
  · rfl
  · change tensorUnitary U.symm (LinearIsometryEquiv.refl ℂ _)
      (tensorUnitary U (LinearIsometryEquiv.refl ℂ _) v) = v
    rw [← sum_smul_ket v]
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← prodState_ket, tensorUnitary_prodState, tensorUnitary_prodState]
    simp
  · change tensorUnitary U (LinearIsometryEquiv.refl ℂ _)
      (tensorUnitary U.symm (LinearIsometryEquiv.refl ℂ _) v) = v
    rw [← sum_smul_ket v]
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← prodState_ket, tensorUnitary_prodState, tensorUnitary_prodState]
    simp

/-- A `queries`-call unitary simulation turning an oracle `U_B` on `S_B` into a unitary on
`S_B × Aux`: applies `gates 0`, then for `s = 0, ..., queries - 1` applies `modes s` to `U_B`
on `S_B` followed by `gates (s + 1)`. -/
structure OracleSim (S_B Aux : Type*) [Fintype S_B] [DecidableEq S_B]
    [Fintype Aux] [DecidableEq Aux] where
  /-- Number of calls to `U_B` / `U_B†`. -/
  queries : ℕ
  /-- Oracle call mode at each query step. -/
  modes : Fin queries → OracleMode
  /-- Oracle-independent unitaries before/between/after oracle calls. -/
  gates : Fin (queries + 1) →
    (EuclideanSpace ℂ (S_B × Aux) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (S_B × Aux))

/-- Prefix evaluation of an `OracleSim` up to `k ≤ sim.queries` oracle calls. -/
noncomputable def OracleSim.evalPrefix {S_B Aux : Type*} [Fintype S_B] [DecidableEq S_B]
    [Fintype Aux] [DecidableEq Aux] (sim : OracleSim S_B Aux)
    (U : EuclideanSpace ℂ S_B ≃ₗᵢ[ℂ] EuclideanSpace ℂ S_B) :
    (k : ℕ) → k ≤ sim.queries →
      (EuclideanSpace ℂ (S_B × Aux) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (S_B × Aux))
  | 0, _ => sim.gates ⟨0, Nat.zero_lt_succ _⟩
  | k + 1, hk =>
      (sim.evalPrefix U k (Nat.le_of_succ_le hk)).trans
        ((applyModeOnLeft U (sim.modes ⟨k, hk⟩)).trans (sim.gates ⟨k + 1, Nat.succ_le_succ hk⟩))

/-- Full unitary evaluation of an `OracleSim`. -/
noncomputable def OracleSim.eval {S_B Aux : Type*} [Fintype S_B] [DecidableEq S_B]
    [Fintype Aux] [DecidableEq Aux] (sim : OracleSim S_B Aux)
    (U : EuclideanSpace ℂ S_B ≃ₗᵢ[ℂ] EuclideanSpace ℂ S_B) :
    EuclideanSpace ℂ (S_B × Aux) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (S_B × Aux) :=
  sim.evalPrefix U sim.queries le_rfl

/-- Adjoint oracle simulation `sim.inv` whose evaluation is `(sim.eval U)†`. -/
noncomputable def OracleSim.inv {S_B Aux : Type*} [Fintype S_B] [DecidableEq S_B]
    [Fintype Aux] [DecidableEq Aux] (sim : OracleSim S_B Aux) : OracleSim S_B Aux where
  queries := sim.queries
  modes s := (sim.modes ⟨sim.queries - 1 - s.1, by omega⟩).flip
  gates t := (sim.gates ⟨sim.queries - t.1, by omega⟩).symm

/-- `OracleSim.evalPrefix` is independent of the proof `hk`. -/
private theorem OracleSim.evalPrefix_congr {S_B Aux : Type*} [Fintype S_B] [DecidableEq S_B]
    [Fintype Aux] [DecidableEq Aux] (sim : OracleSim S_B Aux)
    (U : EuclideanSpace ℂ S_B ≃ₗᵢ[ℂ] EuclideanSpace ℂ S_B)
    {k₁ k₂ : ℕ} (heq : k₁ = k₂) (h₁ : k₁ ≤ sim.queries) (h₂ : k₂ ≤ sim.queries) :
    sim.evalPrefix U k₁ h₁ = sim.evalPrefix U k₂ h₂ := by
  subst heq; rfl

private theorem reindexUnitary_reindexUnitary_symm {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (v : EuclideanSpace ℂ β) :
    reindexUnitary e (reindexUnitary e.symm v) = v := by
  ext x; simp [reindexUnitary_apply]

private theorem reindexUnitary_symm_eq {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) : (reindexUnitary e).symm = reindexUnitary e.symm := by
  ext v x
  have h := (reindexUnitary e).symm_apply_eq.mpr (reindexUnitary_reindexUnitary_symm e v).symm
  exact congrArg (fun w : EuclideanSpace ℂ α ↦ w.ofLp x) h

/-- `sim.inv.eval U` equals `(sim.eval U).symm`. -/
theorem OracleSim.inv_eval {S_B Aux : Type*} [Fintype S_B] [DecidableEq S_B]
    [Fintype Aux] [DecidableEq Aux] (sim : OracleSim S_B Aux)
    (U : EuclideanSpace ℂ S_B ≃ₗᵢ[ℂ] EuclideanSpace ℂ S_B) :
    sim.inv.eval U = (sim.eval U).symm := by
  have hcancel : ∀ (j : ℕ) (hj : j ≤ sim.queries) (v : EuclideanSpace ℂ (S_B × Aux)),
      sim.inv.evalPrefix U j hj (sim.eval U v) =
        (sim.gates ⟨sim.queries - j, by omega⟩).symm
          (sim.evalPrefix U (sim.queries - j) (by omega) v) := by
    intro j
    induction j with
    | zero =>
      intro hj v
      change (sim.gates ⟨sim.queries - 0, by omega⟩).symm (sim.evalPrefix U sim.queries le_rfl v) =
        _
      congr 2
    | succ j ih =>
      intro hj v
      have hj' : j ≤ sim.queries := by omega
      change (sim.gates ⟨sim.queries - (j + 1), by omega⟩).symm
        (applyModeOnLeft U (sim.modes ⟨sim.queries - 1 - j, by omega⟩).flip
          (sim.inv.evalPrefix U j hj' (sim.eval U v))) = _
      rw [ih hj']
      have hsub : sim.queries - j = (sim.queries - (j + 1)) + 1 := by omega
      rw [sim.evalPrefix_congr U hsub (by omega) (by omega)]
      change (sim.gates ⟨sim.queries - (j + 1), by omega⟩).symm
        (applyModeOnLeft U (sim.modes ⟨sim.queries - 1 - j, by omega⟩).flip
          ((sim.gates ⟨sim.queries - j, by omega⟩).symm
            (sim.gates ⟨sim.queries - (j + 1) + 1, by omega⟩
              (applyModeOnLeft U (sim.modes ⟨sim.queries - (j + 1), by omega⟩)
                (sim.evalPrefix U (sim.queries - (j + 1)) (by omega) v))))) = _
      have hidx1 : (⟨sim.queries - (j + 1) + 1, by omega⟩ : Fin (sim.queries + 1)) =
          ⟨sim.queries - j, by omega⟩ := Fin.ext (by dsimp only; omega)
      have hidx2 : (⟨sim.queries - 1 - j, by omega⟩ : Fin sim.queries) =
          ⟨sim.queries - (j + 1), by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hidx1, hidx2, LinearIsometryEquiv.symm_apply_apply, applyModeOnLeft_flip_apply]
  have h1 : ∀ v : EuclideanSpace ℂ (S_B × Aux), sim.inv.eval U (sim.eval U v) = v := fun v ↦ by
    change sim.inv.evalPrefix U sim.queries le_rfl (sim.eval U v) = v
    rw [hcancel sim.queries le_rfl v]
    have h0 : sim.queries - sim.queries = 0 := Nat.sub_self _
    rw [sim.evalPrefix_congr U h0 (by omega) (Nat.zero_le _)]
    have hidx : (⟨sim.queries - sim.queries, by omega⟩ : Fin (sim.queries + 1)) =
        ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext h0
    rw [hidx]
    exact (sim.gates ⟨0, Nat.zero_lt_succ _⟩).symm_apply_apply v
  ext v p
  have h2 : sim.inv.eval U v = (sim.eval U).symm v := by
    have h := congrArg (sim.inv.eval U) ((sim.eval U).apply_symm_apply v).symm
    rwa [h1 ((sim.eval U).symm v)] at h
  exact congrArg (fun w : EuclideanSpace ℂ (S_B × Aux) ↦ w.ofLp p) h2

/-- Coherent oracle substitution: given a `K`-query unitary simulation `sim` (`1 ≤ K`) of an oracle
on `S_A ≃ S_B × Aux` using calls to `U_B`, any `T`-query `QuantumOracleCircuit S_A W_A` compiles
into a `(T * K)`-query `QuantumOracleCircuit S_B W_B` whose acceptance probability on `U_B`
matches `C_A` on the simulated oracle `V_A(U_B)` identically. -/
theorem QuantumOracleCircuit.exists_subst_sim {S_A S_B Aux W_A : Type}
    [Fintype S_A] [Fintype S_B] [DecidableEq S_B]
    [Fintype Aux] [DecidableEq Aux] [Fintype W_A]
    (e : S_A ≃ S_B × Aux) (sim : OracleSim S_B Aux) (hK : 1 ≤ sim.queries)
    (C_A : QuantumOracleCircuit S_A W_A)
    (acc_A : Finset (S_A × OracleMode × W_A)) :
    ∃ (W_B : Type) (_ : Fintype W_B) (_ : DecidableEq W_B)
      (C_B : QuantumOracleCircuit S_B W_B)
      (acc_B : Finset (S_B × OracleMode × W_B)),
      C_B.queries = C_A.queries * sim.queries ∧
      ∀ U_B : EuclideanSpace ℂ S_B ≃ₗᵢ[ℂ] EuclideanSpace ℂ S_B,
        let V_A : EuclideanSpace ℂ S_A ≃ₗᵢ[ℂ] EuclideanSpace ℂ S_A :=
          (reindexUnitary e).trans ((sim.eval U_B).trans (reindexUnitary e.symm))
        C_B.acceptProb acc_B U_B = C_A.acceptProb acc_A V_A := by
  classical
  let K : ℕ := sim.queries
  let W_B := Aux × OracleMode × W_A
  let eFull : (S_B × OracleMode × W_B) ≃ ((S_A × OracleMode × W_A) × OracleMode) :=
    { toFun := fun ⟨sb, mB, aux, mA, w⟩ ↦ ((e.symm (sb, aux), mA, w), mB)
      invFun := fun ⟨⟨sa, mA, w⟩, mB⟩ ↦ ((e sa).1, mB, (e sa).2, mA, w)
      left_inv := fun ⟨sb, mB, aux, mA, w⟩ ↦ by simp
      right_inv := fun ⟨⟨sa, mA, w⟩, mB⟩ ↦ by simp }
  let eSplit : (S_B × OracleMode × W_B) ≃ (OracleMode × W_A × ((S_B × Aux) × OracleMode)) :=
    { toFun := fun ⟨sb, mB, aux, mA, w⟩ ↦ (mA, w, ((sb, aux), mB))
      invFun := fun ⟨mA, w, ⟨sb, aux⟩, mB⟩ ↦ (sb, mB, aux, mA, w)
      left_inv := fun ⟨_, _, _, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, ⟨_, _⟩, _⟩ ↦ rfl }
  -- Helper: lift a unitary `V` on `S_A × OracleMode × W_A` to `S_B × OracleMode × W_B`
  let liftA (V : EuclideanSpace ℂ (S_A × OracleMode × W_A) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (S_A × OracleMode × W_A)) :
      EuclideanSpace ℂ (S_B × OracleMode × W_B) ≃ₗᵢ[ℂ]
        EuclideanSpace ℂ (S_B × OracleMode × W_B) :=
    (reindexUnitary eFull).trans
      ((tensorUnitary V (LinearIsometryEquiv.refl ℂ _)).trans (reindexUnitary eFull.symm))
  -- Helper: controlled on `mA`, apply `G mA` on `S_B × Aux` and `M mA` on `mB`
  let liftCtrl (G : OracleMode →
      (EuclideanSpace ℂ (S_B × Aux) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (S_B × Aux)))
      (M : OracleMode →
      (EuclideanSpace ℂ OracleMode ≃ₗᵢ[ℂ] EuclideanSpace ℂ OracleMode)) :
      EuclideanSpace ℂ (S_B × OracleMode × W_B) ≃ₗᵢ[ℂ]
        EuclideanSpace ℂ (S_B × OracleMode × W_B) :=
    (reindexUnitary eSplit).trans
      ((ctrlUnitary fun mA ↦ tensorUnitary (LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ W_A))
        (tensorUnitary (G mA) (M mA))).trans (reindexUnitary eSplit.symm))
  -- Mode and gate selectors conditioned on `mA ∈ {.id, .fwd, .inv}`
  let simMode (mA : OracleMode) (s : Fin K) : OracleMode :=
    match mA with
    | .id => .id
    | .fwd => sim.modes s
    | .inv => sim.inv.modes s
  let simGate (mA : OracleMode) (t : Fin (K + 1)) :
      EuclideanSpace ℂ (S_B × Aux) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (S_B × Aux) :=
    match mA with
    | .id => LinearIsometryEquiv.refl ℂ _
    | .fwd => sim.gates t
    | .inv => sim.inv.gates t
  let startGate : EuclideanSpace ℂ (S_B × OracleMode × W_B) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (S_B × OracleMode × W_B) :=
    liftCtrl (fun mA ↦ simGate mA ⟨0, Nat.zero_lt_succ _⟩)
      (fun mA ↦ modeSwap .id (simMode mA ⟨0, hK⟩))
  let finishGate : EuclideanSpace ℂ (S_B × OracleMode × W_B) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (S_B × OracleMode × W_B) :=
    liftCtrl (fun mA ↦ simGate mA ⟨K, Nat.lt_succ_self _⟩)
      (fun mA ↦ modeSwap (simMode mA ⟨K - 1, by omega⟩) .id)
  let initB : EuclideanSpace ℂ (S_B × OracleMode × W_B) :=
    reindexUnitary eFull.symm (prodState C_A.init (ket OracleMode.id))
  have hinitB_norm : ‖initB‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map, norm_prodState, C_A.init_norm, norm_ket, mul_one]
  let stepB : Fin (C_A.queries * K) →
      (EuclideanSpace ℂ (S_B × OracleMode × W_B) ≃ₗᵢ[ℂ]
        EuclideanSpace ℂ (S_B × OracleMode × W_B)) := fun t ↦
    let q := t.1 / K
    let s := t.1 % K
    have hq : q < C_A.queries := Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using t.2)
    have hs : s < K := Nat.mod_lt _ (by omega)
    if s = 0 then
      if q = 0 then (liftA (C_A.step ⟨q, hq⟩)).trans startGate
      else finishGate.trans ((liftA (C_A.step ⟨q, hq⟩)).trans startGate)
    else
      liftCtrl (fun mA ↦ simGate mA ⟨s, by omega⟩)
        (fun mA ↦ modeSwap (simMode mA ⟨s - 1, by omega⟩) (simMode mA ⟨s, hs⟩))
  let finalB : EuclideanSpace ℂ (S_B × OracleMode × W_B) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (S_B × OracleMode × W_B) :=
    if C_A.queries = 0 then liftA C_A.final
    else finishGate.trans (liftA C_A.final)
  let C_B : QuantumOracleCircuit S_B W_B :=
    { queries := C_A.queries * K
      init := initB
      init_norm := hinitB_norm
      step := stepB
      final := finalB }
  let acc_B : Finset (S_B × OracleMode × W_B) :=
    acc_A.image fun x ↦ eFull.symm (x, OracleMode.id)
  refine ⟨W_B, inferInstance, inferInstance, C_B, acc_B, rfl, fun U_B ↦ ?_⟩
  intro V_A
  -- Key action lemmas in `eFull` and `eSplit` coordinates
  have hliftA_apply : ∀ (V : EuclideanSpace ℂ (S_A × OracleMode × W_A) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (S_A × OracleMode × W_A))
      (φ : EuclideanSpace ℂ (S_A × OracleMode × W_A)) (mB : OracleMode),
      liftA V (reindexUnitary eFull.symm (prodState φ (ket mB))) =
        reindexUnitary eFull.symm (prodState (V φ) (ket mB)) := by
    intro V φ mB
    simp only [liftA, LinearIsometryEquiv.trans_apply, reindexUnitary_reindexUnitary_symm,
      tensorUnitary_prodState, LinearIsometryEquiv.coe_refl, id_eq]
  have hsplit_ket : ∀ (sa : S_A) (mA : OracleMode) (w : W_A) (mB : OracleMode),
      reindexUnitary eFull.symm (prodState (ket (sa, mA, w)) (ket mB)) =
        reindexUnitary eSplit.symm
          (prodState (ket mA) (prodState (ket w) (prodState (ket (e sa)) (ket mB)))) := by
    intro sa mA w mB
    ext ⟨sb, mB', aux, mA', w'⟩
    simp only [reindexUnitary_apply, prodState_apply, ket_apply, eFull, eSplit, Equiv.symm_symm,
      Equiv.coe_fn_mk, Prod.ext_iff]
    have heq : (e.symm (sb, aux) = sa) ↔ (sb = (e sa).1 ∧ aux = (e sa).2) := by
      constructor
      · intro h; rw [← h, Equiv.apply_symm_apply]; exact ⟨rfl, rfl⟩
      · intro ⟨h1, h2⟩; rw [h1, h2, Prod.mk.eta, Equiv.symm_apply_apply]
    rw [heq]
    by_cases h1 : sb = (e sa).1 <;> by_cases h2 : aux = (e sa).2 <;>
      by_cases h3 : mA' = mA <;> by_cases h4 : w' = w <;> by_cases h5 : mB' = mB <;>
      simp [h1, h2, h3, h4, h5]
  have hliftCtrl_apply : ∀ (G : OracleMode →
      (EuclideanSpace ℂ (S_B × Aux) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (S_B × Aux)))
      (M : OracleMode → (EuclideanSpace ℂ OracleMode ≃ₗᵢ[ℂ] EuclideanSpace ℂ OracleMode))
      (mA : OracleMode) (w : W_A) (ψ : EuclideanSpace ℂ (S_B × Aux)) (mB : OracleMode),
      liftCtrl G M (reindexUnitary eSplit.symm
          (prodState (ket mA) (prodState (ket w) (prodState ψ (ket mB))))) =
        reindexUnitary eSplit.symm
          (prodState (ket mA) (prodState (ket w) (prodState (G mA ψ) (M mA (ket mB))))) := by
    intro G M mA w ψ mB
    simp only [liftCtrl, LinearIsometryEquiv.trans_apply, reindexUnitary_reindexUnitary_symm,
      ctrlUnitary_prodState_ket, tensorUnitary_prodState, LinearIsometryEquiv.coe_refl, id_eq]
  have horacle_split : ∀ (mA : OracleMode) (w : W_A) (ψ : EuclideanSpace ℂ (S_B × Aux))
      (mB : OracleMode),
      oracleCall U_B (reindexUnitary eSplit.symm
          (prodState (ket mA) (prodState (ket w) (prodState ψ (ket mB))))) =
        reindexUnitary eSplit.symm
          (prodState (ket mA) (prodState (ket w) (prodState (applyModeOnLeft U_B mB ψ) (ket mB))))
            := by
    intro mA w ψ mB
    have hbasis : ∀ (sb : S_B) (aux : Aux),
        oracleCall U_B (reindexUnitary eSplit.symm
            (prodState (ket mA) (prodState (ket w) (prodState (ket (sb, aux)) (ket mB))))) =
          reindexUnitary eSplit.symm
            (prodState (ket mA) (prodState (ket w)
              (prodState (applyModeOnLeft U_B mB (ket (sb, aux))) (ket mB)))) := by
      intro sb aux
      have hL : reindexUnitary eSplit.symm
          (prodState (ket mA) (prodState (ket w) (prodState (ket (sb, aux)) (ket mB)))) =
          prodState (ket sb) (ket (mB, (aux, mA, w))) := by
        ext ⟨sb', mB', aux', mA', w'⟩
        simp only [reindexUnitary_apply, prodState_apply, ket_apply, eSplit, Equiv.symm_symm,
          Equiv.coe_fn_mk, Prod.mk.injEq]
        by_cases h1 : sb' = sb <;> by_cases h2 : mB' = mB <;> by_cases h3 : aux' = aux <;>
          by_cases h4 : mA' = mA <;> by_cases h5 : w' = w <;> simp [W_B, h1, h2, h3, h4, h5]
      rw [hL, oracleCall_prodState_ket]
      cases mB
      · ext ⟨sb', mB', aux', mA', w'⟩
        simp only [applyModeOnLeft, LinearIsometryEquiv.coe_refl, id_eq, reindexUnitary_apply,
          prodState_apply, ket_apply, eSplit, Equiv.symm_symm, Equiv.coe_fn_mk, Prod.mk.injEq]
        by_cases h1 : sb' = sb <;> by_cases h2 : mB' = OracleMode.id <;> by_cases h3 : aux' =
          aux <;>
          by_cases h4 : mA' = mA <;> by_cases h5 : w' = w <;> simp [W_B, h1, h2, h3, h4, h5]
      · rw [show ket (sb, aux) = prodState (ket sb) (ket aux) from (prodState_ket _ _).symm]
        simp only [applyModeOnLeft, tensorUnitary_prodState, LinearIsometryEquiv.coe_refl, id_eq]
        ext ⟨sb', mB', aux', mA', w'⟩
        simp only [reindexUnitary_apply, prodState_apply, ket_apply, eSplit, Equiv.symm_symm,
          Equiv.coe_fn_mk, Prod.mk.injEq]
        by_cases h2 : mB' = OracleMode.fwd <;> by_cases h3 : aux' = aux <;>
          by_cases h4 : mA' = mA <;> by_cases h5 : w' = w <;> simp [W_B, h2, h3, h4, h5]
      · rw [show ket (sb, aux) = prodState (ket sb) (ket aux) from (prodState_ket _ _).symm]
        simp only [applyModeOnLeft, tensorUnitary_prodState, LinearIsometryEquiv.coe_refl, id_eq]
        ext ⟨sb', mB', aux', mA', w'⟩
        simp only [reindexUnitary_apply, prodState_apply, ket_apply, eSplit, Equiv.symm_symm,
          Equiv.coe_fn_mk, Prod.mk.injEq]
        by_cases h2 : mB' = OracleMode.inv <;> by_cases h3 : aux' = aux <;>
          by_cases h4 : mA' = mA <;> by_cases h5 : w' = w <;> simp [W_B, h2, h3, h4, h5]
    rw [← sum_smul_ket ψ]
    simp only [prodState_sum_left, prodState_smul_left, prodState_sum_right, prodState_smul_right,
      map_sum, map_smul]
    refine Finset.sum_congr rfl fun p _ ↦ by rw [hbasis p.1 p.2]
  -- Helper: running `K` steps of `sim` on a state `reindexUnitary eFull.symm (prodState φ (ket
  -- .id))`
  -- reproduces `reindexUnitary eFull.symm (prodState (oracleCall V_A φ) (ket .id))`!
  let simEvalMode (mA : OracleMode) (k : ℕ) (hk : k ≤ K) :
      EuclideanSpace ℂ (S_B × Aux) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (S_B × Aux) :=
    match mA with
    | .id => LinearIsometryEquiv.refl ℂ _
    | .fwd => sim.evalPrefix U_B k hk
    | .inv => sim.inv.evalPrefix U_B k hk
  -- Inner induction over a single block `q` (`0 ≤ q < C_A.queries`)
  have hblock : ∀ (q : ℕ) (hq : q < C_A.queries),
      let startVec : EuclideanSpace ℂ (S_B × OracleMode × W_B) :=
        if q = 0 then C_B.runPrefix U_B 0 (Nat.zero_le _)
        else finishGate (C_B.runPrefix U_B (q * K) (by
          change q * K ≤ C_A.queries * K; exact Nat.mul_le_mul_right K hq.le))
      ∀ (φ : EuclideanSpace ℂ (S_A × OracleMode × W_A)),
        startVec = reindexUnitary eFull.symm (prodState φ (ket OracleMode.id)) →
        finishGate (C_B.runPrefix U_B ((q + 1) * K) (by
          change (q + 1) * K ≤ C_A.queries * K; exact Nat.mul_le_mul_right K hq)) =
          reindexUnitary eFull.symm (prodState (oracleCall V_A (C_A.step ⟨q, hq⟩ φ))
            (ket OracleMode.id)) := by
    intro q hq startVec φ hstart
    set ψ := C_A.step ⟨q, hq⟩ φ
    -- Prove invariant for `s = 1, ..., K`
    have hsub : ∀ (s : ℕ) (hs1 : 1 ≤ s) (hsK : s ≤ K),
        C_B.runPrefix U_B (q * K + s) (by
          change q * K + s ≤ C_A.queries * K
          have h1 : (q + 1) * K ≤ C_A.queries * K := Nat.mul_le_mul_right K hq
          have h2 : (q + 1) * K = q * K + K := by rw [Nat.add_mul, one_mul]
          omega) =
        ∑ p : S_A × OracleMode × W_A, ψ.ofLp p •
          reindexUnitary eSplit.symm
            (prodState (ket p.2.1) (prodState (ket p.2.2)
              (prodState (applyModeOnLeft U_B (simMode p.2.1 ⟨s - 1, by omega⟩)
                (simEvalMode p.2.1 (s - 1) (by omega) (ket (e p.1))))
                (ket (simMode p.2.1 ⟨s - 1, by omega⟩))))) := by
      intro s
      induction s with
      | zero => intro hs1; omega
      | succ s ih =>
        intro _ hsK
        by_cases hs0 : s = 0
        · subst hs0
          have hidx_lt : q * K < C_B.queries := by
            change q * K < C_A.queries * K
            have : (q + 1) * K ≤ C_A.queries * K := Nat.mul_le_mul_right K hq
            have : (q + 1) * K = q * K + K := by rw [Nat.add_mul, one_mul]
            omega
          rw [QuantumOracleCircuit.runPrefix_succ]
          have hdiv : (q * K) / K = q := Nat.mul_div_left q (by omega)
          have hmod : (q * K) % K = 0 := Nat.mul_mod_left q K
          have hst_apply : C_B.step ⟨q * K, hidx_lt⟩ (C_B.runPrefix U_B (q * K) hidx_lt.le) =
              startGate (reindexUnitary eFull.symm (prodState ψ (ket OracleMode.id))) := by
            by_cases hq0 : q = 0
            · subst hq0
              have hstep0 : C_B.step ⟨0 * K, hidx_lt⟩ =
                  (liftA (C_A.step ⟨0, hq⟩)).trans startGate := by
                simp only [C_B, stepB, Nat.zero_mul, Nat.zero_div, Nat.zero_mod, ite_true]
              rw [hstep0, LinearIsometryEquiv.trans_apply]
              have hst0 : C_B.runPrefix U_B (0 * K) hidx_lt.le =
                  reindexUnitary eFull.symm (prodState φ (ket OracleMode.id)) := by
                simpa [startVec] using hstart
              rw [hst0, hliftA_apply]
            · have hstepq : C_B.step ⟨q * K, hidx_lt⟩ =
                  finishGate.trans ((liftA (C_A.step ⟨q, hq⟩)).trans startGate) := by
                simp only [C_B, stepB, hdiv, hmod, hq0, ite_true, ite_false]
              rw [hstepq, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply]
              have hstq : finishGate (C_B.runPrefix U_B (q * K) hidx_lt.le) =
                  reindexUnitary eFull.symm (prodState φ (ket OracleMode.id)) := by
                simpa [startVec, hq0] using hstart
              rw [hstq, hliftA_apply]
          rw [hst_apply]
          conv_lhs => rw [← sum_smul_ket ψ]
          simp only [prodState_sum_left, prodState_smul_left, map_sum, map_smul]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          congr 1
          rw [hsplit_ket p.1 p.2.1 p.2.2 OracleMode.id, hliftCtrl_apply, modeSwap_ket,
            horacle_split]
          cases p.2.1 <;> rfl
        · have hs1' : 1 ≤ s := by omega
          have hidx_lt : q * K + s < C_B.queries := by
            change q * K + s < C_A.queries * K
            have : (q + 1) * K ≤ C_A.queries * K := Nat.mul_le_mul_right K hq
            have : (q + 1) * K = q * K + K := by rw [Nat.add_mul, one_mul]
            omega
          rw [C_B.runPrefix_congr U_B (show q * K + (s + 1) = (q * K + s) + 1 by omega) _
            (by omega)]
          rw [QuantumOracleCircuit.runPrefix_succ, ih hs1' (by omega)]
          have hmod : (q * K + s) % K = s := by
            rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
          have hstep_s : C_B.step ⟨q * K + s, hidx_lt⟩ =
              liftCtrl (fun mA ↦ simGate mA ⟨s, by omega⟩)
                (fun mA ↦ modeSwap (simMode mA ⟨s - 1, by omega⟩)
                  (simMode mA ⟨s, by omega⟩)) := by
            simp only [C_B, stepB, hmod, hs0, ite_false]
          rw [hstep_s]
          simp only [map_sum, map_smul]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          congr 1
          rw [hliftCtrl_apply, modeSwap_ket, horacle_split]
          have hprev : simGate p.2.1 ⟨s, by omega⟩
              (applyModeOnLeft U_B (simMode p.2.1 ⟨s - 1, by omega⟩)
                (simEvalMode p.2.1 (s - 1) (by omega) (ket (e p.1)))) =
              simEvalMode p.2.1 s (by omega) (ket (e p.1)) := by
            have hs_eq : s = (s - 1) + 1 := by omega
            cases hmA : p.2.1
            · rfl
            · dsimp [simGate, simMode, simEvalMode]
              rw [sim.evalPrefix_congr U_B hs_eq (by omega) (by omega)]
              change sim.gates ⟨s, by omega⟩ _ = sim.gates ⟨s - 1 + 1, by omega⟩ _
              have hfin : (⟨s - 1 + 1, by omega⟩ : Fin (sim.queries + 1)) = ⟨s, by omega⟩ :=
                Fin.ext (by dsimp only; omega)
              rw [hfin]; rfl
            · dsimp [simGate, simMode, simEvalMode]
              have hq_inv : sim.inv.queries = K := rfl
              rw [sim.inv.evalPrefix_congr U_B hs_eq (by rw [hq_inv]; omega)
                (by rw [hq_inv]; omega)]
              change sim.inv.gates ⟨s, by rw [hq_inv]; omega⟩ _ =
                sim.inv.gates ⟨s - 1 + 1, by rw [hq_inv]; omega⟩ _
              have hfin : (⟨s - 1 + 1, by rw [hq_inv]; omega⟩ : Fin (sim.inv.queries + 1)) =
                  ⟨s, by rw [hq_inv]; omega⟩ := Fin.ext (by dsimp only; omega)
              rw [hfin]; rfl
          rw [hprev]
          rfl
    have hKeq : (q + 1) * K = q * K + K := by rw [Nat.add_mul, one_mul]
    have hqK_le : q * K + K ≤ C_B.queries := by
      change q * K + K ≤ C_A.queries * K
      rw [← hKeq]
      exact Nat.mul_le_mul_right K hq
    rw [C_B.runPrefix_congr U_B hKeq _ hqK_le, hsub K hK le_rfl]
    simp only [map_sum, map_smul]
    -- Match with `reindexUnitary eFull.symm (prodState (oracleCall V_A ψ) (ket .id))`
    have horacleA : oracleCall V_A ψ =
        ∑ p : S_A × OracleMode × W_A, ψ.ofLp p •
          prodState ((match p.2.1 with
            | .id => LinearIsometryEquiv.refl ℂ _
            | .fwd => V_A
            | .inv => V_A.symm) (ket p.1)) (ket (p.2.1, p.2.2)) := by
      conv_lhs => rw [← sum_smul_ket ψ]
      simp only [map_sum, map_smul]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      congr 1
      rw [show ket p = prodState (ket p.1) (ket (p.2.1, p.2.2)) from (prodState_ket _ _).symm,
        oracleCall_prodState_ket]
      cases p.2.1 <;> rfl
    rw [horacleA]
    simp only [prodState_sum_left, prodState_smul_left, map_sum, map_smul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    congr 1
    rw [hliftCtrl_apply, modeSwap_ket]
    have hfull : simGate p.2.1 ⟨K, Nat.lt_succ_self _⟩
        (applyModeOnLeft U_B (simMode p.2.1 ⟨K - 1, by omega⟩)
          (simEvalMode p.2.1 (K - 1) (by omega) (ket (e p.1)))) =
        (match p.2.1 with
          | .id => LinearIsometryEquiv.refl ℂ _
          | .fwd => sim.eval U_B
          | .inv => (sim.eval U_B).symm) (ket (e p.1)) := by
      have hK_eq : K = (K - 1) + 1 := by omega
      cases hmA : p.2.1
      · rfl
      · dsimp only [simGate, simMode, simEvalMode, OracleSim.eval]
        rw [sim.evalPrefix_congr U_B hK_eq le_rfl (by omega)]
        change sim.gates ⟨K, _⟩ _ = sim.gates ⟨K - 1 + 1, _⟩ _
        have hfin : (⟨K - 1 + 1, by omega⟩ : Fin (sim.queries + 1)) = ⟨K, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hfin]; rfl
      · rw [← sim.inv_eval U_B]
        dsimp only [simGate, simMode, simEvalMode, OracleSim.eval]
        have hinv_eq : sim.inv.queries = (K - 1) + 1 := hK_eq
        rw [sim.inv.evalPrefix_congr U_B hinv_eq le_rfl (by change (K - 1) + 1 ≤ K; omega)]
        change sim.inv.gates ⟨K, _⟩ _ = sim.inv.gates ⟨K - 1 + 1, _⟩ _
        have hfin : (⟨K - 1 + 1, by change K - 1 + 1 < K + 1; omega⟩ : Fin (sim.inv.queries + 1)) =
            ⟨K, by change K < K + 1; omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hfin]; rfl
    rw [hfull]
    -- Show the two embeddings agree on every vector `w : EuclideanSpace ℂ (S_B × Aux)`!
    have hVA_mode : ∀ (mA : OracleMode),
        (match mA with
          | .id => LinearIsometryEquiv.refl ℂ _
          | .fwd => V_A
          | .inv => V_A.symm) (ket p.1) =
        reindexUnitary e.symm ((match mA with
          | .id => LinearIsometryEquiv.refl ℂ _
          | .fwd => sim.eval U_B
          | .inv => (sim.eval U_B).symm) (ket (e p.1))) := fun mA ↦ by
      cases mA
      · simp [reindexUnitary_ket]
      · simp [V_A, reindexUnitary_ket]
      · change (reindexUnitary e).symm
            ((sim.eval U_B).symm ((reindexUnitary e.symm).symm (ket p.1))) =
            reindexUnitary e.symm ((sim.eval U_B).symm (ket (e p.1)))
        rw [reindexUnitary_symm_eq e, reindexUnitary_symm_eq e.symm, Equiv.symm_symm,
          reindexUnitary_ket]
    rw [hVA_mode p.2.1]
    set v_res := (match p.2.1 with
      | .id => LinearIsometryEquiv.refl ℂ _
      | .fwd => sim.eval U_B
      | .inv => (sim.eval U_B).symm) (ket (e p.1))
    ext ⟨sb, mB, aux, mA', w'⟩
    simp only [reindexUnitary_apply, prodState_apply, ket_apply, eSplit, eFull, Equiv.symm_symm,
      Equiv.coe_fn_mk, Prod.mk.injEq, Equiv.apply_symm_apply]
    by_cases h1 : mA' = p.2.1 <;> by_cases h2 : w' = p.2.2 <;> by_cases h3 : mB = OracleMode.id <;>
      simp [h1, h2, h3]
  -- Outer induction over `q ≤ C_A.queries`
  have houter : ∀ (q : ℕ) (hq : q ≤ C_A.queries),
      (if q = 0 then C_B.runPrefix U_B 0 (Nat.zero_le _)
       else finishGate (C_B.runPrefix U_B (q * K) (by
         change q * K ≤ C_A.queries * K; exact Nat.mul_le_mul_right K hq))) =
      reindexUnitary eFull.symm (prodState (C_A.runPrefix V_A q hq) (ket OracleMode.id)) := by
    intro q
    induction q with
    | zero =>
      intro _
      simp only [ite_true, QuantumOracleCircuit.runPrefix_zero]
      rfl
    | succ q ih =>
      intro hq
      simp only [Nat.succ_ne_zero, ite_false]
      rw [QuantumOracleCircuit.runPrefix_succ]
      exact hblock q hq (C_A.runPrefix V_A q (Nat.le_of_succ_le hq)) (ih (Nat.le_of_succ_le hq))
  -- Deduce `C_B.run U_B = reindexUnitary eFull.symm (prodState (C_A.run V_A) (ket .id))`
  have hrun : C_B.run U_B =
      reindexUnitary eFull.symm (prodState (C_A.run V_A) (ket OracleMode.id)) := by
    rw [QuantumOracleCircuit.run_eq, QuantumOracleCircuit.run_eq]
    by_cases h0 : C_A.queries = 0
    · have h0' : C_B.queries = 0 := by change C_A.queries * K = 0; rw [h0, zero_mul]
      have hfin : C_B.final = liftA C_A.final := by simp [C_B, finalB, h0]
      rw [hfin, C_B.runPrefix_congr U_B h0' le_rfl (by omega)]
      have hbase := houter 0 (Nat.zero_le _)
      simp only [ite_true] at hbase
      rw [hbase, hliftA_apply, C_A.runPrefix_congr V_A h0 le_rfl (by omega)]
    · have hfin : C_B.final = finishGate.trans (liftA C_A.final) := by simp [C_B, finalB, h0]
      rw [hfin, LinearIsometryEquiv.trans_apply]
      have htop := houter C_A.queries le_rfl
      simp only [h0, ite_false] at htop
      rw [htop, hliftA_apply]
  -- Conclude identical acceptance probability
  rw [QuantumOracleCircuit.acceptProb_eq_sum, QuantumOracleCircuit.acceptProb_eq_sum]
  rw [Finset.sum_image (fun x₁ _ x₂ _ h ↦ by
    have := eFull.symm.injective h; exact congrArg Prod.fst this)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [hrun]
  simp [reindexUnitary_apply, prodState_apply, ket_apply]

/-! ### Lemma 4.1 (`lem: construct A by B`): Deterministic Simulation of `O_A` from `O_B` -/

/-- Helper: normalized `i`-th slice state `|i⟩ ⊗ ∑ j, √(D_i(j)) |j⟩ |φ_{i,j}⟩` in `S_B`. -/
private noncomputable def samplingSliceState {m n : ℕ} {G : Type*}
    (𝒟 : Fin m → PMF (Fin (n + 1))) (φ : Fin m → Fin (n + 1) → EuclideanSpace ℂ G) (i : Fin m) :
    EuclideanSpace ℂ (Fin m × Fin (n + 1) × G) :=
  ∑ j : Fin (n + 1), ((Real.sqrt (𝒟 i j).toReal : ℝ) : ℂ) •
    prodState (ket i) (prodState (ket j) (φ i j))

private theorem samplingSliceState_norm {m n : ℕ} {G : Type*} [Fintype G]
    (𝒟 : Fin m → PMF (Fin (n + 1))) (φ : Fin m → Fin (n + 1) → EuclideanSpace ℂ G)
    (hφ : ∀ i j, ‖φ i j‖ = 1) (i : Fin m) :
    ‖samplingSliceState 𝒟 φ i‖ = 1 := by
  have hcoord : ∀ (i' : Fin m) (j' : Fin (n + 1)) (g : G),
      (samplingSliceState 𝒟 φ i).ofLp (i', j', g) =
        if i' = i then ((Real.sqrt (𝒟 i j').toReal : ℝ) : ℂ) * (φ i j').ofLp g else 0 := by
    intro i' j' g
    simp only [samplingSliceState, ofLp_sum, ofLp_smul]
    rw [Finset.sum_eq_single j']
    · simp only [prodState_apply, ket_apply, ite_true, one_mul]
      by_cases hi : i' = i <;> simp [hi]
    · intro k _ hk; simp [prodState_apply, ket_apply, hk.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ p : Fin m × Fin (n + 1) × G, ‖(samplingSliceState 𝒟 φ i).ofLp p‖ ^ 2 = 1 := by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
    · rw [Fintype.sum_prod_type]
      calc ∑ j : Fin (n + 1), ∑ g : G, ‖(samplingSliceState 𝒟 φ i).ofLp (i, j, g)‖ ^ 2
          = ∑ j : Fin (n + 1), (𝒟 i j).toReal := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have h1 : ∑ g : G, ‖(samplingSliceState 𝒟 φ i).ofLp (i, j, g)‖ ^ 2 =
                (𝒟 i j).toReal * ∑ g : G, ‖(φ i j).ofLp g‖ ^ 2 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun g _ ↦ ?_
              simp only [hcoord i j g, ite_true, norm_mul, mul_pow,
                Complex.norm_real, Real.norm_eq_abs, sq_abs,
                Real.sq_sqrt ENNReal.toReal_nonneg]
            have h2 : ∑ g : G, ‖(φ i j).ofLp g‖ ^ 2 = 1 := by
              have hnm := hφ i j
              rw [EuclideanSpace.norm_eq] at hnm
              have hsq := congrArg (· ^ 2) hnm
              rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), one_pow] at hsq
            rw [h1, h2, mul_one]
        _ = 1 := Cslib.Probability.PMF.sum_toReal (𝒟 i)
    · intro i' _ hi'
      exact Finset.sum_eq_zero fun p _ ↦ by rw [hcoord i' p.1 p.2]; simp [hi']
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum, Real.sqrt_one]

/-- **Lemma 4.1 (`lem: construct A by B`)** of `arXiv:2608.00741`:
for any `m ≥ 1`, `n : ℕ`, garbage register `G`, and initial states `i₀ : Fin m`, `g₀ : G`, there
exists an explicit oracle-independent unitary simulation `sim` making `1 ≤ sim.queries ≤ 4 √m`
applications of `O_B` and `O_B†` that deterministically implements a valid quantum query access
oracle `O_A` (with augmented garbage register `G' = Fin m × G × Bool` and initial garbage
`(i₀, g₀, false)`) for every collection `𝒟` and every valid quantum sampling access oracle `O_B`. -/
theorem construct_query_access_from_sampling {m n : ℕ} (hm : 1 ≤ m)
    {G : Type} [Fintype G] [DecidableEq G] (i₀ : Fin m) (g₀ : G) :
    let S_B := Fin m × Fin (n + 1) × G
    let Aux := Fin m × Bool
    let G' := Fin m × G × Bool
    let e : (Fin m × Fin (n + 1) × G') ≃ S_B × Aux :=
      { toFun := fun ⟨i, j, i', g, b⟩ ↦ ((i', j, g), (i, b))
        invFun := fun ⟨⟨i', j, g⟩, i, b⟩ ↦ (i, j, i', g, b)
        left_inv := fun ⟨_, _, _, _, _⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _, _⟩, _, _⟩ ↦ rfl }
    ∃ sim : OracleSim S_B Aux,
      1 ≤ sim.queries ∧
      (sim.queries : ℝ) ≤ 4 * Real.sqrt (m : ℝ) ∧
      ∀ (𝒟 : Fin m → PMF (Fin (n + 1)))
        (O_B : EuclideanSpace ℂ S_B ≃ₗᵢ[ℂ] EuclideanSpace ℂ S_B),
        IsQuantumSamplingAccess 𝒟 i₀ g₀ O_B →
        IsQuantumQueryAccess 𝒟 (i₀, g₀, false)
          ((reindexUnitary e).trans ((sim.eval O_B).trans (reindexUnitary e.symm))) := by
  intro S_B Aux G' e
  by_cases hm1 : m = 1
  · -- Degenerate `m = 1` case: 1 forward call to `O_B` already implements `O_A`!
    let sim : OracleSim S_B Aux :=
      { queries := 1
        modes := fun _ ↦ .fwd
        gates := fun _ ↦ LinearIsometryEquiv.refl ℂ _ }
    refine ⟨sim, le_rfl, ?_, fun 𝒟 O_B hOB ↦ ?_⟩
    · have hm1R : (m : ℝ) = 1 := by exact_mod_cast hm1
      change ((1 : ℕ) : ℝ) ≤ 4 * Real.sqrt (m : ℝ)
      rw [hm1R]; norm_num
    rcases (isQuantumSamplingAccess_iff.mp hOB) with ⟨φ, hφ_norm, hφ_orth, hOB_eq⟩
    refine isQuantumQueryAccess_iff.mpr
      ⟨fun i j ↦ prodState (ket i) (prodState (φ i j) (ket false)), fun i j ↦ ?_,
        fun i j l hjl ↦ ?_, fun i ↦ ?_⟩
    · simp [norm_prodState, norm_ket, hφ_norm i j]
    · simp only [inner_prodState, hφ_orth i j l hjl, zero_mul, mul_zero]
    · have hi_eq : i = i₀ := Fin.ext (by omega)
      subst hi_eq
      have hket : reindexUnitary e (ket (i, (0 : Fin (n + 1)), (i, g₀, false))) =
          prodState (ket (i, (0 : Fin (n + 1)), g₀)) (ket (i, false)) := by
        rw [reindexUnitary_ket, prodState_ket]; rfl
      change reindexUnitary e.symm
        (sim.eval O_B (reindexUnitary e (ket (i, (0 : Fin (n + 1)), (i, g₀, false))))) = _
      rw [hket]
      have heval : sim.eval O_B (prodState (ket (i, (0 : Fin (n + 1)), g₀)) (ket (i, false))) =
          prodState (O_B (ket (i, (0 : Fin (n + 1)), g₀))) (ket (i, false)) := by
        change tensorUnitary O_B (LinearIsometryEquiv.refl ℂ _)
          (prodState (ket (i, (0 : Fin (n + 1)), g₀)) (ket (i, false))) = _
        rw [tensorUnitary_prodState]; rfl
      rw [heval, hOB_eq]
      have hsum1 : ∑ i' : Fin m, ((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) •
            ∑ j : Fin (n + 1), ((Real.sqrt (𝒟 i' j).toReal : ℝ) : ℂ) •
              prodState (ket i') (prodState (ket j) (φ i' j)) =
          ∑ j : Fin (n + 1), ((Real.sqrt (𝒟 i j).toReal : ℝ) : ℂ) •
            prodState (ket i) (prodState (ket j) (φ i j)) := by
        rw [Finset.sum_eq_single i]
        · simp [hm1]
        · intro i' _ hi'; exact absurd (Fin.ext (by omega)) hi'
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum1, prodState_sum_left, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [prodState_smul_left, map_smul]
      congr 1
      ext ⟨i₁, j₁, i₂, g₁, b₁⟩
      simp only [reindexUnitary_apply, prodState_apply, ket_apply, e, Equiv.symm_symm,
        Equiv.coe_fn_mk, Prod.mk.injEq]
      by_cases h1 : i₁ = i <;> by_cases h2 : j₁ = j <;> by_cases h3 : i₂ = i <;>
        by_cases h4 : b₁ = false <;> simp [h1, h2, h3, h4]
  · -- Main case `m ≥ 2`: controlled DAA (`2 * daaSteps (1/m) + 1` calls)
    have hm2 : 2 ≤ m := by omega
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    let a : ℝ := 1 / (m : ℝ)
    have ha0 : 0 < a := by dsimp [a]; positivity
    have ha1 : a ≤ 1 := by
      dsimp [a]; rw [div_le_one hm_pos]; exact_mod_cast hm
    let k : ℕ := Nat.ceil (Real.pi / (4 * Real.arcsin (Real.sqrt a)) - 1 / 2)
    let θt : ℝ := Real.pi / (2 * (2 * (k : ℝ) + 1))
    have hθ : 0 < θt ∧ θt ≤ Real.arcsin (Real.sqrt a) ∧ (Real.sin θt) ^ 2 ≤ a := by
      have hs0 : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha0
      have hs1 : Real.sqrt a ≤ 1 := Real.sqrt_le_one.mpr ha1
      have hθ_pos : 0 < Real.arcsin (Real.sqrt a) := Real.arcsin_pos.mpr hs0
      have hθ_le : Real.arcsin (Real.sqrt a) ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
      have hceil : Real.pi / (4 * Real.arcsin (Real.sqrt a)) - 1 / 2 ≤ (k : ℝ) := Nat.le_ceil _
      have h2k : Real.pi / (2 * Real.arcsin (Real.sqrt a)) ≤ 2 * (k : ℝ) + 1 := by
        have h4 : Real.pi / (4 * Real.arcsin (Real.sqrt a)) =
            (1 / 2) * (Real.pi / (2 * Real.arcsin (Real.sqrt a))) := by ring
        linarith
      have hpos : 0 < θt := by dsimp [θt]; positivity
      have hle : θt ≤ Real.arcsin (Real.sqrt a) := by
        dsimp [θt]
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (2 * (k : ℝ) + 1))]
        have hmul := mul_le_mul_of_nonneg_left h2k
          (show (0 : ℝ) ≤ 2 * Real.arcsin (Real.sqrt a) by positivity)
        have hsimp : 2 * Real.arcsin (Real.sqrt a) * (Real.pi / (2 * Real.arcsin (Real.sqrt a))) =
            Real.pi := by field_simp
        linarith
      have hsin_le : Real.sin θt ≤ Real.sqrt a := by
        have hm' := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hθ_le hle
        rwa [Real.sin_arcsin (by linarith) hs1] at hm'
      have hsin_nn : 0 ≤ Real.sin θt :=
        Real.sin_nonneg_of_nonneg_of_le_pi hpos.le (by linarith)
      have hsq : (Real.sin θt) ^ 2 ≤ a := by
        calc (Real.sin θt) ^ 2 ≤ (Real.sqrt a) ^ 2 := sq_le_sq' (by linarith) hsin_le
          _ = a := Real.sq_sqrt ha0.le
      exact ⟨hpos, hle, hsq⟩
    let r : ℝ := Real.sqrt ((Real.sin θt) ^ 2 / a)
    let s : ℝ := Real.sqrt (1 - (Real.sin θt) ^ 2 / a)
    have hrs : r ^ 2 + s ^ 2 = 1 := by
      have hdiv0 : 0 ≤ (Real.sin θt) ^ 2 / a := by positivity
      have hdiv1 : (Real.sin θt) ^ 2 / a ≤ 1 := (div_le_one ha0).mpr hθ.2.2
      rw [Real.sq_sqrt hdiv0, Real.sq_sqrt (by linarith)]; ring
    let K : ℕ := 2 * k + 1
    let eM : (S_B × Aux) ≃ (Fin m × (S_B × Bool)) :=
      { toFun := fun ⟨sb, i, b⟩ ↦ (i, (sb, b))
        invFun := fun ⟨i, sb, b⟩ ↦ (sb, (i, b))
        left_inv := fun ⟨_, _, _⟩ ↦ rfl
        right_inv := fun ⟨_, _, _⟩ ↦ rfl }
    let liftM (V : Fin m → (EuclideanSpace ℂ (S_B × Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (S_B × Bool))) :
        EuclideanSpace ℂ (S_B × Aux) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (S_B × Aux) :=
      (reindexUnitary eM).trans ((ctrlUnitary V).trans (reindexUnitary eM.symm))
    let Pi (i : Fin m) : EuclideanSpace ℂ S_B →L[ℂ] EuclideanSpace ℂ S_B :=
      predProj fun x : S_B ↦ decide (x.1 = i)
    have hPi : ∀ i : Fin m, IsOrthogonalProj (Pi i) := fun i ↦ isOrthogonalProj_predProj _
    let Rot (i : Fin m) : EuclideanSpace ℂ (S_B × Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (S_B × Bool) :=
      projAncRot (Pi i) (hPi i) r s hrs
    let Pext (i : Fin m) : EuclideanSpace ℂ (S_B × Bool) →L[ℂ] EuclideanSpace ℂ (S_B × Bool) :=
      projWithAncFalse (Pi i)
    have hPext : ∀ i : Fin m, IsOrthogonalProj (Pext i) :=
      fun i ↦ isOrthogonalProj_projWithAncFalse (hPi i)
    let Rmid (i : Fin m) : EuclideanSpace ℂ (S_B × Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (S_B × Bool) :=
      ((Rot i).trans (projRefl (Pext i) (hPext i))).trans (Rot i).symm
    let S0ext : EuclideanSpace ℂ (S_B × Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (S_B × Bool) :=
      stateRefl (ket ((i₀, (0 : Fin (n + 1)), g₀), false)) (norm_ket _)
    let sim : OracleSim S_B Aux :=
      { queries := K
        modes := fun t ↦ if t.1 % 2 = 0 then .fwd else .inv
        gates := fun t ↦
          if t.1 = 0 then LinearIsometryEquiv.refl ℂ _
          else if t.1 = K then liftM Rot
          else if t.1 % 2 = 1 then liftM Rmid
          else liftM (fun _ ↦ S0ext) }
    have hq_le : (sim.queries : ℝ) ≤ 4 * Real.sqrt (m : ℝ) := by
      have hs0 : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha0
      have hs1 : Real.sqrt a ≤ 1 := Real.sqrt_le_one.mpr ha1
      have hlo : Real.sqrt a ≤ Real.arcsin (Real.sqrt a) := by
        have hsin : Real.sin (Real.arcsin (Real.sqrt a)) = Real.sqrt a :=
          Real.sin_arcsin (by linarith) hs1
        conv_lhs => rw [← hsin]
        exact Real.sin_le (Real.arcsin_nonneg.mpr hs0.le)
      have hbd : ((2 * k + 1 : ℕ) : ℝ) ≤ 4 / Real.sqrt a := by
        push_cast
        by_cases hneg : Real.pi / (4 * Real.arcsin (Real.sqrt a)) - 1 / 2 ≤ 0
        · have hk0 : k = 0 := Nat.ceil_eq_zero.mpr hneg
          rw [hk0]; simp only [Nat.cast_zero, mul_zero, zero_add]
          rw [le_div_iff₀ hs0]; linarith
        · push Not at hneg
          have hθ_pos : 0 < Real.arcsin (Real.sqrt a) := Real.arcsin_pos.mpr hs0
          have hlt : (k : ℝ) < Real.pi / (4 * Real.arcsin (Real.sqrt a)) - 1 / 2 + 1 :=
            Nat.ceil_lt_add_one hneg.le
          have hpi4 : Real.pi / (2 * Real.arcsin (Real.sqrt a)) ≤ 2 / Real.sqrt a := by
            rw [div_le_div_iff₀ (by positivity) hs0]
            have hpi : Real.pi < 4 := Real.pi_lt_four
            nlinarith
          have h2le : (2 : ℝ) ≤ 2 / Real.sqrt a := by rw [le_div_iff₀ hs0]; linarith
          have hhalf : 2 * (Real.pi / (4 * Real.arcsin (Real.sqrt a))) =
              Real.pi / (2 * Real.arcsin (Real.sqrt a)) := by ring
          have h4 : 2 / Real.sqrt a + 2 / Real.sqrt a = 4 / Real.sqrt a := by ring
          linarith
      have hsqrt : 1 / Real.sqrt a = Real.sqrt (m : ℝ) := by
        dsimp [a]; rw [Real.sqrt_div zero_le_one, Real.sqrt_one, one_div_one_div]
      change ((2 * k + 1 : ℕ) : ℝ) ≤ 4 * Real.sqrt (m : ℝ)
      calc ((2 * k + 1 : ℕ) : ℝ) ≤ 4 / Real.sqrt a := hbd
        _ = 4 * (1 / Real.sqrt a) := by ring
        _ = 4 * Real.sqrt (m : ℝ) := by rw [hsqrt]
    refine ⟨sim, by change 1 ≤ 2 * k + 1; omega, hq_le, fun 𝒟 O_B hOB ↦ ?_⟩
    rcases (isQuantumSamplingAccess_iff.mp hOB) with ⟨φ, hφ_norm, hφ_orth, hOB_eq⟩
    -- Action of `liftM` and `applyModeOnLeft` in `eM` coordinates
    have hliftM : ∀ (V : Fin m →
        (EuclideanSpace ℂ (S_B × Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (S_B × Bool)))
        (i : Fin m) (v : EuclideanSpace ℂ (S_B × Bool)),
        liftM V (reindexUnitary eM.symm (prodState (ket i) v)) =
          reindexUnitary eM.symm (prodState (ket i) (V i v)) := fun V i v ↦ by
      simp only [liftM, LinearIsometryEquiv.trans_apply, reindexUnitary_reindexUnitary_symm,
        ctrlUnitary_prodState_ket]
    have hmode_eM : ∀ (mB : OracleMode) (i : Fin m) (v : EuclideanSpace ℂ (S_B × Bool)),
        applyModeOnLeft O_B mB (reindexUnitary eM.symm (prodState (ket i) v)) =
          reindexUnitary eM.symm (prodState (ket i) (applyModeOnLeft O_B mB v)) := by
      intro mB i v
      have hbasis : ∀ (sb : S_B) (b : Bool),
          applyModeOnLeft O_B mB (reindexUnitary eM.symm (prodState (ket i) (ket (sb, b)))) =
            reindexUnitary eM.symm (prodState (ket i) (applyModeOnLeft O_B mB (ket (sb, b)))) := by
        intro sb b
        have hL : reindexUnitary eM.symm (prodState (ket i) (ket (sb, b))) =
            prodState (ket sb) (ket (i, b)) := by
          rw [prodState_ket, reindexUnitary_ket, prodState_ket]; rfl
        cases mB
        · rfl
        · rw [hL, show ket (sb, b) = prodState (ket sb) (ket b) from (prodState_ket _ _).symm]
          simp only [applyModeOnLeft, tensorUnitary_prodState, LinearIsometryEquiv.coe_refl, id_eq]
          ext ⟨sb', i', b'⟩
          simp only [reindexUnitary_apply, prodState_apply, ket_apply, eM, Equiv.symm_symm,
            Equiv.coe_fn_mk, Prod.mk.injEq]
          by_cases hi : i' = i <;> by_cases hb : b' = b <;> simp [hi, hb]
        · rw [hL, show ket (sb, b) = prodState (ket sb) (ket b) from (prodState_ket _ _).symm]
          simp only [applyModeOnLeft, tensorUnitary_prodState, LinearIsometryEquiv.coe_refl, id_eq]
          ext ⟨sb', i', b'⟩
          simp only [reindexUnitary_apply, prodState_apply, ket_apply, eM, Equiv.symm_symm,
            Equiv.coe_fn_mk, Prod.mk.injEq]
          by_cases hi : i' = i <;> by_cases hb : b' = b <;> simp [hi, hb]
      rw [← sum_smul_ket v]
      simp only [prodState_sum_right, prodState_smul_right, map_sum, map_smul]
      refine Finset.sum_congr rfl fun p _ ↦ by rw [hbasis p.1 p.2]
    -- Show `sim.eval O_B` acts on each slice `i` as `Qext_i^[k] (Aext_i v)`!
    let Aext (i : Fin m) : EuclideanSpace ℂ (S_B × Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (S_B × Bool) :=
      (tensorUnitary O_B (LinearIsometryEquiv.refl ℂ _)).trans (Rot i)
    let Qext (i : Fin m) : EuclideanSpace ℂ (S_B × Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (S_B × Bool) :=
      groverIterate (Aext i) ((i₀, (0 : Fin (n + 1)), g₀), false) (Pext i) (hPext i)
    have hOB_tensor_symm :
        (tensorUnitary O_B (LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ Bool))).symm =
          tensorUnitary O_B.symm (LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ Bool)) := by
      ext v p
      have h1 : tensorUnitary O_B (LinearIsometryEquiv.refl ℂ _)
          (tensorUnitary O_B.symm (LinearIsometryEquiv.refl ℂ _) v) = v :=
        applyModeOnLeft_flip_apply O_B .inv v
      have h2 := (tensorUnitary O_B (LinearIsometryEquiv.refl ℂ _)).symm_apply_eq.mpr h1.symm
      exact congrArg (fun w : EuclideanSpace ℂ (S_B × Bool) ↦ w.ofLp p) h2
    have hstep_Q : ∀ (i : Fin m) (w : EuclideanSpace ℂ (S_B × Bool)),
        applyModeOnLeft O_B .fwd (S0ext (applyModeOnLeft O_B .inv (Rmid i w))) =
          (Rot i).symm (Qext i (Rot i w)) := by
      intro i w
      have hAext_symm : ∀ u : EuclideanSpace ℂ (S_B × Bool),
          (Aext i).symm u = applyModeOnLeft O_B .inv ((Rot i).symm u) := fun u ↦ by
        change (tensorUnitary O_B (LinearIsometryEquiv.refl ℂ _)).symm ((Rot i).symm u) = _
        rw [hOB_tensor_symm]; rfl
      rw [groverIterate_eq_comp]
      simp only [Aext, Rmid, LinearIsometryEquiv.trans_apply, hAext_symm,
        LinearIsometryEquiv.symm_apply_apply]
      rfl
    have hsim_q : sim.queries = 2 * k + 1 := rfl
    -- Loop invariant on `sim.evalPrefix O_B (2 * j + 1)`
    have hloop : ∀ (i : Fin m) (v : EuclideanSpace ℂ (S_B × Bool)) (j : ℕ) (hj : j ≤ k),
        sim.evalPrefix O_B (2 * j + 1) (by rw [hsim_q]; omega)
          (reindexUnitary eM.symm (prodState (ket i) v)) =
        reindexUnitary eM.symm (prodState (ket i)
          (if j = k then (Qext i)^[k] (Aext i v)
           else Rmid i ((Rot i).symm ((Qext i)^[j] (Aext i v))))) := by
      intro i v j
      induction j with
      | zero =>
        intro hj
        change sim.gates ⟨1, by rw [hsim_q]; omega⟩
          (applyModeOnLeft O_B (sim.modes ⟨0, by rw [hsim_q]; omega⟩)
            (sim.gates ⟨0, by rw [hsim_q]; omega⟩ (reindexUnitary eM.symm (prodState (ket i) v)))) =
          _
        have hg0 : sim.gates ⟨0, by rw [hsim_q]; omega⟩ = LinearIsometryEquiv.refl ℂ _ := by
          simp [sim]
        have hm0 : sim.modes ⟨0, by rw [hsim_q]; omega⟩ = .fwd := by simp [sim]
        rw [hg0, hm0]
        change sim.gates ⟨1, _⟩ (applyModeOnLeft O_B .fwd
          (reindexUnitary eM.symm (prodState (ket i) v))) = _
        rw [hmode_eM]
        by_cases hk0 : k = 0
        · have hg1 : sim.gates ⟨1, by rw [hsim_q]; omega⟩ = liftM Rot := by
            simp only [sim, K, hk0]; norm_num
          rw [hg1, hliftM]
          simp [hk0, Aext, applyModeOnLeft]
        · have hg1 : sim.gates ⟨1, by rw [hsim_q]; omega⟩ = liftM Rmid := by
            simp only [sim, K, Nat.one_ne_zero, ite_false]
            have hne : (1 : ℕ) ≠ 2 * k + 1 := by omega
            simp only [hne, ite_false, ite_true]
          rw [hg1, hliftM]
          have hne0 : (0 : ℕ) ≠ k := Ne.symm hk0
          simp only [hne0, ite_false, Function.iterate_zero_apply, Aext,
            LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply]
          rfl
      | succ j ih =>
        intro hj
        have hj' : j < k := by omega
        have hstep_eq : 2 * (j + 1) + 1 = (2 * j + 1 + 1) + 1 := by ring
        rw [sim.evalPrefix_congr O_B hstep_eq _ (by rw [hsim_q]; omega)]
        change sim.gates ⟨2 * j + 1 + 1 + 1, by rw [hsim_q]; omega⟩
          (applyModeOnLeft O_B (sim.modes ⟨2 * j + 1 + 1, by rw [hsim_q]; omega⟩)
            (sim.gates ⟨2 * j + 1 + 1, by rw [hsim_q]; omega⟩
              (applyModeOnLeft O_B (sim.modes ⟨2 * j + 1, by rw [hsim_q]; omega⟩)
                (sim.evalPrefix O_B (2 * j + 1) (by rw [hsim_q]; omega)
                  (reindexUnitary eM.symm (prodState (ket i) v)))))) = _
        rw [ih hj'.le]
        simp only [hj'.ne, ite_false]
        have hm1 : sim.modes ⟨2 * j + 1, by rw [hsim_q]; omega⟩ = .inv := by
          simp only [sim]; split_ifs with h <;> [omega; rfl]
        have hm2 : sim.modes ⟨2 * j + 1 + 1, by rw [hsim_q]; omega⟩ = .fwd := by
          simp only [sim]; split_ifs with h <;> [rfl; omega]
        have hg_mid : sim.gates ⟨2 * j + 1 + 1, by rw [hsim_q]; omega⟩ =
            liftM (fun _ ↦ S0ext) := by
          simp only [sim, K]
          have h1 : 2 * j + 1 + 1 ≠ 0 := by omega
          have h2 : 2 * j + 1 + 1 ≠ 2 * k + 1 := by omega
          have h3 : (2 * j + 1 + 1) % 2 ≠ 1 := by omega
          simp only [h1, h2, h3, ite_false]
        rw [hm1, hm2, hg_mid, hmode_eM, hliftM, hmode_eM, hstep_Q,
          LinearIsometryEquiv.apply_symm_apply, ← Function.iterate_succ_apply' (Qext i)]
        by_cases htop : j + 1 = k
        · have hg_last : sim.gates ⟨2 * j + 1 + 1 + 1, by rw [hsim_q]; omega⟩ = liftM Rot := by
            simp only [sim, K]
            have h2 : 2 * j + 1 + 1 + 1 = 2 * k + 1 := by omega
            have h0 : 2 * k + 1 ≠ 0 := by omega
            simp only [h2, h0, ite_false, ite_true]
          rw [hg_last, hliftM, LinearIsometryEquiv.apply_symm_apply]
          simp [htop]
        · have hg_next : sim.gates ⟨2 * j + 1 + 1 + 1, by rw [hsim_q]; omega⟩ = liftM Rmid := by
            simp only [sim, K]
            have h1 : 2 * j + 1 + 1 + 1 ≠ 0 := by omega
            have h2 : 2 * j + 1 + 1 + 1 ≠ 2 * k + 1 := by omega
            have h3 : (2 * j + 1 + 1 + 1) % 2 = 1 := by omega
            simp only [h1, h2, h3, ite_false, ite_true]
          rw [hg_next, hliftM]
          simp [htop]
    -- Apply `hloop` + `detAmpAmpUnitary_apply` to each slice `i : Fin m`!
    refine isQuantumQueryAccess_iff.mpr
      ⟨fun i j ↦ prodState (ket i) (prodState (φ i j) (ket false)), fun i j ↦ ?_,
        fun i j l hjl ↦ ?_, fun i ↦ ?_⟩
    · simp [norm_prodState, norm_ket, hφ_norm i j]
    · simp only [inner_prodState, hφ_orth i j l hjl, zero_mul, mul_zero]
    · have hket : reindexUnitary e (ket (i, (0 : Fin (n + 1)), (i₀, g₀, false))) =
          reindexUnitary eM.symm
            (prodState (ket i) (ket ((i₀, (0 : Fin (n + 1)), g₀), false))) := by
        rw [reindexUnitary_ket, prodState_ket, reindexUnitary_ket]; rfl
      change reindexUnitary e.symm
        (sim.eval O_B (reindexUnitary e (ket (i, (0 : Fin (n + 1)), (i₀, g₀, false))))) = _
      rw [hket]
      have heval_i := hloop i (ket ((i₀, (0 : Fin (n + 1)), g₀), false)) k le_rfl
      simp only [ite_true] at heval_i
      change reindexUnitary e.symm
        (sim.evalPrefix O_B (2 * k + 1) le_rfl
          (reindexUnitary eM.symm
            (prodState (ket i) (ket ((i₀, (0 : Fin (n + 1)), g₀), false))))) = _
      rw [heval_i]
      let ψ₀ : EuclideanSpace ℂ S_B := samplingSliceState 𝒟 φ i
      let ψ₁ : EuclideanSpace ℂ S_B :=
        ((1 / Real.sqrt ((m : ℝ) - 1) : ℝ) : ℂ) •
          ∑ i' ∈ Finset.univ.erase i, samplingSliceState 𝒟 φ i'
      have hψ₀_norm : ‖ψ₀‖ = 1 := samplingSliceState_norm 𝒟 φ hφ_norm i
      have hP0 : Pi i ψ₀ = ψ₀ := by
        ext ⟨i', j', g'⟩
        simp only [Pi, predProj_apply, decide_eq_true_eq]
        by_cases hi' : i' = i
        · simp [hi']
        · simp only [hi', ite_false, ψ₀, samplingSliceState, ofLp_sum, ofLp_smul]
          symm
          exact Finset.sum_eq_zero fun j _ ↦ by simp [prodState_apply, ket_apply, hi']
      have hP_other : ∀ i' : Fin m, i' ≠ i → Pi i (samplingSliceState 𝒟 φ i') = 0 := by
        intro i' hi'
        ext ⟨i'', j'', g''⟩
        simp only [Pi, predProj_apply, decide_eq_true_eq, PiLp.zero_apply]
        by_cases h1 : i'' = i
        · subst h1
          simp only [ite_true, samplingSliceState, ofLp_sum, ofLp_smul]
          exact Finset.sum_eq_zero fun j _ ↦ by simp [prodState_apply, ket_apply, hi'.symm]
        · simp [h1]
      have hP1 : Pi i ψ₁ = 0 := by
        simp only [ψ₁, map_smul, map_sum]
        rw [Finset.sum_eq_zero fun i' hi' ↦ hP_other i' (Finset.ne_of_mem_erase hi'), smul_zero]
      have hslice_orth : ∀ i₁ i₂ : Fin m, i₁ ≠ i₂ →
          inner ℂ (samplingSliceState 𝒟 φ i₁) (samplingSliceState 𝒟 φ i₂) = 0 := by
        intro i₁ i₂ hne
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        change ∑ p : S_B, (samplingSliceState 𝒟 φ i₂).ofLp p *
          star ((samplingSliceState 𝒟 φ i₁).ofLp p) = 0
        refine Finset.sum_eq_zero fun ⟨i', j', g'⟩ _ ↦ ?_
        by_cases h1 : i' = i₁
        · have h0 : (samplingSliceState 𝒟 φ i₂).ofLp (i', j', g') = 0 := by
            rw [h1]
            simp only [samplingSliceState, ofLp_sum, ofLp_smul]
            exact Finset.sum_eq_zero fun j _ ↦ by simp [prodState_apply, ket_apply, hne]
          rw [h0, zero_mul]
        · have h0 : (samplingSliceState 𝒟 φ i₁).ofLp (i', j', g') = 0 := by
            simp only [samplingSliceState, ofLp_sum, ofLp_smul]
            exact Finset.sum_eq_zero fun j _ ↦ by simp [prodState_apply, ket_apply, h1]
          rw [h0, star_zero, mul_zero]
      have hψ₁_norm : ‖ψ₁‖ = 1 := by
        have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
          have : (2 : ℝ) ≤ m := Nat.cast_le.mpr hm2; linarith
        have hsum_sq : ‖∑ i' ∈ Finset.univ.erase i, samplingSliceState 𝒟 φ i'‖ ^ 2 =
            (m : ℝ) - 1 := by
          have hnorm_sum : ∀ (S : Finset (Fin m)),
              ‖∑ i' ∈ S, samplingSliceState 𝒟 φ i'‖ ^ 2 = (S.card : ℝ) := by
            intro S
            induction S using Finset.induction_on with
            | empty => simp
            | @insert x S hx ihS =>
              rw [Finset.sum_insert hx]
              have horth : inner ℂ (samplingSliceState 𝒟 φ x)
                  (∑ i' ∈ S, samplingSliceState 𝒟 φ i') = 0 := by
                rw [inner_sum]
                exact Finset.sum_eq_zero fun i' hi' ↦
                  hslice_orth x i' (fun h ↦ hx (h ▸ hi'))
              have hpy := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
              rw [samplingSliceState_norm 𝒟 φ hφ_norm x] at hpy
              rw [Finset.card_insert_of_notMem hx, Nat.cast_add, Nat.cast_one]
              nlinarith [sq ‖samplingSliceState 𝒟 φ x + ∑ i' ∈ S, samplingSliceState 𝒟 φ i'‖,
                sq ‖∑ i' ∈ S, samplingSliceState 𝒟 φ i'‖]
          rw [hnorm_sum, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
            Fintype.card_fin, Nat.cast_sub hm, Nat.cast_one]
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
        have hroot : ‖∑ i' ∈ Finset.univ.erase i, samplingSliceState 𝒟 φ i'‖ =
            Real.sqrt ((m : ℝ) - 1) := by
          rw [← hsum_sq, Real.sqrt_sq (norm_nonneg _)]
        rw [hroot]; field_simp
      have hOB_decomp : O_B (ket (i₀, (0 : Fin (n + 1)), g₀)) =
          ((Real.sqrt a : ℝ) : ℂ) • ψ₀ + ((Real.sqrt (1 - a) : ℝ) : ℂ) • ψ₁ := by
        rw [hOB_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have ha_sqrt : Real.sqrt a = 1 / Real.sqrt (m : ℝ) := by
          dsimp [a]; rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
        have h1a_sqrt : Real.sqrt (1 - a) * (1 / Real.sqrt ((m : ℝ) - 1)) =
            1 / Real.sqrt (m : ℝ) := by
          have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
            have : (2 : ℝ) ≤ m := Nat.cast_le.mpr hm2; linarith
          have h1a_eq : 1 - a = ((m : ℝ) - 1) / (m : ℝ) := by
            dsimp [a]; field_simp
          rw [h1a_eq, Real.sqrt_div hm1_pos.le]
          field_simp
        rw [ha_sqrt]
        congr 1
        simp only [ψ₁, smul_smul, Finset.smul_sum, samplingSliceState]
        refine Finset.sum_congr rfl fun i' _ ↦ ?_
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        congr 1
        rw [← h1a_sqrt]; push_cast; ring
      have hθ_lt_pi : θt < Real.pi :=
        lt_of_le_of_lt hθ.2.1 (by linarith [Real.arcsin_le_pi_div_two (Real.sqrt a), Real.pi_pos])
      have hsin_pos : 0 < Real.sin θt := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ_lt_pi
      have hcos_pos : 0 < Real.cos θt := by
        have hlt_half : θt < Real.pi / 2 := by
          have ha_lt1 : a < 1 := by
            dsimp [a]; rw [div_lt_one hm_pos]; exact_mod_cast (by omega : 1 < m)
          have hsq_lt1 : Real.sqrt a < 1 := by nlinarith [Real.sq_sqrt ha0.le, Real.sqrt_nonneg a]
          have harcsin_lt : Real.arcsin (Real.sqrt a) < Real.pi / 2 := by
            rw [← Real.arcsin_one]
            exact Real.arcsin_lt_arcsin (by linarith [Real.sqrt_nonneg a]) hsq_lt1 le_rfl
          exact lt_of_le_of_lt hθ.2.1 harcsin_lt
        exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hlt_half⟩
      have hAext : Aext i (ket ((i₀, (0 : Fin (n + 1)), g₀), false)) =
          ((Real.sin θt : ℝ) : ℂ) • prodState ψ₀ (ket false) +
            (((Real.sqrt (a - (Real.sin θt) ^ 2) : ℝ) : ℂ) • prodState ψ₀ (ket true) +
              ((Real.sqrt (1 - a) : ℝ) : ℂ) • prodState ψ₁ (ket false)) := by
        change Rot i (tensorUnitary O_B (LinearIsometryEquiv.refl ℂ _)
          (ket ((i₀, (0 : Fin (n + 1)), g₀), false))) = _
        rw [← prodState_ket, tensorUnitary_prodState, LinearIsometryEquiv.coe_refl, id_eq,
          hOB_decomp, prodState_add_left, prodState_smul_left, prodState_smul_left,
          map_add, map_smul, map_smul, projAncRot_prodState_false, projAncRot_prodState_false,
          hP0, hP1]
        simp only [sub_self, zero_add, sub_zero, smul_zero, prodState_zero_left, add_zero,
          smul_add, prodState_smul_left, smul_smul]
        have hr_mul : Real.sqrt a * r = Real.sin θt := by
          dsimp [r]
          rw [← Real.sqrt_mul ha0.le, mul_div_cancel₀ _ ha0.ne', Real.sqrt_sq hsin_pos.le]
        have hs_mul : Real.sqrt a * s = Real.sqrt (a - (Real.sin θt) ^ 2) := by
          dsimp [s]; rw [← Real.sqrt_mul ha0.le]; congr 1; field_simp
        rw [← Complex.ofReal_mul, hr_mul, ← Complex.ofReal_mul, hs_mul, add_assoc]
      set w := ((Real.sqrt (a - (Real.sin θt) ^ 2) : ℝ) : ℂ) • prodState ψ₀ (ket true) +
        ((Real.sqrt (1 - a) : ℝ) : ℂ) • prodState ψ₁ (ket false)
      have hw_orth : inner ℂ (prodState ψ₀ (ket true)) (prodState ψ₁ (ket false)) = 0 := by
        rw [inner_prodState]
        have : inner ℂ (ket true) (ket false) = 0 := by
          rw [EuclideanSpace.inner_eq_star_dotProduct]
          change ∑ b : Bool, (ket false).ofLp b * star ((ket true).ofLp b) = 0
          simp [ket_apply]
        rw [this, mul_zero]
      have hw_norm : ‖w‖ = Real.cos θt := by
        have hi : inner ℂ (((Real.sqrt (a - (Real.sin θt) ^ 2) : ℝ) : ℂ) • prodState ψ₀ (ket true))
            (((Real.sqrt (1 - a) : ℝ) : ℂ) • prodState ψ₁ (ket false)) = 0 := by
          rw [inner_smul_left, inner_smul_right, hw_orth, mul_zero, mul_zero]
        have hpy := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hi
        simp only [norm_smul, norm_prodState, hψ₀_norm, hψ₁_norm, norm_ket, mul_one,
          Complex.norm_real, Real.norm_eq_abs] at hpy
        have hsq1 : |Real.sqrt (a - (Real.sin θt) ^ 2)| ^ 2 = a - (Real.sin θt) ^ 2 := by
          rw [sq_abs, Real.sq_sqrt (by linarith only [hθ.2.2])]
        have hsq2 : |Real.sqrt (1 - a)| ^ 2 = 1 - a := by
          rw [sq_abs, Real.sq_sqrt (by linarith only [ha1])]
        have hsc := Real.sin_sq_add_cos_sq θt
        have hw_sq : ‖w‖ ^ 2 = (Real.cos θt) ^ 2 := by
          calc ‖w‖ ^ 2 = ‖w‖ * ‖w‖ := sq _
            _ = |Real.sqrt (a - (Real.sin θt) ^ 2)| ^ 2 + |Real.sqrt (1 - a)| ^ 2 := by
                rw [sq |Real.sqrt (a - (Real.sin θt) ^ 2)|, sq |Real.sqrt (1 - a)|]; exact hpy
            _ = (a - (Real.sin θt) ^ 2) + (1 - a) := by rw [hsq1, hsq2]
            _ = 1 - (Real.sin θt) ^ 2 := by ring
            _ = (Real.cos θt) ^ 2 := by linarith only [hsc]
        rw [← Real.sqrt_sq (norm_nonneg w), hw_sq, Real.sqrt_sq hcos_pos.le]
      set ψ₁' : EuclideanSpace ℂ (S_B × Bool) := (((Real.cos θt)⁻¹ : ℝ) : ℂ) • w
      have hψ₀'_norm : ‖prodState ψ₀ (ket false)‖ = 1 := by
        rw [norm_prodState, hψ₀_norm, norm_ket, mul_one]
      have hψ₁'_norm : ‖ψ₁'‖ = 1 := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos hcos_pos,
          hw_norm, inv_mul_cancel₀ hcos_pos.ne']
      have hP0' : Pext i (prodState ψ₀ (ket false)) = prodState ψ₀ (ket false) := by
        simp [Pext, projWithAncFalse_prodState_ket, hP0]
      have hP1' : Pext i ψ₁' = 0 := by
        simp [ψ₁', w, Pext, projWithAncFalse_prodState_ket, hP1, prodState_zero_left]
      have hAext' : Aext i (ket ((i₀, (0 : Fin (n + 1)), g₀), false)) =
          (Real.sin θt : ℂ) • prodState ψ₀ (ket false) + (Real.cos θt : ℂ) • ψ₁' := by
        rw [hAext]; congr 1
        simp only [ψ₁', smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hcos_pos.ne',
          Complex.ofReal_one, one_smul]
      have hQres : (Qext i)^[k] (Aext i (ket ((i₀, (0 : Fin (n + 1)), g₀), false))) =
          prodState ψ₀ (ket false) := by
        rw [hAext', groverIterate_pow_rotation (Aext i) ((i₀, (0 : Fin (n + 1)), g₀), false)
          (Pext i) (hPext i) hψ₀'_norm hψ₁'_norm hP0' hP1' hAext' k θt]
        have hfin_ang : θt + 2 * (k : ℝ) * θt = Real.pi / 2 := by
          have hden : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
          dsimp only [θt]; field_simp; ring
        rw [hfin_ang, Real.sin_pi_div_two, Real.cos_pi_div_two]; simp
      rw [hQres]
      ext ⟨i₁, j₁, i₂, g₁, b₁⟩
      simp only [reindexUnitary_apply, prodState_apply, ket_apply, e, eM, Equiv.symm_symm,
        Equiv.coe_fn_mk, ψ₀, samplingSliceState, ofLp_sum, ofLp_smul]
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases h1 : i₁ = i <;> by_cases h2 : j₁ = j <;> by_cases h3 : i₂ = i <;>
        cases b₁ <;>
        simp only [h1, h2, h3, ite_true, ite_false, Bool.true_eq_false, one_mul, mul_one,
          zero_mul, mul_zero]

/-! ### Theorem 4.2 (`thm: upper bound of Oracle B`): Sampling-Access Upper Bound -/

/-- **Theorem 4.2 (`thm: upper bound of Oracle B`)** of `arXiv:2608.00741`:
for any `m ≥ 1`, `n : ℕ`, `γ ∈ (0, 1)`, and `ε ∈ (0, 1)`, there exists a quantum sampling-access
tester (`IsQuantumSamplingTester γ ε i₀ g₀ C acc`) using `Õ(√m / ε)` queries to `O_B` and `O_B†`,
specifically at most `1.2 × 10^22 * √m * (log(1 / ε) + 1) ^ 3 / ε` queries. -/
theorem sampling_access_upper_bound {m n : ℕ} (hm : 1 ≤ m) {G : Type} [Fintype G] [DecidableEq G]
    (i₀ : Fin m) (g₀ : G) {γ ε : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (C : QuantumOracleCircuit (Fin m × Fin (n + 1) × G) W)
      (acc : Finset ((Fin m × Fin (n + 1) × G) × OracleMode × W)),
      (C.queries : ℝ) ≤
        12000000000000000000000 * Real.sqrt (m : ℝ) * (Real.log (1 / ε) + 1) ^ 3 / ε ∧
      IsQuantumSamplingTester γ ε i₀ g₀ C acc := by
  let S_B := Fin m × Fin (n + 1) × G
  let Aux := Fin m × Bool
  let G' := Fin m × G × Bool
  let e : (Fin m × Fin (n + 1) × G') ≃ S_B × Aux :=
    { toFun := fun ⟨i, j, i', g, b⟩ ↦ ((i', j, g), (i, b))
      invFun := fun ⟨⟨i', j, g⟩, i, b⟩ ↦ (i, j, i', g, b)
      left_inv := fun ⟨_, _, _, _, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _, _⟩, _, _⟩ ↦ rfl }
  obtain ⟨sim, hsim1, hsim_q, hsim_ok⟩ := construct_query_access_from_sampling (n := n) hm i₀ g₀
  obtain ⟨W_A, hF_A, hD_A, C_A, acc_A, hq_A, htest_A⟩ :=
    query_access_upper_bound (m := m) (n := n) hm (G := G') (i₀, g₀, false) hγ0 hγ1 hε0 hε1
  let _ : Fintype W_A := hF_A
  let _ : DecidableEq W_A := hD_A
  obtain ⟨W_B, hF_B, hD_B, C_B, acc_B, hq_B, hacc_eq⟩ :=
    QuantumOracleCircuit.exists_subst_sim e sim hsim1 C_A acc_A
  have hlog_nn : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε0).mpr hε1.le)
  have hq_ub : (C_B.queries : ℝ) ≤
      12000000000000000000000 * Real.sqrt (m : ℝ) * (Real.log (1 / ε) + 1) ^ 3 / ε := by
    rw [hq_B, Nat.cast_mul]
    calc (C_A.queries : ℝ) * (sim.queries : ℝ)
        ≤ (3000000000000000000000 * (Real.log (1 / ε) + 1) ^ 3 / ε) * (4 * Real.sqrt (m : ℝ)) :=
          mul_le_mul hq_A hsim_q (Nat.cast_nonneg _) (by positivity)
      _ = 12000000000000000000000 * Real.sqrt (m : ℝ) * (Real.log (1 / ε) + 1) ^ 3 / ε := by ring
  refine ⟨W_B, hF_B, hD_B, C_B, acc_B, hq_ub, isQuantumSamplingTester_iff.mpr ⟨?_, ?_⟩⟩
  · intro 𝒟 O_B hOB hsim
    rw [hacc_eq O_B]
    exact (isQuantumQueryTester_iff.mp htest_A).1 𝒟 _ (hsim_ok 𝒟 O_B hOB) hsim
  · intro 𝒟 O_B hOB hfar
    rw [hacc_eq O_B]
    exact (isQuantumQueryTester_iff.mp htest_A).2 𝒟 _ (hsim_ok 𝒟 O_B hOB) hfar

end Papers.arxiv_2608_00741
