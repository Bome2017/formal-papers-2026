module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debora Ramacciotti, Martin Steinbach, Bence
   Temesi, Andreea-Iulia Lefterovici, Antonio F. Rotundo, "Approximate Sparse State Preparation
   with the Grover-Rudolph Algorithm", arXiv:2604.24973, https://arxiv.org/abs/2604.24973.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_24973.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Layered Grover--Rudolph Circuits and Preparation Tree

Formalization of the Grover--Rudolph state-preparation circuit, coarse-grained preparation tree,
prefix probabilities, support sets `S_k`, and baseline rotation angles (`arXiv:2604.24973`,
Section 2.1).

## Main definitions

* `Papers.arxiv_2604_24973.layerUnitary`, `Papers.arxiv_2604_24973.ctrlRyPlacedGate`,
  `Papers.arxiv_2604_24973.layerCircuit`, `Papers.arxiv_2604_24973.layeredCircuit`,
  `Papers.arxiv_2604_24973.groverRudolphCircuit`: pattern-controlled `R_y` gates and layered
  circuits on `Cslib.Quantum.Circuit`.
* `Papers.arxiv_2604_24973.branchFactor`, `Papers.arxiv_2604_24973.branchProb`,
  `Papers.arxiv_2604_24973.preparedAmp`, `Papers.arxiv_2604_24973.layerState`:
  branching factors `g(θ, b)`, `f(θ, b)` and path-product amplitudes.
* `Papers.arxiv_2604_24973.coarseAmp`, `Papers.arxiv_2604_24973.prefixProb`,
  `Papers.arxiv_2604_24973.supportPrefixes`, `Papers.arxiv_2604_24973.baselineAngle`:
  coarse-grained states `ψ^{(k)}`, prefix probabilities `P^{(k)}_s`, nonzero prefix sets `S_k`,
  and baseline Grover--Rudolph angles (`eq:coarse_grained_state`, `eq:angles_phases`).

## Main results

* `Papers.arxiv_2604_24973.ctrlRyPlacedGate_matrix`,
  `Papers.arxiv_2604_24973.layerCircuit_matrix`: matrix characterization of pattern-controlled
  `R_y` circuits.
* `Papers.arxiv_2604_24973.groverRudolphCircuit_run_zero`: running any layered rotation circuit
  on `|0^n⟩` produces the path-product state.
* `Papers.arxiv_2604_24973.coarseAmp_rec`, `Papers.arxiv_2604_24973.prefixProb_eq_prod`:
  preparation tree recursion (`eq:coarse_grained_state`) and product formula
  (`eq:prefix_probability_angles`).
* `Papers.arxiv_2604_24973.groverRudolph_prepares_state`: exact preparation of `|ψ⟩` by the
  Grover--Rudolph circuit (`eq:state_to_prepare`, `eq:recursion`).
* `Papers.arxiv_2604_24973.card_supportPrefixes_le`: sparsity bound `|S_k| ≤ d`
  (`main.tex:216`).
-/

public section

namespace Papers.arxiv_2604_24973

open Finset Matrix Real
open scoped BigOperators

/-! ### Pattern-controlled `R_y` gates and layered Grover--Rudolph circuits -/

private theorem sum_update_pair {n : ℕ} {β : Type*} [AddCommMonoid β]
    (x : Fin n → Bool) (k : Fin n) (f : (Fin n → Bool) → β) :
    ∑ z : Fin n → Bool, (if z = Function.update x k (z k) then f z else 0) =
      f (Function.update x k false) + f (Function.update x k true) := by
  let s : Finset (Fin n → Bool) := {Function.update x k false, Function.update x k true}
  have hsub :
      ∑ z : Fin n → Bool, (if z = Function.update x k (z k) then f z else 0) =
        ∑ z ∈ s, f z := by
    rw [← Finset.sum_subset (Finset.subset_univ s)]
    · refine Finset.sum_congr rfl fun z hz ↦ ?_
      simp only [s, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · have heq : Function.update x k false =
            Function.update x k ((Function.update x k false) k) := by
          simp only [Function.update_self]
        rw [ite_eq_left_of_eq_true _ _ (eq_true heq)]
      · have heq : Function.update x k true =
            Function.update x k ((Function.update x k true) k) := by
          simp only [Function.update_self]
        rw [ite_eq_left_of_eq_true _ _ (eq_true heq)]
    · intro z _ hzs
      have hne : z ≠ Function.update x k (z k) := by
        intro heq
        apply hzs
        cases hzk : z k
        · rw [heq, hzk]; exact Finset.mem_insert_self _ _
        · rw [heq, hzk]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      rw [ite_eq_right_of_eq_false _ _ (eq_false hne)]
  rw [hsub]
  have hne_ft : Function.update x k false ≠ Function.update x k true := by
    intro h
    have := congrFun h k
    simp only [Function.update_self] at this
    cases this
  exact Finset.sum_pair hne_ft

/-- The layer unitary `U_k(Θ_k)` on `n` qubits applying `R_y(Θ_k(b_{<k}))` to target qubit `k`
conditioned on the first `k` qubits. -/
noncomputable def layerUnitary {n : ℕ} (k : Fin n) (θ : (Fin k → Bool) → ℝ) :
    unitaryGroup (Fin n → Bool) ℂ :=
  ⟨Matrix.of fun y b ↦
      if ∀ j : Fin n, j ≠ k → y j = b j then
        ryMatrix (θ (prefixBits b k.1 k.2.le)) (y k) (b k)
      else 0, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.of_apply]
    by_cases hoff : ∀ j : Fin n, j ≠ k → y j = x j
    · have hterm : ∀ z : Fin n → Bool,
          (if ∀ j : Fin n, j ≠ k → y j = z j then
              ryMatrix (θ (prefixBits z k.1 k.2.le)) (y k) (z k) else 0) *
            star (if ∀ j : Fin n, j ≠ k → x j = z j then
              ryMatrix (θ (prefixBits z k.1 k.2.le)) (x k) (z k) else 0) =
          if z = Function.update x k (z k) then
            ryMatrix (θ (prefixBits x k.1 k.2.le)) (y k) (z k) *
              star (ryMatrix (θ (prefixBits x k.1 k.2.le)) (x k) (z k))
          else 0 := by
        intro z
        by_cases hz : z = Function.update x k (z k)
        · have hzoff_x : ∀ j : Fin n, j ≠ k → x j = z j := by
            intro j hj; rw [hz]; simp only [Function.update_of_ne hj]
          have hzoff_y : ∀ j : Fin n, j ≠ k → y j = z j := fun j hj ↦
            (hoff j hj).trans (hzoff_x j hj)
          have hzp : prefixBits z k.1 k.2.le = prefixBits x k.1 k.2.le := by
            rw [hz]; exact prefixBits_update_of_eq x k (z k)
          rw [ite_eq_left_of_eq_true _ _ (eq_true hzoff_y),
            ite_eq_left_of_eq_true _ _ (eq_true hzoff_x),
            ite_eq_left_of_eq_true _ _ (eq_true hz), hzp]
        · have hnot : ¬(∀ j : Fin n, j ≠ k → x j = z j) := by
            intro hall
            apply hz
            funext j
            by_cases hj : j = k
            · subst hj; simp only [Function.update_self]
            · simp only [Function.update_of_ne hj, hall j hj]
          rw [ite_eq_right_of_eq_false _ _ (eq_false hnot),
            ite_eq_right_of_eq_false _ _ (eq_false hz),
            star_zero, mul_zero]
      simp_rw [hterm]
      rw [sum_update_pair x k (fun z ↦
        ryMatrix (θ (prefixBits x k.1 k.2.le)) (y k) (z k) *
          star (ryMatrix (θ (prefixBits x k.1 k.2.le)) (x k) (z k)))]
      simp only [Function.update_self]
      have hu := congrFun (congrFun
        (Matrix.mem_unitaryGroup_iff.mp (ryMatrix_mem_unitaryGroup (θ (prefixBits x k.1 k.2.le))))
        (y k)) (x k)
      rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_bool, add_comm] at hu
      simp only [Matrix.star_apply] at hu
      rw [hu]
      have hyx : (y = x) ↔ y k = x k :=
        ⟨fun h ↦ by rw [h], fun hk ↦ funext fun j ↦ if hj : j = k then hj ▸ hk else hoff j hj⟩
      exact if_congr hyx.symm rfl rfl
    · have hyx : y ≠ x := fun h ↦ hoff fun j _ ↦ by rw [h]
      rw [ite_eq_right_of_eq_false _ _ (eq_false hyx)]
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      by_cases hy : ∀ j : Fin n, j ≠ k → y j = z j
      · have hx : ¬(∀ j : Fin n, j ≠ k → x j = z j) := fun hx ↦
          hoff fun j hj ↦ (hy j hj).trans (hx j hj).symm
        rw [ite_eq_right_of_eq_false _ _ (eq_false hx), star_zero, mul_zero]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hy), zero_mul]⟩

theorem layerUnitary_apply {n : ℕ} (k : Fin n) (θ : (Fin k → Bool) → ℝ) (y b : Fin n → Bool) :
    (layerUnitary k θ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y b =
      if ∀ j : Fin n, j ≠ k → y j = b j then
        ryMatrix (θ (prefixBits b k.1 k.2.le)) (y k) (b k)
      else 0 := by
  rfl

/-- `layerUnitary` with zero angles is the identity unitary. -/
@[simp]
theorem layerUnitary_zero {n : ℕ} (k : Fin n) : layerUnitary k (fun _ ↦ 0) = 1 := by
  apply Subtype.ext
  ext y b
  rw [Submonoid.coe_one, Matrix.one_apply, layerUnitary_apply]
  by_cases hoff : ∀ j : Fin n, j ≠ k → y j = b j
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hoff), ryMatrix_zero, Matrix.one_apply]
    have hyb : (y = b) ↔ y k = b k :=
      ⟨fun h ↦ by rw [h], fun hk ↦ funext fun j ↦ if hj : j = k then hj ▸ hk else hoff j hj⟩
    exact if_congr hyb.symm rfl rfl
  · have hyb : y ≠ b := fun h ↦ hoff fun j _ ↦ by rw [h]
    rw [ite_eq_right_of_eq_false _ _ (eq_false hoff), ite_eq_right_of_eq_false _ _ (eq_false hyb)]

/-- Multiplying two layer unitaries on the same layer `k` adds their rotation angles pointwise. -/
theorem layerUnitary_mul {n : ℕ} (k : Fin n) (θ₁ θ₂ : (Fin k → Bool) → ℝ) :
    layerUnitary k θ₁ * layerUnitary k θ₂ = layerUnitary k (fun s ↦ θ₁ s + θ₂ s) := by
  apply Subtype.ext
  ext y b
  rw [Submonoid.coe_mul, Matrix.mul_apply, layerUnitary_apply]
  by_cases hoff : ∀ j : Fin n, j ≠ k → y j = b j
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hoff)]
    simp only [layerUnitary_apply]
    have hterm : ∀ z : Fin n → Bool,
        (if ∀ j : Fin n, j ≠ k → y j = z j then
            ryMatrix (θ₁ (prefixBits z k.1 k.2.le)) (y k) (z k) else 0) *
          (if ∀ j : Fin n, j ≠ k → z j = b j then
            ryMatrix (θ₂ (prefixBits b k.1 k.2.le)) (z k) (b k) else 0) =
        if z = Function.update b k (z k) then
          ryMatrix (θ₁ (prefixBits b k.1 k.2.le)) (y k) (z k) *
            ryMatrix (θ₂ (prefixBits b k.1 k.2.le)) (z k) (b k)
        else 0 := by
      intro z
      by_cases hz : z = Function.update b k (z k)
      · have hzb : ∀ j : Fin n, j ≠ k → z j = b j := fun j hj ↦ by
          rw [hz]; simp only [Function.update_of_ne hj]
        have hyz : ∀ j : Fin n, j ≠ k → y j = z j := fun j hj ↦
          (hoff j hj).trans (hzb j hj).symm
        have hzp : prefixBits z k.1 k.2.le = prefixBits b k.1 k.2.le := by
          rw [hz]; exact prefixBits_update_of_eq b k (z k)
        rw [ite_eq_left_of_eq_true _ _ (eq_true hyz), ite_eq_left_of_eq_true _ _ (eq_true hzb),
          ite_eq_left_of_eq_true _ _ (eq_true hz), hzp]
      · have hnot : ¬(∀ j : Fin n, j ≠ k → z j = b j) := by
          intro hall
          apply hz
          funext j
          by_cases hj : j = k
          · subst hj; simp only [Function.update_self]
          · simp only [Function.update_of_ne hj, hall j hj]
        rw [ite_eq_right_of_eq_false _ _ (eq_false hnot),
          ite_eq_right_of_eq_false _ _ (eq_false hz), mul_zero]
    simp_rw [hterm]
    rw [sum_update_pair b k (fun z ↦
      ryMatrix (θ₁ (prefixBits b k.1 k.2.le)) (y k) (z k) *
        ryMatrix (θ₂ (prefixBits b k.1 k.2.le)) (z k) (b k))]
    simp only [Function.update_self]
    have hmul := congrFun (congrFun
      (ryMatrix_mul (θ₁ (prefixBits b k.1 k.2.le)) (θ₂ (prefixBits b k.1 k.2.le)))
      (y k)) (b k)
    rw [Matrix.mul_apply, Fintype.sum_bool, add_comm] at hmul
    exact hmul
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hoff)]
    simp only [layerUnitary_apply]
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    by_cases hyz : ∀ j : Fin n, j ≠ k → y j = z j
    · have hzb : ¬(∀ j : Fin n, j ≠ k → z j = b j) := fun hzb ↦
        hoff fun j hj ↦ (hyz j hj).trans (hzb j hj)
      rw [ite_eq_right_of_eq_false _ _ (eq_false hzb), mul_zero]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hyz), zero_mul]

/-- Multi-controlled `R_y(θ)` gate on `m + 1` qubits: applies `R_y(θ)` to the last qubit when the
first `m` control qubits match `ctrlBits`, and acts as the identity otherwise. -/
noncomputable def multiCtrlRyGate (m : ℕ) (ctrlBits : Fin m → Bool) (θ : ℝ) :
    Cslib.Quantum.Gate (m + 1) :=
  layerUnitary (Fin.last m) (fun s ↦ if s = ctrlBits then θ else 0)

/-- The list of active (non-empty) control qubit positions of a control pattern `x`. -/
def ControlPattern.activeControls {k : ℕ} (x : ControlPattern k) : List (Fin k) :=
  (List.finRange k).filter (fun t ↦ decide (x t ≠ .empty))

theorem ControlPattern.activeControls_nodup {k : ℕ} (x : ControlPattern k) :
    x.activeControls.Nodup :=
  (List.nodup_finRange k).filter _

theorem ControlPattern.activeControls_length {k : ℕ} (x : ControlPattern k) :
    x.activeControls.length = x.numControls := by
  have htoFinset :
      x.activeControls.toFinset = Finset.univ.filter (fun t : Fin k ↦ x t ≠ .empty) := by
    ext t
    simp [ControlPattern.activeControls]
  rw [ControlPattern.numControls_eq_card_filter, ← htoFinset,
    List.toFinset_card_of_nodup x.activeControls_nodup]

/-- Wire embedding for `ctrlRyPlacedGate k x θ`, placing the active controls of `x` on the first
`x.activeControls.length` wires and the target qubit `k` on the last wire. -/
def ctrlRyWires {n : ℕ} (k : Fin n) (x : ControlPattern k.1) :
    Fin (x.activeControls.length + 1) ↪ Fin n where
  toFun i :=
    if h : i.1 < x.activeControls.length then
      ⟨(x.activeControls.get ⟨i.1, h⟩).1, Nat.lt_trans (x.activeControls.get ⟨i.1, h⟩).2 k.2⟩
    else k
  inj' := by
    intro i₁ i₂ h
    dsimp only at h
    by_cases h₁ : i₁.1 < x.activeControls.length <;>
      by_cases h₂ : i₂.1 < x.activeControls.length
    · simp only [h₁, h₂, ↓reduceDIte] at h
      have hv : (x.activeControls.get ⟨i₁.1, h₁⟩).1 = (x.activeControls.get ⟨i₂.1, h₂⟩).1 :=
        congrArg (Fin.val (n := n)) h
      have hidx : (⟨i₁.1, h₁⟩ : Fin x.activeControls.length) = ⟨i₂.1, h₂⟩ :=
        (List.Nodup.get_inj_iff x.activeControls_nodup).mp (Fin.ext hv)
      exact Fin.ext (congrArg (Fin.val (n := x.activeControls.length)) hidx)
    · simp only [h₁, h₂, ↓reduceDIte] at h
      have hv : (x.activeControls.get ⟨i₁.1, h₁⟩).1 = k.1 := congrArg (Fin.val (n := n)) h
      exact absurd hv (Nat.ne_of_lt (x.activeControls.get ⟨i₁.1, h₁⟩).2)
    · simp only [h₁, h₂, ↓reduceDIte] at h
      have hv : k.1 = (x.activeControls.get ⟨i₂.1, h₂⟩).1 := congrArg (Fin.val (n := n)) h
      exact absurd hv.symm (Nat.ne_of_lt (x.activeControls.get ⟨i₂.1, h₂⟩).2)
    · exact Fin.ext (by omega)

/-- A pattern-controlled `R_y(θ)` gate on target qubit `k` with active controls determined by
`x ∈ {0, 1, e}^k`, realized as a `Cslib.Quantum.PlacedGate n` of arity `x.numControls + 1`. -/
noncomputable def ctrlRyPlacedGate {n : ℕ} (k : Fin n) (x : ControlPattern k.1) (θ : ℝ) :
    Cslib.Quantum.PlacedGate n :=
  let ctrls := x.activeControls
  let m := ctrls.length
  let ctrlBits : Fin m → Bool := fun i ↦ (x (ctrls.get i) == .one)
  ⟨m + 1, multiCtrlRyGate m ctrlBits θ, ctrlRyWires k x⟩

/-- The arity of `ctrlRyPlacedGate k x θ` equals `x.numControls + 1`. -/
theorem ctrlRyPlacedGate_arity {n : ℕ} (k : Fin n) (x : ControlPattern k.1) (θ : ℝ) :
    (ctrlRyPlacedGate k x θ).arity = x.numControls + 1 := by
  simp [ctrlRyPlacedGate, ControlPattern.activeControls_length]

/-- The whole-register unitary of `ctrlRyPlacedGate k x θ` equals `layerUnitary k` with angle `θ`
on `B(x)` and `0` elsewhere. -/
theorem ctrlRyPlacedGate_matrix {n : ℕ} (k : Fin n) (x : ControlPattern k.1) (θ : ℝ) :
    (ctrlRyPlacedGate k x θ).matrix =
      layerUnitary k (fun s ↦ if s ∈ consistentBitstrings x then θ else 0) := by
  apply Subtype.ext
  ext y b
  rw [Cslib.Quantum.PlacedGate.matrix_apply, layerUnitary_apply]
  let ctrls := x.activeControls
  let m := ctrls.length
  let ctrlBits : Fin m → Bool := fun i ↦ (x (ctrls.get i) == .one)
  let w : Fin (m + 1) ↪ Fin n := ctrlRyWires k x
  have hlast : w (Fin.last m) = k := by
    change (if h : (Fin.last m).1 < m then _ else k) = k
    simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte]
  have hwire_lt : ∀ (i : Fin m),
      w ⟨i.1, Nat.lt_succ_of_lt i.2⟩ =
        ⟨(ctrls.get i).1, Nat.lt_trans (ctrls.get i).2 k.2⟩ := by
    intro i
    change (if h : i.1 < m then _ else k) = _
    simp only [i.2, ↓reduceDIte]
    exact Fin.ext rfl
  have hcond :
      ((∀ j : Fin n, (¬∃ i, w i = j) → y j = b j) ∧
        (∀ i : Fin (m + 1), i ≠ Fin.last m → y (w i) = b (w i))) ↔
      (∀ j : Fin n, j ≠ k → y j = b j) := by
    constructor
    · rintro ⟨hoff, hon⟩ j hjk
      by_cases hex : ∃ i, w i = j
      · rcases hex with ⟨i, rfl⟩
        have hine : i ≠ Fin.last m := fun hi ↦ hjk (by rw [hi, hlast])
        exact hon i hine
      · exact hoff j hex
    · intro hall
      refine ⟨fun j hnot ↦ hall j (fun hjk ↦ hnot ⟨Fin.last m, hlast.trans hjk.symm⟩), ?_⟩
      intro i hine
      have hne : w i ≠ k := fun h ↦ hine (w.injective (h.trans hlast.symm))
      exact hall (w i) hne
  have hmatch :
      (prefixBits (b ∘ w) m (Nat.le_succ m) = ctrlBits) ↔
        prefixBits b k.1 k.2.le ∈ consistentBitstrings x := by
    rw [mem_consistentBitstrings]
    constructor
    · intro heq t ht
      have htmem : t ∈ ctrls := by
        simp [ctrls, ControlPattern.activeControls, List.mem_filter, List.mem_finRange, ht]
      obtain ⟨i, hi⟩ := List.mem_iff_get.mp htmem
      have hfi := congrFun heq i
      rw [prefixBits_apply, Function.comp_apply, hwire_lt i] at hfi
      rw [prefixBits_apply, ← hi]
      exact hfi
    · intro hcons
      funext i
      have htmem : ctrls.get i ∈ ctrls := List.get_mem _ _
      have ht : x (ctrls.get i) ≠ .empty := by
        have hmem := (List.mem_filter.mp htmem).2
        simpa using hmem
      have hct := hcons (ctrls.get i) ht
      rw [prefixBits_apply] at hct
      rw [prefixBits_apply, Function.comp_apply, hwire_lt i]
      exact hct
  change (if ∀ j : Fin n, (¬∃ i, w i = j) → y j = b j then
      ((multiCtrlRyGate m ctrlBits θ : Matrix (Fin (m + 1) → Bool) (Fin (m + 1) → Bool) ℂ))
        (y ∘ w) (b ∘ w) else 0) = _
  by_cases hoff : ∀ j : Fin n, (¬∃ i, w i = j) → y j = b j
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hoff)]
    change (layerUnitary (Fin.last m) (fun s ↦ if s = ctrlBits then θ else 0) :
      Matrix _ _ ℂ) (y ∘ w) (b ∘ w) = _
    rw [layerUnitary_apply]
    simp only [Function.comp_apply]
    by_cases hon : ∀ i : Fin (m + 1), i ≠ Fin.last m → y (w i) = b (w i)
    · have hall : ∀ j : Fin n, j ≠ k → y j = b j := hcond.mp ⟨hoff, hon⟩
      rw [ite_eq_left_of_eq_true _ _ (eq_true hon),
        ite_eq_left_of_eq_true _ _ (eq_true hall), hlast]
      exact congrArg (fun a ↦ ryMatrix a (y k) (b k)) (if_congr hmatch rfl rfl)
    · have nhall : ¬(∀ j : Fin n, j ≠ k → y j = b j) := fun hall ↦ hon (hcond.mpr hall).2
      rw [ite_eq_right_of_eq_false _ _ (eq_false hon),
        ite_eq_right_of_eq_false _ _ (eq_false nhall)]
  · have nhall : ¬(∀ j : Fin n, j ≠ k → y j = b j) := fun hall ↦ hoff (hcond.mpr hall).1
    rw [ite_eq_right_of_eq_false _ _ (eq_false hoff), ite_eq_right_of_eq_false _ _ (eq_false nhall)]

/-- A layer circuit built from a list of pattern-controlled `R_y` gates at layer `k`. -/
noncomputable def layerCircuit {n : ℕ} (k : Fin n) (gs : List (ControlPattern k.1 × ℝ)) :
    Cslib.Quantum.Circuit n :=
  gs.map fun g ↦ ctrlRyPlacedGate k g.1 g.2

/-- Total effective rotation angle accumulated on prefix `s` by a list of gates at layer `k`. -/
def layerEffectiveAngle {k : ℕ} (gs : List (ControlPattern k × ℝ)) (s : Fin k → Bool) : ℝ :=
  (gs.map fun g ↦ if s ∈ consistentBitstrings g.1 then g.2 else 0).sum

@[simp]
theorem layerEffectiveAngle_nil {k : ℕ} (s : Fin k → Bool) :
    layerEffectiveAngle ([] : List (ControlPattern k × ℝ)) s = 0 := by
  rfl

@[simp]
theorem layerEffectiveAngle_cons {k : ℕ} (x : ControlPattern k) (θ : ℝ)
    (gs : List (ControlPattern k × ℝ)) (s : Fin k → Bool) :
    layerEffectiveAngle ((x, θ) :: gs) s =
      (if s ∈ consistentBitstrings x then θ else 0) + layerEffectiveAngle gs s := by
  rfl

/-- The unitary of a list of pattern-controlled `R_y` gates at layer `k` equals `layerUnitary k`
at their accumulated effective angle function. -/
theorem layerCircuit_matrix {n : ℕ} (k : Fin n) (gs : List (ControlPattern k.1 × ℝ)) :
    Cslib.Quantum.Circuit.matrix (layerCircuit k gs) = layerUnitary k (layerEffectiveAngle gs) := by
  induction gs with
  | nil =>
    have h0 : layerEffectiveAngle ([] : List (ControlPattern k.1 × ℝ)) = fun _ ↦ 0 := by
      funext s; simp [layerEffectiveAngle]
    rw [h0, layerUnitary_zero]
    rfl
  | cons g gs ih =>
    change Cslib.Quantum.Circuit.matrix (ctrlRyPlacedGate k g.1 g.2 :: layerCircuit k gs) = _
    rw [Cslib.Quantum.Circuit.matrix_cons, ih, ctrlRyPlacedGate_matrix, layerUnitary_mul]
    congr 1
    funext s
    simp only [layerEffectiveAngle, List.map_cons, List.sum_cons, add_comm]

/-- A full `n`-qubit angle table specifying the rotation angle `Θ_k(s)` for every layer
`k ∈ {0, …, n - 1}` and control prefix `s ∈ {0, 1}^k`. -/
abbrev AngleTable (n : ℕ) := ∀ k : Fin n, (Fin k → Bool) → ℝ

/-- Canonical gate list for layer `k` from a pointwise angle assignment `θ`. -/
noncomputable def canonicalLayerGates {n : ℕ} (k : Fin n) (θ : (Fin k → Bool) → ℝ) :
    List (ControlPattern k.1 × ℝ) :=
  (Finset.univ : Finset (Fin k → Bool)).toList.map fun s ↦ (ControlPattern.ofBits s, θ s)

theorem layerEffectiveAngle_canonical {n : ℕ} (k : Fin n) (θ : (Fin k → Bool) → ℝ) :
    layerEffectiveAngle (canonicalLayerGates k θ) = θ := by
  funext s
  unfold layerEffectiveAngle canonicalLayerGates
  rw [List.map_map]
  have hfn :
      ((fun g : ControlPattern k.1 × ℝ ↦ if s ∈ consistentBitstrings g.1 then g.2 else 0) ∘
        fun x ↦ (ControlPattern.ofBits x, θ x)) =
      fun x ↦ if s = x then θ x else 0 := by
    funext x
    simp only [Function.comp_apply, consistentBitstrings_ofBits, Finset.mem_singleton]
  rw [hfn]
  have hsum :
      ((Finset.univ : Finset (Fin k → Bool)).toList.map (fun x ↦ if s = x then θ x else 0)).sum =
        ∑ x : Fin k → Bool, if s = x then θ x else 0 := by
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
    rfl
  rw [hsum, Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ↓reduceIte]

/-- The full layered Grover--Rudolph circuit on `n` qubits realized from a per-layer gate list. -/
noncomputable def layeredCircuit {n : ℕ} (layers : ∀ k : Fin n, List (ControlPattern k.1 × ℝ)) :
    Cslib.Quantum.Circuit n :=
  (List.finRange n).flatMap fun k ↦ layerCircuit k (layers k)

/-- The canonical Grover--Rudolph `Cslib.Quantum.Circuit n` determined by an angle table `Θ`. -/
noncomputable def groverRudolphCircuit {n : ℕ} (Θ : AngleTable n) : Cslib.Quantum.Circuit n :=
  layeredCircuit fun k ↦ canonicalLayerGates k (Θ k)

/-- The prefix circuit consisting of the first `k` layers (`0, …, k - 1`) of an angle table `Θ`. -/
noncomputable def prefixCircuit {n : ℕ} (Θ : AngleTable n) (k : ℕ) (hk : k ≤ n) :
    Cslib.Quantum.Circuit n :=
  (List.finRange k).flatMap fun i ↦
    let ki : Fin n := ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩
    layerCircuit ki (canonicalLayerGates ki (Θ ki))

/-- Any per-layer gate list whose effective angle equals `Θ` at every layer defines the exact same
circuit unitary as `groverRudolphCircuit Θ`. -/
theorem layeredCircuit_matrix_eq_groverRudolph {n : ℕ}
    (layers : ∀ k : Fin n, List (ControlPattern k.1 × ℝ)) (Θ : AngleTable n)
    (heq : ∀ k : Fin n, layerEffectiveAngle (layers k) = Θ k) :
    Cslib.Quantum.Circuit.matrix (layeredCircuit layers) =
      Cslib.Quantum.Circuit.matrix (groverRudolphCircuit Θ) := by
  have hflat : ∀ (ks : List (Fin n)),
      Cslib.Quantum.Circuit.matrix (ks.flatMap fun k ↦ layerCircuit k (layers k)) =
      Cslib.Quantum.Circuit.matrix
        (ks.flatMap fun k ↦ layerCircuit k (canonicalLayerGates k (Θ k))) := by
    intro ks
    induction ks with
    | nil => rfl
    | cons k ks ih =>
      simp only [List.flatMap_cons, Cslib.Quantum.Circuit.matrix_append, ih,
        layerCircuit_matrix, heq k, layerEffectiveAngle_canonical]
  exact hflat (List.finRange n)

/-- Any two per-layer gate lists with identical effective angles at every layer produce the same
circuit unitary. -/
theorem layeredCircuit_matrix_eq_of_effective_eq {n : ℕ}
    (layers₁ layers₂ : ∀ k : Fin n, List (ControlPattern k.1 × ℝ))
    (heq : ∀ k : Fin n, layerEffectiveAngle (layers₁ k) = layerEffectiveAngle (layers₂ k)) :
    Cslib.Quantum.Circuit.matrix (layeredCircuit layers₁) =
      Cslib.Quantum.Circuit.matrix (layeredCircuit layers₂) := by
  rw [layeredCircuit_matrix_eq_groverRudolph layers₁ (fun k ↦ layerEffectiveAngle (layers₂ k)) heq,
    layeredCircuit_matrix_eq_groverRudolph layers₂ (fun k ↦ layerEffectiveAngle (layers₂ k))
      (fun _ ↦ rfl)]

theorem prefixCircuit_zero {n : ℕ} (Θ : AngleTable n) :
    prefixCircuit Θ 0 (Nat.zero_le n) = [] := by
  rfl

theorem prefixCircuit_full {n : ℕ} (Θ : AngleTable n) :
    prefixCircuit Θ n le_rfl = groverRudolphCircuit Θ := by
  rfl

theorem prefixCircuit_succ {n k : ℕ} (Θ : AngleTable n) (hk : k + 1 ≤ n) :
    prefixCircuit Θ (k + 1) hk =
      prefixCircuit Θ k (Nat.le_of_succ_le hk) ++
        layerCircuit ⟨k, hk⟩ (canonicalLayerGates ⟨k, hk⟩ (Θ ⟨k, hk⟩)) := by
  unfold prefixCircuit
  rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_singleton, List.flatMap_map]
  rfl

/-! ### Path-product amplitudes, branch factors, and prepared states -/

/-- The amplitude factor `g(θ, 0) = cos(θ/2)`, `g(θ, 1) = sin(θ/2)` (`main.tex:722-724`). -/
noncomputable def branchFactor (θ : ℝ) (b : Bool) : ℝ :=
  if b then Real.sin (θ / 2) else Real.cos (θ / 2)

/-- The branching probability factor `f(θ, 0) = cos²(θ/2)`, `f(θ, 1) = sin²(θ/2)`
(`main.tex:243-245`). -/
noncomputable def branchProb (θ : ℝ) (b : Bool) : ℝ :=
  (branchFactor θ b) ^ 2

@[simp]
theorem branchFactor_false (θ : ℝ) : branchFactor θ false = Real.cos (θ / 2) := by rfl

@[simp]
theorem branchFactor_true (θ : ℝ) : branchFactor θ true = Real.sin (θ / 2) := by rfl

@[simp]
theorem branchProb_false (θ : ℝ) : branchProb θ false = Real.cos (θ / 2) ^ 2 := by rfl

@[simp]
theorem branchProb_true (θ : ℝ) : branchProb θ true = Real.sin (θ / 2) ^ 2 := by rfl

theorem branchFactor_nonneg {θ : ℝ} (h0 : 0 ≤ θ) (hpi : θ ≤ π) (b : Bool) :
    0 ≤ branchFactor θ b := by
  cases b
  · exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
  · exact Real.sin_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩

theorem branchProb_false_add_true (θ : ℝ) : branchProb θ false + branchProb θ true = 1 := by
  simp [branchProb, Real.cos_sq_add_sin_sq]

/-- Amplitude of prefix `s ∈ {0, 1}^k` after applying the first `k` layers of `Θ` to `|0^n⟩`:
`∏_{l=0}^{k-1} g(Θ_l(s_{<l}), s_l)`. -/
noncomputable def preparedAmp {n : ℕ} (Θ : AngleTable n) (k : ℕ) (hk : k ≤ n)
    (s : Fin k → Bool) : ℝ :=
  ∏ l : Fin k, branchFactor (Θ ⟨l.1, Nat.lt_of_lt_of_le l.2 hk⟩ (prefixBits s l.1 l.2.le)) (s l)

/-- Explicit product formula for `preparedAmp`. -/
theorem preparedAmp_eq_prod {n : ℕ} (Θ : AngleTable n) (k : ℕ) (hk : k ≤ n)
    (s : Fin k → Bool) :
    preparedAmp Θ k hk s =
      ∏ l : Fin k,
        branchFactor (Θ ⟨l.1, Nat.lt_of_lt_of_le l.2 hk⟩ (prefixBits s l.1 l.2.le)) (s l) := by
  rfl

/-- If two angle tables agree on all layers `< k`, they give identical amplitudes at depth `k`. -/
theorem preparedAmp_eq_of_agree_lt {n : ℕ} {Θ₁ Θ₂ : AngleTable n} {k : ℕ} (hk : k ≤ n)
    (hagree : ∀ j : Fin n, j.1 < k → Θ₁ j = Θ₂ j) (s : Fin k → Bool) :
    preparedAmp Θ₁ k hk s = preparedAmp Θ₂ k hk s := by
  unfold preparedAmp
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  rw [hagree ⟨l.1, Nat.lt_of_lt_of_le l.2 hk⟩ l.2]

theorem preparedAmp_zero {n : ℕ} (Θ : AngleTable n) (s : Fin 0 → Bool) :
    preparedAmp Θ 0 (Nat.zero_le n) s = 1 := by
  simp [preparedAmp]

theorem preparedAmp_snoc {n k : ℕ} (Θ : AngleTable n) (hk : k + 1 ≤ n)
    (s : Fin k → Bool) (a : Bool) :
    preparedAmp Θ (k + 1) hk (Fin.snoc s a) =
      preparedAmp Θ k (Nat.le_of_succ_le hk) s * branchFactor (Θ ⟨k, hk⟩ s) a := by
  unfold preparedAmp
  rw [Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl fun l _ ↦ ?_
    have hp : prefixBits (Fin.snoc s a) l.1 (Nat.le_of_lt (Fin.castSucc l).2) =
        prefixBits s l.1 l.2.le := by
      funext i
      rw [prefixBits_apply, prefixBits_apply]
      simp [Fin.snoc, Nat.lt_trans i.2 l.2]
    simp [hp]
  · simp [prefixBits_snoc]

theorem preparedAmp_nonneg {n k : ℕ} {Θ : AngleTable n} (hk : k ≤ n)
    (hΘ : ∀ (j : Fin n) (s : Fin j → Bool), Θ j s ∈ Set.Icc 0 π) (s : Fin k → Bool) :
    0 ≤ preparedAmp Θ k hk s := by
  unfold preparedAmp
  exact Finset.prod_nonneg fun l _ ↦
    branchFactor_nonneg (hΘ _ _).1 (hΘ _ _).2 (s l)

theorem sum_preparedAmp_sq {n : ℕ} (Θ : AngleTable n) (k : ℕ) (hk : k ≤ n) :
    ∑ s : Fin k → Bool, preparedAmp Θ k hk s ^ 2 = 1 := by
  induction k with
  | zero =>
    have : Unique (Fin 0 → Bool) :=
      { default := Fin.elim0
        uniq := fun s ↦ funext fun i ↦ Fin.elim0 i }
    rw [Fintype.sum_unique, preparedAmp_zero, one_pow]
  | succ k ih =>
    let e : (Fin (k + 1) → Bool) ≃ (Fin k → Bool) × Bool :=
      { toFun := fun s ↦ (prefixBits s k (Nat.le_succ k), s (Fin.last k))
        invFun := fun p ↦ Fin.snoc p.1 p.2
        left_inv := snoc_prefixBits
        right_inv := fun p ↦ Prod.ext (prefixBits_snoc p.1 p.2) (by simp) }
    rw [Fintype.sum_equiv e _ (fun p ↦ preparedAmp Θ (k + 1) hk (Fin.snoc p.1 p.2) ^ 2)
      (fun s ↦ by simp [e, snoc_prefixBits])]
    rw [Fintype.sum_prod_type]
    have hstep : ∀ s : Fin k → Bool,
        ∑ a : Bool, preparedAmp Θ (k + 1) hk (Fin.snoc s a) ^ 2 =
          preparedAmp Θ k (Nat.le_of_succ_le hk) s ^ 2 := by
      intro s
      rw [Fintype.sum_bool, add_comm]
      simp only [preparedAmp_snoc, mul_pow, ← mul_add, branchFactor_false, branchFactor_true,
        Real.cos_sq_add_sin_sq, mul_one]
    simp_rw [hstep]
    exact ih (Nat.le_of_succ_le hk)

/-- The `k`-qubit state `|φ^{(k)}⟩` entering layer `k` of the circuit `Θ`. -/
noncomputable def layerState {n : ℕ} (Θ : AngleTable n) (k : ℕ) (hk : k ≤ n) :
    Cslib.Quantum.Qubits k :=
  realState (preparedAmp Θ k hk)

theorem layerState_apply {n : ℕ} (Θ : AngleTable n) (k : ℕ) (hk : k ≤ n) (s : Fin k → Bool) :
    (layerState Θ k hk).ofLp s = (preparedAmp Θ k hk s : ℂ) := by
  rw [layerState, realState_apply]

theorem norm_layerState {n : ℕ} (Θ : AngleTable n) (k : ℕ) (hk : k ≤ n) :
    ‖layerState Θ k hk‖ = 1 :=
  norm_realState_eq_one (sum_preparedAmp_sq Θ k hk)

/-- Action of a single `layerUnitary k θ` on a state supported on qubits `< k` (with qubits
`≥ k` in `|0⟩`). -/
theorem eval_layerUnitary_padded {n k : ℕ} (hk : k + 1 ≤ n)
    (α : (Fin k → Bool) → ℝ) (θ : (Fin k → Bool) → ℝ) :
    Cslib.Quantum.unitaryEquiv (layerUnitary ⟨k, hk⟩ θ)
      (realState fun b : Fin n → Bool ↦
        if ∀ j : Fin n, k ≤ j.1 → b j = false then α (prefixBits b k (Nat.le_of_succ_le hk))
        else 0) =
    realState fun b : Fin n → Bool ↦
      if ∀ j : Fin n, k + 1 ≤ j.1 → b j = false then
        α (prefixBits b k (Nat.le_of_succ_le hk)) *
          branchFactor (θ (prefixBits b k (Nat.le_of_succ_le hk))) (b ⟨k, hk⟩)
      else 0 := by
  ext y
  rw [Cslib.Quantum.unitaryEquiv_apply, Matrix.mulVec, dotProduct]
  simp only [realState_apply, layerUnitary_apply]
  let kFin : Fin n := ⟨k, hk⟩
  let b0 : Fin n → Bool := Function.update y kFin false
  have hterm : ∀ z : Fin n → Bool,
      (if ∀ j : Fin n, j ≠ kFin → y j = z j then
          ryMatrix (θ (prefixBits z k (Nat.le_of_succ_le hk))) (y kFin) (z kFin) else 0) *
        (if ∀ j : Fin n, k ≤ j.1 → z j = false then
          (α (prefixBits z k (Nat.le_of_succ_le hk)) : ℂ) else 0) =
      if z = b0 then
        if ∀ j : Fin n, k + 1 ≤ j.1 → y j = false then
          (α (prefixBits y k (Nat.le_of_succ_le hk)) : ℂ) *
            (branchFactor (θ (prefixBits y k (Nat.le_of_succ_le hk))) (y kFin) : ℂ)
        else 0
      else 0 := by
    intro z
    by_cases hzb0 : z = b0
    · subst hzb0
      have hyb0 : ∀ j : Fin n, j ≠ kFin → y j = b0 j := fun j hj ↦ by
        simp only [b0, Function.update_of_ne hj]
      have hpb0 : prefixBits b0 k (Nat.le_of_succ_le hk) =
          prefixBits y k (Nat.le_of_succ_le hk) :=
        prefixBits_update_of_eq y kFin false
      have hb0k : b0 kFin = false := by simp only [b0, Function.update_self]
      have hzero_iff : (∀ j : Fin n, k ≤ j.1 → b0 j = false) ↔
          (∀ j : Fin n, k + 1 ≤ j.1 → y j = false) := by
        constructor
        · intro h j hj
          have hne : j ≠ kFin := by
            intro heq
            have hv : j.1 = k := congrArg Fin.val heq
            omega
          have := h j (by omega)
          simpa only [b0, Function.update_of_ne hne] using this
        · intro h j hj
          by_cases hjk : j = kFin
          · subst hjk; exact hb0k
          · have hgt : k + 1 ≤ j.1 := by
              have : j.1 ≠ k := fun heq ↦ hjk (Fin.ext heq)
              omega
            simpa only [b0, Function.update_of_ne hjk] using h j hgt
      rw [ite_eq_left_of_eq_true _ _ (eq_true hyb0), ite_eq_left_of_eq_true _ _ (eq_true rfl),
        hpb0, hb0k, if_congr hzero_iff rfl rfl]
      by_cases htail : ∀ j : Fin n, k + 1 ≤ j.1 → y j = false
      · rw [ite_eq_left_of_eq_true _ _ (eq_true htail), ite_eq_left_of_eq_true _ _ (eq_true htail)]
        cases y kFin
        · simp only [ryMatrix_false_false, branchFactor_false, mul_comm]
        · simp only [ryMatrix_true_false, branchFactor_true, mul_comm]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false htail),
          ite_eq_right_of_eq_false _ _ (eq_false htail), mul_zero]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hzb0)]
      by_cases hyz : ∀ j : Fin n, j ≠ kFin → y j = z j
      · have hnot0 : ¬(∀ j : Fin n, k ≤ j.1 → z j = false) := by
          intro hzero
          apply hzb0
          funext j
          by_cases hjk : j = kFin
          · subst hjk
            simp only [b0, Function.update_self]
            exact hzero kFin le_rfl
          · simp only [b0, Function.update_of_ne hjk]
            exact (hyz j hjk).symm
        rw [ite_eq_right_of_eq_false _ _ (eq_false hnot0), mul_zero]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hyz), zero_mul]
  have hcast : ∀ z : Fin n → Bool,
      ((if ∀ j : Fin n, k ≤ j.1 → z j = false then α (prefixBits z k (Nat.le_of_succ_le hk))
        else 0 : ℝ) : ℂ) =
      if ∀ j : Fin n, k ≤ j.1 → z j = false then (α (prefixBits z k (Nat.le_of_succ_le hk)) : ℂ)
      else 0 := fun z ↦ by
    by_cases h : ∀ j : Fin n, k ≤ j.1 → z j = false
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true h)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false h),
        Complex.ofReal_zero]
  rw [Finset.sum_congr rfl fun z _ ↦ by rw [hcast z, hterm z]]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  by_cases htail : ∀ j : Fin n, k + 1 ≤ j.1 → y j = false
  · rw [ite_eq_left_of_eq_true _ _ (eq_true htail),
      ite_eq_left_of_eq_true _ _ (eq_true htail), Complex.ofReal_mul]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false htail),
      ite_eq_right_of_eq_false _ _ (eq_false htail), Complex.ofReal_zero]

/-- After running the first `k` layers of `Θ` on `|0^n⟩`, the `n`-qubit state holds
`preparedAmp Θ k hk` on the first `k` qubits and `|0⟩` on the remaining `n - k` qubits. -/
theorem prefixCircuit_run_zero {n : ℕ} (Θ : AngleTable n) (k : ℕ) (hk : k ≤ n) :
    (prefixCircuit Θ k hk).run (fun _ ↦ false) =
      realState fun b : Fin n → Bool ↦
        if ∀ j : Fin n, k ≤ j.1 → b j = false then preparedAmp Θ k hk (prefixBits b k hk)
        else 0 := by
  induction k with
  | zero =>
    rw [Cslib.Quantum.Circuit.run, prefixCircuit_zero, Cslib.Quantum.Circuit.eval_nil]
    ext b
    simp only [Cslib.Quantum.ket_apply, realState_apply, preparedAmp_zero]
    have hiff : (b = fun _ ↦ false) ↔ (∀ j : Fin n, 0 ≤ j.1 → b j = false) :=
      ⟨fun h j _ ↦ by rw [h], fun h ↦ funext fun j ↦ h j (Nat.zero_le _)⟩
    rw [if_congr hiff rfl rfl]
    split_ifs <;> simp
  | succ k ih =>
    rw [Cslib.Quantum.Circuit.run, prefixCircuit_succ, Cslib.Quantum.Circuit.eval_append]
    change (layerCircuit ⟨k, hk⟩ (canonicalLayerGates ⟨k, hk⟩ (Θ ⟨k, hk⟩))).eval
      ((prefixCircuit Θ k (Nat.le_of_succ_le hk)).run (fun _ ↦ false)) = _
    rw [ih (Nat.le_of_succ_le hk), Cslib.Quantum.Circuit.eval, layerCircuit_matrix,
      layerEffectiveAngle_canonical, eval_layerUnitary_padded hk]
    congr 1
    funext b
    split_ifs with htail
    · have hsnoc : prefixBits b (k + 1) hk =
          Fin.snoc (prefixBits b k (Nat.le_of_succ_le hk)) (b ⟨k, hk⟩) := by
        funext i
        by_cases hi : i.1 < k
        · rw [prefixBits_apply]
          simp only [Fin.snoc, hi, ↓reduceDIte, cast_eq]
          rw [prefixBits_apply]
          rfl
        · have hik : i = Fin.last k := by
            apply Fin.ext
            rw [Fin.val_last]
            omega
          subst hik
          rw [prefixBits_apply]
          simp only [Fin.snoc_last]
          rfl
      rw [hsnoc, preparedAmp_snoc]
    · rfl

/-- Running the full Grover--Rudolph circuit `groverRudolphCircuit Θ` on `|0^n⟩` prepares
`realState (preparedAmp Θ n le_rfl)`. -/
theorem groverRudolphCircuit_run_zero {n : ℕ} (Θ : AngleTable n) :
    (groverRudolphCircuit Θ).run (fun _ ↦ false) = realState (preparedAmp Θ n le_rfl) := by
  rw [← prefixCircuit_full, prefixCircuit_run_zero]
  congr 1
  funext b
  simp

/-! ### Coarse-grained states, preparation tree, and baseline Grover--Rudolph angles -/

/-- Coarse-grained amplitude `ψ^{(k)}_s = √(∑_{t ∈ {0,1}^{n-k}} ψ_{s t}^2)` at depth `k ≤ n`
(`eq:coarse_grained_state`, `main.tex:181-184`). -/
noncomputable def coarseAmp {n : ℕ} (ψ : (Fin n → Bool) → ℝ) (k : ℕ) (hk : k ≤ n)
    (s : Fin k → Bool) : ℝ :=
  Real.sqrt (∑ t : Fin (n - k) → Bool, ψ (extendBits hk s t) ^ 2)

/-- Prefix probability `P^{(k)}_s = (ψ^{(k)}_s)^2` (`main.tex:232`). -/
noncomputable def prefixProb {n : ℕ} (ψ : (Fin n → Bool) → ℝ) (k : ℕ) (hk : k ≤ n)
    (s : Fin k → Bool) : ℝ :=
  coarseAmp ψ k hk s ^ 2

/-- Set `S_k ⊆ {0, 1}^k` of prefixes occurring with nonzero coarse-grained amplitude before
layer `k` (`main.tex:248`). -/
noncomputable def supportPrefixes {n : ℕ} (ψ : (Fin n → Bool) → ℝ) (k : ℕ) (hk : k ≤ n) :
    Finset (Fin k → Bool) := by
  classical
  exact Finset.univ.filter (fun s ↦ coarseAmp ψ k hk s ≠ 0)

theorem coarseAmp_nonneg {n : ℕ} (ψ : (Fin n → Bool) → ℝ) (k : ℕ) (hk : k ≤ n)
    (s : Fin k → Bool) : 0 ≤ coarseAmp ψ k hk s :=
  Real.sqrt_nonneg _

theorem prefixProb_nonneg {n : ℕ} (ψ : (Fin n → Bool) → ℝ) (k : ℕ) (hk : k ≤ n)
    (s : Fin k → Bool) : 0 ≤ prefixProb ψ k hk s :=
  sq_nonneg _

theorem prefixProb_eq_sq_coarseAmp {n : ℕ} (ψ : (Fin n → Bool) → ℝ) (k : ℕ) (hk : k ≤ n)
    (s : Fin k → Bool) : prefixProb ψ k hk s = coarseAmp ψ k hk s ^ 2 := by
  rfl

theorem coarseAmp_eq_sqrt_sum_sq {n : ℕ} (ψ : (Fin n → Bool) → ℝ) (k : ℕ) (hk : k ≤ n)
    (s : Fin k → Bool) :
    coarseAmp ψ k hk s = Real.sqrt (∑ t : Fin (n - k) → Bool, ψ (extendBits hk s t) ^ 2) := by
  rfl

theorem prefixProb_eq_sum_sq {n : ℕ} (ψ : (Fin n → Bool) → ℝ) (k : ℕ) (hk : k ≤ n)
    (s : Fin k → Bool) :
    prefixProb ψ k hk s = ∑ t : Fin (n - k) → Bool, ψ (extendBits hk s t) ^ 2 := by
  unfold prefixProb coarseAmp
  exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem coarseAmp_full {n : ℕ} {ψ : (Fin n → Bool) → ℝ} (hψ : ∀ b, 0 ≤ ψ b) (b : Fin n → Bool) :
    coarseAmp ψ n le_rfl b = ψ b := by
  unfold coarseAmp
  rw [sum_extendBits_refl b (fun x ↦ ψ x ^ 2), Real.sqrt_sq (hψ b)]

theorem coarseAmp_zero {n : ℕ} {ψ : (Fin n → Bool) → ℝ} (hnorm : ∑ b, ψ b ^ 2 = 1)
    (s : Fin 0 → Bool) : coarseAmp ψ 0 (Nat.zero_le n) s = 1 := by
  unfold coarseAmp
  rw [sum_extendBits_zero s (fun x ↦ ψ x ^ 2), hnorm, Real.sqrt_one]

/-- **Coarse-grained recursion** (`eq:coarse_grained_state`, `main.tex:181-184`):
`ψ^{(k)}_s = √((ψ^{(k+1)}_{s0})^2 + (ψ^{(k+1)}_{s1})^2)`. -/
theorem coarseAmp_rec {n k : ℕ} (ψ : (Fin n → Bool) → ℝ) (hk : k + 1 ≤ n) (s : Fin k → Bool) :
    coarseAmp ψ k (Nat.le_of_succ_le hk) s =
      Real.sqrt (coarseAmp ψ (k + 1) hk (Fin.snoc s false) ^ 2 +
        coarseAmp ψ (k + 1) hk (Fin.snoc s true) ^ 2) := by
  unfold coarseAmp
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  exact congrArg Real.sqrt (sum_suffix_eq_add hk s fun b ↦ ψ b ^ 2)

theorem prefixProb_rec {n k : ℕ} (ψ : (Fin n → Bool) → ℝ) (hk : k + 1 ≤ n) (s : Fin k → Bool) :
    prefixProb ψ k (Nat.le_of_succ_le hk) s =
      prefixProb ψ (k + 1) hk (Fin.snoc s false) + prefixProb ψ (k + 1) hk (Fin.snoc s true) := by
  rw [prefixProb_eq_sum_sq, prefixProb_eq_sum_sq, prefixProb_eq_sum_sq]
  exact sum_suffix_eq_add hk s fun b ↦ ψ b ^ 2

theorem mem_supportPrefixes {n k : ℕ} {ψ : (Fin n → Bool) → ℝ} {hk : k ≤ n} {s : Fin k → Bool} :
    s ∈ supportPrefixes ψ k hk ↔ coarseAmp ψ k hk s ≠ 0 := by
  classical
  simp [supportPrefixes]

/-- **Sparsity bound on coarse-grained states** (`main.tex:216`): if `ψ` has `d` nonzero entries,
then every layer `k ≤ n` has at most `d` nonzero prefixes `|S_k| ≤ d`. -/
theorem card_supportPrefixes_le {n k : ℕ} (ψ : (Fin n → Bool) → ℝ) (hk : k ≤ n) :
    (supportPrefixes ψ k hk).card ≤
      (Finset.univ.filter (fun b : Fin n → Bool ↦ ψ b ≠ 0)).card := by
  classical
  have hsub : supportPrefixes ψ k hk ⊆
      (Finset.univ.filter (fun b : Fin n → Bool ↦ ψ b ≠ 0)).image (fun b ↦ prefixBits b k hk) := by
    intro s hs
    rw [mem_supportPrefixes] at hs
    have hsum_ne : ∑ t : Fin (n - k) → Bool, ψ (extendBits hk s t) ^ 2 ≠ 0 := by
      intro h0
      exact hs (by simp [coarseAmp, h0])
    obtain ⟨t, _, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
    refine Finset.mem_image.mpr ⟨extendBits hk s t, ?_, prefixBits_extendBits hk s t⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro h0
    exact ht (by simp [h0])
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- **Baseline Grover--Rudolph rotation angles** (`eq:angles_phases`, `main.tex:209-211`):
`θ^{(k)}_s = 2 arccos(ψ^{(k+1)}_{s0} / ψ^{(k)}_s)`, with convention `0` when `ψ^{(k)}_s = 0`. -/
noncomputable def baselineAngle {n : ℕ} (ψ : (Fin n → Bool) → ℝ) : AngleTable n :=
  fun k s ↦
    if coarseAmp ψ k.1 k.2.le s = 0 then 0
    else 2 * Real.arccos (coarseAmp ψ (k.1 + 1) k.2 (Fin.snoc s false) / coarseAmp ψ k.1 k.2.le s)

theorem baselineAngle_of_eq_zero {n : ℕ} (ψ : (Fin n → Bool) → ℝ) (k : Fin n) (s : Fin k → Bool)
    (h0 : coarseAmp ψ k.1 k.2.le s = 0) : baselineAngle ψ k s = 0 := by
  simp [baselineAngle, h0]

theorem baselineAngle_of_ne_zero {n : ℕ} (ψ : (Fin n → Bool) → ℝ) (k : Fin n) (s : Fin k → Bool)
    (h0 : coarseAmp ψ k.1 k.2.le s ≠ 0) :
    baselineAngle ψ k s =
      2 * Real.arccos (coarseAmp ψ (k.1 + 1) k.2 (Fin.snoc s false) /
        coarseAmp ψ k.1 k.2.le s) := by
  simp [baselineAngle, h0]

theorem baselineAngle_mem_Icc {n : ℕ} (ψ : (Fin n → Bool) → ℝ) (k : Fin n) (s : Fin k → Bool) :
    baselineAngle ψ k s ∈ Set.Icc 0 π := by
  unfold baselineAngle
  split_ifs with h0
  · exact ⟨le_rfl, Real.pi_pos.le⟩
  · have hpos : 0 < coarseAmp ψ k.1 k.2.le s :=
      lt_of_le_of_ne (coarseAmp_nonneg ψ k.1 k.2.le s) (Ne.symm h0)
    have hnn : 0 ≤ coarseAmp ψ (k.1 + 1) k.2 (Fin.snoc s false) / coarseAmp ψ k.1 k.2.le s :=
      div_nonneg (coarseAmp_nonneg ψ _ _ _) hpos.le
    have hle : coarseAmp ψ (k.1 + 1) k.2 (Fin.snoc s false) / coarseAmp ψ k.1 k.2.le s ≤ 1 := by
      rw [div_le_one hpos]
      have hsq : coarseAmp ψ (k.1 + 1) k.2 (Fin.snoc s false) ^ 2 ≤
          coarseAmp ψ k.1 k.2.le s ^ 2 := by
        have hrec := prefixProb_rec ψ k.2 s
        unfold prefixProb at hrec
        linarith [sq_nonneg (coarseAmp ψ (k.1 + 1) k.2 (Fin.snoc s true))]
      nlinarith [coarseAmp_nonneg ψ (k.1 + 1) k.2 (Fin.snoc s false), hpos]
    have harc_nn : 0 ≤ Real.arccos
        (coarseAmp ψ (k.1 + 1) k.2 (Fin.snoc s false) / coarseAmp ψ k.1 k.2.le s) :=
      Real.arccos_nonneg _
    have harc_le : Real.arccos
        (coarseAmp ψ (k.1 + 1) k.2 (Fin.snoc s false) / coarseAmp ψ k.1 k.2.le s) ≤ π / 2 :=
      Real.arccos_le_pi_div_two.mpr hnn
    constructor <;> linarith

theorem coarseAmp_mul_branchFactor {n k : ℕ} (ψ : (Fin n → Bool) → ℝ) (hk : k + 1 ≤ n)
    (s : Fin k → Bool) (a : Bool) :
    coarseAmp ψ k (Nat.le_of_succ_le hk) s * branchFactor (baselineAngle ψ ⟨k, hk⟩ s) a =
      coarseAmp ψ (k + 1) hk (Fin.snoc s a) := by
  have hrec := prefixProb_rec ψ hk s
  unfold prefixProb at hrec
  by_cases h0 : coarseAmp ψ k (Nat.le_of_succ_le hk) s = 0
  · have hsum0 : coarseAmp ψ (k + 1) hk (Fin.snoc s false) ^ 2 +
        coarseAmp ψ (k + 1) hk (Fin.snoc s true) ^ 2 = 0 := by
      rw [← hrec, h0, zero_pow two_ne_zero]
    have h0f : coarseAmp ψ (k + 1) hk (Fin.snoc s false) = 0 := by
      nlinarith [sq_nonneg (coarseAmp ψ (k + 1) hk (Fin.snoc s false)),
        sq_nonneg (coarseAmp ψ (k + 1) hk (Fin.snoc s true))]
    have h0t : coarseAmp ψ (k + 1) hk (Fin.snoc s true) = 0 := by
      nlinarith [sq_nonneg (coarseAmp ψ (k + 1) hk (Fin.snoc s false)),
        sq_nonneg (coarseAmp ψ (k + 1) hk (Fin.snoc s true))]
    cases a <;> simp [h0, h0f, h0t]
  · have hpos : 0 < coarseAmp ψ k (Nat.le_of_succ_le hk) s :=
      lt_of_le_of_ne (coarseAmp_nonneg ψ _ _ _) (Ne.symm h0)
    have hratio_nn :
        0 ≤ coarseAmp ψ (k + 1) hk (Fin.snoc s false) / coarseAmp ψ k (Nat.le_of_succ_le hk) s :=
      div_nonneg (coarseAmp_nonneg ψ _ _ _) hpos.le
    have hratio_le :
        coarseAmp ψ (k + 1) hk (Fin.snoc s false) / coarseAmp ψ k (Nat.le_of_succ_le hk) s ≤ 1 := by
      rw [div_le_one hpos]
      nlinarith [coarseAmp_nonneg ψ (k + 1) hk (Fin.snoc s false),
        sq_nonneg (coarseAmp ψ (k + 1) hk (Fin.snoc s true))]
    have hhalf : baselineAngle ψ ⟨k, hk⟩ s / 2 =
        Real.arccos (coarseAmp ψ (k + 1) hk (Fin.snoc s false) /
          coarseAmp ψ k (Nat.le_of_succ_le hk) s) := by
      simp [baselineAngle, h0]
    cases a
    · simp only [branchFactor_false, hhalf,
        Real.cos_arccos (by linarith) hratio_le]
      exact mul_div_cancel₀ _ h0
    · simp only [branchFactor_true, hhalf, Real.sin_arccos]
      have hsub : 1 - (coarseAmp ψ (k + 1) hk (Fin.snoc s false) /
          coarseAmp ψ k (Nat.le_of_succ_le hk) s) ^ 2 =
          (coarseAmp ψ (k + 1) hk (Fin.snoc s true) /
            coarseAmp ψ k (Nat.le_of_succ_le hk) s) ^ 2 := by
        field_simp [h0]
        linarith
      rw [hsub, Real.sqrt_sq (div_nonneg (coarseAmp_nonneg ψ _ _ _) hpos.le)]
      exact mul_div_cancel₀ _ h0

/-- The path-product amplitude of the baseline Grover--Rudolph angles equals `coarseAmp` at every
depth `k ≤ n`. -/
theorem preparedAmp_baselineAngle {n : ℕ} {ψ : (Fin n → Bool) → ℝ} (hnorm : ∑ b, ψ b ^ 2 = 1)
    (k : ℕ) (hk : k ≤ n) (s : Fin k → Bool) :
    preparedAmp (baselineAngle ψ) k hk s = coarseAmp ψ k hk s := by
  induction k with
  | zero =>
    rw [preparedAmp_zero, coarseAmp_zero hnorm]
  | succ k ih =>
    rw [← snoc_prefixBits s, preparedAmp_snoc, ih (Nat.le_of_succ_le hk),
      coarseAmp_mul_branchFactor]

/-- **Product formula for prefix probabilities** (`eq:prefix_probability_angles`,
`main.tex:235-246`):
`P^{(k)}_{i_1…i_k} = ∏_{l=1}^k f(θ^{(l-1)}_{i_1…i_{l-1}}, i_l)`. -/
theorem prefixProb_eq_prod {n : ℕ} {ψ : (Fin n → Bool) → ℝ} (hnorm : ∑ b, ψ b ^ 2 = 1)
    (k : ℕ) (hk : k ≤ n) (s : Fin k → Bool) :
    prefixProb ψ k hk s =
      ∏ l : Fin k,
        branchProb (baselineAngle ψ ⟨l.1, Nat.lt_of_lt_of_le l.2 hk⟩ (prefixBits s l.1 l.2.le))
          (s l) := by
  unfold prefixProb
  rw [← preparedAmp_baselineAngle hnorm k hk s, preparedAmp, ← Finset.prod_pow]
  rfl

/-- **Correctness of the Grover--Rudolph algorithm** (`eq:state_to_prepare`, `eq:recursion`,
`main.tex:172-212`): starting from `|0^n⟩`, the Grover--Rudolph circuit prepares `|ψ⟩`. -/
theorem groverRudolph_prepares_state {n : ℕ} {ψ : (Fin n → Bool) → ℝ}
    (hψ : ∀ b, 0 ≤ ψ b) (hnorm : ∑ b, ψ b ^ 2 = 1) :
    (groverRudolphCircuit (baselineAngle ψ)).run (fun _ ↦ false) = realState ψ := by
  rw [groverRudolphCircuit_run_zero]
  congr 1
  funext b
  rw [preparedAmp_baselineAngle hnorm n le_rfl b, coarseAmp_full hψ b]

end Papers.arxiv_2604_24973
