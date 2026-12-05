module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prasad Nimantha Madusanka Ukwatta Hewage,
   Midhun Chakkravarthy, Ruvan Kumara Abeysekara, "Mitigating Barren Plateaus in Variational
   Quantum Circuits through PDE-Constrained Loss Functions", arXiv:2604.09957,
   https://arxiv.org/abs/2604.09957. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_09957.Ansatz
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact Ansatz Evaluation: Dead `R_Z` Parameters and Depth-1 Closed Form

This module derives exact closed-form structural properties of the hardware-efficient and
physics-structured variational quantum circuits defined in `Ansatz.lean` for arXiv:2604.09957:

* Under matrix-multiplication order (`physAnsatzCircuit`, `allToAllAnsatzCircuit`), every
  first-layer `R_Z` gate acts on `|0⟩^{⊗ n}` purely by a global phase, leaving every
  expectation value completely independent of all first-layer `R_Z` angles for every `L ≥ 1`.
* Under circuit order (`physAnsatzCircuitOrder`), every final-layer `R_Z` gate commutes with
  the diagonal Pauli-`Z` observables through the classical CNOT layer, leaving every Pauli-`Z`
  expectation value independent of all final-layer `R_Z` angles for every `L ≥ 1`.
* At depth `L = 1`, under both gate-ordering conventions, the `k`-th single-qubit Pauli-`Z`
  expectation equals the prefix cosine product `∏_{i ≤ k} cos(θ_i)`.

## Main results

* `Papers.arxiv_2604_09957.expectationVal_physAnsatz_indep_first_rz`
* `Papers.arxiv_2604_09957.expectationVal_allToAllAnsatz_indep_first_rz`
* `Papers.arxiv_2604_09957.pauliZExpect_physAnsatzCircuitOrder_indep_last_rz`
* `Papers.arxiv_2604_09957.pauliZExpect_physAnsatz_depthOne`
* `Papers.arxiv_2604_09957.pauliZExpect_physAnsatzCircuitOrder_depthOne`
-/

public section

namespace Papers.arxiv_2604_09957

open Cslib.Quantum Matrix Finset

/-- A single `R_Z` gate acts diagonally on every basis state `|x⟩` with a unit-modulus phase. -/
theorem placeRZ_eval_ket {n : ℕ} (k : Fin n) (θ : ℝ) (x : Fin n → Bool) :
    (placeRZ k θ).eval (ket x) =
      (if x k then Complex.exp (Complex.I * (θ / 2 : ℝ))
       else Complex.exp (-Complex.I * (θ / 2 : ℝ))) • ket x := by
  ext y
  rw [PlacedGate.eval_ket_apply, placeRZ_matrix_apply, WithLp.ofLp_smul, Pi.smul_apply,
    smul_eq_mul, ket_apply, gateRZ_apply]
  by_cases h : y = x
  · subst h
    simp
  · simp only [h, ↓reduceIte, mul_zero]
    by_cases hoff : ∀ j, j ≠ k → y j = x j
    · have hne : y k ≠ x k := fun hk ↦ h (funext fun j ↦ by
        by_cases hj : j = k
        · subst hj; exact hk
        · exact hoff j hj)
      simp only [hne, ↓reduceIte, ite_self]
    · simp only [hoff, ↓reduceIte]

/-- Applying `placeRZ k θ` multiplies amplitude `ψ_y` by a unit-modulus phase, preserving
every basis probability `‖ψ_y‖^2`. -/
theorem norm_placeRZ_eval_apply {n : ℕ} (k : Fin n) (θ : ℝ) (ψ : Qubits n) (y : Fin n → Bool) :
    ‖((placeRZ k θ).eval ψ).ofLp y‖ = ‖ψ.ofLp y‖ := by
  have hlin : (placeRZ k θ).eval ψ =
      ∑ x : Fin n → Bool, ψ.ofLp x • (placeRZ k θ).eval (ket x) := by
    conv_lhs => rw [← sum_smul_ket ψ]
    simp [map_sum, map_smul]
  rw [hlin]
  have hval : ((∑ x : Fin n → Bool, ψ.ofLp x • (placeRZ k θ).eval (ket x)).ofLp y) =
      ψ.ofLp y * (if y k then Complex.exp (Complex.I * (θ / 2 : ℝ))
                  else Complex.exp (-Complex.I * (θ / 2 : ℝ))) := by
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      placeRZ_eval_ket, ket_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]
  rw [hval, norm_mul]
  have h1 : ‖Complex.exp (Complex.I * (θ / 2 : ℝ))‖ = 1 := by
    rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  have h2 : ‖Complex.exp (-Complex.I * (θ / 2 : ℝ))‖ = 1 := by
    have : -Complex.I * ((θ / 2 : ℝ) : ℂ) = (((-(θ / 2) : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  cases y k
  · simp only [Bool.false_eq_true, ↓reduceIte, h2, mul_one]
  · simp only [↓reduceIte, h1, mul_one]

/-- An entire `R_Z` layer preserves every computational-basis amplitude norm `‖ψ_y‖`. -/
theorem norm_rzLayer_eval_apply {n : ℕ} (θ : Fin n → ℝ) (ψ : Qubits n) (y : Fin n → Bool) :
    ‖((rzLayer n θ).eval ψ).ofLp y‖ = ‖ψ.ofLp y‖ := by
  rw [rzLayer_eq_map]
  suffices ∀ (ks : List (Fin n)) (χ : Qubits n),
      ‖(Circuit.eval (n := n) (ks.map fun k ↦ placeRZ k (θ k)) χ).ofLp y‖ = ‖χ.ofLp y‖ from
    this (List.finRange n) ψ
  intro ks
  induction ks with
  | nil => intro χ; simp
  | cons k ks ih =>
    intro χ
    simp only [List.map_cons, Circuit.eval_cons]
    rw [ih, norm_placeRZ_eval_apply]

/-- A layer of `R_Z` gates acts on `|0⟩^{⊗ n}` purely by a global phase of modulus `1`. -/
theorem rzLayer_eval_ket_zero {n : ℕ} (θ : Fin n → ℝ) :
    ∃ c : ℂ, ‖c‖ = 1 ∧
      (rzLayer n θ).eval (ket (fun _ : Fin n ↦ false)) = c • ket (fun _ : Fin n ↦ false) := by
  rw [rzLayer_eq_map]
  suffices ∀ ks : List (Fin n), ∃ c : ℂ, ‖c‖ = 1 ∧
      Circuit.eval (n := n) (ks.map fun k ↦ placeRZ k (θ k)) (ket (fun _ : Fin n ↦ false)) =
        c • ket (fun _ : Fin n ↦ false) from this (List.finRange n)
  intro ks
  induction ks with
  | nil => exact ⟨1, by simp, by simp⟩
  | cons k ks ih =>
    rcases ih with ⟨c, hc, heq⟩
    let ω : ℂ := Complex.exp (-Complex.I * (θ k / 2 : ℝ))
    have hω : ‖ω‖ = 1 := by
      have : -Complex.I * ((θ k / 2 : ℝ) : ℂ) = (((-(θ k / 2) : ℝ) : ℂ) * Complex.I) := by
        push_cast; ring
      simp only [ω, this, Complex.norm_exp_ofReal_mul_I]
    refine ⟨ω * c, by rw [norm_mul, hω, hc, mul_one], ?_⟩
    simp only [List.map_cons, Circuit.eval_cons]
    have hstep : (placeRZ k (θ k)).eval (ket (fun _ : Fin n ↦ false)) =
        ω • ket (fun _ : Fin n ↦ false) := by
      simpa [ω] using placeRZ_eval_ket k (θ k) (fun _ : Fin n ↦ false)
    rw [hstep, map_smul, heq, smul_smul]

/-- **Dead first-layer `R_Z` parameters in matrix-multiplication order**:
for all `n`, all `L ≥ 1`, any observable `O`, and any first-layer `R_Z` angle `rzIdx n L 0 k`,
the expectation value of `physAnsatzCircuit n L φ` is completely independent of that angle. -/
theorem expectationVal_physAnsatz_indep_first_rz {n L : ℕ} (hL : 0 < L)
    (O : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (φ : Fin (2 * n * L) → ℝ) (k : Fin n) (t : ℝ) :
    expectationVal O
        (pqcState (physAnsatzCircuit n L (Function.update φ (rzIdx n L ⟨0, hL⟩ k) t))) =
      expectationVal O (pqcState (physAnsatzCircuit n L φ)) := by
  obtain ⟨tail, hsplit⟩ := physAnsatzCircuit_split_first_rz hL φ k
  have heval : ∀ s : ℝ,
      expectationVal O
          (pqcState (physAnsatzCircuit n L (Function.update φ (rzIdx n L ⟨0, hL⟩ k) s))) =
        expectationVal O (tail.eval (ket (fun _ : Fin n ↦ false))) := fun s ↦ by
    rw [hsplit s, pqcState_eq_eval, Circuit.eval_append]
    obtain ⟨c, hc, hrz⟩ := rzLayer_eval_ket_zero
      (fun m ↦ Function.update φ (rzIdx n L ⟨0, hL⟩ k) s (rzIdx n L ⟨0, hL⟩ m))
    rw [hrz, map_smul, expectationVal_smul, hc, one_pow, one_mul]
  have h0 := heval (φ (rzIdx n L ⟨0, hL⟩ k))
  rw [Function.update_eq_self] at h0
  exact (heval t).trans h0.symm

/-- Specialized first-layer `R_Z` invariance for single-qubit Pauli-`Z` expectations on
`physAnsatzCircuit`. -/
theorem pauliZExpect_physAnsatz_indep_first_rz {n L : ℕ} (hL : 0 < L)
    (φ : Fin (2 * n * L) → ℝ) (j k : Fin n) (t : ℝ) :
    pauliZExpect k
        (pqcState (physAnsatzCircuit n L (Function.update φ (rzIdx n L ⟨0, hL⟩ j) t))) =
      pauliZExpect k (pqcState (physAnsatzCircuit n L φ)) := by
  obtain ⟨tail, hsplit⟩ := physAnsatzCircuit_split_first_rz hL φ j
  have heval : ∀ s : ℝ,
      pauliZExpect k
          (pqcState (physAnsatzCircuit n L (Function.update φ (rzIdx n L ⟨0, hL⟩ j) s))) =
        pauliZExpect k (tail.eval (ket (fun _ : Fin n ↦ false))) := fun s ↦ by
    rw [hsplit s, pqcState_eq_eval, Circuit.eval_append]
    obtain ⟨c, hc, hrz⟩ := rzLayer_eval_ket_zero
      (fun m ↦ Function.update φ (rzIdx n L ⟨0, hL⟩ j) s (rzIdx n L ⟨0, hL⟩ m))
    rw [hrz, map_smul, pauliZExpect_smul, hc, one_pow, one_mul]
  have h0 := heval (φ (rzIdx n L ⟨0, hL⟩ j))
  rw [Function.update_eq_self] at h0
  exact (heval t).trans h0.symm

/-- Exact invariance of `allToAllAnsatzCircuit` under first-layer `R_Z` angles as well. -/
theorem expectationVal_allToAllAnsatz_indep_first_rz {n L : ℕ} (hL : 0 < L)
    (O : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (φ : Fin (2 * n * L) → ℝ) (k : Fin n) (t : ℝ) :
    expectationVal O
        (pqcState (allToAllAnsatzCircuit n L (Function.update φ (rzIdx n L ⟨0, hL⟩ k) t))) =
      expectationVal O (pqcState (allToAllAnsatzCircuit n L φ)) := by
  obtain ⟨tail, hsplit⟩ := allToAllAnsatzCircuit_split_first_rz hL φ k
  have heval : ∀ s : ℝ,
      expectationVal O
          (pqcState (allToAllAnsatzCircuit n L (Function.update φ (rzIdx n L ⟨0, hL⟩ k) s))) =
        expectationVal O (tail.eval (ket (fun _ : Fin n ↦ false))) := fun s ↦ by
    rw [hsplit s, pqcState_eq_eval, Circuit.eval_append]
    obtain ⟨c, hc, hrz⟩ := rzLayer_eval_ket_zero
      (fun m ↦ Function.update φ (rzIdx n L ⟨0, hL⟩ k) s (rzIdx n L ⟨0, hL⟩ m))
    rw [hrz, map_smul, expectationVal_smul, hc, one_pow, one_mul]
  have h0 := heval (φ (rzIdx n L ⟨0, hL⟩ k))
  rw [Function.update_eq_self] at h0
  exact (heval t).trans h0.symm

/-- Specialized first-layer `R_Z` invariance for single-qubit Pauli-`Z` expectations on
`allToAllAnsatzCircuit`. -/
theorem pauliZExpect_allToAllAnsatz_indep_first_rz {n L : ℕ} (hL : 0 < L)
    (φ : Fin (2 * n * L) → ℝ) (j k : Fin n) (t : ℝ) :
    pauliZExpect k
        (pqcState (allToAllAnsatzCircuit n L (Function.update φ (rzIdx n L ⟨0, hL⟩ j) t))) =
      pauliZExpect k (pqcState (allToAllAnsatzCircuit n L φ)) := by
  obtain ⟨tail, hsplit⟩ := allToAllAnsatzCircuit_split_first_rz hL φ j
  have heval : ∀ s : ℝ,
      pauliZExpect k
          (pqcState (allToAllAnsatzCircuit n L (Function.update φ (rzIdx n L ⟨0, hL⟩ j) s))) =
        pauliZExpect k (tail.eval (ket (fun _ : Fin n ↦ false))) := fun s ↦ by
    rw [hsplit s, pqcState_eq_eval, Circuit.eval_append]
    obtain ⟨c, hc, hrz⟩ := rzLayer_eval_ket_zero
      (fun m ↦ Function.update φ (rzIdx n L ⟨0, hL⟩ j) s (rzIdx n L ⟨0, hL⟩ m))
    rw [hrz, map_smul, pauliZExpect_smul, hc, one_pow, one_mul]
  have h0 := heval (φ (rzIdx n L ⟨0, hL⟩ j))
  rw [Function.update_eq_self] at h0
  exact (heval t).trans h0.symm

private lemma pauliZExpect_cnot_list_rzLayer {n : ℕ} (W : Circuit n)
    (hW : ∀ g ∈ W, ∃ (c t : Fin n) (h : c ≠ t), g = placeCNOT h)
    (θ : Fin n → ℝ) (ψ : Qubits n) (k : Fin n) :
    pauliZExpect k (W.eval ((rzLayer n θ).eval ψ)) = pauliZExpect k (W.eval ψ) := by
  suffices ∀ (W : Circuit n),
      (∀ g ∈ W, ∃ (c t : Fin n) (h : c ≠ t), g = placeCNOT h) →
      ∀ (χ₁ χ₂ : Qubits n), (∀ y, ‖χ₁.ofLp y‖ = ‖χ₂.ofLp y‖) →
        ∀ y, ‖(W.eval χ₁).ofLp y‖ = ‖(W.eval χ₂).ofLp y‖ by
    have hnorm := this W hW ((rzLayer n θ).eval ψ) ψ (norm_rzLayer_eval_apply θ ψ)
    simp only [pauliZExpect_eq_sum]
    refine Finset.sum_congr rfl fun x _ ↦ by rw [hnorm x]
  intro W
  induction W with
  | nil => intro _ χ₁ χ₂ h y; simpa using h y
  | cons g W ih =>
    intro hW χ₁ χ₂ h y
    simp only [Circuit.eval_cons]
    refine ih (fun g' hg' ↦ hW g' (List.mem_cons_of_mem g hg')) (g.eval χ₁) (g.eval χ₂) ?_ y
    obtain ⟨c, t, hct, rfl⟩ := hW g List.mem_cons_self
    intro z
    rw [placeCNOT_eval_apply, placeCNOT_eval_apply]
    exact h _

/-- **Dead last-layer `R_Z` parameters in circuit order**:
for all `n`, all `L ≥ 1`, any `k, j : Fin n`, the Pauli-`Z` expectation `f_k` of
`physAnsatzCircuitOrder n L φ` is completely independent of the final-layer `R_Z` angle
`rzIdx n L (L - 1) j`. -/
theorem pauliZExpect_physAnsatzCircuitOrder_indep_last_rz {n L : ℕ} (hL : 0 < L)
    (φ : Fin (2 * n * L) → ℝ) (j k : Fin n) (t : ℝ) :
    pauliZExpect k
        (pqcState (physAnsatzCircuitOrder n L
          (Function.update φ (rzIdx n L ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩ j) t))) =
      pauliZExpect k (pqcState (physAnsatzCircuitOrder n L φ)) := by
  let lastL : Fin L := ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩
  obtain ⟨pref, hsplit⟩ := physAnsatzCircuitOrder_split_last_rz hL φ j
  have heval : ∀ s : ℝ,
      pauliZExpect k
          (pqcState (physAnsatzCircuitOrder n L (Function.update φ (rzIdx n L lastL j) s))) =
        pauliZExpect k ((nnEntanglingLayer n).eval (pref.eval (ket (fun _ ↦ false)))) := fun s ↦ by
    rw [hsplit s, pqcState_eq_eval, Circuit.eval_append, Circuit.eval_append]
    exact pauliZExpect_cnot_list_rzLayer (nnEntanglingLayer n)
      (fun _ hg ↦ mem_nnEntanglingLayer_is_cnot hg) _ _ k
  have h0 := heval (φ (rzIdx n L lastL j))
  rw [Function.update_eq_self] at h0
  exact (heval t).trans h0.symm

/-! ### Exact depth-1 closed form `f_k(φ) = ∏_{i ≤ k} cos(θ_i)` -/

private noncomputable def ryProductState (n : ℕ) (θ : Fin n → ℝ) : Qubits n :=
  WithLp.toLp 2 fun x : Fin n → Bool ↦
    ∏ i : Fin n, if x i then (Real.sin (θ i / 2) : ℂ) else (Real.cos (θ i / 2) : ℂ)

private lemma placeRY_eval_prod {n : ℕ} (s : Finset (Fin n)) (k : Fin n) (hk : k ∉ s)
    (θ : Fin n → ℝ) :
    (placeRY k (θ k)).eval
        (WithLp.toLp 2 fun x : Fin n → Bool ↦
          ∏ i : Fin n, if i ∈ s then
            (if x i then (Real.sin (θ i / 2) : ℂ) else (Real.cos (θ i / 2) : ℂ))
          else (if x i then 0 else 1)) =
      WithLp.toLp 2 fun x : Fin n → Bool ↦
        ∏ i : Fin n, if i ∈ insert k s then
          (if x i then (Real.sin (θ i / 2) : ℂ) else (Real.cos (θ i / 2) : ℂ))
        else (if x i then 0 else 1) := by
  ext y
  simp only [PlacedGate.eval, unitaryEquiv_apply, mulVec, dotProduct]
  simp_rw [placeRY_matrix_apply]
  let x₀ : Fin n → Bool := Function.update y k false
  let x₁ : Fin n → Bool := Function.update y k true
  have hx₀₁ : x₀ ≠ x₁ := fun h ↦ by
    have := congrFun h k; simp [x₀, x₁] at this
  have hx₀_off : ∀ j, j ≠ k → y j = x₀ j := fun j hj ↦ (Function.update_of_ne hj false y).symm
  have hx₁_off : ∀ j, j ≠ k → y j = x₁ j := fun j hj ↦ (Function.update_of_ne hj true y).symm
  have hx₀_k : x₀ k = false := Function.update_self k false y
  have hx₁_k : x₁ k = true := Function.update_self k true y
  have hsupp : ∀ x : Fin n → Bool,
      (∀ j, j ≠ k → y j = x j) ↔ x = x₀ ∨ x = x₁ := fun x ↦ by
    constructor
    · intro h
      cases hxk : x k
      · left; funext j; by_cases hj : j = k
        · subst hj; simp [x₀, hxk]
        · simp [x₀, Function.update_of_ne hj, h j hj]
      · right; funext j; by_cases hj : j = k
        · subst hj; simp [x₁, hxk]
        · simp [x₁, Function.update_of_ne hj, h j hj]
    · rintro (rfl | rfl)
      · exact hx₀_off
      · exact hx₁_off
  have hsum :
      (∑ x : Fin n → Bool,
        (if ∀ j, j ≠ k → y j = x j then
          (gateRY (θ k) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ y k) (fun _ ↦ x k)
          else 0) *
        ∏ i : Fin n, if i ∈ s then
          (if x i then (Real.sin (θ i / 2) : ℂ) else (Real.cos (θ i / 2) : ℂ))
        else (if x i then 0 else 1)) =
      (gateRY (θ k) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ y k) (fun _ ↦ false) *
        (∏ i : Fin n, if i ∈ s then
          (if x₀ i then (Real.sin (θ i / 2) : ℂ) else (Real.cos (θ i / 2) : ℂ))
        else (if x₀ i then 0 else 1)) +
      (gateRY (θ k) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ y k) (fun _ ↦ true) *
        (∏ i : Fin n, if i ∈ s then
          (if x₁ i then (Real.sin (θ i / 2) : ℂ) else (Real.cos (θ i / 2) : ℂ))
        else (if x₁ i then 0 else 1)) := by
    rw [Finset.sum_eq_add x₀ x₁ hx₀₁]
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hx₀_off),
        ite_eq_left_of_eq_true _ _ (eq_true hx₁_off), hx₀_k, hx₁_k]
    · intro x _ hne
      have hnot : ¬∀ j, j ≠ k → y j = x j := by
        rw [hsupp]; push Not; exact hne
      simp only [hnot, ↓reduceIte, zero_mul]
    · exact fun h ↦ absurd (Finset.mem_univ x₀) h
    · exact fun h ↦ absurd (Finset.mem_univ x₁) h
  rw [hsum]
  have hprod₁ :
      (∏ i : Fin n, if i ∈ s then
        (if x₁ i then (Real.sin (θ i / 2) : ℂ) else (Real.cos (θ i / 2) : ℂ))
      else (if x₁ i then 0 else 1)) = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
    simp [hk, hx₁_k]
  rw [hprod₁, mul_zero, add_zero]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
  have hk_lhs : (if k ∈ s then
      (if x₀ k then (Real.sin (θ k / 2) : ℂ) else (Real.cos (θ k / 2) : ℂ))
    else (if x₀ k then 0 else 1)) = 1 := by simp [hk, hx₀_k]
  have hk_rhs : (if k ∈ insert k s then
      (if y k then (Real.sin (θ k / 2) : ℂ) else (Real.cos (θ k / 2) : ℂ))
    else (if y k then 0 else 1)) =
      (gateRY (θ k) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ y k) (fun _ ↦ false) := by
    cases y k <;> simp [gateRY_apply]
  rw [hk_lhs, one_mul, hk_rhs]
  congr 1
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hne : i ≠ k := (Finset.mem_erase.mp hi).1
  simp [x₀, hne]

private lemma ryLayer_eval_ket_zero (n : ℕ) (θ : Fin n → ℝ) :
    (ryLayer n θ).eval (ket (fun _ : Fin n ↦ false)) = ryProductState n θ := by
  rw [ryLayer_eq_map]
  have hgen : ∀ (l : List (Fin n)) (s : Finset (Fin n)),
      l.Nodup → (∀ k ∈ l, k ∉ s) →
      Circuit.eval (n := n) (l.map fun k ↦ placeRY k (θ k))
          (WithLp.toLp 2 fun x : Fin n → Bool ↦
            ∏ i : Fin n, if i ∈ s then
              (if x i then (Real.sin (θ i / 2) : ℂ) else (Real.cos (θ i / 2) : ℂ))
            else (if x i then 0 else 1)) =
        WithLp.toLp 2 fun x : Fin n → Bool ↦
          ∏ i : Fin n, if i ∈ (l.toFinset ∪ s) then
            (if x i then (Real.sin (θ i / 2) : ℂ) else (Real.cos (θ i / 2) : ℂ))
          else (if x i then 0 else 1) := by
    intro l
    induction l with
    | nil => intro s _ _; simp
    | cons k l ih =>
      intro s hnodup hdisj
      rw [List.nodup_cons] at hnodup
      simp only [List.map_cons, Circuit.eval_cons]
      rw [placeRY_eval_prod s k (hdisj k List.mem_cons_self) θ]
      have hdisj' : ∀ m ∈ l, m ∉ insert k s := fun m hm hmem ↦ by
        rcases Finset.mem_insert.mp hmem with rfl | hms
        · exact hnodup.1 hm
        · exact hdisj m (List.mem_cons_of_mem k hm) hms
      rw [ih (insert k s) hnodup.2 hdisj']
      congr 1
      funext x
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hset : l.toFinset ∪ insert k s = (k :: l).toFinset ∪ s := by
        ext a; simp [or_comm]
      rw [hset]
  have hket : ket (fun _ : Fin n ↦ false) =
      WithLp.toLp 2 fun x : Fin n → Bool ↦
        ∏ i : Fin n, if i ∈ (∅ : Finset (Fin n)) then
          (if x i then (Real.sin (θ i / 2) : ℂ) else (Real.cos (θ i / 2) : ℂ))
        else (if x i then 0 else 1) := by
    ext x
    rw [ket_apply]
    simp only [Finset.notMem_empty, ↓reduceIte]
    by_cases hx : x = fun _ ↦ false
    · subst hx; simp
    · simp only [hx, ↓reduceIte]
      have hex : ∃ i, x i = true := by
        by_contra hall; push Not at hall
        exact hx (funext fun i ↦ by cases h : x i <;> simp_all)
      rcases hex with ⟨i, hi⟩
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])).symm
  rw [hket, hgen (List.finRange n) ∅ (List.nodup_finRange n) (fun _ _ ↦ by simp)]
  ext x
  simp [ryProductState]

private def boolSign (b : Bool) : ℝ := if b then -1 else 1

private lemma boolSign_xor (a b : Bool) : boolSign (a ^^ b) = boolSign a * boolSign b := by
  cases a <;> cases b <;> simp [boolSign]

private def nnChainPerm (n : ℕ) : (m : ℕ) → m ≤ n - 1 → Equiv.Perm (Fin n → Bool)
  | 0, _ => Equiv.refl _
  | m + 1, hm =>
    let prev := nnChainPerm n m (by omega)
    let step : Equiv.Perm (Fin n → Bool) :=
      Function.Involutive.toPerm
        (fun x ↦ Function.update x ⟨m + 1, by omega⟩ (x ⟨m + 1, by omega⟩ ^^ x ⟨m, by omega⟩))
        (fun x ↦ by
          funext j
          by_cases hj : j = ⟨m + 1, by omega⟩
          · subst hj; simp
          · simp [Function.update_of_ne hj])
    prev.trans step

private lemma nnChain_eval_ket (n : ℕ) (m : ℕ) (hm : m ≤ n - 1) (x : Fin n → Bool) :
    Circuit.eval (n := n)
        (((List.finRange (n - 1)).take m).map fun k : Fin (n - 1) ↦
          placeCNOT (n := n) (c := ⟨k.1, by omega⟩) (t := ⟨k.1 + 1, by omega⟩)
            (by intro h; have := congrArg Fin.val h; dsimp at this; omega))
        (ket x) =
      ket (nnChainPerm n m hm x) := by
  induction m with
  | zero => simp [nnChainPerm]
  | succ m ih =>
    have hlt : m < (List.finRange (n - 1)).length := by simp; omega
    have htake : (List.finRange (n - 1)).take (m + 1) =
        (List.finRange (n - 1)).take m ++ [(List.finRange (n - 1))[m]'hlt] :=
      List.take_succ_eq_append_getElem hlt
    rw [htake, List.map_append, List.map_singleton, Circuit.eval_append, ih (by omega),
      Circuit.eval_cons, Circuit.eval_nil]
    simp only [List.getElem_finRange]
    rw [placeCNOT_eval_ket]
    rfl

private lemma boolSign_nnChainPerm (n : ℕ) (m : ℕ) (hm : m ≤ n - 1) (x : Fin n → Bool)
    (k : Fin n) :
    boolSign (nnChainPerm n m hm x k) =
      if k.1 ≤ m then
        ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i ≤ k), boolSign (x i)
      else boolSign (x k) := by
  induction m generalizing k with
  | zero =>
    simp only [nnChainPerm, Equiv.refl_apply, Nat.le_zero]
    by_cases hk : k.1 = 0
    · simp only [hk, ↓reduceIte]
      have hfilt : Finset.univ.filter (fun i : Fin n ↦ i ≤ k) = {k} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hi; exact Fin.ext (by have : i.1 ≤ k.1 := hi; omega)
        · rintro rfl; exact le_rfl
      rw [hfilt, Finset.prod_singleton]
    · simp [hk]
  | succ m ih =>
    have hstep : nnChainPerm n (m + 1) hm x =
        Function.update (nnChainPerm n m (by omega) x) ⟨m + 1, by omega⟩
          (nnChainPerm n m (by omega) x ⟨m + 1, by omega⟩ ^^
            nnChainPerm n m (by omega) x ⟨m, by omega⟩) := rfl
    rw [hstep]
    by_cases hk : k = ⟨m + 1, by omega⟩
    · subst hk
      simp only [Function.update_self, boolSign_xor, le_refl, ↓reduceIte]
      rw [ih (by omega) ⟨m + 1, by omega⟩, ih (by omega) ⟨m, by omega⟩]
      have hnotle : ¬(m + 1 ≤ m) := by omega
      simp only [hnotle, ↓reduceIte, le_refl]
      have hsplit : Finset.univ.filter (fun i : Fin n ↦ i ≤ ⟨m + 1, by omega⟩) =
          insert (⟨m + 1, by omega⟩ : Fin n)
            (Finset.univ.filter (fun i : Fin n ↦ i ≤ ⟨m, by omega⟩)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.le_def,
          Fin.ext_iff]
        omega
      have hnotmem : (⟨m + 1, by omega⟩ : Fin n) ∉
          Finset.univ.filter (fun i : Fin n ↦ i ≤ ⟨m, by omega⟩) := by
        simp [Fin.le_def]
      rw [hsplit, Finset.prod_insert hnotmem]
    · rw [Function.update_of_ne hk, ih (by omega) k]
      have hiff : k.1 ≤ m ↔ k.1 ≤ m + 1 := by
        have hval : k.1 ≠ m + 1 := fun h ↦ hk (Fin.ext h)
        omega
      simp only [hiff]

private lemma nnEntanglingLayer_eval_ket (n : ℕ) (x : Fin n → Bool) :
    (nnEntanglingLayer n).eval (ket x) = ket (nnChainPerm n (n - 1) le_rfl x) := by
  rw [nnEntanglingLayer_eq_map]
  have htake : (List.finRange (n - 1)).take (n - 1) = List.finRange (n - 1) := by
    rw [List.take_of_length_le]; simp
  simpa [htake] using nnChain_eval_ket n (n - 1) le_rfl x

private lemma pauliZExpect_perm_eval {n : ℕ} (W : Circuit n) (σ : Equiv.Perm (Fin n → Bool))
    (hW : ∀ x, W.eval (ket x) = ket (σ x)) (ψ : Qubits n) (k : Fin n) :
    pauliZExpect k (W.eval ψ) =
      ∑ x : Fin n → Bool, boolSign (σ x k) * ‖ψ.ofLp x‖ ^ 2 := by
  have hamp : ∀ y : Fin n → Bool, (W.eval ψ).ofLp y = ψ.ofLp (σ.symm y) := fun y ↦ by
    have hlin : W.eval ψ = ∑ x : Fin n → Bool, ψ.ofLp x • ket (σ x) := by
      conv_lhs => rw [← sum_smul_ket ψ]
      simp [map_sum, map_smul, hW]
    rw [hlin]
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      ket_apply, mul_ite, mul_one, mul_zero]
    have hiff : ∀ x : Fin n → Bool, (y = σ x) ↔ (x = σ.symm y) := fun x ↦ by
      rw [eq_comm, ← Equiv.eq_symm_apply]
    simp_rw [hiff]
    simp
  rw [pauliZExpect_eq_sum]
  refine (Fintype.sum_equiv σ.symm
    (fun y ↦ (if y k then (-1 : ℝ) else 1) * ‖(W.eval ψ).ofLp y‖ ^ 2)
    (fun x ↦ boolSign (σ x k) * ‖ψ.ofLp x‖ ^ 2) ?_)
  intro y
  rw [hamp y]
  simp [boolSign]

private lemma pauliZExpect_nnEntangling_ryProduct (n : ℕ) (θ : Fin n → ℝ) (k : Fin n) :
    pauliZExpect k ((nnEntanglingLayer n).eval (ryProductState n θ)) =
      ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i ≤ k), Real.cos (θ i) := by
  rw [pauliZExpect_perm_eval (nnEntanglingLayer n) (nnChainPerm n (n - 1) le_rfl)
    (nnEntanglingLayer_eval_ket n) (ryProductState n θ) k]
  have hk_le : k.1 ≤ n - 1 := by omega
  let g : Fin n → Bool → ℝ := fun i b ↦
    (if i ≤ k then boolSign b else 1) *
      (if b then Real.sin (θ i / 2) ^ 2 else Real.cos (θ i / 2) ^ 2)
  have hterm : ∀ x : Fin n → Bool,
      boolSign (nnChainPerm n (n - 1) le_rfl x k) * ‖(ryProductState n θ).ofLp x‖ ^ 2 =
        ∏ i : Fin n, g i (x i) := fun x ↦ by
    rw [boolSign_nnChainPerm n (n - 1) le_rfl x k]
    simp only [hk_le, ↓reduceIte]
    have hnorm_sq : ‖(ryProductState n θ).ofLp x‖ ^ 2 =
        ∏ i : Fin n, if x i then Real.sin (θ i / 2) ^ 2 else Real.cos (θ i / 2) ^ 2 := by
      simp only [ryProductState, norm_prod, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      cases x i
      · simp only [Bool.false_eq_true, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      · simp only [↓reduceIte, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hprod_filt :
        (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i ≤ k), boolSign (x i)) =
          ∏ i : Fin n, if i ≤ k then boolSign (x i) else 1 := by
      rw [← Finset.prod_filter]
    rw [hprod_filt, hnorm_sq, ← Finset.prod_mul_distrib]
  simp_rw [hterm]
  rw [← Fintype.prod_sum g]
  have hfactor : ∀ i : Fin n,
      (∑ b : Bool, g i b) = if i ≤ k then Real.cos (θ i) else 1 := fun i ↦ by
    simp only [g, Fintype.sum_bool]
    by_cases hi : i ≤ k
    · simp only [hi, ↓reduceIte, Bool.false_eq_true, boolSign]
      have hcos := Real.cos_two_mul' (θ i / 2)
      have h2 : 2 * (θ i / 2) = θ i := by ring
      rw [h2] at hcos
      linarith
    · simp only [hi, ↓reduceIte, Bool.false_eq_true, one_mul]
      have hpyth := Real.cos_sq_add_sin_sq (θ i / 2)
      linarith
  simp_rw [hfactor]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one]

/-- **Exact depth-1 closed form for the physics-structured ansatz**:
at depth `L = 1`, the `k`-th Pauli-`Z` output of `physAnsatzCircuit n 1 φ` equals the
prefix product `∏_{i ≤ k} cos(θ_i)` of the `R_Y` rotation angles. -/
theorem pauliZExpect_physAnsatz_depthOne (n : ℕ) (φ : Fin (2 * n * 1) → ℝ) (k : Fin n) :
    pauliZExpect k (pqcState (physAnsatzCircuit n 1 φ)) =
      ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i ≤ k), Real.cos (φ (ryIdx n 1 0 i)) := by
  rw [physAnsatzCircuit_depthOne, pqcState_eq_eval, Circuit.eval_append, Circuit.eval_append]
  obtain ⟨c, hc, hrz⟩ := rzLayer_eval_ket_zero (fun m ↦ φ (rzIdx n 1 0 m))
  rw [hrz, map_smul, map_smul, pauliZExpect_smul, hc, one_pow, one_mul,
    ryLayer_eval_ket_zero]
  exact pauliZExpect_nnEntangling_ryProduct n (fun m ↦ φ (ryIdx n 1 0 m)) k

/-- **Exact depth-1 closed form in circuit order**:
`physAnsatzCircuitOrder n 1 φ` produces the identical closed form `∏_{i ≤ k} cos(θ_i)`. -/
theorem pauliZExpect_physAnsatzCircuitOrder_depthOne (n : ℕ) (φ : Fin (2 * n * 1) → ℝ)
    (k : Fin n) :
    pauliZExpect k (pqcState (physAnsatzCircuitOrder n 1 φ)) =
      ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i ≤ k), Real.cos (φ (ryIdx n 1 0 i)) := by
  rw [physAnsatzCircuitOrder_depthOne, pqcState_eq_eval, Circuit.eval_append,
    Circuit.eval_append,
    pauliZExpect_cnot_list_rzLayer (nnEntanglingLayer n)
      (fun _ hg ↦ mem_nnEntanglingLayer_is_cnot hg),
    ryLayer_eval_ket_zero]
  exact pauliZExpect_nnEntangling_ryProduct n (fun m ↦ φ (ryIdx n 1 0 m)) k

end Papers.arxiv_2604_09957
