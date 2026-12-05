module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Kelly, Victoria S. Ordonez, Michael
   R. Geller, Yohannes Abate, "Quantum algorithm for Valiant-Vazirani reduction",
   arXiv:2606.18428, https://arxiv.org/abs/2606.18428. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_18428.IsolationProbability
public import Papers.arxiv_2606_18428.ModularCircuit
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Abrams-Lloyd Encoding Circuit and End-to-End Quantum Valiant-Vazirani Reduction

Formalization of the Abrams-Lloyd encoding circuit (Figure 2, `main.tex:314-335`) and the
end-to-end quantum Valiant-Vazirani reduction (`main.tex:447-469`) of Kelly, Ordonez, Geller,
and Abate, *Quantum algorithm for Valiant-Vazirani reduction* (`arXiv:2606.18428`).

## Main definitions

* `Papers.arxiv_2606_18428.hadamardLayer`: the parallel layer `H^{⊗ n}` of Hadamard gates on
  data qubits `0, ..., n - 1`.
* `Papers.arxiv_2606_18428.abramsLloydCodes`: the full Abrams-Lloyd circuit
  `H^{⊗ n} ∘ U ∘ H^{⊗ n}` on `n + r + 1` qubits (Figure 2, `main.tex:314-324`).
* `Papers.arxiv_2606_18428.dataZeroOutcomes`: the postselection event that the `n`-qubit data
  register measures `|0⟩^{⊗ n}`.

## Main results

* `Papers.arxiv_2606_18428.hadamardLayer_eval_ket_apply`: exact computational-basis action of
  `H^{⊗ k}` on `Cslib.Quantum.Qubits m`.
* `Papers.arxiv_2606_18428.abramsLloyd_postselect_amplitudes`,
  `Papers.arxiv_2606_18428.abramsLloyd_postselect_prob_eq`,
  `Papers.arxiv_2606_18428.abramsLloyd_postselect_prob_ge_half`: exact amplitudes
  `1 - s / 2^n` on `|0^n, 0^r, 0⟩` and `s / 2^n` on `|0^n, 0^r, 1⟩`, with postselection
  probability `(1 - s / 2^n)^2 + (s / 2^n)^2 ≥ 1 / 2` (Figure 2 caption, `main.tex:320`).
* `Papers.arxiv_2606_18428.quantumValiantVazirani_reduction`: combined end-to-end theorem
  linking unsatisfiability preservation, optimal-`k` unique-solution isolation (`p > 1 / 32`),
  independent repetition amplification, `O(n^3)` ancilla and CCNOT filtered oracle construction,
  and Abrams-Lloyd UNIQUE-SAT state encoding.
* `Papers.arxiv_2606_18428.quantumValiantVazirani_nonvacuity_witness`: concrete non-degenerate
  witness on `n = 3`, `s = 2`, `k = 4` exercising all definitions and theorems jointly.
-/

public section

namespace Papers.arxiv_2606_18428

open Finset
open Cslib
open Cslib.Quantum
open Cslib.Quantum.GateCode
open scoped BigOperators

/-! ### Parallel Hadamard Layer `H^{⊗ k}` on `Qubits m` -/

/-- Layer of Hadamard gates applied to qubits `0, 1, ..., k - 1` (Figure 2, `main.tex:318`). -/
def hadamardLayer : ℕ → List GateCode
  | 0 => []
  | k + 1 => hadamardLayer k ++ [(true, k, [])]

/-- Every gate code in `hadamardLayer k` is well-formed on `m ≥ k` qubits. -/
theorem wellFormed_hadamardLayer {k m : ℕ} (hk : k ≤ m) :
    ∀ g ∈ hadamardLayer k, WellFormed m g := by
  induction k with
  | zero => intro _ hg; simp [hadamardLayer] at hg
  | succ k ih =>
    intro g hg
    simp only [hadamardLayer, List.mem_append, List.mem_singleton] at hg
    rcases hg with hg | rfl
    · exact ih (by omega) g hg
    · simp [WellFormed]; omega

private theorem eval_toPlacedGate_hadamard_apply {m t : ℕ} {g : PlacedGate m}
    (hg : toPlacedGate? m (true, t, []) = some g) (ht : t < m)
    (ψ : Qubits m) (y : Fin m → Bool) :
    (g.eval ψ).ofLp y =
      ∑ c : Bool,
        ((if y ⟨t, ht⟩ && c then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
          ψ.ofLp (Function.update y ⟨t, ht⟩ c) := by
  have hmat : (g.eval ψ).ofLp y =
      ∑ u : Fin m → Bool, (g.matrix : Matrix _ _ ℂ) y u * ψ.ofLp u := by
    rw [PlacedGate.eval, unitaryEquiv_apply, Matrix.mulVec, dotProduct]
  rw [hmat]
  simp only [toPlacedGate?, ht, ↓reduceDIte, Option.some.injEq] at hg
  subst hg
  let S : Finset (Fin m → Bool) := {Function.update y ⟨t, ht⟩ false, Function.update y ⟨t, ht⟩ true}
  have hsupp : ∀ u ∈ Finset.univ, u ∉ S →
      (PlacedGate.matrix
        { arity := 1
          wires := ⟨![⟨t, ht⟩], fun i j _ => Subsingleton.elim i j⟩
          gate := Gate.hadamard } : Matrix _ _ ℂ) y u * ψ.ofLp u = 0 := by
    intro u _ hu
    rw [PlacedGate.matrix_apply]
    split_ifs with hall
    · exfalso
      apply hu
      have heq : u = Function.update y ⟨t, ht⟩ (u ⟨t, ht⟩) := by
        funext j
        by_cases hj : j = ⟨t, ht⟩
        · subst hj; simp
        · rw [Function.update_of_ne hj]
          have hnot : ¬ ∃ i : Fin 1,
              (⟨![⟨t, ht⟩], fun i j _ => Subsingleton.elim i j⟩ : Fin 1 ↪ Fin m) i = j :=
            fun ⟨i, hi⟩ => hj (by rw [Subsingleton.elim i 0] at hi; exact hi.symm)
          exact (hall j hnot).symm
      rw [heq]
      cases u ⟨t, ht⟩ <;> simp [S]
    · simp
  rw [← Finset.sum_subset (Finset.subset_univ S) hsupp]
  have hne : Function.update y ⟨t, ht⟩ false ≠ Function.update y ⟨t, ht⟩ true := by
    intro h
    have := congrFun h ⟨t, ht⟩
    simp at this
  rw [Finset.sum_pair hne, Fintype.sum_bool, add_comm]
  have hterm : ∀ c : Bool,
      (PlacedGate.matrix
        { arity := 1
          wires := ⟨![⟨t, ht⟩], fun i j _ => Subsingleton.elim i j⟩
          gate := Gate.hadamard } : Matrix _ _ ℂ) y (Function.update y ⟨t, ht⟩ c) =
        (if y ⟨t, ht⟩ && c then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    intro c
    rw [PlacedGate.matrix_apply, ite_eq_left_of_eq_true _ _ (eq_true (fun j hj => by
      have hne_j : j ≠ ⟨t, ht⟩ := fun heq => hj ⟨0, heq.symm⟩
      rw [Function.update_of_ne hne_j]))]
    simp only [Gate.hadamard_apply, Function.comp_apply]
    have hw : (⟨![⟨t, ht⟩], fun i j _ => Subsingleton.elim i j⟩ : Fin 1 ↪ Fin m) 0 = ⟨t, ht⟩ := rfl
    simp only [hw, Function.update_self]
  rw [hterm false, hterm true]

/-- **Exact computational-basis action of `H^{⊗ k}`**: applying Hadamard gates to the first `k`
qubits sends `|z⟩` to `2^{-k/2} ∑_{y} (-1)^{z_{<k} · y_{<k}} |y⟩` over basis strings `y`
agreeing with `z` on qubits `≥ k`. -/
theorem hadamardLayer_eval_ket_apply {k m : ℕ} (hk : k ≤ m) (z y : Fin m → Bool) :
    ((Circuit.ofCodes m (hadamardLayer k)).eval (ket z)).ofLp y =
      if ∀ j : Fin m, k ≤ j.1 → y j = z j then
        (∏ i : Fin k, if z ⟨i.1, by omega⟩ && y ⟨i.1, by omega⟩ then (-1 : ℂ) else 1) *
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ k
      else 0 := by
  induction k generalizing y with
  | zero =>
    simp only [hadamardLayer, Circuit.ofCodes_nil, Circuit.eval_nil, ket_apply,
      Nat.zero_le, forall_true_left, Finset.univ_eq_empty, Finset.prod_empty, pow_zero, mul_one]
    have heq : (y = z) ↔ (∀ j : Fin m, y j = z j) := funext_iff
    simp [heq]
  | succ k ih =>
    have hkt : k < m := by omega
    obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp
      (isSome_toPlacedGate?_iff.mpr (show WellFormed m (true, k, []) by simp [WellFormed, hkt]))
    rw [hadamardLayer, Circuit.ofCodes_append, Circuit.eval_append]
    have hsingle : Circuit.ofCodes m [(true, k, [])] = [g] := by
      simp [Circuit.ofCodes, hg]
    rw [hsingle, Circuit.eval_cons, Circuit.eval_nil,
      eval_toPlacedGate_hadamard_apply hg hkt _ y]
    set ψ := (Circuit.ofCodes m (hadamardLayer k)).eval (ket z) with hψ
    have hterm : ∀ c : Bool,
        ψ.ofLp (Function.update y ⟨k, hkt⟩ c) =
          if (c = z ⟨k, hkt⟩ ∧ ∀ j : Fin m, k + 1 ≤ j.1 → y j = z j) then
            (∏ i : Fin k, if z ⟨i.1, by omega⟩ && y ⟨i.1, by omega⟩ then (-1 : ℂ) else 1) *
              (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ k
          else 0 := by
      intro c
      rw [hψ, ih (by omega) (Function.update y ⟨k, hkt⟩ c)]
      have hcond : (∀ j : Fin m, k ≤ j.1 → Function.update y ⟨k, hkt⟩ c j = z j) ↔
          (c = z ⟨k, hkt⟩ ∧ ∀ j : Fin m, k + 1 ≤ j.1 → y j = z j) := by
        constructor
        · intro hall
          refine ⟨by simpa using hall ⟨k, hkt⟩ le_rfl, fun j hj => ?_⟩
          have hne : j ≠ ⟨k, hkt⟩ := fun h => by have := congrArg Fin.val h; simp at this; omega
          simpa [Function.update_of_ne hne] using hall j (by omega)
        · rintro ⟨hc, hall⟩ j hj
          by_cases hjk : j = ⟨k, hkt⟩
          · subst hjk; simpa using hc
          · rw [Function.update_of_ne hjk]
            exact hall j (by have : j.1 ≠ k := fun h => hjk (Fin.ext h); omega)
      have hprod :
          (∏ i : Fin k,
            if z ⟨i.1, by omega⟩ && Function.update y ⟨k, hkt⟩ c ⟨i.1, by omega⟩
            then (-1 : ℂ) else 1) =
          (∏ i : Fin k, if z ⟨i.1, by omega⟩ && y ⟨i.1, by omega⟩ then (-1 : ℂ) else 1) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        have hne : (⟨i.1, by omega⟩ : Fin m) ≠ ⟨k, hkt⟩ := by
          intro h; have := congrArg Fin.val h; simp at this; have := i.2; omega
        rw [Function.update_of_ne hne]
      rw [hprod]
      exact if_congr hcond rfl rfl
    simp only [hterm]
    by_cases htail : ∀ j : Fin m, k + 1 ≤ j.1 → y j = z j
    · rw [ite_eq_left_of_eq_true _ _ (eq_true htail), Fin.prod_univ_castSucc, Fintype.sum_bool]
      simp only [Fin.val_last, Fin.val_castSucc]
      by_cases hzk : z ⟨k, hkt⟩ = true
      · have h1 : (true = z ⟨k, hkt⟩ ∧ ∀ j : Fin m, k + 1 ≤ j.1 → y j = z j) = True :=
          eq_true ⟨hzk.symm, htail⟩
        have h2 : (false = z ⟨k, hkt⟩ ∧ ∀ j : Fin m, k + 1 ≤ j.1 → y j = z j) = False :=
          eq_false (by simp [hzk])
        simp only [h1, h2, ↓reduceIte]
        simp only [hzk, Bool.true_and, Bool.and_true, mul_zero, add_zero]
        ring
      · have hzf : z ⟨k, hkt⟩ = false := Bool.eq_false_iff.mpr hzk
        have h1 : (true = z ⟨k, hkt⟩ ∧ ∀ j : Fin m, k + 1 ≤ j.1 → y j = z j) = False :=
          eq_false (by simp [hzf])
        have h2 : (false = z ⟨k, hkt⟩ ∧ ∀ j : Fin m, k + 1 ≤ j.1 → y j = z j) = True :=
          eq_true ⟨hzf.symm, htail⟩
        simp only [h1, h2, ↓reduceIte]
        simp only [hzf, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
          mul_zero, zero_add]
        ring
    · rw [ite_eq_right_of_eq_false _ _ (eq_false htail)]
      refine Finset.sum_eq_zero fun c _ => ?_
      have hcf : (c = z ⟨k, hkt⟩ ∧ ∀ j : Fin m, k + 1 ≤ j.1 → y j = z j) = False :=
        eq_false (fun h => htail h.2)
      simp only [hcf, ↓reduceIte, mul_zero]

/-! ### Abrams-Lloyd Encoding Circuit (Figure 2, `main.tex:314-335`) -/

/-- The Abrams-Lloyd encoding circuit `H^{⊗ n} ∘ U ∘ H^{⊗ n}` on `n + r + 1` qubits
(Figure 2, `main.tex:314-324`): prepares the uniform superposition on the `n` data qubits,
applies the reversible oracle `U`, and applies a second `H^{⊗ n}` before postselection onto
`|0⟩^{⊗ n}`. -/
def abramsLloydCodes (n : ℕ) (oracle : List GateCode) : List GateCode :=
  hadamardLayer n ++ oracle ++ hadamardLayer n

/-- The postselection event on `n + r + 1` qubits: the first `n` data qubits all measure `0`
(`|0⟩^{⊗ n}`, Figure 2, `main.tex:320, 334`). -/
def dataZeroOutcomes (n r : ℕ) : Finset (Fin (n + r + 1) → Bool) :=
  Finset.univ.filter fun y => ∀ i : Fin n, y ⟨i.1, by omega⟩ = false

private theorem inv_sqrt_two_pow_mul_self (n : ℕ) :
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n =
      (((2 ^ n : ℝ)⁻¹ : ℝ) : ℂ) := by
  have h2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = ((2⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  rw [← mul_pow, h2, ← Complex.ofReal_pow, inv_pow]

/-- Exact state after the first Hadamard layer on `|0^{n + r + 1}⟩`: uniform superposition
`2^{-n/2} ∑_x |x⟩|0⟩^{⊗ r}|0⟩`. -/
theorem hadamardLayer_eval_zero (n r : ℕ) :
    (Circuit.ofCodes (n + r + 1) (hadamardLayer n)).eval
        (ket (packOracleState n r 0 0 false)) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n •
        ∑ x : BitString n, ket (packOracleState n r x 0 false) := by
  ext y
  rw [hadamardLayer_eval_ket_apply (by omega)]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  have hsum_ofLp :
      (∑ x : BitString n, ket (packOracleState n r x 0 false)).ofLp y =
        ∑ x : BitString n, (ket (packOracleState n r x 0 false)).ofLp y := by
    simp [WithLp.ofLp_sum]
  rw [hsum_ofLp]
  have hzero_sign :
      (∏ i : Fin n,
        if packOracleState n r 0 0 false ⟨i.1, by omega⟩ && y ⟨i.1, by omega⟩
        then (-1 : ℂ) else 1) = 1 := by
    refine Finset.prod_eq_one fun i _ => ?_
    have hi : packOracleState n r 0 0 false ⟨i.1, by omega⟩ = false := by
      rw [packOracleState_apply_data n r 0 0 false _ i.2]
      rfl
    simp [hi]
  rw [hzero_sign, one_mul]
  by_cases htail : ∀ j : Fin (n + r + 1), n ≤ j.1 → y j = packOracleState n r 0 0 false j
  · rw [ite_eq_left_of_eq_true _ _ (eq_true htail)]
    let x₀ : BitString n := fun i => y ⟨i.1, by omega⟩
    have hy_eq : y = packOracleState n r x₀ 0 false := by
      funext j
      by_cases hj : j.1 < n
      · rw [packOracleState_apply_data n r x₀ 0 false j hj]
      · rw [htail j (by omega), packOracleState_apply_ge n r 0 x₀ 0 false j (by omega)]
    have hsum_one : (∑ x : BitString n, (ket (packOracleState n r x 0 false)).ofLp y) = 1 := by
      rw [Finset.sum_eq_single x₀]
      · simp [ket_apply, hy_eq]
      · intro x _ hne
        have hne_st : y ≠ packOracleState n r x 0 false := by
          intro heq
          rw [hy_eq] at heq
          have hinj := @packOracleState_injective n r (x₀, 0, false) (x, 0, false) heq
          exact hne (congrArg Prod.fst hinj).symm
        simp only [ket_apply, hne_st, ↓reduceIte]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hsum_one, mul_one]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false htail)]
    have hsum_zero : (∑ x : BitString n, (ket (packOracleState n r x 0 false)).ofLp y) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      have hne_st : y ≠ packOracleState n r x 0 false := by
        intro heq
        apply htail
        intro j hj
        rw [heq, packOracleState_apply_ge n r x 0 0 false j hj]
      simp only [ket_apply, hne_st, ↓reduceIte]
    rw [hsum_zero, mul_zero]

/-- **Exact postselection amplitudes of the Abrams-Lloyd encoding circuit (Figure 2,
`main.tex:314-335`)**: given any reversible oracle `U` implementing `f : BitString n → Bool`
with `s = #{x : f x = true}` satisfying assignments, the final state
`ψ = (H^{⊗ n} ∘ U ∘ H^{⊗ n}) |0^{n + r + 1}⟩` has:
* amplitude `1 - s / 2^n` on `|0^n, 0^r, 0⟩`,
* amplitude `s / 2^n` on `|0^n, 0^r, 1⟩`, and
* amplitude `0` on every other outcome in `dataZeroOutcomes n r`. -/
theorem abramsLloyd_postselect_amplitudes {n r : ℕ} {f : BitString n → Bool}
    {oracle : List GateCode} (horacle : ImplementsOracle n r f oracle) :
    let ψ := (Circuit.ofCodes (n + r + 1) (abramsLloydCodes n oracle)).eval
      (ket (packOracleState n r 0 0 false))
    let s : ℕ := (Finset.univ.filter fun x : BitString n => f x = true).card
    ψ.ofLp (packOracleState n r 0 0 false) = ((1 - (s : ℝ) / (2 ^ n : ℝ) : ℝ) : ℂ) ∧
      ψ.ofLp (packOracleState n r 0 0 true) = (((s : ℝ) / (2 ^ n : ℝ) : ℝ) : ℂ) ∧
      ∀ y ∈ dataZeroOutcomes n r,
        y ≠ packOracleState n r 0 0 false → y ≠ packOracleState n r 0 0 true → ψ.ofLp y = 0 := by
  intro ψ s
  have hψ_step :
      ψ = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n •
        ∑ x : BitString n,
          (Circuit.ofCodes (n + r + 1) (hadamardLayer n)).eval
            (ket (packOracleState n r x 0 (f x))) := by
    dsimp only [ψ]
    rw [abramsLloydCodes, Circuit.ofCodes_append, Circuit.ofCodes_append,
      Circuit.eval_append, Circuit.eval_append, hadamardLayer_eval_zero, map_smul, map_sum]
    have hU : ∀ x : BitString n,
        (Circuit.ofCodes (n + r + 1) oracle).eval (ket (packOracleState n r x 0 false)) =
          ket (packOracleState n r x 0 (f x)) := fun x => by
      simpa using horacle.eval_ket x false
    simp_rw [hU]
    rw [map_smul, map_sum]
  have hamp_dataZero : ∀ y ∈ dataZeroOutcomes n r,
      ψ.ofLp y =
        (((2 ^ n : ℝ)⁻¹ : ℝ) : ℂ) *
          ∑ x : BitString n,
            if ∀ j : Fin (n + r + 1), n ≤ j.1 → y j = packOracleState n r x 0 (f x) j
            then (1 : ℂ) else 0 := by
    intro y hy
    rw [dataZeroOutcomes, Finset.mem_filter] at hy
    have hy0 : ∀ i : Fin n, y ⟨i.1, by omega⟩ = false := hy.2
    rw [hψ_step, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_sum,
      Finset.sum_apply]
    have hterm : ∀ x : BitString n,
        ((Circuit.ofCodes (n + r + 1) (hadamardLayer n)).eval
            (ket (packOracleState n r x 0 (f x)))).ofLp y =
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n *
            if ∀ j : Fin (n + r + 1), n ≤ j.1 → y j = packOracleState n r x 0 (f x) j
            then (1 : ℂ) else 0 := by
      intro x
      rw [hadamardLayer_eval_ket_apply (by omega)]
      have hsign :
          (∏ i : Fin n,
            if packOracleState n r x 0 (f x) ⟨i.1, by omega⟩ && y ⟨i.1, by omega⟩
            then (-1 : ℂ) else 1) = 1 := by
        refine Finset.prod_eq_one fun i _ => by simp [hy0 i]
      rw [hsign, one_mul]
      split_ifs <;> ring
    simp_rw [hterm]
    rw [← Finset.mul_sum, ← mul_assoc, inv_sqrt_two_pow_mul_self]
  have hmem0 : packOracleState n r 0 0 false ∈ dataZeroOutcomes n r := by
    simp only [dataZeroOutcomes, Finset.mem_filter, Finset.mem_univ, true_and]
    intro i
    rw [packOracleState_apply_data n r 0 0 false _ i.2]
    rfl
  have hmem1 : packOracleState n r 0 0 true ∈ dataZeroOutcomes n r := by
    simp only [dataZeroOutcomes, Finset.mem_filter, Finset.mem_univ, true_and]
    intro i
    rw [packOracleState_apply_data n r 0 0 true _ i.2]
    rfl
  have htail_iff : ∀ (b : Bool) (x : BitString n),
      (∀ j : Fin (n + r + 1), n ≤ j.1 →
        packOracleState n r 0 0 b j = packOracleState n r x 0 (f x) j) ↔ f x = b := by
    intro b x
    constructor
    · intro hall
      have hlast := hall ⟨n + r, by omega⟩ (Nat.le_add_right n r)
      rw [packOracleState_apply_out n r 0 0 b _ rfl,
        packOracleState_apply_out n r x 0 (f x) _ rfl] at hlast
      exact hlast.symm
    · intro hfx j hj
      rw [hfx]
      exact packOracleState_apply_ge n r 0 x 0 b j hj
  refine ⟨?_, ?_, ?_⟩
  · rw [hamp_dataZero _ hmem0]
    simp_rw [htail_iff false]
    have hcard_false :
        (Finset.univ.filter fun x : BitString n => f x = false).card + s = 2 ^ n := by
      have hcompl : (Finset.univ.filter fun x : BitString n => f x = false) =
          (Finset.univ.filter fun x : BitString n => f x = true)ᶜ := by
        ext x; simp
      rw [hcompl, Finset.card_compl]
      have htot : Fintype.card (BitString n) = 2 ^ n := by simp [BitString]
      have hle : s ≤ 2 ^ n := by
        calc s ≤ Fintype.card (BitString n) := Finset.card_le_univ _
          _ = 2 ^ n := htot
      rw [htot]
      omega
    have hsum_cast :
        (∑ x : BitString n, if f x = false then (1 : ℂ) else 0) =
          (((2 ^ n : ℝ) - (s : ℝ) : ℝ) : ℂ) := by
      rw [Finset.sum_boole]
      have hreal : ((Finset.univ.filter fun x : BitString n => f x = false).card : ℝ) =
          (2 ^ n : ℝ) - (s : ℝ) := by
        have h' : ((Finset.univ.filter fun x : BitString n => f x = false).card : ℝ) +
            (s : ℝ) = (2 ^ n : ℝ) := by exact_mod_cast hcard_false
        linarith
      exact_mod_cast hreal
    rw [hsum_cast, ← Complex.ofReal_mul]
    congr 1
    have hpow : (2 ^ n : ℝ) ≠ 0 := by positivity
    field_simp [hpow]
  · rw [hamp_dataZero _ hmem1]
    simp_rw [htail_iff true]
    rw [Finset.sum_boole, ← Complex.ofReal_natCast, ← Complex.ofReal_mul]
    congr 1
    ring
  · intro y hy hne0 hne1
    rw [hamp_dataZero y hy]
    have hsum_zero :
        (∑ x : BitString n,
          if ∀ j : Fin (n + r + 1), n ≤ j.1 → y j = packOracleState n r x 0 (f x) j
          then (1 : ℂ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      have hnot : ¬ ∀ j : Fin (n + r + 1), n ≤ j.1 → y j = packOracleState n r x 0 (f x) j := by
        intro hall
        rw [dataZeroOutcomes, Finset.mem_filter] at hy
        have hy_eq : y = packOracleState n r 0 0 (f x) := by
          funext j
          by_cases hj : j.1 < n
          · rw [packOracleState_apply_data n r 0 0 (f x) j hj]
            exact hy.2 ⟨j.1, hj⟩
          · rw [hall j (by omega), packOracleState_apply_ge n r x 0 0 (f x) j (by omega)]
        cases hfx : f x <;> rw [hfx] at hy_eq
        · exact hne0 hy_eq
        · exact hne1 hy_eq
      simp only [hnot, ↓reduceIte]
    rw [hsum_zero, mul_zero]

/-- **Exact Abrams-Lloyd postselection probability (Figure 2, `main.tex:320`)**:
measuring `|0⟩^{⊗ n}` on the `n` data qubits succeeds with exact probability
`(1 - s / 2^n)^2 + (s / 2^n)^2`. -/
theorem abramsLloyd_postselect_prob_eq {n r : ℕ} {f : BitString n → Bool}
    {oracle : List GateCode} (horacle : ImplementsOracle n r f oracle) :
    let ψ := (Circuit.ofCodes (n + r + 1) (abramsLloydCodes n oracle)).eval
      (ket (packOracleState n r 0 0 false))
    let s : ℕ := (Finset.univ.filter fun x : BitString n => f x = true).card
    measureProb ψ (dataZeroOutcomes n r) =
      (1 - (s : ℝ) / (2 ^ n : ℝ)) ^ 2 + ((s : ℝ) / (2 ^ n : ℝ)) ^ 2 := by
  intro ψ s
  obtain ⟨hamp0, hamp1, hampOther⟩ := abramsLloyd_postselect_amplitudes horacle
  let y0 := packOracleState n r 0 0 false
  let y1 := packOracleState n r 0 0 true
  have hy0_mem : y0 ∈ dataZeroOutcomes n r := by
    simp only [dataZeroOutcomes, y0, Finset.mem_filter, Finset.mem_univ, true_and]
    intro i
    rw [packOracleState_apply_data n r 0 0 false _ i.2]
    rfl
  have hy1_mem : y1 ∈ dataZeroOutcomes n r := by
    simp only [dataZeroOutcomes, y1, Finset.mem_filter, Finset.mem_univ, true_and]
    intro i
    rw [packOracleState_apply_data n r 0 0 true _ i.2]
    rfl
  have hne : y0 ≠ y1 := by
    intro h
    have := congrArg (fun z => readBit z (n + r)) h
    simp [y0, y1] at this
  have hsub : ({y0, y1} : Finset _) ⊆ dataZeroOutcomes n r := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact hy0_mem
    · exact hy1_mem
  rw [measureProb, ← Finset.sum_subset hsub]
  · rw [Finset.sum_pair hne, hamp0, hamp1, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  · intro y hy hy_not
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy_not
    rw [hampOther y hy hy_not.1 hy_not.2, norm_zero, zero_pow (by decide)]

/-- **Abrams-Lloyd postselection bound (`main.tex:320`)**: for every Boolean function `f`,
the postselection step of Figure 2 succeeds with probability at least `1 / 2`. -/
theorem abramsLloyd_postselect_prob_ge_half {n r : ℕ} {f : BitString n → Bool}
    {oracle : List GateCode} (horacle : ImplementsOracle n r f oracle) :
    (1 / 2 : ℝ) ≤
      measureProb
        ((Circuit.ofCodes (n + r + 1) (abramsLloydCodes n oracle)).eval
          (ket (packOracleState n r 0 0 false)))
        (dataZeroOutcomes n r) := by
  rw [abramsLloyd_postselect_prob_eq horacle]
  nlinarith [sq_nonneg ((Finset.univ.filter fun x : BitString n => f x = true).card / (2 ^ n : ℝ) -
    1 / 2)]

/-! ### End-to-End Quantum Valiant-Vazirani Reduction (`main.tex:447-469`) -/

/-- **Main Theorem (Quantum algorithm for Valiant-Vazirani reduction, `main.tex:217-469`)**:
Given any deduplicated 3-CNF formula `φ` on `n` bits (`φ.length ≤ 8 * n ^ 3`):
1. **Unsatisfiable preservation**: if `¬ IsSatisfiable φ`, then for every `k` and affine hash
   `seed : HashSeed k n`, the filtered 3-CNF has `0` solutions, the modular filtered oracle
   satisfies Eq. `oracle`, and the Abrams-Lloyd encoder postselects onto `|0⟩^{⊗ n}` with
   probability `1` and output-qubit `|1⟩`-amplitude `0`.
2. **Satisfiable isolation + cubic-overhead quantum oracle + Abrams-Lloyd UNIQUE-SAT encoding**:
   if `IsSatisfiable φ`, then there exists `k ∈ {3, ..., n + 3}` such that:
   * A uniform affine hash `seed : HashSeed k n` isolates a unique solution (`IsUniqueSat
     (filteredThreeCNF φ seed)`) with probability `> 1 / 32`, and `T > 0` independent trials fail
     with probability `< (31 / 32) ^ T`.
   * For every isolating `seed`, the modular filtered oracle `filteredOracleCodes φ seed`
     implements `filteredEval (ThreeCNF.eval φ) seed` (`ImplementsOracle`), uses `O(n^3)`
     ancillas (`≤ 48 n^3 + 25 n^2 + 91 n + 39`) and `O(n^3)` CCNOT gates
     (`≤ 48 n^3 + 24 n^2 + 84 n + 36`), and the Abrams-Lloyd circuit postselects onto
     `|0⟩^{⊗ n}` with probability `(1 - 2^{-n})^2 + (2^{-n})^2 ≥ 1 / 2` and exact postselected
     output amplitudes `1 - 2^{-n}` (on `|0⟩`) and `2^{-n}` (on `|1⟩`). -/
theorem quantumValiantVazirani_reduction {n : ℕ} (φ : ThreeCNF n) (hm : φ.length ≤ 8 * n ^ 3) :
    (¬ IsSatisfiable φ →
      ∀ (k : ℕ) (seed : HashSeed k n),
        numSolutions (filteredThreeCNF φ seed) = 0 ∧
        ImplementsOracle n (filteredOracleAncillas φ seed)
          (filteredEval (ThreeCNF.eval φ) seed) (filteredOracleCodes φ seed) ∧
        measureProb
          ((Circuit.ofCodes (n + filteredOracleAncillas φ seed + 1)
              (abramsLloydCodes n (filteredOracleCodes φ seed))).eval
            (ket (packOracleState n (filteredOracleAncillas φ seed) 0 0 false)))
          (dataZeroOutcomes n (filteredOracleAncillas φ seed)) = 1 ∧
        ((Circuit.ofCodes (n + filteredOracleAncillas φ seed + 1)
            (abramsLloydCodes n (filteredOracleCodes φ seed))).eval
          (ket (packOracleState n (filteredOracleAncillas φ seed) 0 0 false))).ofLp
          (packOracleState n (filteredOracleAncillas φ seed) 0 0 true) = 0) ∧
    (IsSatisfiable φ →
      ∃ k : ℕ, 3 ≤ k ∧ k ≤ n + 3 ∧
        (1 / 32 : ℝ) <
          (Finset.dens {seed : HashSeed k n | IsUniqueSat (filteredThreeCNF φ seed)} : ℝ) ∧
        (∀ T : ℕ, 0 < T →
          (Finset.dens {seeds : Fin T → HashSeed k n |
            ∀ t, ¬ IsUniqueSat (filteredThreeCNF φ (seeds t))} : ℝ) < (31 / 32 : ℝ) ^ T) ∧
        ∀ seed : HashSeed k n, IsUniqueSat (filteredThreeCNF φ seed) →
          ImplementsOracle n (filteredOracleAncillas φ seed)
            (filteredEval (ThreeCNF.eval φ) seed) (filteredOracleCodes φ seed) ∧
          filteredOracleAncillas φ seed ≤ 48 * n ^ 3 + 25 * n ^ 2 + 91 * n + 39 ∧
          ccnotCount (filteredOracleCodes φ seed) ≤ 48 * n ^ 3 + 24 * n ^ 2 + 84 * n + 36 ∧
          (1 / 2 : ℝ) ≤
            measureProb
              ((Circuit.ofCodes (n + filteredOracleAncillas φ seed + 1)
                  (abramsLloydCodes n (filteredOracleCodes φ seed))).eval
                (ket (packOracleState n (filteredOracleAncillas φ seed) 0 0 false)))
              (dataZeroOutcomes n (filteredOracleAncillas φ seed)) ∧
          ((Circuit.ofCodes (n + filteredOracleAncillas φ seed + 1)
              (abramsLloydCodes n (filteredOracleCodes φ seed))).eval
            (ket (packOracleState n (filteredOracleAncillas φ seed) 0 0 false))).ofLp
            (packOracleState n (filteredOracleAncillas φ seed) 0 0 false) =
              ((1 - (1 : ℝ) / (2 ^ n : ℝ) : ℝ) : ℂ) ∧
          ((Circuit.ofCodes (n + filteredOracleAncillas φ seed + 1)
              (abramsLloydCodes n (filteredOracleCodes φ seed))).eval
            (ket (packOracleState n (filteredOracleAncillas φ seed) 0 0 false))).ofLp
            (packOracleState n (filteredOracleAncillas φ seed) 0 0 true) =
              (((1 : ℝ) / (2 ^ n : ℝ) : ℝ) : ℂ)) := by
  constructor
  · intro hunsat k seed
    have hempty : satisfyingSet φ = ∅ := by
      rw [isSatisfiable_iff_numSolutions_pos, numSolutions_eq_card, not_lt, Nat.le_zero,
        Finset.card_eq_zero] at hunsat
      exact hunsat
    have hns : numSolutions (filteredThreeCNF φ seed) = 0 := by
      rw [numSolutions_filteredThreeCNF_eq, hempty, filteredCount_empty]
    have himpl := implementsOracle_filteredOracleCodes φ seed
    have hs0 : (Finset.univ.filter fun x : BitString n =>
        filteredEval (ThreeCNF.eval φ) seed x = true).card = 0 := by
      rw [← filteredSolutions_satisfyingSet, hempty, filteredSolutions_empty, Finset.card_empty]
    have hprob := abramsLloyd_postselect_prob_eq himpl
    have hamp := (abramsLloyd_postselect_amplitudes himpl).2.1
    rw [hs0] at hprob hamp
    refine ⟨hns, himpl, ?_, ?_⟩
    · simpa using hprob
    · simpa using hamp
  · intro hsat
    rw [isSatisfiable_iff_numSolutions_pos, numSolutions_eq_card] at hsat
    have hpos : 1 ≤ (satisfyingSet φ).card := hsat
    have hle : (satisfyingSet φ).card ≤ 2 ^ n := by
      rw [← numSolutions_eq_card]
      exact numSolutions_le_two_pow φ
    obtain ⟨k, hk3, hkn, hl, hu⟩ := exists_optimal_k hpos hle
    have huniq_eq : ∀ seed : HashSeed k n,
        IsUniqueSat (filteredThreeCNF φ seed) ↔ filteredCount (satisfyingSet φ) seed = 1 :=
      fun seed => by rw [isUniqueSat_iff, numSolutions_filteredThreeCNF_eq]
    refine ⟨k, hk3, hkn, ?_, ?_, ?_⟩
    · convert valiantVazirani_unique_prob_gt_one_div_32 k n (Finset.card_pos.mp hsat) hl hu using 3
      ext seed
      simp [huniq_eq]
    · intro T hT
      convert dens_all_fail_independent_trials_lt k n T (Finset.card_pos.mp hsat) hl hu hT using 3
      ext seeds
      simp [huniq_eq]
    · intro seed huniq
      have himpl := implementsOracle_filteredOracleCodes φ seed
      have hres := filteredOracle_resources_cubic φ seed hm hkn
      have hprob_ge := abramsLloyd_postselect_prob_ge_half himpl
      have hs1 : (Finset.univ.filter fun x : BitString n =>
          filteredEval (ThreeCNF.eval φ) seed x = true).card = 1 := by
        rw [← filteredSolutions_satisfyingSet, ← filteredCount_eq_card]
        exact (huniq_eq seed).mp huniq
      obtain ⟨hamp0, hamp1, _⟩ := abramsLloyd_postselect_amplitudes himpl
      rw [hs1] at hamp0 hamp1
      exact ⟨himpl, hres.1, hres.2.1, hprob_ge, by simpa using hamp0, by simpa using hamp1⟩

/-! ### Non-Degenerate Intended-Domain Joint-Hypothesis Witness -/

/-- Concrete non-degenerate witness (`n = 3`, `s = 2`, `k = 4`, with a weight-3 hash row
exercising XOR-chain unraveling): `φ = (x₀ ∨ x₀ ∨ x₀) ∧ (¬x₁ ∨ ¬x₁ ∨ ¬x₁) ∧ (x₀ ∨ ¬x₁ ∨ x₂)`
has `2` solutions, optimal `k = 4` satisfies `8s ≤ 2^k < 16s`, and an explicit full-support
affine hash isolates a unique solution (`numSolutions = 1`) whose Abrams-Lloyd circuit achieves
postselection probability `25 / 32 ≥ 1 / 2` and nonzero `|1⟩`-amplitude `1 / 8`. -/
theorem quantumValiantVazirani_nonvacuity_witness :
    ∃ (φ : ThreeCNF 3) (seed : HashSeed 4 3),
      φ.Nodup ∧ φ.length ≤ 8 * 3 ^ 3 ∧
      numSolutions φ = 2 ∧
      8 * numSolutions φ ≤ 2 ^ 4 ∧ 2 ^ 4 < 16 * numSolutions φ ∧
      hashAuxCount seed = 2 ∧
      IsUniqueSat (filteredThreeCNF φ seed) ∧
      ImplementsOracle 3 (filteredOracleAncillas φ seed)
        (filteredEval (ThreeCNF.eval φ) seed) (filteredOracleCodes φ seed) ∧
      measureProb
        ((Circuit.ofCodes (3 + filteredOracleAncillas φ seed + 1)
            (abramsLloydCodes 3 (filteredOracleCodes φ seed))).eval
          (ket (packOracleState 3 (filteredOracleAncillas φ seed) 0 0 false)))
        (dataZeroOutcomes 3 (filteredOracleAncillas φ seed)) = 25 / 32 ∧
      ((Circuit.ofCodes (3 + filteredOracleAncillas φ seed + 1)
          (abramsLloydCodes 3 (filteredOracleCodes φ seed))).eval
        (ket (packOracleState 3 (filteredOracleAncillas φ seed) 0 0 false))).ofLp
        (packOracleState 3 (filteredOracleAncillas φ seed) 0 0 true) = (1 / 8 : ℂ) := by
  let φ : ThreeCNF 3 :=
    [ ⟨(0, true), (0, true), (0, true)⟩,
      ⟨(1, false), (1, false), (1, false)⟩,
      ⟨(0, true), (1, false), (2, true)⟩ ]
  let A : Fin 4 → BitString 3 :=
    ![ ![true, false, false],
       ![false, true, false],
       ![false, false, true],
       ![true, true, true] ]
  let b : BitString 4 := ![true, false, true, false]
  let seed : HashSeed 4 3 := (A, b)
  have hnodup : φ.Nodup := by
    simp only [φ, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
      and_true, not_or]
    refine ⟨⟨?_, ?_⟩, ?_, not_false⟩ <;> intro h <;> cases h
  have hlen : φ.length ≤ 8 * 3 ^ 3 := by decide
  let x₀ : BitString 3 := ![true, false, false]
  let x₁ : BitString 3 := ![true, false, true]
  have hx01 : x₀ ≠ x₁ := by
    intro h
    have := congrFun h 2
    simp [x₀, x₁] at this
  have hsat_set : satisfyingSet φ = {x₀, x₁} := by
    ext x
    rw [mem_satisfyingSet, Finset.mem_insert, Finset.mem_singleton]
    simp only [φ, ThreeCNF.eval_cons, ThreeCNF.eval_nil, ThreeClause.eval_eq, Bool.and_true,
      Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨h0, h1, _⟩
      have hx0 : x 0 = true := by tauto
      have hx1 : x 1 = false := by tauto
      cases hx2 : x 2
      · left; funext i; fin_cases i <;> simp [x₀, hx0, hx1, hx2]
      · right; funext i; fin_cases i <;> simp [x₁, hx0, hx1, hx2]
    · rintro (rfl | rfl) <;> simp [x₀, x₁]
  have hsol : numSolutions φ = 2 := by
    rw [numSolutions_eq_card, hsat_set, Finset.card_pair hx01]
  have haux : hashAuxCount seed = 2 := by
    rw [hashAuxCount_eq_sum, Fin.sum_univ_four]
    have hsingleton : ∀ (r : Fin 4) (j₀ : Fin 3),
        (∀ j : Fin 3, A r j = true ↔ j = j₀) → rowSupport (A r) = [j₀] := by
      intro r j₀ hj
      have hnd : (rowSupport (A r)).Nodup := rowSupport_nodup (A r)
      cases hL : rowSupport (A r) with
      | nil =>
        have hmem : j₀ ∈ rowSupport (A r) := (mem_rowSupport _ _).mpr ((hj j₀).mpr rfl)
        simp [hL] at hmem
      | cons a rest =>
        have ha : a = j₀ := (hj a).mp ((mem_rowSupport _ _).mp (by simp [hL]))
        subst ha
        cases rest with
        | nil => rfl
        | cons b rest' =>
          have hb : b = a := (hj b).mp ((mem_rowSupport _ _).mp (by simp [hL]))
          rw [hL, List.nodup_cons] at hnd
          exact (hnd.1 (hb ▸ List.mem_cons_self ..)).elim
    have h0 : rowSupport (A 0) = [0] := hsingleton 0 0 fun j => by fin_cases j <;> simp [A]
    have h1 : rowSupport (A 1) = [1] := hsingleton 1 1 fun j => by fin_cases j <;> simp [A]
    have h2 : rowSupport (A 2) = [2] := hsingleton 2 2 fun j => by fin_cases j <;> simp [A]
    have h3 : (rowSupport (A 3)).length = 3 := by
      have hall : ∀ j : Fin 3, j ∈ rowSupport (A 3) := fun j => by
        rw [mem_rowSupport]; fin_cases j <;> simp [A]
      have hge : 3 ≤ (rowSupport (A 3)).length := by
        have hsub : (List.finRange 3).Subperm (rowSupport (A 3)) :=
          List.subperm_of_subset (List.nodup_finRange 3) (fun j _ => hall j)
        simpa using hsub.length_le
      exact le_antisymm (rowSupport_length_le _) hge
    have hc3 : chainAuxCount (rowSupport (A 3)) (b 3) = 2 := by
      cases hL : rowSupport (A 3) with
      | nil => simp [hL] at h3
      | cons a rest =>
        cases rest with
        | nil => simp [hL] at h3
        | cons c rest' =>
          simp only [chainAuxCount_cons_cons]
          simp [hL] at h3
          omega
    simp [seed, h0, h1, h2, hc3]
  have hhx1 : hashEval seed x₁ = 0 := by
    funext i
    fin_cases i <;> decide
  have hhx0 : hashEval seed x₀ ≠ 0 := by
    intro h
    have h2 := congrFun h 2
    revert h2
    decide
  have hfilt_set : filteredSolutions (satisfyingSet φ) seed = {x₁} := by
    ext x
    rw [mem_filteredSolutions, hsat_set, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, hh⟩
      · exact (hhx0 hh).elim
      · rfl
    · rintro rfl
      exact ⟨Or.inr rfl, hhx1⟩
  have hfilt : filteredCount (satisfyingSet φ) seed = 1 := by
    rw [filteredCount_eq_card, hfilt_set, Finset.card_singleton]
  have huniq : IsUniqueSat (filteredThreeCNF φ seed) := by
    rw [isUniqueSat_iff, numSolutions_filteredThreeCNF_eq, hfilt]
  have himpl := implementsOracle_filteredOracleCodes φ seed
  have hs1 : (Finset.univ.filter fun x : BitString 3 =>
      filteredEval (ThreeCNF.eval φ) seed x = true).card = 1 := by
    rw [← filteredSolutions_satisfyingSet, ← filteredCount_eq_card]
    exact hfilt
  have hprob := abramsLloyd_postselect_prob_eq himpl
  have hamp1 := (abramsLloyd_postselect_amplitudes himpl).2.1
  rw [hs1] at hprob hamp1
  refine ⟨φ, seed, hnodup, hlen, hsol, by omega, by omega, haux, huniq, himpl, ?_, ?_⟩
  · rw [hprob]; norm_num
  · rw [hamp1]; norm_num

end Papers.arxiv_2606_18428

end
