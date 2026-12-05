module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Bartusek, Eli Goldin, "A Note on
   Boosting Uncloneable Encryption in Microcrypt", arXiv:2605.27647,
   https://arxiv.org/abs/2605.27647. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_27647.RandomizedEncodings
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Quantum Multiplexing and Multi-Query Hybrid Lifts

Core quantum multiplexing and adaptive multi-query hybrid infrastructure for Section 3.2 of
Bartusek–Goldin, *"A Note on Boosting Uncloneable Encryption in Microcrypt"* (`arXiv:2605.27647`):

* `cswapBlock`, `cswapPair`, `cswapSelect`: zero-ancilla Fredkin-gate controlled swap and quantum
  multiplexer acting identically on arbitrary mixed/entangled `w`-qubit registers.
* `MultiQueryAdversary`, `IsReusableINDCPA.multiChallenge_negligible`,
  `IsPseudorandom.multiChallenge_negligible`: generic `Q(λ)`-query adaptive hybrid lifts from
  single-challenge reusable IND-CPA and pseudorandomness.

## Main definitions

* `QProg.cswapBlock`, `QProg.cswapPair`, `QProg.cswapSelect`.
* `MultiQueryAdversary`, `MultiQueryAdversary.run`.

## Main results

* `QProg.eval_cswapPair_joinState`, `QProg.eval_cswapSelect_joinState`.
* `QuantumEncScheme.IsReusableINDCPA.multiChallenge_negligible`,
  `QuantumEncScheme.IsPseudorandom.multiChallenge_negligible`.
-/

namespace Papers.arxiv_2605_27647

open scoped Matrix ComplexOrder BigOperators NNReal ENNReal
open Matrix Cslib Cslib.Quantum Cslib.Crypto Cslib.Probability

public section

/-! ### Controlled-Swap (Fredkin) Quantum Multiplexers -/

namespace QProg

/-- Single Fredkin (controlled-swap) gate on wires `(c, x, y)` using `CNOT · Toffoli · CNOT`. -/
def cswapWires {n : ℕ} (c x y : Fin n) (hcx : c ≠ x) (hcy : c ≠ y) (hxy : x ≠ y) : QProg n n :=
  ((cnotGate y x hxy.symm).comp (toffoliGate c x y hcx hcy hxy)).comp (cnotGate y x hxy.symm)

@[simp]
theorem cost_cswapWires {n : ℕ} (c x y : Fin n) (hcx : c ≠ x) (hcy : c ≠ y) (hxy : x ≠ y) :
    (cswapWires c x y hcx hcy hxy).cost = 3 := by
  simp [cswapWires]

/-- Involution swapping coordinates `x` and `y` iff bit `z c = true`. -/
def cswapWiresPerm {n : ℕ} (c x y : Fin n) (hcx : c ≠ x) (hcy : c ≠ y) :
    Equiv.Perm (Fin n → Bool) :=
  Function.Involutive.toPerm
    (fun z => if z c then Function.update (Function.update z x (z y)) y (z x) else z)
    (fun z => by
      by_cases hzc : z c = true
      · simp only [hzc, ite_true]
        have h1 : Function.update (Function.update z x (z y)) y (z x) c = true := by
          simp [Function.update_of_ne hcy, Function.update_of_ne hcx, hzc]
        simp only [h1, ite_true]
        ext j
        by_cases hjy : j = y
        · subst hjy
          by_cases hxy : x = j
          · subst hxy; simp
          · simp [Function.update_of_ne hxy]
        · by_cases hjx : j = x
          · subst hjx; simp [Function.update_of_ne hjy]
          · simp [Function.update_of_ne hjy, Function.update_of_ne hjx]
      · simp [hzc])

theorem eval_cswapWires {n : ℕ} (c x y : Fin n) (hcx : c ≠ x) (hcy : c ≠ y) (hxy : x ≠ y) :
    (cswapWires c x y hcx hcy hxy).eval = CPTPChannel.reindex (cswapWiresPerm c x y hcx hcy) := by
  simp only [cswapWires, eval_comp, eval_cnotGate_eq_reindex, eval_toffoliGate_eq_reindex,
    reindex_comp_reindex]
  congr 1; ext z j
  simp only [Equiv.trans_apply, Equiv.coe_fn_mk, Function.Involutive.toPerm, cswapWiresPerm]
  by_cases hjy : j = y
  · subst hjy
    simp only [Function.update_of_ne hxy.symm, Function.update_self, Function.update_of_ne hcx]
    cases hc : z c <;> cases hx : z x <;> cases hy : z j <;> simp [hy]
  · by_cases hjx : j = x
    · subst hjx
      simp only [Function.update_of_ne hjy, Function.update_self, Function.update_of_ne hcx]
      cases hc : z c <;> cases hx : z j <;> cases hy : z y <;>
        simp [Function.update_of_ne hjy, Function.update_of_ne (Ne.symm hjy), Function.update_self,
          hx, hy]
    · simp only [Function.update_of_ne hjy, Function.update_of_ne hjx]
      cases hc : z c <;> simp [Function.update_of_ne hjy, Function.update_of_ne hjx]

/-- Controlled swap of two `w`-qubit registers controlled on wire `0` (`1 + (w + w)` qubits). -/
def cswapBlock (w : ℕ) : QProg (1 + (w + w)) (1 + (w + w)) :=
  QProg.seq (List.ofFn fun i : Fin w =>
    let c : Fin (1 + (w + w)) := ⟨0, by omega⟩
    let x : Fin (1 + (w + w)) := ⟨1 + i.val, by omega⟩
    let y : Fin (1 + (w + w)) := ⟨1 + w + i.val, by omega⟩
    cswapWires c x y
      (fun h => by have := congrArg Fin.val h; dsimp [c, x] at this; omega)
      (fun h => by have := congrArg Fin.val h; dsimp [c, y] at this; omega)
      (fun h => by have := congrArg Fin.val h; dsimp [x, y] at this; omega))

theorem cost_cswapBlock (w : ℕ) : (cswapBlock w).cost = 3 * w := by
  simp only [cswapBlock, cost_seq, List.map_ofFn, List.sum_ofFn, Function.comp_apply,
    cost_cswapWires, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

/-- Involution on `1 + (w + w)` bits that swaps the two `w`-bit blocks iff bit `0` is `true`. -/
def cswapBlockPerm (w : ℕ) : Equiv.Perm (Fin (1 + (w + w)) → Bool) :=
  Function.Involutive.toPerm
    (fun z =>
      if (splitBitsEquiv 1 (w + w) z).1 0 then
        appendBits (splitBitsEquiv 1 (w + w) z).1
          (appendBits (splitBitsEquiv w w (splitBitsEquiv 1 (w + w) z).2).2
            (splitBitsEquiv w w (splitBitsEquiv 1 (w + w) z).2).1)
      else z)
    (fun z => by
      by_cases hb : (splitBitsEquiv 1 (w + w) z).1 0 = true
      · simp only [hb, ite_true, splitBitsEquiv_appendBits]
        ext j
        rw [appendBits_apply]
        by_cases h0 : j.val < 1
        · simp only [h0, ↓reduceDIte, splitBitsEquiv_fst]
          exact congrArg z (Fin.ext rfl)
        · simp only [h0, ↓reduceDIte]
          rw [appendBits_apply]
          by_cases h1 : j.val - 1 < w
          · simp only [h1, ↓reduceDIte, splitBitsEquiv_fst,
              splitBitsEquiv_snd]
            exact congrArg z (Fin.ext (by simp [Fin.natAdd]; omega))
          · simp only [h1, ↓reduceDIte, splitBitsEquiv_snd]
            exact congrArg z (Fin.ext (by simp [Fin.natAdd]; omega))
      · simp [hb])

theorem eval_cswapBlock (w : ℕ) :
    (cswapBlock w).eval = CPTPChannel.reindex (cswapBlockPerm w) := by
  let stepPerm : (k : ℕ) → k ≤ w → Equiv.Perm (Fin (1 + (w + w)) → Bool) := fun k _ =>
    Function.Involutive.toPerm
      (fun z j =>
        if z ⟨0, by omega⟩ then
          if h1 : 1 ≤ j.val ∧ j.val < 1 + k then z ⟨j.val + w, by omega⟩
          else if h2 : 1 + w ≤ j.val ∧ j.val < 1 + w + k then z ⟨j.val - w, by omega⟩
          else z j
        else z j)
      (fun z => by
        ext j; dsimp only
        by_cases h0 : z ⟨0, by omega⟩ = true
        · have hn10 : ¬(1 ≤ 0 ∧ 0 < 1 + k) := by omega
          have hn20 : ¬(1 + w ≤ 0 ∧ 0 < 1 + w + k) := by omega
          simp only [h0, hn10, hn20, ↓reduceDIte, ↓reduceIte]
          by_cases h1 : 1 ≤ j.val ∧ j.val < 1 + k
          · have h2 : 1 + w ≤ j.val + w ∧ j.val + w < 1 + w + k := by omega
            have hn1 : ¬(1 ≤ j.val + w ∧ j.val + w < 1 + k) := by omega
            simp only [h1, hn1, h2, ↓reduceDIte, Nat.add_sub_cancel, and_self]
          · by_cases h2 : 1 + w ≤ j.val ∧ j.val < 1 + w + k
            · have h1' : 1 ≤ j.val - w ∧ j.val - w < 1 + k := by omega
              simp only [h1, h2, h1', ↓reduceDIte]
              exact congrArg z (Fin.ext (by simp; omega))
            · simp only [h1, h2, ↓reduceDIte]
        · simp only [h0, Bool.false_eq_true, ↓reduceIte])
  have hstep : ∀ (k : ℕ) (hk : k ≤ w),
      (QProg.seq (List.ofFn fun i : Fin k =>
        let c : Fin (1 + (w + w)) := ⟨0, by omega⟩
        let x : Fin (1 + (w + w)) := ⟨1 + i.val, by omega⟩
        let y : Fin (1 + (w + w)) := ⟨1 + w + i.val, by omega⟩
        cswapWires c x y
          (fun h => by have := congrArg Fin.val h; dsimp [c, x] at this; omega)
          (fun h => by have := congrArg Fin.val h; dsimp [c, y] at this; omega)
          (fun h => by have := congrArg Fin.val h; dsimp [x, y] at this; omega))).eval =
        CPTPChannel.reindex (stepPerm k hk) := by
    intro k hk
    induction k with
    | zero =>
      simp only [List.ofFn_zero, eval_seq_nil]
      have h0 : stepPerm 0 hk = Equiv.refl _ := by
        ext z j; simp only [stepPerm, Function.Involutive.toPerm, Equiv.coe_fn_mk, Equiv.refl_apply]
        split_ifs with hb h1 h2 <;> try rfl
        · omega
        · omega
      rw [h0, reindex_refl]
    | succ k ih =>
      rw [List.ofFn_succ', List.concat_eq_append, eval_seq_append, eval_seq_cons, eval_seq_nil,
        CPTPChannel.id_comp, eval_cswapWires]
      have hprev : (List.ofFn fun i : Fin k =>
          cswapWires (n := 1 + (w + w)) ⟨0, by omega⟩ ⟨1 + i.castSucc.val, by omega⟩
            ⟨1 + w + i.castSucc.val, by omega⟩
            (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
            (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
            (fun h => by have := congrArg Fin.val h; dsimp at this; omega)) =
          (List.ofFn fun i : Fin k =>
            cswapWires (n := 1 + (w + w)) ⟨0, by omega⟩ ⟨1 + i.val, by omega⟩
              ⟨1 + w + i.val, by omega⟩
              (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
              (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
              (fun h => by have := congrArg Fin.val h; dsimp at this; omega)) := rfl
      rw [hprev, ih (Nat.le_of_succ_le hk), reindex_comp_reindex]
      congr 1; ext z j
      simp only [Equiv.trans_apply, stepPerm, cswapWiresPerm, Function.Involutive.toPerm,
        Equiv.coe_fn_mk, Fin.val_last]
      have hn10 : ¬(1 ≤ 0 ∧ 0 < 1 + k) := by omega
      have hn20 : ¬(1 + w ≤ 0 ∧ 0 < 1 + w + k) := by omega
      by_cases hb : z ⟨0, by omega⟩ = true
      · simp only [hb, hn10, hn20, ↓reduceDIte, ↓reduceIte]
        by_cases hjx : j = ⟨1 + k, by omega⟩
        · subst hjx
          have hn1 : ¬(1 ≤ 1 + w + k ∧ 1 + w + k < 1 + k) := by omega
          have hn2 : ¬(1 + w ≤ 1 + w + k ∧ 1 + w + k < 1 + w + k) := by omega
          have hne : (⟨1 + k, by omega⟩ : Fin (1 + (w + w))) ≠ ⟨1 + w + k, by omega⟩ := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          have h1' : 1 ≤ 1 + k ∧ 1 + k < 1 + (k + 1) := by omega
          simp only [Function.update_of_ne hne, Function.update_self, hn1, hn2, h1', ↓reduceDIte]
          exact congrArg z (Fin.ext (by simp; omega))
        · by_cases hjy : j = ⟨1 + w + k, by omega⟩
          · subst hjy
            have hn1 : ¬(1 ≤ 1 + k ∧ 1 + k < 1 + k) := by omega
            have hn2 : ¬(1 + w ≤ 1 + k ∧ 1 + k < 1 + w + k) := by omega
            have hn1' : ¬(1 ≤ 1 + w + k ∧ 1 + w + k < 1 + (k + 1)) := by omega
            have h2' : 1 + w ≤ 1 + w + k ∧ 1 + w + k < 1 + w + (k + 1) := by omega
            simp only [Function.update_self, hn1, hn2, hn1', h2', ↓reduceDIte]
            exact congrArg z (Fin.ext (by simp; omega))
          · have hneq1 : j.val ≠ 1 + k := fun h => hjx (Fin.ext h)
            have hneq2 : j.val ≠ 1 + w + k := fun h => hjy (Fin.ext h)
            have hiff1 : (1 ≤ j.val ∧ j.val < 1 + (k + 1)) ↔ (1 ≤ j.val ∧ j.val < 1 + k) := by
              omega
            have hiff2 : (1 + w ≤ j.val ∧ j.val < 1 + w + (k + 1)) ↔
                (1 + w ≤ j.val ∧ j.val < 1 + w + k) := by omega
            simp only [Function.update_of_ne hjy, Function.update_of_ne hjx, hiff1, hiff2]
      · simp only [hb, Bool.false_eq_true, ↓reduceIte]
  have hfull := hstep w le_rfl
  have hpeq : stepPerm w le_rfl = cswapBlockPerm w := by
    ext z j
    simp only [stepPerm, cswapBlockPerm, Function.Involutive.toPerm, Equiv.coe_fn_mk]
    have h0 : (splitBitsEquiv 1 (w + w) z).1 0 = z ⟨0, by omega⟩ := by
      rw [splitBitsEquiv_fst]; rfl
    rw [h0]
    by_cases hb : z ⟨0, by omega⟩ = true
    · simp only [hb, ite_true]
      rw [appendBits_apply]
      by_cases hj0 : j.val < 1
      · have hn1 : ¬(1 ≤ j.val ∧ j.val < 1 + w) := by omega
        have hn2 : ¬(1 + w ≤ j.val ∧ j.val < 1 + w + w) := by omega
        simp only [hj0, hn1, hn2, ↓reduceDIte, splitBitsEquiv_fst]
        exact congrArg z (Fin.ext rfl)
      · simp only [hj0, ↓reduceDIte]
        rw [appendBits_apply]
        by_cases hj1 : j.val - 1 < w
        · have h1 : 1 ≤ j.val ∧ j.val < 1 + w := by omega
          simp only [hj1, h1, ↓reduceDIte, splitBitsEquiv_snd]
          exact congrArg z (Fin.ext (by simp [Fin.natAdd]; omega))
        · have hn1 : ¬(1 ≤ j.val ∧ j.val < 1 + w) := by omega
          have h2 : 1 + w ≤ j.val ∧ j.val < 1 + w + w := by omega
          simp only [hj1, hn1, h2, ↓reduceDIte, splitBitsEquiv_fst,
            splitBitsEquiv_snd]
          exact congrArg z (Fin.ext (by simp [Fin.natAdd]; omega))
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]
  simpa [cswapBlock, hpeq] using hfull

/-- Controlled swap of two `w`-qubit registers, tracing out the classical control bit `b`. -/
def cswapPair (w : ℕ) : QProg (1 + (w + w)) (w + w) :=
  ((cswapBlock w).comp (QProg.swap 1 (w + w))).comp (QProg.traceRight (w + w) 1)

theorem cost_cswapPair (w : ℕ) : (cswapPair w).cost = 5 * w + 2 := by
  simp only [cswapPair, cost_comp, cost_cswapBlock, cost_swap, cost_traceRight]
  omega

/-- On any quantum states `ρ₀, ρ₁`, `cswapPair w` swaps them iff control bit `b = true`. -/
theorem eval_cswapPair_joinState {w : ℕ} (b : Bool) (ρ₀ ρ₁ : QubitState w) :
    (cswapPair w).eval.applyState (joinState (basisState (fun _ : Fin 1 => b)) (joinState ρ₀ ρ₁)) =
      if b then joinState ρ₁ ρ₀ else joinState ρ₀ ρ₁ := by
  have hblk : (cswapBlock w).eval.applyState
      (joinState (basisState (fun _ : Fin 1 => b)) (joinState ρ₀ ρ₁)) =
      joinState (basisState (fun _ : Fin 1 => b))
        (if b then joinState ρ₁ ρ₀ else joinState ρ₀ ρ₁) := by
    rw [eval_cswapBlock, CPTPChannel.reindex_applyState]
    apply DensityState.ext; ext p q
    simp only [reindexState_mat, submatrix_apply, joinState_mat, kroneckerMap_apply,
      basisState_mat_apply]
    have hsym : ∀ z : Fin (1 + (w + w)) → Bool,
        (cswapBlockPerm w).symm z =
          if (splitBitsEquiv 1 (w + w) z).1 0 then
            appendBits (splitBitsEquiv 1 (w + w) z).1
              (appendBits (splitBitsEquiv w w (splitBitsEquiv 1 (w + w) z).2).2
                (splitBitsEquiv w w (splitBitsEquiv 1 (w + w) z).2).1)
          else z := fun z => rfl
    rw [hsym p, hsym q]
    by_cases hp : (splitBitsEquiv 1 (w + w) p).1 = (fun _ => b)
    · by_cases hq : (splitBitsEquiv 1 (w + w) q).1 = (fun _ => b)
      · have hp0 : (splitBitsEquiv 1 (w + w) p).1 0 = b := congrFun hp 0
        have hq0 : (splitBitsEquiv 1 (w + w) q).1 0 = b := congrFun hq 0
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, hp0, hq0, hp, hq, joinState_mat,
            submatrix_apply, kroneckerMap_apply]
        · simp only [↓reduceIte, hp0, hq0, splitBitsEquiv_appendBits, hp, hq, joinState_mat,
            submatrix_apply, kroneckerMap_apply]
          ring
      · have hq1 : (splitBitsEquiv 1 (w + w) (if (splitBitsEquiv 1 (w + w) q).1 0 = true then
            appendBits (splitBitsEquiv 1 (w + w) q).1
              (appendBits (splitBitsEquiv w w (splitBitsEquiv 1 (w + w) q).2).2
                (splitBitsEquiv w w (splitBitsEquiv 1 (w + w) q).2).1) else q)).1 =
            (splitBitsEquiv 1 (w + w) q).1 := by
          split_ifs <;> simp [splitBitsEquiv_appendBits]
        rw [hq1]
        simp [hq]
    · have hp1 : (splitBitsEquiv 1 (w + w) (if (splitBitsEquiv 1 (w + w) p).1 0 = true then
          appendBits (splitBitsEquiv 1 (w + w) p).1
            (appendBits (splitBitsEquiv w w (splitBitsEquiv 1 (w + w) p).2).2
              (splitBitsEquiv w w (splitBitsEquiv 1 (w + w) p).2).1) else p)).1 =
          (splitBitsEquiv 1 (w + w) p).1 := by
        split_ifs <;> simp [splitBitsEquiv_appendBits]
      rw [hp1]
      simp [hp]
  simp only [cswapPair, eval_comp, CPTPChannel.comp_applyState, hblk, eval_swap_joinState,
    eval_traceRight_joinState]

/-- Quantum multiplexer on `w`-qubit registers: given `(|b⟩, ρ₀, ρ₁)`, outputs `ρ_b` on `w`
qubits. -/
def cswapSelect (w : ℕ) : QProg (1 + (w + w)) w :=
  (cswapPair w).comp (QProg.traceRight w w)

theorem cost_cswapSelect (w : ℕ) : (cswapSelect w).cost = 6 * w + 2 := by
  simp only [cswapSelect, cost_comp, cost_cswapPair, cost_traceRight]
  omega

/-- On any quantum states `ρ₀, ρ₁`, `cswapSelect w` outputs `if b then ρ₁ else ρ₀`. -/
theorem eval_cswapSelect_joinState {w : ℕ} (b : Bool) (ρ₀ ρ₁ : QubitState w) :
    (cswapSelect w).eval.applyState
        (joinState (basisState (fun _ : Fin 1 => b)) (joinState ρ₀ ρ₁)) =
      if b then ρ₁ else ρ₀ := by
  simp only [cswapSelect, eval_comp, CPTPChannel.comp_applyState, eval_cswapPair_joinState]
  cases b <;> simp

end QProg

/-! ### Multi-Query Adaptive Adversaries and Hybrid Lifts for IND-CPA and Pseudorandomness -/

/-- A non-uniform QPT oracle adversary making `q n` adaptive classical queries to an oracle
`O : (Fin (qIn n) → Bool) → QubitState (qOut n)` and outputting 1 decision qubit. -/
structure MultiQueryAdversary (qIn qOut : ℕ → ℕ) : Type where
  /-- Number of adaptive oracle queries. -/
  q : ℕ → ℕ
  /-- Polynomial bound on query count. -/
  polyQ : PolynomiallyBounded q
  /-- Internal quantum workspace width. -/
  stateQ : ℕ → ℕ
  /-- Polynomial bound on workspace width. -/
  polyState : PolynomiallyBounded stateQ
  /-- Initial workspace state (including non-uniform quantum advice). -/
  initState : ∀ n, QubitState (stateQ n)
  /-- Step `i` preparing query `i` and residual workspace. -/
  step : ∀ n, Fin (q n) → QProg (stateQ n) (qIn n + stateQ n)
  /-- Step `i` absorbing oracle response `i` into the workspace. -/
  merge : ∀ n, Fin (q n) → QProg (qOut n + stateQ n) (stateQ n)
  /-- Final step producing 1 decision qubit. -/
  finish : ∀ n, QProg (stateQ n) 1
  /-- Polynomial bound on total gate/operation cost. -/
  polyCost : PolynomiallyBounded fun n =>
    (∑ i : Fin (q n), ((step n i).cost + (merge n i).cost)) + (finish n).cost

namespace MultiQueryAdversary

/-- Execute `B` with per-query oracles `O : Fin (B.q n) → ...`. -/
noncomputable def runSeq {qIn qOut : ℕ → ℕ} (B : MultiQueryAdversary qIn qOut) (n : ℕ)
    (O : Fin (B.q n) → (Fin (qIn n) → Bool) → QubitState (qOut n)) : QubitState 1 :=
  (B.finish n).eval.applyState
    (TwoPhaseOracleAdversary.runRounds (B.q n) (B.step n) (B.merge n) O (B.initState n))

/-- Equation lemma for `MultiQueryAdversary.runSeq`. -/
theorem runSeq_eq {qIn qOut : ℕ → ℕ} (B : MultiQueryAdversary qIn qOut) (n : ℕ)
    (O : Fin (B.q n) → (Fin (qIn n) → Bool) → QubitState (qOut n)) :
    B.runSeq n O =
      (B.finish n).eval.applyState
        (TwoPhaseOracleAdversary.runRounds (B.q n) (B.step n) (B.merge n) O (B.initState n)) := by
  rfl

/-- Execute `B` with a stationary oracle `O`. -/
noncomputable def run {qIn qOut : ℕ → ℕ} (B : MultiQueryAdversary qIn qOut) (n : ℕ)
    (O : (Fin (qIn n) → Bool) → QubitState (qOut n)) : QubitState 1 :=
  B.runSeq n (fun _ => O)

/-- Equation lemma for `MultiQueryAdversary.run`. -/
theorem run_eq {qIn qOut : ℕ → ℕ} (B : MultiQueryAdversary qIn qOut) (n : ℕ)
    (O : (Fin (qIn n) → Bool) → QubitState (qOut n)) :
    B.run n O = B.runSeq n (fun _ => O) := by
  rfl

/-- Splitting identity for `runRounds` at query index `a` inside `a + 1 + b` rounds. -/
theorem runRounds_split {qIn qOut stateQ : ℕ} (a b : ℕ)
    (step : Fin (a + 1 + b) → QProg stateQ (qIn + stateQ))
    (merge : Fin (a + 1 + b) → QProg (qOut + stateQ) stateQ)
    (O : Fin (a + 1 + b) → (Fin qIn → Bool) → QubitState qOut)
    (ρ : QubitState stateQ) :
    TwoPhaseOracleAdversary.runRounds (a + 1 + b) step merge O ρ =
      TwoPhaseOracleAdversary.runRounds b
        (fun j => step ⟨a + 1 + j.val, by omega⟩)
        (fun j => merge ⟨a + 1 + j.val, by omega⟩)
        (fun j => O ⟨a + 1 + j.val, by omega⟩)
        ((merge ⟨a, by omega⟩).eval.applyState
          ((classicalOracleStep (stateQ := stateQ) (O ⟨a, by omega⟩)).applyState
            ((step ⟨a, by omega⟩).eval.applyState
              (TwoPhaseOracleAdversary.runRounds a
                (fun i => step ⟨i.val, by omega⟩)
                (fun i => merge ⟨i.val, by omega⟩)
                (fun i => O ⟨i.val, by omega⟩) ρ)))) := by
  induction b with
  | zero =>
    rw [TwoPhaseOracleAdversary.runRounds_zero, TwoPhaseOracleAdversary.runRounds_succ]
    rfl
  | succ b ih =>
    change TwoPhaseOracleAdversary.runRounds ((a + 1 + b) + 1) step merge O ρ = _
    rw [TwoPhaseOracleAdversary.runRounds_succ (a + 1 + b),
      TwoPhaseOracleAdversary.runRounds_succ b]
    have hprev := ih (fun i => step i.castSucc) (fun i => merge i.castSucc) (fun i => O i.castSucc)
    simpa only [Fin.castSucc_mk, Fin.val_castSucc, Fin.last] using congrArg
      (fun τ => (merge ⟨a + 1 + b, by omega⟩).eval.applyState
        ((classicalOracleStep (stateQ := stateQ) (O ⟨a + 1 + b, by omega⟩)).applyState
          ((step ⟨a + 1 + b, by omega⟩).eval.applyState τ))) hprev

/-- Congruence of `runRounds` when changing `k₁ = k₂` along an equality. -/
theorem runRounds_congr_len {qIn qOut stateQ : ℕ} {k₁ k₂ : ℕ} (hk : k₁ = k₂)
    (step₁ : Fin k₁ → QProg stateQ (qIn + stateQ))
    (merge₁ : Fin k₁ → QProg (qOut + stateQ) stateQ)
    (O₁ : Fin k₁ → (Fin qIn → Bool) → QubitState qOut)
    (step₂ : Fin k₂ → QProg stateQ (qIn + stateQ))
    (merge₂ : Fin k₂ → QProg (qOut + stateQ) stateQ)
    (O₂ : Fin k₂ → (Fin qIn → Bool) → QubitState qOut)
    (hstep : ∀ i : Fin k₁, step₁ i = step₂ (finCongr hk i))
    (hmerge : ∀ i : Fin k₁, merge₁ i = merge₂ (finCongr hk i))
    (hO : ∀ i : Fin k₁, O₁ i = O₂ (finCongr hk i))
    (ρ : QubitState stateQ) :
    TwoPhaseOracleAdversary.runRounds k₁ step₁ merge₁ O₁ ρ =
      TwoPhaseOracleAdversary.runRounds k₂ step₂ merge₂ O₂ ρ := by
  subst hk
  have hs : step₁ = step₂ := funext fun i => hstep i
  have hm : merge₁ = merge₂ := funext fun i => hmerge i
  have ho : O₁ = O₂ := funext fun i => hO i
  subst hs; subst hm; subst ho; rfl

end MultiQueryAdversary

namespace QuantumEncScheme

/-- Many-query left-vs-right indistinguishability from single-challenge reusable IND-CPA security
(via a standard `Q(λ)`-step hybrid over queries). -/
theorem IsReusableINDCPA.multiChallenge_negligible {S : QuantumEncScheme}
    (hsec : S.IsReusableINDCPA)
    (B : MultiQueryAdversary (fun n => S.ℓ_m n + S.ℓ_m n) S.ℓ_ct) :
    ∃ ε : ℕ → ℝ≥0, Negligible ε ∧ ∀ n,
      |(∑ p : (Fin (S.ℓ_ek n) → Bool) × (Fin (S.ℓ_dk n) → Bool), (S.genDist n p).toReal *
          (measureFirstBit (by omega) (B.run n fun mm =>
            S.encState n p.1 (splitBitsEquiv (S.ℓ_m n) (S.ℓ_m n) mm).2) true).toReal) -
       (∑ p : (Fin (S.ℓ_ek n) → Bool) × (Fin (S.ℓ_dk n) → Bool), (S.genDist n p).toReal *
          (measureFirstBit (by omega) (B.run n fun mm =>
            S.encState n p.1 (splitBitsEquiv (S.ℓ_m n) (S.ℓ_m n) mm).1) true).toReal)|
        ≤ (ε n : ℝ) := by
  let hyb (n k : ℕ) : ℝ :=
    ∑ p : (Fin (S.ℓ_ek n) → Bool) × (Fin (S.ℓ_dk n) → Bool), (S.genDist n p).toReal *
      (measureFirstBit (by omega) (B.runSeq n fun i mm =>
        if i.val < k then S.encState n p.1 (splitBitsEquiv (S.ℓ_m n) (S.ℓ_m n) mm).2
        else S.encState n p.1 (splitBitsEquiv (S.ℓ_m n) (S.ℓ_m n) mm).1) true).toReal
  -- For each `n` with `0 < B.q n`, pick `j* n < B.q n` maximizing `|hyb n (j + 1) - hyb n j|`.
  have hex : ∀ n, ∃ j : ℕ,
      (0 < B.q n → j < B.q n) ∧
      |hyb n (B.q n) - hyb n 0| ≤ (B.q n : ℝ) * |hyb n (j + 1) - hyb n j| := by
    intro n
    by_cases hq : 0 < B.q n
    · have hne : (Finset.univ : Finset (Fin (B.q n))).Nonempty := ⟨⟨0, hq⟩, Finset.mem_univ _⟩
      obtain ⟨j, _, hjmax⟩ := Finset.exists_max_image Finset.univ
        (fun i : Fin (B.q n) => |hyb n (i.val + 1) - hyb n i.val|) hne
      refine ⟨j.val, fun _ => j.isLt, ?_⟩
      have htel : hyb n (B.q n) - hyb n 0 =
          ∑ i : Fin (B.q n), (hyb n (i.val + 1) - hyb n i.val) := by
        have hgo : ∀ m : ℕ, hyb n m - hyb n 0 =
            ∑ i : Fin m, (hyb n (i.val + 1) - hyb n i.val) := by
          intro m; induction m with
          | zero => simp
          | succ m ih =>
            rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; linarith
        exact hgo (B.q n)
      rw [htel]
      calc |∑ i : Fin (B.q n), (hyb n (i.val + 1) - hyb n i.val)|
          ≤ ∑ i : Fin (B.q n), |hyb n (i.val + 1) - hyb n i.val| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin (B.q n), |hyb n (j.val + 1) - hyb n j.val| :=
            Finset.sum_le_sum fun i _ => hjmax i (Finset.mem_univ i)
        _ = (B.q n : ℝ) * |hyb n (j.val + 1) - hyb n j.val| := by simp
    · have hq0 : B.q n = 0 := by omega
      exact ⟨0, fun h => absurd h hq, by simp [hq0]⟩
  choose jStar hjLt hjBd using hex
  -- Single-challenge IND-CPA adversary splitting `B` at query `jStar n`.
  let swapM (n : ℕ) : Fin (S.ℓ_m n + S.ℓ_m n) ≃ Fin (S.ℓ_m n + S.ℓ_m n) :=
    (finSumFinEquiv.symm.trans
      (Equiv.sumComm (Fin (S.ℓ_m n)) (Fin (S.ℓ_m n)))).trans finSumFinEquiv
  let takeR (n : ℕ) : QProg (S.ℓ_m n + S.ℓ_m n) (S.ℓ_m n) :=
    (QProg.reindex (swapM n)).comp (QProg.traceRight (S.ℓ_m n) (S.ℓ_m n))
  let takeL (n : ℕ) : QProg (S.ℓ_m n + S.ℓ_m n) (S.ℓ_m n) :=
    QProg.traceRight (S.ℓ_m n) (S.ℓ_m n)
  let C : TwoPhaseOracleAdversary S.ℓ_m S.ℓ_ct (fun n => S.ℓ_m n + S.ℓ_m n) S.ℓ_ct (fun _ => 1) :=
    { q₁ := fun n => if 0 < B.q n then jStar n else 0
      q₂ := fun n => if 0 < B.q n then B.q n - 1 - jStar n else 0
      polyQ₁ := B.polyQ.mono_of_le fun n => by
        split_ifs with h
        · exact Nat.le_of_lt (hjLt n h)
        · exact Nat.zero_le _
      polyQ₂ := B.polyQ.mono_of_le fun n => by
        split_ifs
        · exact Nat.le_trans (Nat.sub_le _ _) (Nat.sub_le _ _)
        · exact Nat.zero_le _
      stateQ := B.stateQ
      polyState := B.polyState
      initState := B.initState
      preStep := fun n i =>
        if h : 0 < B.q n then
          have hi : i.val < B.q n := by
            have h1 : i.val < jStar n := by simpa [h] using i.isLt
            exact lt_trans h1 (hjLt n h)
          (B.step n ⟨i.val, hi⟩).comp ((takeR n).onLeft (B.stateQ n))
        else
          (QProg.appendZero (B.stateQ n) (S.ℓ_m n)).comp (QProg.swap (B.stateQ n) (S.ℓ_m n))
      preMerge := fun n i =>
        if h : 0 < B.q n then
          have hi : i.val < B.q n := by
            have h1 : i.val < jStar n := by simpa [h] using i.isLt
            exact lt_trans h1 (hjLt n h)
          B.merge n ⟨i.val, hi⟩
        else
          (QProg.swap (S.ℓ_ct n) (B.stateQ n)).comp (QProg.traceRight (B.stateQ n) (S.ℓ_ct n))
      preFinish := fun n =>
        if h : 0 < B.q n then B.step n ⟨jStar n, hjLt n h⟩
        else (QProg.appendZero (B.stateQ n) (S.ℓ_m n + S.ℓ_m n)).comp
          (QProg.swap (B.stateQ n) (S.ℓ_m n + S.ℓ_m n))
      postInit := fun n =>
        if h : 0 < B.q n then B.merge n ⟨jStar n, hjLt n h⟩
        else (QProg.swap (S.ℓ_ct n) (B.stateQ n)).comp (QProg.traceRight (B.stateQ n) (S.ℓ_ct n))
      postStep := fun n j =>
        if h : 0 < B.q n then
          have hj : jStar n + 1 + j.val < B.q n := by
            have h1 : j.val < B.q n - 1 - jStar n := by simpa [h] using j.isLt
            have h2 := hjLt n h
            omega
          (B.step n ⟨jStar n + 1 + j.val, hj⟩).comp ((takeL n).onLeft (B.stateQ n))
        else
          (QProg.appendZero (B.stateQ n) (S.ℓ_m n)).comp (QProg.swap (B.stateQ n) (S.ℓ_m n))
      postMerge := fun n j =>
        if h : 0 < B.q n then
          have hj : jStar n + 1 + j.val < B.q n := by
            have h1 : j.val < B.q n - 1 - jStar n := by simpa [h] using j.isLt
            have h2 := hjLt n h
            omega
          B.merge n ⟨jStar n + 1 + j.val, hj⟩
        else
          (QProg.swap (S.ℓ_ct n) (B.stateQ n)).comp (QProg.traceRight (B.stateQ n) (S.ℓ_ct n))
      postFinish := B.finish
      polyCost := by
        have hbound : PolynomiallyBounded fun n =>
            ((∑ i : Fin (B.q n), ((B.step n i).cost + (B.merge n i).cost)) + (B.finish n).cost) +
            B.q n * (3 * S.ℓ_m n) + (4 * S.ℓ_m n + 2 * B.stateQ n + 2 * S.ℓ_ct n) :=
          (B.polyCost.add (B.polyQ.mul ((PolynomiallyBounded.const 3).mul S.polyM))).add
            ((((PolynomiallyBounded.const 4).mul S.polyM).add
              ((PolynomiallyBounded.const 2).mul B.polyState)).add
              ((PolynomiallyBounded.const 2).mul S.polyCt))
        refine hbound.mono_of_le fun n => ?_
        by_cases h : 0 < B.q n
        · have hj := hjLt n h
          have hsplit : jStar n + 1 + (B.q n - 1 - jStar n) = B.q n := by omega
          have h1 : (∑ i : Fin (if 0 < B.q n then jStar n else 0),
              ((if h' : 0 < B.q n then
                  (B.step n ⟨i.val, lt_trans (by simpa [h'] using i.isLt) (hjLt n h')⟩).comp
                    ((takeR n).onLeft (B.stateQ n))
                else (QProg.appendZero (B.stateQ n) (S.ℓ_m n)).comp
                  (QProg.swap (B.stateQ n) (S.ℓ_m n))).cost +
               (if h' : 0 < B.q n then
                  B.merge n ⟨i.val, lt_trans (by simpa [h'] using i.isLt) (hjLt n h')⟩
                else (QProg.swap (S.ℓ_ct n) (B.stateQ n)).comp
                  (QProg.traceRight (B.stateQ n) (S.ℓ_ct n))).cost)) =
              (∑ i : Fin (jStar n),
                ((B.step n ⟨i.val, lt_trans i.isLt hj⟩).cost +
                 (B.merge n ⟨i.val, lt_trans i.isLt hj⟩).cost)) +
              jStar n * (3 * S.ℓ_m n) := by
            have hq1 : (if 0 < B.q n then jStar n else 0) = jStar n := by simp [h]
            have hcomp := (finCongr hq1.symm).sum_comp (fun x : Fin (if 0 < B.q n then
                jStar n else 0) =>
              ((if h' : 0 < B.q n then
                  (B.step n ⟨x.val, lt_trans (by simpa [h'] using x.isLt) (hjLt n h')⟩).comp
                    ((takeR n).onLeft (B.stateQ n))
                else (QProg.appendZero (B.stateQ n) (S.ℓ_m n)).comp
                  (QProg.swap (B.stateQ n) (S.ℓ_m n))).cost +
               (if h' : 0 < B.q n then
                  B.merge n ⟨x.val, lt_trans (by simpa [h'] using x.isLt) (hjLt n h')⟩
                else (QProg.swap (S.ℓ_ct n) (B.stateQ n)).comp
                  (QProg.traceRight (B.stateQ n) (S.ℓ_ct n))).cost))
            rw [← hcomp]
            calc ∑ i : Fin (jStar n), _
                = ∑ i : Fin (jStar n),
                    (((B.step n ⟨i.val, lt_trans i.isLt hj⟩).cost +
                      (B.merge n ⟨i.val, lt_trans i.isLt hj⟩).cost) + 3 * S.ℓ_m n) := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  simp only [h, ↓reduceDIte, QProg.cost_comp, QProg.cost_onLeft, takeR,
                    QProg.cost_reindex, QProg.cost_traceRight, finCongr_apply, Fin.val_cast]
                  omega
              _ = _ := by
                  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
                    Fintype.card_fin, smul_eq_mul]
          have h2 : (∑ j : Fin (if 0 < B.q n then B.q n - 1 - jStar n else 0),
              ((if h' : 0 < B.q n then
                  (B.step n ⟨jStar n + 1 + j.val, by
                    have h1 : j.val < B.q n - 1 - jStar n := by simpa [h'] using j.isLt
                    have h2 := hjLt n h'; omega⟩).comp ((takeL n).onLeft (B.stateQ n))
                else (QProg.appendZero (B.stateQ n) (S.ℓ_m n)).comp
                  (QProg.swap (B.stateQ n) (S.ℓ_m n))).cost +
               (if h' : 0 < B.q n then
                  B.merge n ⟨jStar n + 1 + j.val, by
                    have h1 : j.val < B.q n - 1 - jStar n := by simpa [h'] using j.isLt
                    have h2 := hjLt n h'; omega⟩
                else (QProg.swap (S.ℓ_ct n) (B.stateQ n)).comp
                  (QProg.traceRight (B.stateQ n) (S.ℓ_ct n))).cost)) ≤
              (∑ j : Fin (B.q n - 1 - jStar n),
                ((B.step n ⟨jStar n + 1 + j.val, by omega⟩).cost +
                 (B.merge n ⟨jStar n + 1 + j.val, by omega⟩).cost)) +
              (B.q n - 1 - jStar n) * (3 * S.ℓ_m n) := by
            have hq2 : (if 0 < B.q n then B.q n - 1 - jStar n else 0) = B.q n - 1 - jStar n := by
              simp [h]
            have hcomp := (finCongr hq2.symm).sum_comp (fun x : Fin (if 0 < B.q n then
                B.q n - 1 - jStar n else 0) =>
              ((if h' : 0 < B.q n then
                  (B.step n ⟨jStar n + 1 + x.val, by
                    have h1 : x.val < B.q n - 1 - jStar n := by simpa [h'] using x.isLt
                    have h2 := hjLt n h'; omega⟩).comp ((takeL n).onLeft (B.stateQ n))
                else (QProg.appendZero (B.stateQ n) (S.ℓ_m n)).comp
                  (QProg.swap (B.stateQ n) (S.ℓ_m n))).cost +
               (if h' : 0 < B.q n then
                  B.merge n ⟨jStar n + 1 + x.val, by
                    have h1 : x.val < B.q n - 1 - jStar n := by simpa [h'] using x.isLt
                    have h2 := hjLt n h'; omega⟩
                else (QProg.swap (S.ℓ_ct n) (B.stateQ n)).comp
                  (QProg.traceRight (B.stateQ n) (S.ℓ_ct n))).cost))
            rw [← hcomp]
            calc ∑ j : Fin (B.q n - 1 - jStar n), _
                ≤ ∑ j : Fin (B.q n - 1 - jStar n),
                    (((B.step n ⟨jStar n + 1 + j.val, by omega⟩).cost +
                      (B.merge n ⟨jStar n + 1 + j.val, by omega⟩).cost) + 3 * S.ℓ_m n) := by
                  refine Finset.sum_le_sum fun j _ => ?_
                  simp only [h, ↓reduceDIte, QProg.cost_comp, QProg.cost_onLeft, takeL,
                    QProg.cost_traceRight, finCongr_apply, Fin.val_cast]
                  omega
              _ = _ := by
                  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
                    Fintype.card_fin, smul_eq_mul]
          have hparts : (∑ i : Fin (jStar n),
                ((B.step n ⟨i.val, lt_trans i.isLt hj⟩).cost +
                 (B.merge n ⟨i.val, lt_trans i.isLt hj⟩).cost)) +
              ((B.step n ⟨jStar n, hj⟩).cost + (B.merge n ⟨jStar n, hj⟩).cost) +
              (∑ j : Fin (B.q n - 1 - jStar n),
                ((B.step n ⟨jStar n + 1 + j.val, by omega⟩).cost +
                 (B.merge n ⟨jStar n + 1 + j.val, by omega⟩).cost)) =
              ∑ i : Fin (B.q n), ((B.step n i).cost + (B.merge n i).cost) := by
            rw [← (finCongr hsplit).sum_comp]
            rw [Fin.sum_univ_add, Fin.sum_univ_castSucc]
            simp only [Fin.castAdd_mk, Fin.last]
            rfl
          have hmul : jStar n * (3 * S.ℓ_m n) + (B.q n - 1 - jStar n) * (3 * S.ℓ_m n) ≤
              B.q n * (3 * S.ℓ_m n) := by
            rw [← Nat.add_mul]
            exact Nat.mul_le_mul_right _ (by omega)
          rw [h1]
          simp only [h, ↓reduceDIte] at h2 ⊢
          omega
        · rw [Finset.sum_eq_zero (fun i _ => by have hi := i.isLt; simp [h] at hi),
            Finset.sum_eq_zero (fun j _ => by have hj' := j.isLt; simp [h] at hj')]
          simp only [h, ↓reduceDIte, QProg.cost_comp, QProg.cost_appendZero,
            QProg.cost_swap, QProg.cost_traceRight]
          omega }
  -- `takeR`/`takeL` composed with `classicalOracleStep` matches left/right projections.
  have htakeR_ch : ∀ (n : ℕ) (O : (Fin (S.ℓ_m n) → Bool) → QubitState (S.ℓ_ct n)),
      (classicalOracleStep (stateQ := B.stateQ n) O).comp ((takeR n).onLeft (B.stateQ n)).eval =
        classicalOracleStep (stateQ := B.stateQ n)
          (fun mm => O (splitBitsEquiv (S.ℓ_m n) (S.ℓ_m n) mm).2) := by
    intro n O
    apply CPTPChannel.ext; ext M a b'
    simp only [takeR, QProg.eval_onLeft, QProg.eval_comp, QProg.eval_traceRight,
      QProg.eval_reindex, CPTPChannel.comp_toLinearMap, LinearMap.comp_apply,
      classicalOracleStep_toLinearMap_apply, CPTPChannel.reindex_toLinearMap_apply,
      CPTPChannel.onLeft_toLinearMap_apply, CPTPChannel.partialTraceRight_toLinearMap,
      partialTraceRight_apply, Equiv.symm_symm, splitBitsEquiv_symm_apply]
    rw [← (splitBitsEquiv (S.ℓ_m n) (S.ℓ_m n)).symm.sum_comp, Fintype.sum_prod_type,
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun m₂ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m₁ _ => ?_
    have hsw : (bitEquiv (swapM n)).symm (appendBits m₂ m₁) = appendBits m₁ m₂ := by
      ext j
      simp only [bitEquiv_symm_apply, swapM, Equiv.trans_apply, Equiv.sumComm_apply]
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · simp only [finSumFinEquiv_symm_apply_castAdd, Sum.swap_inl, finSumFinEquiv_apply_right]
        rw [appendBits_snd, appendBits_fst]
      · simp only [finSumFinEquiv_symm_apply_natAdd, Sum.swap_inr, finSumFinEquiv_apply_left]
        rw [appendBits_fst, appendBits_snd]
    simp only [splitBitsEquiv_appendBits, hsw, splitBitsEquiv_symm_apply, Matrix.of_apply]
  have htakeL_ch : ∀ (n : ℕ) (O : (Fin (S.ℓ_m n) → Bool) → QubitState (S.ℓ_ct n)),
      (classicalOracleStep (stateQ := B.stateQ n) O).comp ((takeL n).onLeft (B.stateQ n)).eval =
        classicalOracleStep (stateQ := B.stateQ n)
          (fun mm => O (splitBitsEquiv (S.ℓ_m n) (S.ℓ_m n) mm).1) := by
    intro n O
    apply CPTPChannel.ext; ext M a b'
    simp only [takeL, QProg.eval_onLeft, QProg.eval_traceRight, CPTPChannel.comp_toLinearMap,
      LinearMap.comp_apply, classicalOracleStep_toLinearMap_apply,
      CPTPChannel.reindex_toLinearMap_apply, CPTPChannel.onLeft_toLinearMap_apply,
      CPTPChannel.partialTraceRight_toLinearMap, partialTraceRight_apply, Equiv.symm_symm,
      splitBitsEquiv_symm_apply]
    rw [← (splitBitsEquiv (S.ℓ_m n) (S.ℓ_m n)).symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun m₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m₂ _ => ?_
    simp [splitBitsEquiv_symm_apply]
  have hC_eq : ∀ (n : ℕ) (hq : 0 < B.q n) (ek : Fin (S.ℓ_ek n) → Bool) (b : Bool),
      C.runTwoPhase n (S.encState n ek) (fun mm => S.encState n ek
        (if b then (splitBitsEquiv (S.ℓ_m n) (S.ℓ_m n) mm).2
         else (splitBitsEquiv (S.ℓ_m n) (S.ℓ_m n) mm).1)) =
      B.runSeq n (fun i mm =>
        if i.val < (if b then jStar n + 1 else jStar n) then
          S.encState n ek (splitBitsEquiv (S.ℓ_m n) (S.ℓ_m n) mm).2
        else S.encState n ek (splitBitsEquiv (S.ℓ_m n) (S.ℓ_m n) mm).1) := by
    intro n hq ek b
    have hj := hjLt n hq
    have hsplit : jStar n + 1 + (B.q n - 1 - jStar n) = B.q n := by omega
    rw [TwoPhaseOracleAdversary.runTwoPhase_eq, TwoPhaseOracleAdversary.runTwoPhaseSeq_eq,
      MultiQueryAdversary.runSeq]
    congr 1
    rw [MultiQueryAdversary.runRounds_congr_len hsplit.symm
      (B.step n) (B.merge n) _
      (fun i => B.step n (finCongr hsplit i))
      (fun i => B.merge n (finCongr hsplit i))
      (fun i mm =>
        if (finCongr hsplit i).val < (if b then jStar n + 1 else jStar n) then
          S.encState n ek (splitBitsEquiv (S.ℓ_m n) (S.ℓ_m n) mm).2
        else S.encState n ek (splitBitsEquiv (S.ℓ_m n) (S.ℓ_m n) mm).1)
      (fun i => by simp) (fun i => by simp) (fun i => by simp)]
    rw [MultiQueryAdversary.runRounds_split (jStar n) (B.q n - 1 - jStar n)]
    have hrounds_comp : ∀ (k : ℕ) (st : Fin k → QProg (B.stateQ n) (S.ℓ_m n + S.ℓ_m n + B.stateQ n))
        (mg : Fin k → QProg (S.ℓ_ct n + B.stateQ n) (B.stateQ n))
        (projP : QProg (S.ℓ_m n + S.ℓ_m n) (S.ℓ_m n))
        (O : (Fin (S.ℓ_m n) → Bool) → QubitState (S.ℓ_ct n))
        (O' : (Fin (S.ℓ_m n + S.ℓ_m n) → Bool) → QubitState (S.ℓ_ct n))
        (hch : (classicalOracleStep (stateQ := B.stateQ n) O).comp
            (projP.onLeft (B.stateQ n)).eval =
          classicalOracleStep (stateQ := B.stateQ n) O')
        (ρ : QubitState (B.stateQ n)),
        TwoPhaseOracleAdversary.runRounds k (fun i => (st i).comp (projP.onLeft (B.stateQ n))) mg
          (fun _ => O) ρ =
        TwoPhaseOracleAdversary.runRounds k st mg (fun _ => O') ρ := by
      intro k st mg projP O O' hch ρ
      induction k with
      | zero => rw [TwoPhaseOracleAdversary.runRounds_zero, TwoPhaseOracleAdversary.runRounds_zero]
      | succ k ih =>
        rw [TwoPhaseOracleAdversary.runRounds_succ, TwoPhaseOracleAdversary.runRounds_succ]
        simp only [QProg.eval_comp, CPTPChannel.comp_applyState]
        rw [ih (fun i => st i.castSucc) (fun i => mg i.castSucc)]
        rw [← CPTPChannel.comp_applyState (classicalOracleStep (stateQ := B.stateQ n) O), hch]
    have hpre : TwoPhaseOracleAdversary.runRounds (C.q₁ n) (C.preStep n) (C.preMerge n)
          (fun _ => S.encState n ek) (C.initState n) =
        TwoPhaseOracleAdversary.runRounds (jStar n)
          (fun i => B.step n (finCongr hsplit ⟨i.val, by omega⟩))
          (fun i => B.merge n (finCongr hsplit ⟨i.val, by omega⟩))
          (fun i mm =>
            if (finCongr hsplit ⟨i.val, by omega⟩).val < (if b then jStar n + 1 else jStar n) then
              S.encState n ek (splitBitsEquiv (S.ℓ_m n) (S.ℓ_m n) mm).2
            else S.encState n ek (splitBitsEquiv (S.ℓ_m n) (S.ℓ_m n) mm).1)
          (B.initState n) := by
      have hq1 : C.q₁ n = jStar n := by simp [C, hq]
      rw [MultiQueryAdversary.runRounds_congr_len hq1
        (C.preStep n) (C.preMerge n) _
        (fun i => (B.step n ⟨i.val, lt_trans i.isLt hj⟩).comp ((takeR n).onLeft (B.stateQ n)))
        (fun i => B.merge n ⟨i.val, lt_trans i.isLt hj⟩)
        (fun _ => S.encState n ek)
        (fun i => by simp [C, hq]) (fun i => by simp [C, hq]) (fun _ => rfl)]
      rw [hrounds_comp _ _ _ (takeR n) (S.encState n ek)
        (fun mm => S.encState n ek (splitBitsEquiv (S.ℓ_m n) (S.ℓ_m n) mm).2)
        (htakeR_ch n (S.encState n ek))]
      refine MultiQueryAdversary.runRounds_congr_len rfl _ _ _ _ _ _
        (fun _ => rfl) (fun _ => rfl) (fun i => ?_) _
      funext mm
      have hlt : (finCongr hsplit ⟨i.val, by omega⟩).val <
          (if b then jStar n + 1 else jStar n) := by
        cases b <;> simp
      simp only [finCongr_refl, Equiv.refl_apply, hlt, ↓reduceIte]
    have hmid : (C.postInit n).eval.applyState
          ((classicalOracleStep (stateQ := B.stateQ n) (fun mm => S.encState n ek
            (if b then (splitBitsEquiv (S.ℓ_m n) (S.ℓ_m n) mm).2
             else (splitBitsEquiv (S.ℓ_m n) (S.ℓ_m n) mm).1))).applyState
            ((C.preFinish n).eval.applyState
              (TwoPhaseOracleAdversary.runRounds (C.q₁ n) (C.preStep n) (C.preMerge n)
                (fun _ => S.encState n ek) (C.initState n)))) =
        (B.merge n (finCongr hsplit ⟨jStar n, by omega⟩)).eval.applyState
          ((classicalOracleStep (stateQ := B.stateQ n) (fun mm =>
            if (finCongr hsplit ⟨jStar n, by omega⟩).val < (if b then jStar n + 1 else jStar n) then
              S.encState n ek (splitBitsEquiv (S.ℓ_m n) (S.ℓ_m n) mm).2
            else S.encState n ek (splitBitsEquiv (S.ℓ_m n) (S.ℓ_m n) mm).1)).applyState
            ((B.step n (finCongr hsplit ⟨jStar n, by omega⟩)).eval.applyState
              (TwoPhaseOracleAdversary.runRounds (jStar n)
                (fun i => B.step n (finCongr hsplit ⟨i.val, by omega⟩))
                (fun i => B.merge n (finCongr hsplit ⟨i.val, by omega⟩))
                (fun i mm =>
                  if (finCongr hsplit ⟨i.val, by omega⟩).val <
                      (if b then jStar n + 1 else jStar n) then
                    S.encState n ek (splitBitsEquiv (S.ℓ_m n) (S.ℓ_m n) mm).2
                  else S.encState n ek (splitBitsEquiv (S.ℓ_m n) (S.ℓ_m n) mm).1)
                (B.initState n)))) := by
      rw [hpre]
      simp only [C, hq, ↓reduceDIte]
      have hcond : (fun mm => S.encState n ek
          (if b then (splitBitsEquiv (S.ℓ_m n) (S.ℓ_m n) mm).2
           else (splitBitsEquiv (S.ℓ_m n) (S.ℓ_m n) mm).1)) =
          (fun mm => if (finCongr hsplit ⟨jStar n, by omega⟩).val <
              (if b then jStar n + 1 else jStar n) then
            S.encState n ek (splitBitsEquiv (S.ℓ_m n) (S.ℓ_m n) mm).2
          else S.encState n ek (splitBitsEquiv (S.ℓ_m n) (S.ℓ_m n) mm).1) := by
        funext mm; cases b <;> simp
      rw [hcond]
      rfl
    rw [hmid]
    have hq2 : C.q₂ n = B.q n - 1 - jStar n := by simp [C, hq]
    rw [MultiQueryAdversary.runRounds_congr_len hq2
      (C.postStep n) (C.postMerge n) _
      (fun j => (B.step n ⟨jStar n + 1 + j.val, by omega⟩).comp ((takeL n).onLeft (B.stateQ n)))
      (fun j => B.merge n ⟨jStar n + 1 + j.val, by omega⟩)
      (fun _ => S.encState n ek)
      (fun j => by simp [C, hq]) (fun j => by simp [C, hq]) (fun _ => rfl)]
    rw [hrounds_comp _ _ _ (takeL n) (S.encState n ek)
      (fun mm => S.encState n ek (splitBitsEquiv (S.ℓ_m n) (S.ℓ_m n) mm).1)
      (htakeL_ch n (S.encState n ek))]
    refine MultiQueryAdversary.runRounds_congr_len rfl _ _ _ _ _ _
      (fun _ => rfl) (fun _ => rfl) (fun j => ?_) _
    funext mm
    have hge : ¬((finCongr hsplit ⟨jStar n + 1 + j.val, by omega⟩).val <
        (if b then jStar n + 1 else jStar n)) := by
      cases b <;> simp <;> omega
    simp only [finCongr_refl, Equiv.refl_apply, hge, ↓reduceIte]
  obtain ⟨ε₀, hε₀, hb₀⟩ := hsec.distinguish_negligible C
  refine ⟨fun n => (B.q n : ℝ≥0) * ε₀ n, hε₀.polynomiallyBounded_mul B.polyQ, fun n => ?_⟩
  have hL : (∑ p : (Fin (S.ℓ_ek n) → Bool) × (Fin (S.ℓ_dk n) → Bool), (S.genDist n p).toReal *
      (measureFirstBit (by omega) (B.run n fun mm =>
        S.encState n p.1 (splitBitsEquiv (S.ℓ_m n) (S.ℓ_m n) mm).2) true).toReal) =
      hyb n (B.q n) := by
    refine Finset.sum_congr rfl fun p _ => ?_
    refine congrArg (fun ρ =>
      (S.genDist n p).toReal * (measureFirstBit (by omega) ρ true).toReal) ?_
    simp only [MultiQueryAdversary.run, MultiQueryAdversary.runSeq]
    refine congrArg (fun ρ => (B.finish n).eval.applyState ρ) ?_
    refine MultiQueryAdversary.runRounds_congr_len rfl _ _ _ _ _ _
      (fun _ => rfl) (fun _ => rfl) (fun i => by funext mm; simp [i.isLt]) _
  have hR : (∑ p : (Fin (S.ℓ_ek n) → Bool) × (Fin (S.ℓ_dk n) → Bool), (S.genDist n p).toReal *
      (measureFirstBit (by omega) (B.run n fun mm =>
        S.encState n p.1 (splitBitsEquiv (S.ℓ_m n) (S.ℓ_m n) mm).1) true).toReal) = hyb n 0 := by
    refine Finset.sum_congr rfl fun p _ => ?_
    refine congrArg (fun ρ =>
      (S.genDist n p).toReal * (measureFirstBit (by omega) ρ true).toReal) ?_
    simp only [MultiQueryAdversary.run, MultiQueryAdversary.runSeq]
    refine congrArg (fun ρ => (B.finish n).eval.applyState ρ) ?_
    refine MultiQueryAdversary.runRounds_congr_len rfl _ _ _ _ _ _
      (fun _ => rfl) (fun _ => rfl) (fun i => by funext mm; simp) _
  rw [hL, hR]
  by_cases hq : 0 < B.q n
  · have hC1 : |hyb n (jStar n + 1) - hyb n (jStar n)| ≤ (ε₀ n : ℝ) := by
      have h1 := hb₀ n
      have hT : (∑ p : (Fin (S.ℓ_ek n) → Bool) × (Fin (S.ℓ_dk n) → Bool), (S.genDist n p).toReal *
          (measureFirstBit (by omega) (C.runTwoPhase n (S.encState n p.1)
            (fun mm => S.encState n p.1 (splitBitsEquiv (S.ℓ_m n) (S.ℓ_m n) mm).2)) true).toReal) =
          hyb n (jStar n + 1) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        have := hC_eq n hq p.1 true
        simp only [ite_true] at this
        rw [this]
      have hF : (∑ p : (Fin (S.ℓ_ek n) → Bool) × (Fin (S.ℓ_dk n) → Bool), (S.genDist n p).toReal *
          (measureFirstBit (by omega) (C.runTwoPhase n (S.encState n p.1)
            (fun mm => S.encState n p.1 (splitBitsEquiv (S.ℓ_m n) (S.ℓ_m n) mm).1)) true).toReal) =
          hyb n (jStar n) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        have := hC_eq n hq p.1 false
        simp only [Bool.false_eq_true, ↓reduceIte] at this
        rw [this]
      rw [← hT, ← hF]; exact h1
    calc |hyb n (B.q n) - hyb n 0|
        ≤ (B.q n : ℝ) * |hyb n (jStar n + 1) - hyb n (jStar n)| := hjBd n
      _ ≤ (B.q n : ℝ) * (ε₀ n : ℝ) := mul_le_mul_of_nonneg_left hC1 (Nat.cast_nonneg _)
      _ = (((B.q n : ℝ≥0) * ε₀ n : ℝ≥0) : ℝ) := by push_cast; rfl
  · have hq0 : B.q n = 0 := by omega
    simp [hq0]

/-- Many-query real-vs-maximally-mixed indistinguishability from single-challenge pseudorandom
encryption security (via a `Q(λ)`-step hybrid over queries). -/
theorem IsPseudorandom.multiChallenge_negligible {S : QuantumEncScheme}
    (hpr : S.IsPseudorandom)
    (B : MultiQueryAdversary S.ℓ_m S.ℓ_ct) :
    ∃ ε : ℕ → ℝ≥0, Negligible ε ∧ ∀ n,
      |(∑ p : (Fin (S.ℓ_ek n) → Bool) × (Fin (S.ℓ_dk n) → Bool), (S.genDist n p).toReal *
          (measureFirstBit (by omega) (B.run n (S.encState n p.1)) true).toReal) -
       (∑ p : (Fin (S.ℓ_ek n) → Bool) × (Fin (S.ℓ_dk n) → Bool), (S.genDist n p).toReal *
          (measureFirstBit (by omega) (B.run n (fun _ => maxMixedQubits (S.ℓ_ct n))) true).toReal)|
        ≤ (ε n : ℝ) := by
  let hyb (n k : ℕ) : ℝ :=
    ∑ p : (Fin (S.ℓ_ek n) → Bool) × (Fin (S.ℓ_dk n) → Bool), (S.genDist n p).toReal *
      (measureFirstBit (by omega) (B.runSeq n fun i m =>
        if i.val < k then S.encState n p.1 m else maxMixedQubits (S.ℓ_ct n)) true).toReal
  have hex : ∀ n, ∃ j : ℕ,
      (0 < B.q n → j < B.q n) ∧
      |hyb n (B.q n) - hyb n 0| ≤ (B.q n : ℝ) * |hyb n (j + 1) - hyb n j| := by
    intro n
    by_cases hq : 0 < B.q n
    · have hne : (Finset.univ : Finset (Fin (B.q n))).Nonempty := ⟨⟨0, hq⟩, Finset.mem_univ _⟩
      obtain ⟨j, _, hjmax⟩ := Finset.exists_max_image Finset.univ
        (fun i : Fin (B.q n) => |hyb n (i.val + 1) - hyb n i.val|) hne
      refine ⟨j.val, fun _ => j.isLt, ?_⟩
      have htel : hyb n (B.q n) - hyb n 0 =
          ∑ i : Fin (B.q n), (hyb n (i.val + 1) - hyb n i.val) := by
        have hgo : ∀ m : ℕ, hyb n m - hyb n 0 =
            ∑ i : Fin m, (hyb n (i.val + 1) - hyb n i.val) := by
          intro m; induction m with
          | zero => simp
          | succ m ih =>
            rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; linarith
        exact hgo (B.q n)
      rw [htel]
      calc |∑ i : Fin (B.q n), (hyb n (i.val + 1) - hyb n i.val)|
          ≤ ∑ i : Fin (B.q n), |hyb n (i.val + 1) - hyb n i.val| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin (B.q n), |hyb n (j.val + 1) - hyb n j.val| :=
            Finset.sum_le_sum fun i _ => hjmax i (Finset.mem_univ i)
        _ = (B.q n : ℝ) * |hyb n (j.val + 1) - hyb n j.val| := by simp
    · have hq0 : B.q n = 0 := by omega
      exact ⟨0, fun h => absurd h hq, by simp [hq0]⟩
  choose jStar hjLt hjBd using hex
  -- Single-challenge PR adversary: pre-queries `< jStar n` go to the real `Enc` oracle, query
  -- `jStar n` is the PR challenge, and post-queries `> jStar n` are simulated locally using
  -- `prepareMaxMixed (S.ℓ_ct n)` inside `postFinish` (0 post-oracle queries needed!).
  let randOracleProg (n : ℕ) : QProg (S.ℓ_m n) (S.ℓ_ct n) :=
    (QProg.discard (S.ℓ_m n)).comp (QProg.prepareMaxMixed (S.ℓ_ct n))
  have hrand_eval : ∀ n (m : Fin (S.ℓ_m n) → Bool),
      (randOracleProg n).eval.applyState (basisState m) = maxMixedQubits (S.ℓ_ct n) := by
    intro n m
    simp only [randOracleProg, QProg.eval_comp, CPTPChannel.comp_applyState,
      QProg.eval_discard_applyState, QProg.eval_prepareMaxMixed]
  let C : TwoPhaseOracleAdversary S.ℓ_m S.ℓ_ct S.ℓ_m S.ℓ_ct (fun _ => 1) :=
    { q₁ := fun n => if 0 < B.q n then jStar n else 0
      q₂ := fun _ => 0
      polyQ₁ := B.polyQ.mono_of_le fun n => by
        split_ifs with h
        · exact Nat.le_of_lt (hjLt n h)
        · exact Nat.zero_le _
      polyQ₂ := PolynomiallyBounded.const 0
      stateQ := B.stateQ
      polyState := B.polyState
      initState := B.initState
      preStep := fun n i =>
        if h : 0 < B.q n then
          B.step n ⟨i.val, lt_trans (by simpa [h] using i.isLt) (hjLt n h)⟩
        else (QProg.appendZero (B.stateQ n) (S.ℓ_m n)).comp (QProg.swap (B.stateQ n) (S.ℓ_m n))
      preMerge := fun n i =>
        if h : 0 < B.q n then
          B.merge n ⟨i.val, lt_trans (by simpa [h] using i.isLt) (hjLt n h)⟩
        else (QProg.swap (S.ℓ_ct n) (B.stateQ n)).comp (QProg.traceRight (B.stateQ n) (S.ℓ_ct n))
      preFinish := fun n =>
        if h : 0 < B.q n then B.step n ⟨jStar n, hjLt n h⟩
        else (QProg.appendZero (B.stateQ n) (S.ℓ_m n)).comp (QProg.swap (B.stateQ n) (S.ℓ_m n))
      postInit := fun n =>
        if h : 0 < B.q n then B.merge n ⟨jStar n, hjLt n h⟩
        else (QProg.swap (S.ℓ_ct n) (B.stateQ n)).comp (QProg.traceRight (B.stateQ n) (S.ℓ_ct n))
      postStep := fun _ j => Fin.elim0 j
      postMerge := fun _ j => Fin.elim0 j
      postFinish := fun n =>
        if h : 0 < B.q n then
          (TwoPhaseOracleAdversary.compileRounds (B.q n - 1 - jStar n)
            (fun j => B.step n ⟨jStar n + 1 + j.val, by have := hjLt n h; omega⟩)
            (fun j => B.merge n ⟨jStar n + 1 + j.val, by have := hjLt n h; omega⟩)
            (fun _ => randOracleProg n)).comp (B.finish n)
        else B.finish n
      polyCost := by
        have hbound : PolynomiallyBounded fun n =>
            ((∑ i : Fin (B.q n), ((B.step n i).cost + (B.merge n i).cost)) + (B.finish n).cost) +
            B.q n * (3 * S.ℓ_m n + 4 * S.ℓ_ct n + 4) +
            (2 * S.ℓ_m n + 2 * B.stateQ n + 2 * S.ℓ_ct n) :=
          (B.polyCost.add (B.polyQ.mul ((((PolynomiallyBounded.const 3).mul S.polyM).add
            ((PolynomiallyBounded.const 4).mul S.polyCt)).add (PolynomiallyBounded.const 4)))).add
            ((((PolynomiallyBounded.const 2).mul S.polyM).add
              ((PolynomiallyBounded.const 2).mul B.polyState)).add
              ((PolynomiallyBounded.const 2).mul S.polyCt))
        refine hbound.mono_of_le fun n => ?_
        by_cases h : 0 < B.q n
        · have hj := hjLt n h
          have hsplit : jStar n + 1 + (B.q n - 1 - jStar n) = B.q n := by omega
          have h1 : (∑ i : Fin (if 0 < B.q n then jStar n else 0),
              ((if h' : 0 < B.q n then
                  B.step n ⟨i.val, lt_trans (by simpa [h'] using i.isLt) (hjLt n h')⟩
                else (QProg.appendZero (B.stateQ n) (S.ℓ_m n)).comp
                  (QProg.swap (B.stateQ n) (S.ℓ_m n))).cost +
               (if h' : 0 < B.q n then
                  B.merge n ⟨i.val, lt_trans (by simpa [h'] using i.isLt) (hjLt n h')⟩
                else (QProg.swap (S.ℓ_ct n) (B.stateQ n)).comp
                  (QProg.traceRight (B.stateQ n) (S.ℓ_ct n))).cost)) =
              ∑ i : Fin (jStar n),
                ((B.step n ⟨i.val, lt_trans i.isLt hj⟩).cost +
                 (B.merge n ⟨i.val, lt_trans i.isLt hj⟩).cost) := by
            have hq1 : (if 0 < B.q n then jStar n else 0) = jStar n := by simp [h]
            have hcomp := (finCongr hq1.symm).sum_comp (fun x : Fin (if 0 < B.q n then
                jStar n else 0) =>
              ((if h' : 0 < B.q n then
                  B.step n ⟨x.val, lt_trans (by simpa [h'] using x.isLt) (hjLt n h')⟩
                else (QProg.appendZero (B.stateQ n) (S.ℓ_m n)).comp
                  (QProg.swap (B.stateQ n) (S.ℓ_m n))).cost +
               (if h' : 0 < B.q n then
                  B.merge n ⟨x.val, lt_trans (by simpa [h'] using x.isLt) (hjLt n h')⟩
                else (QProg.swap (S.ℓ_ct n) (B.stateQ n)).comp
                  (QProg.traceRight (B.stateQ n) (S.ℓ_ct n))).cost))
            rw [← hcomp]
            refine Finset.sum_congr rfl fun i _ => by simp [h]
          have hrand_cost : (randOracleProg n).cost ≤ 2 * S.ℓ_m n + 4 * S.ℓ_ct n + 4 := by
            simp only [randOracleProg, QProg.cost_comp, QProg.cost_discard]
            have := QProg.cost_prepareMaxMixed (S.ℓ_ct n)
            omega
          have h2 : (TwoPhaseOracleAdversary.compileRounds (B.q n - 1 - jStar n)
              (fun j => B.step n ⟨jStar n + 1 + j.val, by omega⟩)
              (fun j => B.merge n ⟨jStar n + 1 + j.val, by omega⟩)
              (fun _ => randOracleProg n)).cost ≤
              (∑ j : Fin (B.q n - 1 - jStar n),
                ((B.step n ⟨jStar n + 1 + j.val, by omega⟩).cost +
                 (B.merge n ⟨jStar n + 1 + j.val, by omega⟩).cost)) +
              (B.q n - 1 - jStar n) * (3 * S.ℓ_m n + 4 * S.ℓ_ct n + 4) := by
            rw [TwoPhaseOracleAdversary.cost_compileRounds]
            calc ∑ j : Fin (B.q n - 1 - jStar n), _
                ≤ ∑ j : Fin (B.q n - 1 - jStar n),
                    (((B.step n ⟨jStar n + 1 + j.val, by omega⟩).cost +
                      (B.merge n ⟨jStar n + 1 + j.val, by omega⟩).cost) +
                     (3 * S.ℓ_m n + 4 * S.ℓ_ct n + 4)) :=
                  Finset.sum_le_sum fun j _ => by omega
              _ = _ := by
                  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
                    Fintype.card_fin, smul_eq_mul]
          have hparts : (∑ i : Fin (jStar n),
                ((B.step n ⟨i.val, lt_trans i.isLt hj⟩).cost +
                 (B.merge n ⟨i.val, lt_trans i.isLt hj⟩).cost)) +
              ((B.step n ⟨jStar n, hj⟩).cost + (B.merge n ⟨jStar n, hj⟩).cost) +
              (∑ j : Fin (B.q n - 1 - jStar n),
                ((B.step n ⟨jStar n + 1 + j.val, by omega⟩).cost +
                 (B.merge n ⟨jStar n + 1 + j.val, by omega⟩).cost)) =
              ∑ i : Fin (B.q n), ((B.step n i).cost + (B.merge n i).cost) := by
            rw [← (finCongr hsplit).sum_comp, Fin.sum_univ_add, Fin.sum_univ_castSucc]
            simp only [Fin.castAdd_mk, Fin.last]
            rfl
          have hmul : (B.q n - 1 - jStar n) * (3 * S.ℓ_m n + 4 * S.ℓ_ct n + 4) ≤
              B.q n * (3 * S.ℓ_m n + 4 * S.ℓ_ct n + 4) :=
            Nat.mul_le_mul_right _ (by omega)
          simp only [h, ↓reduceDIte, QProg.cost_comp, Finset.univ_eq_empty, Finset.sum_empty,
            add_zero] at h1 ⊢
          omega
        · rw [Finset.sum_eq_zero (fun i _ => by have hi := i.isLt; simp [h] at hi)]
          simp only [h, ↓reduceDIte, Finset.univ_eq_empty, Finset.sum_empty,
            QProg.cost_comp, QProg.cost_appendZero, QProg.cost_swap, QProg.cost_traceRight]
          omega }
  have hC_eq : ∀ (n : ℕ) (hq : 0 < B.q n) (ek : Fin (S.ℓ_ek n) → Bool) (b : Bool),
      C.runTwoPhase n (S.encState n ek)
        (if b then S.encState n ek else fun _ => maxMixedQubits (S.ℓ_ct n)) =
      B.runSeq n (fun i m =>
        if i.val < (if b then jStar n + 1 else jStar n) then S.encState n ek m
        else maxMixedQubits (S.ℓ_ct n)) := by
    intro n hq ek b
    have hj := hjLt n hq
    have hsplit : jStar n + 1 + (B.q n - 1 - jStar n) = B.q n := by omega
    rw [TwoPhaseOracleAdversary.runTwoPhase_eq, TwoPhaseOracleAdversary.runTwoPhaseSeq_eq,
      MultiQueryAdversary.runSeq]
    simp only [C, hq, ↓reduceDIte, TwoPhaseOracleAdversary.runRounds_zero, QProg.eval_comp,
      CPTPChannel.comp_applyState]
    congr 1
    rw [TwoPhaseOracleAdversary.eval_compileRounds_applyState _ _ _ _
      (fun _ _ => maxMixedQubits (S.ℓ_ct n)) (fun _ m => hrand_eval n m)]
    rw [MultiQueryAdversary.runRounds_congr_len hsplit.symm
      (B.step n) (B.merge n) _
      (fun i => B.step n (finCongr hsplit i))
      (fun i => B.merge n (finCongr hsplit i))
      (fun i m =>
        if (finCongr hsplit i).val < (if b then jStar n + 1 else jStar n) then S.encState n ek m
        else maxMixedQubits (S.ℓ_ct n))
      (fun i => by simp) (fun i => by simp) (fun i => by simp)]
    rw [MultiQueryAdversary.runRounds_split (jStar n) (B.q n - 1 - jStar n)]
    have hpre : TwoPhaseOracleAdversary.runRounds (if 0 < B.q n then jStar n else 0)
          (fun i => B.step n ⟨i.val, lt_trans (by simpa [hq] using i.isLt) (hjLt n hq)⟩)
          (fun i => B.merge n ⟨i.val, lt_trans (by simpa [hq] using i.isLt) (hjLt n hq)⟩)
          (fun _ => S.encState n ek) (B.initState n) =
        TwoPhaseOracleAdversary.runRounds (jStar n)
          (fun i => B.step n (finCongr hsplit ⟨i.val, by omega⟩))
          (fun i => B.merge n (finCongr hsplit ⟨i.val, by omega⟩))
          (fun i m =>
            if (finCongr hsplit ⟨i.val, by omega⟩).val < (if b then jStar n + 1 else jStar n) then
              S.encState n ek m else maxMixedQubits (S.ℓ_ct n))
          (B.initState n) := by
      have hq1 : (if 0 < B.q n then jStar n else 0) = jStar n := by simp [hq]
      refine MultiQueryAdversary.runRounds_congr_len hq1 _ _ _ _ _ _
        (fun i => by simp) (fun i => by simp) (fun i => ?_) _
      funext m
      have hlt : (finCongr hsplit ⟨(finCongr hq1 i).val, by omega⟩).val <
          (if b then jStar n + 1 else jStar n) := by
        have hi : i.val < jStar n := by simpa [hq] using i.isLt
        cases b <;> simp <;> omega
      simp only [hlt, ↓reduceIte]
    rw [hpre]
    have hmid : (if b then S.encState n ek else fun _ => maxMixedQubits (S.ℓ_ct n)) =
        (fun m => if (finCongr hsplit ⟨jStar n, by omega⟩).val <
            (if b then jStar n + 1 else jStar n) then S.encState n ek m
          else maxMixedQubits (S.ℓ_ct n)) := by
      funext m; cases b <;> simp
    rw [hmid]
    refine MultiQueryAdversary.runRounds_congr_len rfl _ _ _ _ _ _
      (fun _ => rfl) (fun _ => rfl) (fun j => ?_) _
    funext m
    have hge : ¬((finCongr hsplit ⟨jStar n + 1 + j.val, by omega⟩).val <
        (if b then jStar n + 1 else jStar n)) := by
      cases b <;> simp <;> omega
    simp only [finCongr_refl, Equiv.refl_apply, hge, ↓reduceIte]
  obtain ⟨ε₀, hε₀, hb₀⟩ := hpr.distinguish_negligible C
  refine ⟨fun n => (B.q n : ℝ≥0) * ε₀ n, hε₀.polynomiallyBounded_mul B.polyQ, fun n => ?_⟩
  have hL : (∑ p : (Fin (S.ℓ_ek n) → Bool) × (Fin (S.ℓ_dk n) → Bool), (S.genDist n p).toReal *
      (measureFirstBit (by omega) (B.run n (S.encState n p.1)) true).toReal) = hyb n (B.q n) := by
    refine Finset.sum_congr rfl fun p _ => ?_
    refine congrArg (fun ρ =>
      (S.genDist n p).toReal * (measureFirstBit (by omega) ρ true).toReal) ?_
    simp only [MultiQueryAdversary.run, MultiQueryAdversary.runSeq]
    refine congrArg (fun ρ => (B.finish n).eval.applyState ρ) ?_
    refine MultiQueryAdversary.runRounds_congr_len rfl _ _ _ _ _ _
      (fun _ => rfl) (fun _ => rfl) (fun i => by funext m; simp [i.isLt]) _
  have hR : (∑ p : (Fin (S.ℓ_ek n) → Bool) × (Fin (S.ℓ_dk n) → Bool), (S.genDist n p).toReal *
      (measureFirstBit (by omega) (B.run n (fun _ => maxMixedQubits (S.ℓ_ct n))) true).toReal) =
      hyb n 0 := by
    refine Finset.sum_congr rfl fun p _ => ?_
    refine congrArg (fun ρ =>
      (S.genDist n p).toReal * (measureFirstBit (by omega) ρ true).toReal) ?_
    simp only [MultiQueryAdversary.run, MultiQueryAdversary.runSeq]
    refine congrArg (fun ρ => (B.finish n).eval.applyState ρ) ?_
    refine MultiQueryAdversary.runRounds_congr_len rfl _ _ _ _ _ _
      (fun _ => rfl) (fun _ => rfl) (fun i => by funext m; simp) _
  rw [hL, hR]
  by_cases hq : 0 < B.q n
  · have hC1 : |hyb n (jStar n + 1) - hyb n (jStar n)| ≤ (ε₀ n : ℝ) := by
      have h1 := hb₀ n
      have hT : (∑ p : (Fin (S.ℓ_ek n) → Bool) × (Fin (S.ℓ_dk n) → Bool), (S.genDist n p).toReal *
          (measureFirstBit (by omega) (C.runTwoPhase n (S.encState n p.1)
            (fun m => S.encState n p.1 m)) true).toReal) = hyb n (jStar n + 1) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        have := hC_eq n hq p.1 true
        simp only [ite_true] at this
        rw [this]
      have hF : (∑ p : (Fin (S.ℓ_ek n) → Bool) × (Fin (S.ℓ_dk n) → Bool), (S.genDist n p).toReal *
          (measureFirstBit (by omega) (C.runTwoPhase n (S.encState n p.1)
            (fun _ => maxMixedQubits (S.ℓ_ct n))) true).toReal) = hyb n (jStar n) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        have := hC_eq n hq p.1 false
        simp only [Bool.false_eq_true, ↓reduceIte] at this
        rw [this]
      rw [← hT, ← hF]; exact h1
    calc |hyb n (B.q n) - hyb n 0|
        ≤ (B.q n : ℝ) * |hyb n (jStar n + 1) - hyb n (jStar n)| := hjBd n
      _ ≤ (B.q n : ℝ) * (ε₀ n : ℝ) := mul_le_mul_of_nonneg_left hC1 (Nat.cast_nonneg _)
      _ = (((B.q n : ℝ≥0) * ε₀ n : ℝ≥0) : ℝ) := by push_cast; rfl
  · have hq0 : B.q n = 0 := by omega
    simp [hq0]

end QuantumEncScheme

end

end Papers.arxiv_2605_27647
