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

public import Papers.arxiv_2605_27647.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Decomposable Classical and Quantum Randomized Encodings (Section 3.1)

Formalization of Section 3.1 of Bartusek–Goldin, *"A Note on Boosting Uncloneable Encryption in
Microcrypt"* (`arXiv:2605.27647`):

* Definition 3.1 (`DCRE`, `DCRE.IsCorrect`, `DCRE.IsSecure`): decomposable classical randomized
  encodings (`main.tex` L433–452).
* Definition 3.2 (`DQRE`, `DQRE.IsCorrect`, `DQRE.IsSecure`): decomposable quantum randomized
  encodings with classical input labels that are classical and type-theoretically independent of
  the quantum resource state `σ` (`main.tex` L454–485).
* Theorem 3.3 (`dqre_indistinguishability`, `thm:simpdqre`, `main.tex` L489–499): proved
  unconditionally under standard Lean axioms by a two-step triangle inequality through `DQRE`'s
  simulator `Sim`.
* Corollary 3.6 (`cor_dqre`, `main.tex` L515–517): compositional corollary combining Theorems 3.4
  and 3.5 (`STOC:BraYue22`, `C:AnaQiaYue22 §7.3`).

## Main definitions

* `PolyIn4`, `PolyIn5`: multi-variable polynomial growth predicates for uniform randomized
  encoding parameters.
* `QProg.prepareBitsFixed`, `QProg.fixParam`, `QProg.fixParamCost`, `QProg.dupClassical`,
  `evalWithClassicalAndRefProg`: concrete `QProg` combinators for hardwired classical circuit
  parameters, classical randomness duplication, and circuit evaluation alongside entangled
  reference systems.
* `DCRE`, `DCRE.IsCorrect`, `DCRE.IsSecure`, `DCREExists`.
* `DQRE`, `DQRE.encodeWithRefProg`, `DQRE.IsCorrect`, `DQRE.IsSecure`, `DQREExists`.

## Main results

* `dqre_indistinguishability`: Theorem 3.3 (`thm:simpdqre`, `main.tex` L489–499).
* `cor_dqre`: Corollary 3.6 (`cor:dqre`, `main.tex` L515–517).
-/

namespace Papers.arxiv_2605_27647

open scoped Matrix ComplexOrder BigOperators NNReal ENNReal
open Matrix Cslib Cslib.Quantum Cslib.Crypto Cslib.Probability

public section

/-! ### Multi-Variable Polynomial Bounds and Parameterized `QProg` Combinators -/

/-- A 4-argument parameter function `f(n, s, ℓ_c, ℓ_out)` is polynomially bounded if composing it
with any polynomially bounded inputs yields a polynomially bounded function of `n`. -/
@[expose]
def PolyIn4 (f : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (s ℓ_c ℓ_out : ℕ → ℕ),
    PolynomiallyBounded s → PolynomiallyBounded ℓ_c → PolynomiallyBounded ℓ_out →
    PolynomiallyBounded fun n => f n (s n) (ℓ_c n) (ℓ_out n)

/-- A 5-argument parameter function `f(n, s, ℓ_q, ℓ_c, ℓ_out)` is polynomially bounded if composing
it with any polynomially bounded inputs yields a polynomially bounded function of `n`. -/
@[expose]
def PolyIn5 (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (s ℓ_q ℓ_c ℓ_out : ℕ → ℕ),
    PolynomiallyBounded s → PolynomiallyBounded ℓ_q →
    PolynomiallyBounded ℓ_c → PolynomiallyBounded ℓ_out →
    PolynomiallyBounded fun n => f n (s n) (ℓ_q n) (ℓ_c n) (ℓ_out n)

/-- Prepare a single computational basis bit `|b⟩` with constant operation cost `5` independent
of `b`. -/
def QProg.prepareBitFixed (b : Bool) : QProg 0 1 :=
  if b then ((QProg.appendZero 0 1).comp (QProg.singleGate StdGate.not 0)).padCost 1
  else (QProg.appendZero 0 1).padCost 2

/-- `prepareBitFixed b` always has exact cost `5`. -/
@[simp]
theorem QProg.cost_prepareBitFixed (b : Bool) : (QProg.prepareBitFixed b).cost = 5 := by
  cases b <;> simp [QProg.prepareBitFixed, QProg.cost_padCost]

/-- `prepareBitFixed b` prepares the exact 1-qubit computational basis state `|b⟩⟨b|`. -/
theorem QProg.eval_prepareBitFixed (b : Bool) :
    (QProg.prepareBitFixed b).eval.applyState (zeroState 0) = basisState (fun _ : Fin 1 => b) := by
  have h0 : joinState (zeroState 0) (zeroState 1) = basisState (fun _ : Fin 1 => false) := by
    rw [zeroState_eq, zeroState_eq, joinState_basisState]
    congr 1; ext i; rw [appendBits_apply]; simp
  cases b
  · simp only [QProg.prepareBitFixed, Bool.false_eq_true, ↓reduceIte, QProg.eval_padCost]
    rw [QProg.eval_appendZero_applyState, h0]
  · simp only [QProg.prepareBitFixed, ↓reduceIte, QProg.eval_padCost, QProg.eval_comp,
      CPTPChannel.comp_applyState]
    rw [QProg.eval_appendZero_applyState, h0, QProg.eval_not_basisState]
    congr 1; ext i; fin_cases i; simp

/-- Prepare a `k`-bit computational basis state `|p⟩` with fixed cost `5 * k` independent of `p`. -/
def QProg.prepareBitsFixed : {k : ℕ} → (Fin k → Bool) → QProg 0 k
  | 0, _ => QProg.id 0
  | k + 1, p =>
      (QProg.reindex (finCongr (by simp))).comp
        ((QProg.prepareBitsFixed (fun i : Fin k => p i.castSucc)).tensor
          (QProg.prepareBitFixed (p (Fin.last k))))

/-- Exact cost of `prepareBitsFixed p` is `5 * k`, completely independent of `p`. -/
@[simp]
theorem QProg.cost_prepareBitsFixed : {k : ℕ} → (p : Fin k → Bool) →
    (QProg.prepareBitsFixed p).cost = 5 * k
  | 0, _ => by simp [QProg.prepareBitsFixed]
  | k + 1, p => by
    simp only [QProg.prepareBitsFixed, QProg.cost_comp, QProg.cost_reindex, QProg.cost_tensor,
      QProg.cost_prepareBitFixed, QProg.cost_prepareBitsFixed]
    omega

/-- `prepareBitsFixed p` prepares `basisState p` from `zeroState 0`. -/
theorem QProg.eval_prepareBitsFixed : {k : ℕ} → (p : Fin k → Bool) →
    (QProg.prepareBitsFixed p).eval.applyState (zeroState 0) = basisState p
  | 0, p => by
    simp only [QProg.prepareBitsFixed, QProg.eval_id, CPTPChannel.id_applyState, zeroState_eq]
    congr 1; exact Subsingleton.elim _ _
  | k + 1, p => by
    have h0 : (QProg.reindex (finCongr (by simp : 0 = 0 + 0))).eval.applyState (zeroState 0) =
        joinState (zeroState 0) (zeroState 0) := by
      apply DensityState.ext; ext a b
      simp [QProg.eval_reindex, CPTPChannel.reindex_applyState, reindexState_mat, zeroState_eq,
        basisState_mat_apply, Subsingleton.elim _ (fun _ : Fin 0 => false)]
    simp only [QProg.prepareBitsFixed, QProg.eval_comp, CPTPChannel.comp_applyState, h0,
      QProg.eval_tensor_joinState, QProg.eval_prepareBitFixed, QProg.eval_prepareBitsFixed,
      joinState_basisState]
    congr 1; ext i
    rw [appendBits_apply]
    by_cases hi : i.val < k
    · simp only [hi, ↓reduceDIte]
      exact congrArg p (Fin.ext rfl)
    · simp only [hi, ↓reduceDIte]
      have hlast : i = Fin.last k := Fin.ext (by have := i.isLt; simp [Fin.last]; omega)
      rw [hlast]

/-- Hardwire a classical parameter `p : Fin k → Bool` onto the left `k` input wires of
`U : QProg (k + m) n`. -/
def QProg.fixParam {k m n : ℕ} (U : QProg (k + m) n) (p : Fin k → Bool) : QProg m n :=
  (QProg.reindex (finCongr (Nat.zero_add m).symm)).comp
    (((QProg.prepareBitsFixed p).tensor (QProg.id m)).comp U)

/-- Equation lemma for `QProg.fixParam`. -/
theorem QProg.fixParam_eq {k m n : ℕ} (U : QProg (k + m) n) (p : Fin k → Bool) :
    U.fixParam p = (QProg.reindex (finCongr (Nat.zero_add m).symm)).comp
      (((QProg.prepareBitsFixed p).tensor (QProg.id m)).comp U) := by rfl

/-- Parameter-independent cost `m + 5 * k + U.cost` of `U.fixParam p`. -/
def QProg.fixParamCost {k m n : ℕ} (U : QProg (k + m) n) : ℕ :=
  m + 5 * k + U.cost

/-- Equation lemma for `QProg.fixParamCost`. -/
theorem QProg.fixParamCost_eq {k m n : ℕ} (U : QProg (k + m) n) :
    U.fixParamCost = m + 5 * k + U.cost := by rfl

/-- Exact cost of `U.fixParam p` equals `U.fixParamCost`, independent of `p`. -/
@[simp]
theorem QProg.cost_fixParam {k m n : ℕ} (U : QProg (k + m) n) (p : Fin k → Bool) :
    (U.fixParam p).cost = U.fixParamCost := by
  simp only [QProg.fixParam, QProg.fixParamCost, QProg.cost_comp, QProg.cost_reindex,
    QProg.cost_tensor, QProg.cost_prepareBitsFixed, QProg.cost_id]
  omega

/-- Evaluating `U.fixParam p` on any state `ρ` equals evaluating `U` on `|p⟩⟨p| ⊗ ρ`. -/
@[simp]
theorem QProg.eval_fixParam_applyState {k m n : ℕ} (U : QProg (k + m) n)
    (p : Fin k → Bool) (ρ : QubitState m) :
    (U.fixParam p).eval.applyState ρ = U.eval.applyState (joinState (basisState p) ρ) := by
  have h0 : (QProg.reindex (finCongr (Nat.zero_add m).symm)).eval.applyState ρ =
      joinState (zeroState 0) ρ := by
    apply DensityState.ext; ext a b
    simp only [QProg.eval_reindex, CPTPChannel.reindex_applyState, reindexState_mat,
      submatrix_apply, joinState_mat, kroneckerMap_apply, zeroState_eq, basisState_mat_apply]
    have ha1 : (splitBitsEquiv 0 m a).1 = fun _ => false := Subsingleton.elim _ _
    have hb1 : (splitBitsEquiv 0 m b).1 = fun _ => false := Subsingleton.elim _ _
    have ha2 : (bitEquiv (finCongr (Nat.zero_add m).symm)).symm a =
        (splitBitsEquiv 0 m a).2 := by
      ext i
      rw [bitEquiv_symm_apply, splitBitsEquiv_snd]
      exact congrArg a (Fin.ext (by simp))
    have hb2 : (bitEquiv (finCongr (Nat.zero_add m).symm)).symm b =
        (splitBitsEquiv 0 m b).2 := by
      ext i
      rw [bitEquiv_symm_apply, splitBitsEquiv_snd]
      exact congrArg b (Fin.ext (by simp))
    simp [ha1, hb1, ha2, hb2]
  simp only [QProg.fixParam, QProg.eval_comp, CPTPChannel.comp_applyState, h0,
    QProg.eval_tensor_joinState, QProg.eval_prepareBitsFixed, QProg.eval_id,
    CPTPChannel.id_applyState]

/-- Wire permutation moving the trailing `c` wires between the leading `a` and middle `b` wires:
`(a + b) + c ≃ (a + c) + b`. -/
def insertMidEquiv (a b c : ℕ) : Fin ((a + b) + c) ≃ Fin ((a + c) + b) :=
  ((finSumFinEquiv.symm.trans
      (Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl (Fin c)))).trans
    ((Equiv.sumAssoc (Fin a) (Fin b) (Fin c)).trans
      ((Equiv.sumCongr (Equiv.refl (Fin a)) (Equiv.sumComm (Fin b) (Fin c))).trans
        (Equiv.sumAssoc (Fin a) (Fin c) (Fin b)).symm))).trans
    ((Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin b))).trans finSumFinEquiv)

/-- Evaluation of `insertMidEquiv` on the three wire blocks. -/
theorem insertMidEquiv_eval (a b c : ℕ) :
    (∀ i : Fin a, insertMidEquiv a b c (Fin.castAdd c (Fin.castAdd b i)) =
      Fin.castAdd b (Fin.castAdd c i)) ∧
    (∀ i : Fin b, insertMidEquiv a b c (Fin.castAdd c (Fin.natAdd a i)) = Fin.natAdd (a + c) i) ∧
    (∀ i : Fin c, insertMidEquiv a b c (Fin.natAdd (a + b) i) =
      Fin.castAdd b (Fin.natAdd a i)) := by
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩ <;>
    simp [insertMidEquiv, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
      finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]

/-- Evaluate a quantum circuit `C : QProg (ℓ_q + ℓ_c) ℓ_out` on classical input `x` and the
left `ℓ_q` qubits of a joint state `ρ : QubitState (ℓ_q + E)`, acting as identity on the
entangled reference system `E`: `(C(ρ_I, x), ρ_E)`. -/
noncomputable def evalWithClassicalAndRefProg {ℓ_q ℓ_c ℓ_out : ℕ}
    (C : QProg (ℓ_q + ℓ_c) ℓ_out) (x : Fin ℓ_c → Bool) (E : ℕ) :
    QProg (ℓ_q + E) (ℓ_out + E) :=
  (QProg.reindex (finCongr (Nat.add_zero (ℓ_q + E)).symm)).comp
    ((((QProg.id (ℓ_q + E)).tensor (QProg.prepareBits x)).comp
      (QProg.reindex (insertMidEquiv ℓ_q E ℓ_c))).comp (C.onLeft E))

/-- Action of `evalWithClassicalAndRefProg` on a product state `ρ_I ⊗ ρ_E`. -/
theorem evalWithClassicalAndRefProg_joinState {ℓ_q ℓ_c ℓ_out : ℕ}
    (C : QProg (ℓ_q + ℓ_c) ℓ_out) (x : Fin ℓ_c → Bool) (E : ℕ)
    (ρ_I : QubitState ℓ_q) (ρ_E : QubitState E) :
    (evalWithClassicalAndRefProg C x E).eval.applyState (joinState ρ_I ρ_E) =
      joinState (C.eval.applyState (joinState ρ_I (basisState x))) ρ_E := by
  have h0 : (QProg.reindex (finCongr (Nat.add_zero (ℓ_q + E)).symm)).eval.applyState
      (joinState ρ_I ρ_E) = joinState (joinState ρ_I ρ_E) (zeroState 0) := by
    apply DensityState.ext; ext a b
    simp only [QProg.eval_reindex, CPTPChannel.reindex_applyState, reindexState_mat,
      submatrix_apply, joinState_mat, kroneckerMap_apply, zeroState_eq, basisState_mat_apply,
      bitEquiv_finCongr_refl, Equiv.refl_symm]
    have ha2 : (splitBitsEquiv (ℓ_q + E) 0 a).2 = fun _ => false := Subsingleton.elim _ _
    have hb2 : (splitBitsEquiv (ℓ_q + E) 0 b).2 = fun _ => false := Subsingleton.elim _ _
    have ha1 : a = (splitBitsEquiv (ℓ_q + E) 0 a).1 := by
      ext i; rw [splitBitsEquiv_fst]; exact congrArg a (Fin.ext rfl)
    have hb1 : b = (splitBitsEquiv (ℓ_q + E) 0 b).1 := by
      ext i; rw [splitBitsEquiv_fst]; exact congrArg b (Fin.ext rfl)
    rw [ha2, hb2, ← ha1, ← hb1]; simp
  have hmid : (QProg.reindex (insertMidEquiv ℓ_q E ℓ_c)).eval.applyState
      (joinState (joinState ρ_I ρ_E) (basisState x)) =
      joinState (joinState ρ_I (basisState x)) ρ_E := by
    apply DensityState.ext; ext a b
    simp only [QProg.eval_reindex, CPTPChannel.reindex_applyState, reindexState_mat,
      submatrix_apply, joinState_mat, kroneckerMap_apply]
    have hsplit : ∀ z : Fin ((ℓ_q + ℓ_c) + E) → Bool,
        let w := (bitEquiv (insertMidEquiv ℓ_q E ℓ_c)).symm z
        (splitBitsEquiv ℓ_q E (splitBitsEquiv (ℓ_q + E) ℓ_c w).1).1 =
          (splitBitsEquiv ℓ_q ℓ_c (splitBitsEquiv (ℓ_q + ℓ_c) E z).1).1 ∧
        (splitBitsEquiv ℓ_q E (splitBitsEquiv (ℓ_q + E) ℓ_c w).1).2 =
          (splitBitsEquiv (ℓ_q + ℓ_c) E z).2 ∧
        (splitBitsEquiv (ℓ_q + E) ℓ_c w).2 =
          (splitBitsEquiv ℓ_q ℓ_c (splitBitsEquiv (ℓ_q + ℓ_c) E z).1).2 := by
      intro z
      refine ⟨?_, ?_, ?_⟩ <;> ext i
      · simp [bitEquiv_symm_apply, insertMidEquiv,
          finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_apply_left]
      · simp [bitEquiv_symm_apply, insertMidEquiv,
          finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
          finSumFinEquiv_apply_right]
      · simp [bitEquiv_symm_apply, insertMidEquiv,
          finSumFinEquiv_symm_apply_natAdd, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
    rcases hsplit a with ⟨ha1, ha2, ha3⟩
    rcases hsplit b with ⟨hb1, hb2, hb3⟩
    rw [ha1, ha2, ha3, hb1, hb2, hb3]
    ring
  simp only [evalWithClassicalAndRefProg, QProg.eval_comp, CPTPChannel.comp_applyState, h0,
    QProg.eval_tensor_joinState, QProg.eval_id, CPTPChannel.id_applyState, QProg.eval_prepareBits,
    hmid, QProg.eval_onLeft_joinState]

/-- Congruence of `evalWithClassicalAndRefProg` under semantic equality of circuits. -/
theorem evalWithClassicalAndRefProg_congr {ℓ_q ℓ_c ℓ_out : ℕ}
    {C₁ C₂ : QProg (ℓ_q + ℓ_c) ℓ_out} (h : C₁.eval = C₂.eval) (x : Fin ℓ_c → Bool) (E : ℕ) :
    (evalWithClassicalAndRefProg C₁ x E).eval = (evalWithClassicalAndRefProg C₂ x E).eval := by
  simp only [evalWithClassicalAndRefProg, QProg.eval_comp, QProg.eval_onLeft, h]

/-- Duplicate a classical `rLen`-bit register `m` times into `m * rLen` qubits using `copyBits`. -/
noncomputable def QProg.dupClassical (rLen : ℕ) : (m : ℕ) → QProg rLen (m * rLen)
  | 0 => (QProg.discard rLen).comp (QProg.reindex (finCongr (Nat.zero_mul rLen).symm))
  | m + 1 =>
      ((QProg.copyBits rLen).comp
        ((QProg.dupClassical rLen m).tensor (QProg.id rLen))).comp
        (QProg.reindex (finCongr (Nat.succ_mul m rLen).symm))

/-- Polynomial cost upper bound for `QProg.dupClassical`. -/
theorem QProg.cost_dupClassical_le (rLen m : ℕ) :
    (QProg.dupClassical rLen m).cost ≤ (m + 1) * (m + 1) * rLen + 2 * m * rLen + 2 * rLen := by
  induction m with
  | zero =>
    simp only [QProg.dupClassical, QProg.cost_comp, QProg.cost_discard, QProg.cost_reindex]
    omega
  | succ m ih =>
    simp only [QProg.dupClassical, QProg.cost_comp, QProg.cost_copyBits, QProg.cost_tensor,
      QProg.cost_id, QProg.cost_reindex]
    nlinarith

/-- On a computational basis state `|r⟩`, `dupClassical rLen m` produces `|r⟩^{⊗ m}`. -/
theorem QProg.eval_dupClassical_basisState (rLen : ℕ) : (m : ℕ) → (r : Fin rLen → Bool) →
    (QProg.dupClassical rLen m).eval.applyState (basisState r) = tensorPowQubits m (basisState r)
  | 0, r => by
    simp only [QProg.dupClassical, QProg.eval_comp, CPTPChannel.comp_applyState,
      QProg.eval_discard_applyState, QProg.eval_reindex, CPTPChannel.reindex_applyState,
      tensorPowQubits_zero]
  | m + 1, r => by
    simp only [QProg.dupClassical, QProg.eval_comp, CPTPChannel.comp_applyState,
      QProg.eval_copyBits_basisState, ← joinState_basisState, QProg.eval_tensor_joinState,
      QProg.eval_id, CPTPChannel.id_applyState, QProg.eval_reindex, CPTPChannel.reindex_applyState,
      tensorPowQubits_succ, QProg.eval_dupClassical_basisState rLen m r]

/-- Interleave `m` pairs of contiguous blocks of widths `a` and `b` in block-major order:
block `i` of `m * a` (`[i*a, (i+1)*a)`) and block `i` of `m * b` (`m*a + [i*b, (i+1)*b)`) map to
block `i` of `m * (a + b)` (`[i*(a+b), (i+1)*(a+b))`). -/
def interleaveBlocksEquiv (m a b : ℕ) : Fin (m * a + m * b) ≃ Fin (m * (a + b)) where
  toFun k :=
    if h : k.val < m * a then
      have ha : 0 < a := by
        by_contra h0; have ha0 : a = 0 := by omega
        simp [ha0] at h
      ⟨(k.val / a) * (a + b) + (k.val % a), by
        have hq : k.val / a < m := Nat.div_lt_of_lt_mul (by nlinarith)
        have hr : k.val % a < a := Nat.mod_lt _ ha
        nlinarith⟩
    else
      have hb : 0 < b := by
        by_contra h0; have hb0 : b = 0 := by omega
        have hk := k.isLt; simp [hb0] at hk; omega
      ⟨((k.val - m * a) / b) * (a + b) + (a + (k.val - m * a) % b), by
        have hq : (k.val - m * a) / b < m := Nat.div_lt_of_lt_mul (by
          have hk := k.isLt
          have hsub : k.val - m * a < m * b := by omega
          nlinarith)
        have hr : (k.val - m * a) % b < b := Nat.mod_lt _ hb
        nlinarith⟩
  invFun k :=
    have hab : 0 < a + b := by
      by_contra h0; have hab0 : a + b = 0 := by omega
      have hk := k.isLt; simp [hab0] at hk
    if hr : k.val % (a + b) < a then
      ⟨(k.val / (a + b)) * a + k.val % (a + b), by
        have hq : k.val / (a + b) < m :=
          Nat.div_lt_of_lt_mul (by have hk := k.isLt; nlinarith)
        nlinarith⟩
    else
      ⟨m * a + ((k.val / (a + b)) * b + (k.val % (a + b) - a)), by
        have hq : k.val / (a + b) < m :=
          Nat.div_lt_of_lt_mul (by have hk := k.isLt; nlinarith)
        have hrm : k.val % (a + b) < a + b := Nat.mod_lt _ hab
        have hsub : k.val % (a + b) - a < b := by omega
        nlinarith⟩
  left_inv k := by
    by_cases h : k.val < m * a
    · have ha : 0 < a := by
        by_contra h0; have ha0 : a = 0 := by omega
        simp [ha0] at h
      have hab : 0 < a + b := by omega
      have hr : k.val % a < a := Nat.mod_lt _ ha
      have hdiv : ((k.val / a) * (a + b) + k.val % a) / (a + b) = k.val / a := by
        rw [Nat.mul_comm (k.val / a) (a + b), Nat.mul_add_div hab,
          Nat.div_eq_of_lt (a := k.val % a) (b := a + b) (by omega), add_zero]
      have hmod : ((k.val / a) * (a + b) + k.val % a) % (a + b) = k.val % a := by
        rw [Nat.mul_comm (k.val / a) (a + b), Nat.mul_add_mod,
          Nat.mod_eq_of_lt (a := k.val % a) (b := a + b) (by omega)]
      apply Fin.ext
      simp only [h, ↓reduceDIte, hdiv, hmod, hr]
      rw [Nat.mul_comm (k.val / a) a, Nat.div_add_mod]
    · have hb : 0 < b := by
        by_contra h0; have hb0 : b = 0 := by omega
        have hk := k.isLt; simp [hb0] at hk; omega
      have hab : 0 < a + b := by omega
      have hr : (k.val - m * a) % b < b := Nat.mod_lt _ hb
      have hdiv : (((k.val - m * a) / b) * (a + b) + (a + (k.val - m * a) % b)) / (a + b) =
          (k.val - m * a) / b := by
        rw [Nat.mul_comm ((k.val - m * a) / b) (a + b), Nat.mul_add_div hab,
          Nat.div_eq_of_lt (a := a + (k.val - m * a) % b) (b := a + b) (by omega), add_zero]
      have hmod : (((k.val - m * a) / b) * (a + b) + (a + (k.val - m * a) % b)) % (a + b) =
          a + (k.val - m * a) % b := by
        rw [Nat.mul_comm ((k.val - m * a) / b) (a + b), Nat.mul_add_mod,
          Nat.mod_eq_of_lt (a := a + (k.val - m * a) % b) (b := a + b) (by omega)]
      have hnr : ¬(a + (k.val - m * a) % b < a) := by omega
      apply Fin.ext
      simp only [h, ↓reduceDIte, hdiv, hmod, hnr, Nat.add_sub_cancel_left]
      have hdm : b * ((k.val - m * a) / b) + (k.val - m * a) % b = k.val - m * a :=
        Nat.div_add_mod _ _
      rw [Nat.mul_comm ((k.val - m * a) / b) b, hdm]; omega
  right_inv k := by
    have hab : 0 < a + b := by
      by_contra h0; have hab0 : a + b = 0 := by omega
      have hk := k.isLt; simp [hab0] at hk
    have hq : k.val / (a + b) < m := Nat.div_lt_of_lt_mul (by have hk := k.isLt; nlinarith)
    have hrm : k.val % (a + b) < a + b := Nat.mod_lt _ hab
    by_cases hr : k.val % (a + b) < a
    · have ha : 0 < a := by omega
      have hlt : (k.val / (a + b)) * a + k.val % (a + b) < m * a := by nlinarith
      have hdiv : ((k.val / (a + b)) * a + k.val % (a + b)) / a = k.val / (a + b) := by
        rw [Nat.mul_comm (k.val / (a + b)) a, Nat.mul_add_div ha,
          Nat.div_eq_of_lt (a := k.val % (a + b)) (b := a) hr, add_zero]
      have hmod : ((k.val / (a + b)) * a + k.val % (a + b)) % a = k.val % (a + b) := by
        rw [Nat.mul_comm (k.val / (a + b)) a, Nat.mul_add_mod,
          Nat.mod_eq_of_lt (a := k.val % (a + b)) (b := a) hr]
      apply Fin.ext
      simp only [hr, ↓reduceDIte, hlt, hdiv, hmod]
      rw [Nat.mul_comm (k.val / (a + b)) (a + b), Nat.div_add_mod]
    · have hb : 0 < b := by omega
      have hge : ¬(m * a + ((k.val / (a + b)) * b + (k.val % (a + b) - a)) < m * a) := by omega
      have hdiv : ((k.val / (a + b)) * b + (k.val % (a + b) - a)) / b = k.val / (a + b) := by
        rw [Nat.mul_comm (k.val / (a + b)) b, Nat.mul_add_div hb,
          Nat.div_eq_of_lt (a := k.val % (a + b) - a) (b := b) (by omega), add_zero]
      have hmod : ((k.val / (a + b)) * b + (k.val % (a + b) - a)) % b = k.val % (a + b) - a := by
        rw [Nat.mul_comm (k.val / (a + b)) b, Nat.mul_add_mod,
          Nat.mod_eq_of_lt (a := k.val % (a + b) - a) (b := b) (by omega)]
      apply Fin.ext
      simp only [hr, ↓reduceDIte, hge, Nat.add_sub_cancel_left, hdiv, hmod]
      have hdm : (a + b) * (k.val / (a + b)) + k.val % (a + b) = k.val := Nat.div_add_mod _ _
      rw [Nat.mul_comm (k.val / (a + b)) (a + b)]; omega

/-- Left-block image formula for `interleaveBlocksEquiv`. -/
theorem interleaveBlocksEquiv_left {m a b : ℕ} (i : Fin m) (r : Fin a) :
    interleaveBlocksEquiv m a b ⟨i.val * a + r.val, by have := i.isLt; have := r.isLt; nlinarith⟩ =
      ⟨i.val * (a + b) + r.val, by have := i.isLt; have := r.isLt; nlinarith⟩ := by
  have hi := i.isLt; have hr := r.isLt; have ha : 0 < a := by omega
  have hlt : i.val * a + r.val < m * a := by nlinarith
  have hdiv : (i.val * a + r.val) / a = i.val := by
    rw [Nat.mul_comm i.val a, Nat.mul_add_div ha, Nat.div_eq_of_lt hr, add_zero]
  have hmod : (i.val * a + r.val) % a = r.val := by
    rw [Nat.mul_comm i.val a, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  apply Fin.ext
  simp [interleaveBlocksEquiv, hlt, hdiv, hmod]

/-- Right-block image formula for `interleaveBlocksEquiv`. -/
theorem interleaveBlocksEquiv_right {m a b : ℕ} (i : Fin m) (r : Fin b) :
    interleaveBlocksEquiv m a b
        ⟨m * a + (i.val * b + r.val), by have := i.isLt; have := r.isLt; nlinarith⟩ =
      ⟨i.val * (a + b) + (a + r.val), by have := i.isLt; have := r.isLt; nlinarith⟩ := by
  have hi := i.isLt; have hr := r.isLt; have hb : 0 < b := by omega
  have hge : ¬(m * a + (i.val * b + r.val) < m * a) := by omega
  have hdiv : (i.val * b + r.val) / b = i.val := by
    rw [Nat.mul_comm i.val b, Nat.mul_add_div hb, Nat.div_eq_of_lt hr, add_zero]
  have hmod : (i.val * b + r.val) % b = r.val := by
    rw [Nat.mul_comm i.val b, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  apply Fin.ext
  simp [interleaveBlocksEquiv, hge, hdiv, hmod]

/-- Interleave `m` triples of registers of widths `a`, `b`, and `c`:
`(m * a + m * b) + m * c ≃ m * ((a + b) + c)`. -/
def interleaveTriplesEquiv (m a b c : ℕ) :
    Fin ((m * a + m * b) + m * c) ≃ Fin (m * ((a + b) + c)) :=
  ((finSumFinEquiv.symm.trans
      (Equiv.sumCongr (interleaveBlocksEquiv m a b) (Equiv.refl (Fin (m * c))))).trans
    finSumFinEquiv).trans (interleaveBlocksEquiv m (a + b) c)

/-- Equation lemma for `interleaveTriplesEquiv`. -/
theorem interleaveTriplesEquiv_eq (m a b c : ℕ) :
    interleaveTriplesEquiv m a b c =
      ((finSumFinEquiv.symm.trans
        (Equiv.sumCongr (interleaveBlocksEquiv m a b) (Equiv.refl (Fin (m * c))))).trans
      finSumFinEquiv).trans (interleaveBlocksEquiv m (a + b) c) := by rfl

/-! ### Definition 3.1: Decomposable Classical Randomized Encodings (DCRE) -/

/-- A decomposable classical randomized encoding `(Enc, Lab, Dec)` (`main.tex` Definition 3.1,
L433–452). For any parameterized classical circuit `U : QProg (k + ℓ_c) ℓ_out` of hardwired cost
`s = U.fixParamCost`, `enc n U` maps the parameter `p` to `(Ĉ, r)`, `labC` maps `(x_i, r)` to a
classical label `x̂_i`, and `dec` recovers `C(x)` from `(Ĉ, x̂)`. -/
structure DCRE : Type where
  /-- Classical randomness bit-length `rLen(λ, s, ℓ_c, ℓ_out)`. -/
  rLen : ℕ → ℕ → ℕ → ℕ → ℕ
  /-- Encoded circuit width `hatCLen(λ, s, ℓ_c, ℓ_out)`. -/
  hatCLen : ℕ → ℕ → ℕ → ℕ → ℕ
  /-- Classical label bit-length `cLabLen(λ, s, ℓ_c, ℓ_out)`. -/
  cLabLen : ℕ → ℕ → ℕ → ℕ → ℕ
  /-- Polynomial bounds on `rLen`, `hatCLen`, and `cLabLen`. -/
  polyR : PolyIn4 rLen
  polyHatC : PolyIn4 hatCLen
  polyCLab : PolyIn4 cLabLen
  /-- Circuit encoding algorithm `Enc(1^λ, U[p]) → (Ĉ, r)`. -/
  enc : ∀ (n : ℕ) {k ℓ_c ℓ_out : ℕ} (U : QProg (k + ℓ_c) ℓ_out),
    QProg k (hatCLen n U.fixParamCost ℓ_c ℓ_out + rLen n U.fixParamCost ℓ_c ℓ_out)
  /-- Per-bit classical label algorithm `Lab_i(1^λ, x_i, r) → x̂_i`. -/
  labC : ∀ (n s ℓ_c ℓ_out : ℕ) (_i : Fin ℓ_c),
    QProg (1 + rLen n s ℓ_c ℓ_out) (cLabLen n s ℓ_c ℓ_out)
  /-- Decoding algorithm `Dec(1^λ, Ĉ, x̂) → y`. -/
  dec : ∀ (n s ℓ_c ℓ_out : ℕ),
    QProg (hatCLen n s ℓ_c ℓ_out + ℓ_c * cLabLen n s ℓ_c ℓ_out) ℓ_out
  /-- Uniform polynomial cost bound for `enc`. -/
  encCostBound : ℕ → ℕ → ℕ → ℕ → ℕ
  /-- Uniform polynomial cost bound for `labC`. -/
  labCCostBound : ℕ → ℕ → ℕ → ℕ → ℕ
  /-- Uniform polynomial cost bound for `dec`. -/
  decCostBound : ℕ → ℕ → ℕ → ℕ → ℕ
  polyEncCost : PolyIn4 encCostBound
  polyLabCCost : PolyIn4 labCCostBound
  polyDecCost : PolyIn4 decCostBound
  enc_cost_le : ∀ (n : ℕ) {k ℓ_c ℓ_out : ℕ} (U : QProg (k + ℓ_c) ℓ_out),
    (enc n U).cost ≤ encCostBound n U.fixParamCost ℓ_c ℓ_out
  labC_cost_le : ∀ (n s ℓ_c ℓ_out : ℕ) (i : Fin ℓ_c),
    (labC n s ℓ_c ℓ_out i).cost ≤ labCCostBound n s ℓ_c ℓ_out
  dec_cost_le : ∀ (n s ℓ_c ℓ_out : ℕ),
    (dec n s ℓ_c ℓ_out).cost ≤ decCostBound n s ℓ_c ℓ_out

namespace DCRE

/-- Total output width `hatCLen + ℓ_c * cLabLen` of a DCRE encoding `(Ĉ, x̂)`. -/
def encOutLen (D : DCRE) (n s ℓ_c ℓ_out : ℕ) : ℕ :=
  D.hatCLen n s ℓ_c ℓ_out + ℓ_c * D.cLabLen n s ℓ_c ℓ_out

/-- Run `Enc(1^λ, U[p]) → (Ĉ, r)` followed by `Lab_i(1^λ, x_i, r) → x̂_i` for all `i ∈ Fin ℓ_c`,
explicitly dephasing `r` and every classical label `x̂_i`. -/
noncomputable def encodeProg (D : DCRE) (n : ℕ) {k ℓ_c ℓ_out : ℕ}
    (U : QProg (k + ℓ_c) ℓ_out) (p : Fin k → Bool) (x : Fin ℓ_c → Bool) :
    QProg 0 (D.encOutLen n U.fixParamCost ℓ_c ℓ_out) :=
  let s := U.fixParamCost
  let rL := D.rLen n s ℓ_c ℓ_out
  let hC := D.hatCLen n s ℓ_c ℓ_out
  let cL := D.cLabLen n s ℓ_c ℓ_out
  let runEnc : QProg 0 (hC + rL) :=
    ((QProg.prepareBits p).comp (D.enc n U)).comp
      ((QProg.id hC).tensor (QProg.dephase rL))
  let dupR : QProg rL (ℓ_c * (1 + rL)) :=
    ((QProg.dupClassical rL ℓ_c).comp
      ((QProg.reindex (finCongr (Nat.zero_add (ℓ_c * rL)).symm)).comp
        (((QProg.prepareBits x).comp (QProg.reindex (finCongr (Nat.mul_one ℓ_c).symm))).tensor
          (QProg.id (ℓ_c * rL))))).comp (QProg.reindex (interleaveBlocksEquiv ℓ_c 1 rL))
  let evalLabs : QProg (ℓ_c * (1 + rL)) (ℓ_c * cL) :=
    QProg.foldTensor ℓ_c fun i => (D.labC n s ℓ_c ℓ_out i).comp (QProg.dephase cL)
  runEnc.comp ((QProg.id hC).tensor (dupR.comp evalLabs))

/-- Predicate that a `QProg ℓ_c ℓ_out` implements a deterministic classical function `f`. -/
def ComputesClassical {ℓ_c ℓ_out : ℕ} (C : QProg ℓ_c ℓ_out)
    (f : (Fin ℓ_c → Bool) → (Fin ℓ_out → Bool)) : Prop :=
  ∀ x, C.eval.applyState (basisState x) = basisState (f x)

/-- Perfect correctness of a DCRE (`main.tex` Definition 3.1, L442–444). -/
def IsCorrect (D : DCRE) : Prop :=
  ∀ (n k ℓ_c ℓ_out : ℕ) (U : QProg (k + ℓ_c) ℓ_out) (p : Fin k → Bool)
    (f : (Fin ℓ_c → Bool) → (Fin ℓ_out → Bool)),
    ComputesClassical (U.fixParam p) f →
    ∀ x : Fin ℓ_c → Bool,
      measureBasis (((D.encodeProg n U p x).comp
        (D.dec n U.fixParamCost ℓ_c ℓ_out)).eval.applyState (zeroState 0)) (f x) = 1

/-- Simulation security of a DCRE (`main.tex` Definition 3.1, L445–451). -/
def IsSecure (D : DCRE) : Prop :=
  ∃ (sim : ∀ (n s ℓ_c ℓ_out : ℕ), QProg ℓ_out (D.encOutLen n s ℓ_c ℓ_out))
    (simCost : ℕ → ℕ → ℕ → ℕ → ℕ),
    PolyIn4 simCost ∧
    (∀ n s ℓ_c ℓ_out, (sim n s ℓ_c ℓ_out).cost ≤ simCost n s ℓ_c ℓ_out) ∧
    ∀ (k ℓ_c ℓ_out : ℕ → ℕ)
      (_hk : PolynomiallyBounded k) (_hℓc : PolynomiallyBounded ℓ_c)
      (_hℓout : PolynomiallyBounded ℓ_out)
      (U : ∀ n, QProg (k n + ℓ_c n) (ℓ_out n))
      (_hU : PolynomiallyBounded fun n => (U n).cost)
      (p : ∀ n, Fin (k n) → Bool)
      (f : ∀ n, (Fin (ℓ_c n) → Bool) → (Fin (ℓ_out n) → Bool))
      (_hf : ∀ n, ComputesClassical ((U n).fixParam (p n)) (f n))
      (x : ∀ n, Fin (ℓ_c n) → Bool)
      (A : QPTChannelFamily (fun n => D.encOutLen n (U n).fixParamCost (ℓ_c n) (ℓ_out n))
        (fun _ => 1)),
      ∃ ε : ℕ → ℝ≥0, Negligible ε ∧ ∀ n,
        |(measureFirstBit (by omega) ((A.run n).applyState
            ((D.encodeProg n (U n) (p n) (x n)).eval.applyState (zeroState 0))) true).toReal -
         (measureFirstBit (by omega) ((A.run n).applyState
            ((sim n (U n).fixParamCost (ℓ_c n) (ℓ_out n)).eval.applyState
              (basisState (f n (x n))))) true).toReal| ≤ (ε n : ℝ)

end DCRE

/-- Existence of a correct and secure decomposable classical randomized encoding. -/
@[expose]
def DCREExists : Prop :=
  ∃ D : DCRE, D.IsCorrect ∧ D.IsSecure

/-! ### Definition 3.2: Decomposable Quantum Randomized Encodings (DQRE) -/

/-- A decomposable quantum randomized encoding `(Enc, Lab^q, Lab^c, Dec)` (`main.tex` Definition
3.2, L454–485). Critically, `labC` takes only `(x_i, r)` and has no access to the quantum resource
state `σ` (`main.tex` L484). -/
structure DQRE : Type where
  /-- Classical randomness bit-length `rLen(λ, s, ℓ_q, ℓ_c, ℓ_out)`. -/
  rLen : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  /-- Encoded circuit width `hatCLen(λ, s, ℓ_q, ℓ_c, ℓ_out)`. -/
  hatCLen : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  /-- Per-qubit resource register width `resQ(λ, s, ℓ_q, ℓ_c, ℓ_out)`. -/
  resQ : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  /-- Per-qubit quantum label width `qLabQ(λ, s, ℓ_q, ℓ_c, ℓ_out)`. -/
  qLabQ : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  /-- Per-bit classical label bit-length `cLabLen(λ, s, ℓ_q, ℓ_c, ℓ_out)`. -/
  cLabLen : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  /-- Polynomial bounds on all five output widths. -/
  polyR : PolyIn5 rLen
  polyHatC : PolyIn5 hatCLen
  polyResQ : PolyIn5 resQ
  polyQLabQ : PolyIn5 qLabQ
  polyCLab : PolyIn5 cLabLen
  /-- Circuit encoding program `Enc(1^λ, U[p], ℓ_q, ℓ_c) → (Ĉ, r, σ_{R_1,...,R_{ℓ_q}})`. -/
  enc : ∀ (n : ℕ) {k ℓ_q ℓ_c ℓ_out : ℕ} (U : QProg (k + (ℓ_q + ℓ_c)) ℓ_out),
    QProg k
      ((hatCLen n U.fixParamCost ℓ_q ℓ_c ℓ_out + rLen n U.fixParamCost ℓ_q ℓ_c ℓ_out) +
        ℓ_q * resQ n U.fixParamCost ℓ_q ℓ_c ℓ_out)
  /-- Quantum input label program `Lab_i^q(1^λ, ρ_i, r, σ_{R_i}) → ρ̂_i`. -/
  labQ : ∀ (n s ℓ_q ℓ_c ℓ_out : ℕ) (_i : Fin ℓ_q),
    QProg ((1 + rLen n s ℓ_q ℓ_c ℓ_out) + resQ n s ℓ_q ℓ_c ℓ_out)
      (qLabQ n s ℓ_q ℓ_c ℓ_out)
  /-- Classical input label program `Lab_i^c(1^λ, x_i, r) → x̂_i` (independent of `σ`). -/
  labC : ∀ (n s ℓ_q ℓ_c ℓ_out : ℕ) (_i : Fin ℓ_c),
    QProg (1 + rLen n s ℓ_q ℓ_c ℓ_out) (cLabLen n s ℓ_q ℓ_c ℓ_out)
  /-- Decoding program `Dec(1^λ, Ĉ, ρ̂, x̂) → τ`. -/
  dec : ∀ (n s ℓ_q ℓ_c ℓ_out : ℕ),
    QProg ((hatCLen n s ℓ_q ℓ_c ℓ_out + ℓ_q * qLabQ n s ℓ_q ℓ_c ℓ_out) +
      ℓ_c * cLabLen n s ℓ_q ℓ_c ℓ_out) ℓ_out
  /-- Uniform polynomial cost bound for `enc`. -/
  encCostBound : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  /-- Uniform polynomial cost bound for `labQ`. -/
  labQCostBound : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  /-- Uniform polynomial cost bound for `labC`. -/
  labCCostBound : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  /-- Uniform polynomial cost bound for `dec`. -/
  decCostBound : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  polyEncCost : PolyIn5 encCostBound
  polyLabQCost : PolyIn5 labQCostBound
  polyLabCCost : PolyIn5 labCCostBound
  polyDecCost : PolyIn5 decCostBound
  enc_cost_le : ∀ (n : ℕ) {k ℓ_q ℓ_c ℓ_out : ℕ} (U : QProg (k + (ℓ_q + ℓ_c)) ℓ_out),
    (enc n U).cost ≤ encCostBound n U.fixParamCost ℓ_q ℓ_c ℓ_out
  labQ_cost_le : ∀ (n s ℓ_q ℓ_c ℓ_out : ℕ) (i : Fin ℓ_q),
    (labQ n s ℓ_q ℓ_c ℓ_out i).cost ≤ labQCostBound n s ℓ_q ℓ_c ℓ_out
  labC_cost_le : ∀ (n s ℓ_q ℓ_c ℓ_out : ℕ) (i : Fin ℓ_c),
    (labC n s ℓ_q ℓ_c ℓ_out i).cost ≤ labCCostBound n s ℓ_q ℓ_c ℓ_out
  dec_cost_le : ∀ (n s ℓ_q ℓ_c ℓ_out : ℕ),
    (dec n s ℓ_q ℓ_c ℓ_out).cost ≤ decCostBound n s ℓ_q ℓ_c ℓ_out

namespace DQRE

/-- Total output width `(hatCLen + ℓ_q * qLabQ) + ℓ_c * cLabLen` of a DQRE encoding
`(Ĉ, ρ̂, x̂)`. -/
@[expose]
def encOutLen (D : DQRE) (n s ℓ_q ℓ_c ℓ_out : ℕ) : ℕ :=
  (D.hatCLen n s ℓ_q ℓ_c ℓ_out + ℓ_q * D.qLabQ n s ℓ_q ℓ_c ℓ_out) +
    ℓ_c * D.cLabLen n s ℓ_q ℓ_c ℓ_out

/-- Polynomial bound on `D.encOutLen`. -/
theorem polyEncOutLen (D : DQRE) : PolyIn5 D.encOutLen := by
  intro s ℓ_q ℓ_c ℓ_out hs hq hc ho
  exact ((D.polyHatC s ℓ_q ℓ_c ℓ_out hs hq hc ho).add
    (hq.mul (D.polyQLabQ s ℓ_q ℓ_c ℓ_out hs hq hc ho))).add
    (hc.mul (D.polyCLab s ℓ_q ℓ_c ℓ_out hs hq hc ho))

/-- Wire permutation reorganizing `(((Ĉ, (r_q, r_c)), σ), I)` into
`(Ĉ, ((I, r_q, σ), r_c))`. -/
private def dqreRouteEquiv (hC rL ℓ_q resQ ℓ_c : ℕ) :
    Fin ((((hC + (ℓ_q * rL + ℓ_c * rL)) + ℓ_q * resQ) + ℓ_q)) ≃
    Fin ((hC + ((ℓ_q * 1 + ℓ_q * rL) + ℓ_q * resQ)) + ℓ_c * rL) :=
  let e1 : Fin (((hC + (ℓ_q * rL + ℓ_c * rL)) + ℓ_q * resQ) + ℓ_q) ≃
      (((Fin hC ⊕ (Fin (ℓ_q * rL) ⊕ Fin (ℓ_c * rL))) ⊕ Fin (ℓ_q * resQ)) ⊕ Fin ℓ_q) :=
    finSumFinEquiv.symm.trans
      (Equiv.sumCongr
        (finSumFinEquiv.symm.trans
          (Equiv.sumCongr
            (finSumFinEquiv.symm.trans
              (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv.symm))
            (Equiv.refl _)))
        (Equiv.refl _))
  let e2 : (((Fin hC ⊕ (Fin (ℓ_q * rL) ⊕ Fin (ℓ_c * rL))) ⊕ Fin (ℓ_q * resQ)) ⊕ Fin ℓ_q) ≃
      ((Fin hC ⊕ ((Fin (ℓ_q * 1) ⊕ Fin (ℓ_q * rL)) ⊕ Fin (ℓ_q * resQ))) ⊕ Fin (ℓ_c * rL)) :=
    { toFun
        | Sum.inl (Sum.inl (Sum.inl c)) => Sum.inl (Sum.inl c)
        | Sum.inl (Sum.inl (Sum.inr (Sum.inl rq))) => Sum.inl (Sum.inr (Sum.inl (Sum.inr rq)))
        | Sum.inl (Sum.inl (Sum.inr (Sum.inr rc))) => Sum.inr rc
        | Sum.inl (Sum.inr s) => Sum.inl (Sum.inr (Sum.inr s))
        | Sum.inr i => Sum.inl (Sum.inr (Sum.inl (Sum.inl (finCongr (Nat.mul_one ℓ_q).symm i))))
      invFun
        | Sum.inl (Sum.inl c) => Sum.inl (Sum.inl (Sum.inl c))
        | Sum.inl (Sum.inr (Sum.inl (Sum.inl i))) =>
            Sum.inr (finCongr (Nat.mul_one ℓ_q) i)
        | Sum.inl (Sum.inr (Sum.inl (Sum.inr rq))) => Sum.inl (Sum.inl (Sum.inr (Sum.inl rq)))
        | Sum.inl (Sum.inr (Sum.inr s)) => Sum.inl (Sum.inr s)
        | Sum.inr rc => Sum.inl (Sum.inl (Sum.inr (Sum.inr rc)))
      left_inv := fun x => by
        rcases x with (((c | (rq | rc)) | s) | i) <;> simp
      right_inv := fun y => by
        rcases y with ((c | ((i | rq) | s)) | rc) <;> simp }
  let e3 : ((Fin hC ⊕ ((Fin (ℓ_q * 1) ⊕ Fin (ℓ_q * rL)) ⊕ Fin (ℓ_q * resQ))) ⊕ Fin (ℓ_c * rL)) ≃
      Fin ((hC + ((ℓ_q * 1 + ℓ_q * rL) + ℓ_q * resQ)) + ℓ_c * rL) :=
    (Equiv.sumCongr
      ((Equiv.sumCongr (Equiv.refl _)
        ((Equiv.sumCongr finSumFinEquiv (Equiv.refl _)).trans finSumFinEquiv)).trans
        finSumFinEquiv)
      (Equiv.refl _)).trans finSumFinEquiv
  (e1.trans e2).trans e3

end DQRE

/-- Entrywise formula for computational-basis dephasing: zeroes off-diagonal entries. -/
theorem QProg.eval_dephase_toLinearMap_apply (d : ℕ)
    (M : Matrix (Fin d → Bool) (Fin d → Bool) ℂ) (a b : Fin d → Bool) :
    (QProg.dephase d).eval.toLinearMap M a b = if a = b then M a b else 0 := by
  simp only [QProg.eval_dephase, CPTPChannel.measureAndApply_toLinearMap_apply,
    CPTPChannel.id_toLinearMap, LinearMap.id_apply, classicalDensityBranch_apply, id_eq]
  rw [Finset.sum_eq_single a]
  · by_cases hab : a = b
    · subst hab; simp
    · simp [hab, Ne.symm hab]
  · intro x _ hx; simp [Ne.symm hx]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Two quantum programs preceded by `QProg.dephase m` have identical CPTP semantics iff they agree
on all computational basis states. -/
theorem QProg.eval_dephase_comp_eq_of_basisState {m n : ℕ} (P Q : QProg m n)
    (h : ∀ x : Fin m → Bool, P.eval.applyState (basisState x) = Q.eval.applyState (basisState x)) :
    ((QProg.dephase m).comp P).eval = ((QProg.dephase m).comp Q).eval := by
  apply CPTPChannel.ext; ext M a b
  have hdeph : (QProg.dephase m).eval.toLinearMap M =
      ∑ x : Fin m → Bool, M x x • (basisState x).mat := by
    ext i j
    rw [QProg.eval_dephase_toLinearMap_apply, Matrix.sum_apply]
    rw [Finset.sum_eq_single i]
    · by_cases hij : i = j
      · subst hij; simp [basisState_mat_apply]
      · simp [hij, Ne.symm hij, basisState_mat_apply]
    · intro x _ hx; simp [basisState_mat_apply, Ne.symm hx]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  simp only [QProg.eval_comp, CPTPChannel.comp_toLinearMap, LinearMap.comp_apply, hdeph, map_sum,
    Matrix.sum_apply, map_smul, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  simpa only [CPTPChannel.applyState_mat] using
    congrFun (congrFun (congrArg DensityState.mat (h x)) a) b

/-- Computational-basis dephasing is idempotent. -/
theorem QProg.eval_dephase_comp_dephase (d : ℕ) :
    (QProg.dephase d).eval.comp (QProg.dephase d).eval = (QProg.dephase d).eval := by
  apply CPTPChannel.ext; ext M a b
  simp only [CPTPChannel.comp_toLinearMap, LinearMap.comp_apply,
    QProg.eval_dephase_toLinearMap_apply]
  split_ifs <;> simp

/-- Tensoring `k` copies of `QProg.dephase w` via `QProg.foldTensor` equals `QProg.dephase (k * w)`.
-/
theorem QProg.eval_foldTensor_dephase (k w : ℕ) :
    (QProg.foldTensor k (fun _ => QProg.dephase w)).eval = (QProg.dephase (k * w)).eval := by
  induction k with
  | zero =>
    apply CPTPChannel.ext; ext M a b
    have ha : a = b := funext fun i => absurd i.isLt (by simp)
    subst ha
    simp only [QProg.foldTensor_zero, QProg.eval_reindex, CPTPChannel.reindex_toLinearMap_apply,
      QProg.eval_dephase_toLinearMap_apply, ite_true]
    exact congrArg₂ M (funext fun i => absurd i.isLt (by simp))
      (funext fun i => absurd i.isLt (by simp))
  | succ k ih =>
    apply CPTPChannel.ext; ext M a b
    simp only [QProg.foldTensor_succ, QProg.eval_comp, QProg.eval_tensor, QProg.eval_reindex, ih,
      CPTPChannel.comp_toLinearMap, LinearMap.comp_apply, CPTPChannel.reindex_toLinearMap_apply,
      CPTPChannel.tensor_eq, CPTPChannel.onRight_toLinearMap_apply,
      CPTPChannel.onLeft_toLinearMap_apply, QProg.eval_dephase_toLinearMap_apply,
      Matrix.of_apply, Equiv.symm_symm]
    have hiff : ((splitBitsEquiv (k * w) w
        ((bitEquiv (finCongr (Nat.succ_mul k w).symm)).symm a)).2 =
        (splitBitsEquiv (k * w) w
          ((bitEquiv (finCongr (Nat.succ_mul k w).symm)).symm b)).2 ∧
        (splitBitsEquiv (k * w) w
          ((bitEquiv (finCongr (Nat.succ_mul k w).symm)).symm a)).1 =
        (splitBitsEquiv (k * w) w
          ((bitEquiv (finCongr (Nat.succ_mul k w).symm)).symm b)).1) ↔ a = b := by
      constructor
      · rintro ⟨h2, h1⟩
        have hpair : splitBitsEquiv (k * w) w
            ((bitEquiv (finCongr (Nat.succ_mul k w).symm)).symm a) =
            splitBitsEquiv (k * w) w
              ((bitEquiv (finCongr (Nat.succ_mul k w).symm)).symm b) := Prod.ext h1 h2
        exact (bitEquiv (finCongr (Nat.succ_mul k w).symm)).symm.injective
          ((splitBitsEquiv (k * w) w).injective hpair)
      · intro hab; subst hab; exact ⟨rfl, rfl⟩
    by_cases hab : a = b
    · subst hab
      have h1 : (splitBitsEquiv (k * w) w
          ((bitEquiv (finCongr (Nat.succ_mul k w).symm)).symm a)).2 =
          (splitBitsEquiv (k * w) w
            ((bitEquiv (finCongr (Nat.succ_mul k w).symm)).symm a)).2 := rfl
      have h2 : (splitBitsEquiv (k * w) w
          ((bitEquiv (finCongr (Nat.succ_mul k w).symm)).symm a)).1 =
          (splitBitsEquiv (k * w) w
            ((bitEquiv (finCongr (Nat.succ_mul k w).symm)).symm a)).1 := rfl
      have hback : (bitEquiv (finCongr (Nat.succ_mul k w))).symm
          ((splitBitsEquiv (k * w) w).symm
            (splitBitsEquiv (k * w) w
              ((bitEquiv (finCongr (Nat.succ_mul k w).symm)).symm a))) = a := by
        rw [Equiv.symm_apply_apply]
        ext i; simp [bitEquiv_symm_apply]
      simp only [ite_true, Prod.mk.eta, hback]
    · have hn : ¬((splitBitsEquiv (k * w) w
          ((bitEquiv (finCongr (Nat.succ_mul k w).symm)).symm a)).2 =
          (splitBitsEquiv (k * w) w
            ((bitEquiv (finCongr (Nat.succ_mul k w).symm)).symm b)).2 ∧
          (splitBitsEquiv (k * w) w
            ((bitEquiv (finCongr (Nat.succ_mul k w).symm)).symm a)).1 =
          (splitBitsEquiv (k * w) w
            ((bitEquiv (finCongr (Nat.succ_mul k w).symm)).symm b)).1) :=
        fun h => hab (hiff.mp h)
      by_cases h2 : (splitBitsEquiv (k * w) w
          ((bitEquiv (finCongr (Nat.succ_mul k w).symm)).symm a)).2 =
          (splitBitsEquiv (k * w) w
            ((bitEquiv (finCongr (Nat.succ_mul k w).symm)).symm b)).2
      · have h1 : (splitBitsEquiv (k * w) w
            ((bitEquiv (finCongr (Nat.succ_mul k w).symm)).symm a)).1 ≠
            (splitBitsEquiv (k * w) w
              ((bitEquiv (finCongr (Nat.succ_mul k w).symm)).symm b)).1 :=
          fun h => hn ⟨h2, h⟩
        simp [hab, h2, h1]
      · simp [hab, h2]

namespace DQRE

/-- Prefix stage of DQRE encoding mapping `(p, I)` (on `k + ℓ_q` qubits) to
`((Ĉ, ρ̂_1...ρ̂_{ℓ_q}), r_c)` where `r_c` holds `ℓ_c` classical copies of the randomness `r`. -/
noncomputable def encPrefixProg (D : DQRE) (n : ℕ) {k ℓ_q ℓ_c ℓ_out : ℕ}
    (U : QProg (k + (ℓ_q + ℓ_c)) ℓ_out) :
    QProg (k + ℓ_q)
      ((D.hatCLen n U.fixParamCost ℓ_q ℓ_c ℓ_out +
        ℓ_q * D.qLabQ n U.fixParamCost ℓ_q ℓ_c ℓ_out) +
        ℓ_c * D.rLen n U.fixParamCost ℓ_q ℓ_c ℓ_out) :=
  let s := U.fixParamCost
  let rL := D.rLen n s ℓ_q ℓ_c ℓ_out
  let hC := D.hatCLen n s ℓ_q ℓ_c ℓ_out
  let res := D.resQ n s ℓ_q ℓ_c ℓ_out
  let splitR : QProg rL (ℓ_q * rL + ℓ_c * rL) :=
    ((QProg.dephase rL).comp (QProg.copyBits rL)).comp
      ((QProg.dupClassical rL ℓ_q).tensor (QProg.dupClassical rL ℓ_c))
  let encStep : QProg k ((hC + (ℓ_q * rL + ℓ_c * rL)) + ℓ_q * res) :=
    (D.enc n U).comp ((((QProg.id hC).tensor splitR).tensor (QProg.id (ℓ_q * res))))
  ((encStep.tensor (QProg.id ℓ_q)).comp
    (QProg.reindex (dqreRouteEquiv hC rL ℓ_q res ℓ_c))).comp
    (((QProg.id hC).tensor
      ((QProg.reindex (interleaveTriplesEquiv ℓ_q 1 rL res)).comp
        (QProg.foldTensor ℓ_q (D.labQ n s ℓ_q ℓ_c ℓ_out)))).tensor (QProg.id (ℓ_c * rL)))

/-- Core DQRE encoding `QProg` mapping `(p, x, I)` (on `(k + ℓ_c) + ℓ_q` qubits) to
`(Ĉ, ρ̂_1...ρ̂_{ℓ_q}, x̂_1...x̂_{ℓ_c})` on `D.encOutLen n U.fixParamCost ℓ_q ℓ_c ℓ_out` qubits,
explicitly dephasing the classical randomness `r` and every classical label `x̂_i`. -/
noncomputable def encodeCoreProg (D : DQRE) (n : ℕ) {k ℓ_q ℓ_c ℓ_out : ℕ}
    (U : QProg (k + (ℓ_q + ℓ_c)) ℓ_out) :
    QProg ((k + ℓ_c) + ℓ_q) (D.encOutLen n U.fixParamCost ℓ_q ℓ_c ℓ_out) :=
  let s := U.fixParamCost
  let rL := D.rLen n s ℓ_q ℓ_c ℓ_out
  let hC := D.hatCLen n s ℓ_q ℓ_c ℓ_out
  let qL := D.qLabQ n s ℓ_q ℓ_c ℓ_out
  let cL := D.cLabLen n s ℓ_q ℓ_c ℓ_out
  let sepX : QProg ((k + ℓ_c) + ℓ_q) ((k + ℓ_q) + ℓ_c) :=
    QProg.reindex (insertMidEquiv k ℓ_c ℓ_q)
  let labCStep : QProg (ℓ_c * rL + ℓ_c) (ℓ_c * cL) :=
    ((QProg.swap (ℓ_c * rL) ℓ_c).comp
      (((QProg.reindex (finCongr (Nat.mul_one ℓ_c).symm)).tensor (QProg.id (ℓ_c * rL))).comp
        (QProg.reindex (interleaveBlocksEquiv ℓ_c 1 rL)))).comp
      (QProg.foldTensor ℓ_c fun i => (D.labC n s ℓ_q ℓ_c ℓ_out i).comp (QProg.dephase cL))
  (sepX.comp (((D.encPrefixProg n U).tensor (QProg.id ℓ_c)).comp
    (QProg.assocLR (hC + ℓ_q * qL) (ℓ_c * rL) ℓ_c))).comp
    ((QProg.id (hC + ℓ_q * qL)).tensor labCStep)

/-- Factoring equation relating `encodeCoreProg` to `encPrefixProg` and the classical label stage.
-/
theorem encodeCoreProg_eq_encPrefix (D : DQRE) (n : ℕ) {k ℓ_q ℓ_c ℓ_out : ℕ}
    (U : QProg (k + (ℓ_q + ℓ_c)) ℓ_out) :
    D.encodeCoreProg n U =
      let s := U.fixParamCost
      let rL := D.rLen n s ℓ_q ℓ_c ℓ_out
      let hC := D.hatCLen n s ℓ_q ℓ_c ℓ_out
      let qL := D.qLabQ n s ℓ_q ℓ_c ℓ_out
      let cL := D.cLabLen n s ℓ_q ℓ_c ℓ_out
      let sepX : QProg ((k + ℓ_c) + ℓ_q) ((k + ℓ_q) + ℓ_c) :=
        QProg.reindex (insertMidEquiv k ℓ_c ℓ_q)
      let labCStep : QProg (ℓ_c * rL + ℓ_c) (ℓ_c * cL) :=
        ((QProg.swap (ℓ_c * rL) ℓ_c).comp
          (((QProg.reindex (finCongr (Nat.mul_one ℓ_c).symm)).tensor (QProg.id (ℓ_c * rL))).comp
            (QProg.reindex (interleaveBlocksEquiv ℓ_c 1 rL)))).comp
          (QProg.foldTensor ℓ_c fun i => (D.labC n s ℓ_q ℓ_c ℓ_out i).comp (QProg.dephase cL))
      (sepX.comp (((D.encPrefixProg n U).tensor (QProg.id ℓ_c)).comp
        (QProg.assocLR (hC + ℓ_q * qL) (ℓ_c * rL) ℓ_c))).comp
        ((QProg.id (hC + ℓ_q * qL)).tensor labCStep) := by
  rfl

/-- The `r_c` randomness register output by `encPrefixProg` is already classically dephased. -/
theorem eval_encPrefixProg_dephase_rc (D : DQRE) (n : ℕ) {k ℓ_q ℓ_c ℓ_out : ℕ}
    (U : QProg (k + (ℓ_q + ℓ_c)) ℓ_out) :
    ((QProg.id (D.hatCLen n U.fixParamCost ℓ_q ℓ_c ℓ_out +
        ℓ_q * D.qLabQ n U.fixParamCost ℓ_q ℓ_c ℓ_out)).tensor
      (QProg.dephase (ℓ_c * D.rLen n U.fixParamCost ℓ_q ℓ_c ℓ_out))).eval.comp
        (D.encPrefixProg n U).eval = (D.encPrefixProg n U).eval := by
  set s := U.fixParamCost
  set rL := D.rLen n s ℓ_q ℓ_c ℓ_out
  set hC := D.hatCLen n s ℓ_q ℓ_c ℓ_out
  set res := D.resQ n s ℓ_q ℓ_c ℓ_out
  set qL := D.qLabQ n s ℓ_q ℓ_c ℓ_out
  set splitR : QProg rL (ℓ_q * rL + ℓ_c * rL) :=
    ((QProg.dephase rL).comp (QProg.copyBits rL)).comp
      ((QProg.dupClassical rL ℓ_q).tensor (QProg.dupClassical rL ℓ_c))
  have hsplit_deph : ((QProg.id (ℓ_q * rL)).tensor (QProg.dephase (ℓ_c * rL))).eval.comp
      splitR.eval = splitR.eval := by
    have h1 : ((QProg.dephase rL).comp
          (((QProg.copyBits rL).comp
            ((QProg.dupClassical rL ℓ_q).tensor (QProg.dupClassical rL ℓ_c))).comp
            ((QProg.id (ℓ_q * rL)).tensor (QProg.dephase (ℓ_c * rL))))).eval =
        ((QProg.dephase rL).comp
          ((QProg.copyBits rL).comp
            ((QProg.dupClassical rL ℓ_q).tensor (QProg.dupClassical rL ℓ_c)))).eval := by
      refine QProg.eval_dephase_comp_eq_of_basisState _ _ fun r => ?_
      simp only [QProg.eval_comp, CPTPChannel.comp_applyState, QProg.eval_copyBits_basisState,
        ← joinState_basisState, QProg.eval_tensor_joinState, QProg.eval_dupClassical_basisState,
        QProg.eval_id, CPTPChannel.id_applyState]
      congr 1
      have htp : ∀ m : ℕ, (QProg.dephase (m * rL)).eval.applyState
          (tensorPowQubits m (basisState r)) = tensorPowQubits m (basisState r) := by
        intro m; rw [← QProg.eval_foldTensor_dephase]
        induction m with
        | zero =>
          apply DensityState.ext; ext a b
          have ha : a = b := funext fun i => absurd i.isLt (by simp)
          subst ha
          simp only [QProg.foldTensor_zero, QProg.eval_reindex, CPTPChannel.reindex_applyState,
            reindexState_mat, submatrix_apply]
          exact congrArg₂ (tensorPowQubits 0 (basisState r)).mat
            (funext fun i => absurd i.isLt (by simp)) (funext fun i => absurd i.isLt (by simp))
        | succ m ih =>
          rw [tensorPowQubits_succ, QProg.foldTensor_succ]
          simp only [QProg.eval_comp, CPTPChannel.comp_applyState, QProg.eval_reindex,
            CPTPChannel.reindex_applyState]
          have hcancel : reindexState (bitEquiv (finCongr (Nat.succ_mul m rL)))
              (reindexState (bitEquiv (finCongr (Nat.succ_mul m rL).symm))
                (joinState (tensorPowQubits m (basisState r)) (basisState r))) =
              joinState (tensorPowQubits m (basisState r)) (basisState r) := by
            apply DensityState.ext; ext a b
            simp only [reindexState_mat, submatrix_apply]
            have ha : (bitEquiv (finCongr (Nat.succ_mul m rL).symm)).symm
                ((bitEquiv (finCongr (Nat.succ_mul m rL))).symm a) = a := by
              ext i; simp [bitEquiv_symm_apply]
            have hb : (bitEquiv (finCongr (Nat.succ_mul m rL).symm)).symm
                ((bitEquiv (finCongr (Nat.succ_mul m rL))).symm b) = b := by
              ext i; simp [bitEquiv_symm_apply]
            rw [ha, hb]
          rw [hcancel, QProg.eval_tensor_joinState, ih]
          have hdb : (QProg.dephase rL).eval.applyState (basisState r) = basisState r := by
            apply DensityState.ext; ext a b
            rw [CPTPChannel.applyState_mat, QProg.eval_dephase_toLinearMap_apply]
            by_cases hab : a = b
            · subst hab; simp
            · by_cases har : a = r
              · subst har; simp [hab, Ne.symm hab, basisState_mat_apply]
              · simp [hab, har, basisState_mat_apply]
          rw [hdb]
      exact htp ℓ_c
    simpa only [splitR, QProg.eval_comp, CPTPChannel.comp_assoc] using h1
  -- Push `(id (hC + ℓ_q * qL)) ⊗ (dephase (ℓ_c * rL))` back through `labQ` and `dqreRouteEquiv`.
  let D_rc : QProg (ℓ_c * rL) (ℓ_c * rL) := QProg.dephase (ℓ_c * rL)
  let labQBlk : QProg (hC + ((ℓ_q * 1 + ℓ_q * rL) + ℓ_q * res)) (hC + ℓ_q * qL) :=
    (QProg.id hC).tensor ((QProg.reindex (interleaveTriplesEquiv ℓ_q 1 rL res)).comp
      (QProg.foldTensor ℓ_q (D.labQ n s ℓ_q ℓ_c ℓ_out)))
  have hcomm1 : ((QProg.id (hC + ℓ_q * qL)).tensor D_rc).eval.comp
        (labQBlk.tensor (QProg.id (ℓ_c * rL))).eval =
      (labQBlk.tensor (QProg.id (ℓ_c * rL))).eval.comp
        ((QProg.id (hC + ((ℓ_q * 1 + ℓ_q * rL) + ℓ_q * res))).tensor D_rc).eval := by
    apply CPTPChannel.ext; ext M a b
    simp only [QProg.eval_tensor, QProg.eval_id, CPTPChannel.comp_toLinearMap, LinearMap.comp_apply,
      CPTPChannel.reindex_toLinearMap_apply, CPTPChannel.tensor_eq,
      CPTPChannel.onRight_toLinearMap_apply, CPTPChannel.onLeft_toLinearMap_apply,
      CPTPChannel.id_toLinearMap, LinearMap.id_apply, Equiv.symm_symm, Matrix.of_apply,
      QProg.eval_dephase_toLinearMap_apply, D_rc]
    by_cases h2 : (splitBitsEquiv (hC + ℓ_q * qL) (ℓ_c * rL) a).2 =
        (splitBitsEquiv (hC + ℓ_q * qL) (ℓ_c * rL) b).2
    · simp only [h2, ↓reduceIte, splitBitsEquiv_symm_apply, splitBitsEquiv_appendBits]
    · simp only [h2, ↓reduceIte, splitBitsEquiv_symm_apply, splitBitsEquiv_appendBits]
      have hzero : (Matrix.of fun (_ _ : Fin (hC + ((ℓ_q * 1 + ℓ_q * rL) + ℓ_q * res)) → Bool) =>
          (0 : ℂ)) = 0 := by ext i j; rfl
      rw [hzero, map_zero, Matrix.zero_apply]
  have hcomm2 : ((QProg.id (hC + ((ℓ_q * 1 + ℓ_q * rL) + ℓ_q * res))).tensor D_rc).eval.comp
        (QProg.reindex (dqreRouteEquiv hC rL ℓ_q res ℓ_c)).eval =
      (QProg.reindex (dqreRouteEquiv hC rL ℓ_q res ℓ_c)).eval.comp
        (((((QProg.id hC).tensor ((QProg.id (ℓ_q * rL)).tensor D_rc)).tensor
          (QProg.id (ℓ_q * res))).tensor (QProg.id ℓ_q)).eval) := by
    apply CPTPChannel.ext; ext M a b
    simp only [QProg.eval_tensor, QProg.eval_id, QProg.eval_reindex,
      CPTPChannel.comp_toLinearMap, LinearMap.comp_apply, CPTPChannel.reindex_toLinearMap_apply,
      CPTPChannel.tensor_eq, CPTPChannel.onRight_toLinearMap_apply,
      CPTPChannel.onLeft_toLinearMap_apply, CPTPChannel.id_toLinearMap, LinearMap.id_apply,
      Equiv.symm_symm, Matrix.of_apply, QProg.eval_dephase_toLinearMap_apply, D_rc]
    have hrc_eq : ∀ z : Fin ((hC + ((ℓ_q * 1 + ℓ_q * rL) + ℓ_q * res)) + ℓ_c * rL) → Bool,
        let w := (bitEquiv (dqreRouteEquiv hC rL ℓ_q res ℓ_c)).symm z
        (splitBitsEquiv (ℓ_q * rL) (ℓ_c * rL)
          (splitBitsEquiv hC (ℓ_q * rL + ℓ_c * rL)
            (splitBitsEquiv (hC + (ℓ_q * rL + ℓ_c * rL)) (ℓ_q * res)
              (splitBitsEquiv ((hC + (ℓ_q * rL + ℓ_c * rL)) + ℓ_q * res) ℓ_q w).1).1).2).2 =
          (splitBitsEquiv (hC + ((ℓ_q * 1 + ℓ_q * rL) + ℓ_q * res)) (ℓ_c * rL) z).2 := by
      intro z; ext i
      simp [bitEquiv_symm_apply, dqreRouteEquiv,
        finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
        finSumFinEquiv_apply_right]
    rw [hrc_eq a, hrc_eq b]
    by_cases h2 : (splitBitsEquiv (hC + ((ℓ_q * 1 + ℓ_q * rL) + ℓ_q * res)) (ℓ_c * rL) a).2 =
        (splitBitsEquiv (hC + ((ℓ_q * 1 + ℓ_q * rL) + ℓ_q * res)) (ℓ_c * rL) b).2
    · simp only [h2, ↓reduceIte]
      have hpa : (splitBitsEquiv (hC + ((ℓ_q * 1 + ℓ_q * rL) + ℓ_q * res)) (ℓ_c * rL)).symm
          ((splitBitsEquiv _ _ a).1, (splitBitsEquiv _ _ b).2) = a := by
        rw [← h2, Prod.mk.eta, Equiv.symm_apply_apply]
      have hpb : (splitBitsEquiv (hC + ((ℓ_q * 1 + ℓ_q * rL) + ℓ_q * res)) (ℓ_c * rL)).symm
          ((splitBitsEquiv _ _ b).1, (splitBitsEquiv _ _ b).2) = b := by
        rw [Prod.mk.eta, Equiv.symm_apply_apply]
      have hqa : ∀ z : Fin ((hC + ((ℓ_q * 1 + ℓ_q * rL) + ℓ_q * res)) + ℓ_c * rL) → Bool,
          (splitBitsEquiv ((hC + (ℓ_q * rL + ℓ_c * rL)) + ℓ_q * res) ℓ_q).symm
            ((splitBitsEquiv (hC + (ℓ_q * rL + ℓ_c * rL)) (ℓ_q * res)).symm
              ((splitBitsEquiv hC (ℓ_q * rL + ℓ_c * rL)).symm
                ((splitBitsEquiv hC (ℓ_q * rL + ℓ_c * rL)
                  (splitBitsEquiv (hC + (ℓ_q * rL + ℓ_c * rL)) (ℓ_q * res)
                    (splitBitsEquiv ((hC + (ℓ_q * rL + ℓ_c * rL)) + ℓ_q * res) ℓ_q
                      ((bitEquiv (dqreRouteEquiv hC rL ℓ_q res ℓ_c)).symm z)).1).1).1,
                 (splitBitsEquiv (ℓ_q * rL) (ℓ_c * rL)).symm
                  ((splitBitsEquiv (ℓ_q * rL) (ℓ_c * rL)
                    (splitBitsEquiv hC (ℓ_q * rL + ℓ_c * rL)
                      (splitBitsEquiv (hC + (ℓ_q * rL + ℓ_c * rL)) (ℓ_q * res)
                        (splitBitsEquiv ((hC + (ℓ_q * rL + ℓ_c * rL)) + ℓ_q * res) ℓ_q
                          ((bitEquiv (dqreRouteEquiv hC rL ℓ_q res ℓ_c)).symm z)).1).1).2).1,
                   (splitBitsEquiv (hC + ((ℓ_q * 1 + ℓ_q * rL) + ℓ_q * res)) (ℓ_c * rL) z).2)),
               (splitBitsEquiv (hC + (ℓ_q * rL + ℓ_c * rL)) (ℓ_q * res)
                (splitBitsEquiv ((hC + (ℓ_q * rL + ℓ_c * rL)) + ℓ_q * res) ℓ_q
                  ((bitEquiv (dqreRouteEquiv hC rL ℓ_q res ℓ_c)).symm z)).1).2),
             (splitBitsEquiv ((hC + (ℓ_q * rL + ℓ_c * rL)) + ℓ_q * res) ℓ_q
              ((bitEquiv (dqreRouteEquiv hC rL ℓ_q res ℓ_c)).symm z)).2) =
            (bitEquiv (dqreRouteEquiv hC rL ℓ_q res ℓ_c)).symm z := fun z => by
        rw [← hrc_eq z, Prod.mk.eta, Equiv.symm_apply_apply, Prod.mk.eta, Equiv.symm_apply_apply,
          Prod.mk.eta, Equiv.symm_apply_apply, Prod.mk.eta, Equiv.symm_apply_apply]
      rw [hpa, hpb, ← h2, hqa a, h2, hqa b]
    · simp only [h2, ↓reduceIte]
  have hten_id_r : ∀ {a₁ b₁ c₁ d : ℕ} (P₂ : QProg b₁ c₁) (P₁ : QProg a₁ b₁),
      (P₂.tensor (QProg.id d)).eval.comp (P₁.tensor (QProg.id d)).eval =
        ((P₁.comp P₂).tensor (QProg.id d)).eval := by
    intro a₁ b₁ c₁ d P₂ P₁
    apply CPTPChannel.ext; ext M u v
    simp only [QProg.eval_tensor, QProg.eval_comp, QProg.eval_id, CPTPChannel.tensor_id_right,
      CPTPChannel.comp_toLinearMap, LinearMap.comp_apply, CPTPChannel.reindex_toLinearMap_apply,
      CPTPChannel.onLeft_toLinearMap_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
    rfl
  have hten_id_l : ∀ {a₂ b₂ c₂ d : ℕ} (Q₂ : QProg b₂ c₂) (Q₁ : QProg a₂ b₂),
      ((QProg.id d).tensor Q₂).eval.comp ((QProg.id d).tensor Q₁).eval =
        ((QProg.id d).tensor (Q₁.comp Q₂)).eval := by
    intro a₂ b₂ c₂ d Q₂ Q₁
    apply CPTPChannel.ext; ext M u v
    simp only [QProg.eval_tensor, QProg.eval_comp, QProg.eval_id, CPTPChannel.tensor_id_left,
      CPTPChannel.comp_toLinearMap, LinearMap.comp_apply, CPTPChannel.reindex_toLinearMap_apply,
      CPTPChannel.onRight_toLinearMap_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
    rfl
  have hcomm3 : (((((QProg.id hC).tensor ((QProg.id (ℓ_q * rL)).tensor D_rc)).tensor
          (QProg.id (ℓ_q * res))).tensor (QProg.id ℓ_q)).eval).comp
        ((((D.enc n U).comp ((((QProg.id hC).tensor splitR).tensor (QProg.id (ℓ_q * res))))).tensor
          (QProg.id ℓ_q)).eval) =
      ((((D.enc n U).comp ((((QProg.id hC).tensor splitR).tensor (QProg.id (ℓ_q * res))))).tensor
          (QProg.id ℓ_q)).eval) := by
    have hinner : (((QProg.id hC).tensor ((QProg.id (ℓ_q * rL)).tensor D_rc)).tensor
          (QProg.id (ℓ_q * res))).eval.comp
        (((D.enc n U).comp (((QProg.id hC).tensor splitR).tensor (QProg.id (ℓ_q * res)))).eval) =
        ((D.enc n U).comp (((QProg.id hC).tensor splitR).tensor (QProg.id (ℓ_q * res)))).eval := by
      rw [QProg.eval_comp, ← CPTPChannel.comp_assoc, hten_id_r]
      have hmid : (((QProg.id hC).tensor splitR).comp
            ((QProg.id hC).tensor ((QProg.id (ℓ_q * rL)).tensor D_rc))).eval =
          ((QProg.id hC).tensor splitR).eval := by
        rw [QProg.eval_comp, hten_id_l, QProg.eval_tensor, QProg.eval_tensor]
        have hs : (splitR.comp ((QProg.id (ℓ_q * rL)).tensor D_rc)).eval = splitR.eval := by
          rw [QProg.eval_comp]; exact hsplit_deph
        rw [hs]
      rw [QProg.eval_tensor, QProg.eval_tensor, hmid]
    rw [hten_id_r, QProg.eval_tensor, QProg.eval_tensor, QProg.eval_comp, hinner]
  simp only [encPrefixProg, QProg.eval_comp]
  rw [← CPTPChannel.comp_assoc ((QProg.id (hC + ℓ_q * qL)).tensor D_rc).eval, hcomm1,
    CPTPChannel.comp_assoc, ← CPTPChannel.comp_assoc
      ((QProg.id (hC + ((ℓ_q * 1 + ℓ_q * rL) + ℓ_q * res))).tensor D_rc).eval, hcomm2,
    CPTPChannel.comp_assoc, hcomm3]

/-- The classical label register `ℓ_c * cL` output by `encodeCoreProg` is already classically
dephased. -/
theorem eval_encodeCoreProg_dephase_labels (D : DQRE) (n : ℕ) {k ℓ_q ℓ_c ℓ_out : ℕ}
    (U : QProg (k + (ℓ_q + ℓ_c)) ℓ_out) :
    ((QProg.id (D.hatCLen n U.fixParamCost ℓ_q ℓ_c ℓ_out +
        ℓ_q * D.qLabQ n U.fixParamCost ℓ_q ℓ_c ℓ_out)).tensor
      (QProg.dephase (ℓ_c * D.cLabLen n U.fixParamCost ℓ_q ℓ_c ℓ_out))).eval.comp
        (D.encodeCoreProg n U).eval = (D.encodeCoreProg n U).eval := by
  set s := U.fixParamCost
  set rL := D.rLen n s ℓ_q ℓ_c ℓ_out
  set hC := D.hatCLen n s ℓ_q ℓ_c ℓ_out
  set qL := D.qLabQ n s ℓ_q ℓ_c ℓ_out
  set cL := D.cLabLen n s ℓ_q ℓ_c ℓ_out
  have hfold : ∀ (m : ℕ) (P : Fin m → QProg (1 + rL) cL),
      (QProg.dephase (m * cL)).eval.comp
        (QProg.foldTensor m fun i => (P i).comp (QProg.dephase cL)).eval =
      (QProg.foldTensor m fun i => (P i).comp (QProg.dephase cL)).eval := by
    intro m P
    induction m with
    | zero =>
      apply CPTPChannel.ext; ext M a b
      have ha : a = b := funext fun i => absurd i.isLt (by simp)
      subst ha
      simp only [CPTPChannel.comp_toLinearMap, LinearMap.comp_apply,
        QProg.eval_dephase_toLinearMap_apply, ite_true]
    | succ m ih =>
      rw [QProg.foldTensor_succ, QProg.eval_comp, QProg.eval_comp]
      have hre : (QProg.dephase ((m + 1) * cL)).eval.comp
            (QProg.reindex (finCongr (Nat.succ_mul m cL).symm)).eval =
          (QProg.reindex (finCongr (Nat.succ_mul m cL).symm)).eval.comp
            ((QProg.dephase (m * cL)).tensor (QProg.dephase cL)).eval := by
        apply CPTPChannel.ext; ext M a b
        simp only [QProg.eval_reindex, QProg.eval_tensor, CPTPChannel.comp_toLinearMap,
          LinearMap.comp_apply, CPTPChannel.reindex_toLinearMap_apply, CPTPChannel.tensor_eq,
          CPTPChannel.onRight_toLinearMap_apply, CPTPChannel.onLeft_toLinearMap_apply,
          QProg.eval_dephase_toLinearMap_apply, Matrix.of_apply, Equiv.symm_symm]
        by_cases hab : a = b
        · subst hab
          simp only [ite_true, Prod.mk.eta, Equiv.symm_apply_apply]
        · have hne : (bitEquiv (finCongr (Nat.succ_mul m cL).symm)).symm a ≠
              (bitEquiv (finCongr (Nat.succ_mul m cL).symm)).symm b :=
            fun h => hab ((bitEquiv (finCongr (Nat.succ_mul m cL).symm)).symm.injective h)
          by_cases h2 : (splitBitsEquiv (m * cL) cL
              ((bitEquiv (finCongr (Nat.succ_mul m cL).symm)).symm a)).2 =
              (splitBitsEquiv (m * cL) cL
                ((bitEquiv (finCongr (Nat.succ_mul m cL).symm)).symm b)).2
          · have h1 : (splitBitsEquiv (m * cL) cL
                ((bitEquiv (finCongr (Nat.succ_mul m cL).symm)).symm a)).1 ≠
                (splitBitsEquiv (m * cL) cL
                  ((bitEquiv (finCongr (Nat.succ_mul m cL).symm)).symm b)).1 :=
              fun h => hne ((splitBitsEquiv (m * cL) cL).injective (Prod.ext h h2))
            simp [hab, h2, h1]
          · simp [hab, h2]
      have hten : ∀ {a₁ b₁ a₂ b₂ : ℕ} (A : QProg a₁ b₁) (B : QProg a₂ b₂),
          ((QProg.dephase b₁).tensor (QProg.dephase b₂)).eval.comp (A.tensor B).eval =
            ((A.comp (QProg.dephase b₁)).tensor (B.comp (QProg.dephase b₂))).eval := by
        intro a₁ b₁ a₂ b₂ A B
        apply CPTPChannel.ext; ext M u v
        simp only [QProg.eval_tensor, QProg.eval_comp, CPTPChannel.comp_toLinearMap,
          LinearMap.comp_apply, CPTPChannel.reindex_toLinearMap_apply, CPTPChannel.tensor_eq,
          CPTPChannel.onRight_toLinearMap_apply, CPTPChannel.onLeft_toLinearMap_apply,
          QProg.eval_dephase_toLinearMap_apply, Matrix.of_apply, Equiv.symm_symm,
          Equiv.apply_symm_apply]
        by_cases h2 : (splitBitsEquiv b₁ b₂ u).2 = (splitBitsEquiv b₁ b₂ v).2
        · by_cases h1 : (splitBitsEquiv b₁ b₂ u).1 = (splitBitsEquiv b₁ b₂ v).1
          · simp only [h1, h2, ↓reduceIte]
          · simp only [h1, h2, ↓reduceIte]
            have hzero : (Matrix.of fun (_ _ : Fin a₂ → Bool) => (0 : ℂ)) = 0 := by ext i j; rfl
            rw [hzero, map_zero, Matrix.zero_apply]
        · simp only [h2, ↓reduceIte]
      rw [← CPTPChannel.comp_assoc, hre, CPTPChannel.comp_assoc,
        ← CPTPChannel.comp_assoc ((QProg.dephase (m * cL)).tensor (QProg.dephase cL)).eval, hten]
      have hA : ((QProg.foldTensor m fun i => (P i.castSucc).comp (QProg.dephase cL)).comp
          (QProg.dephase (m * cL))).eval =
          (QProg.foldTensor m fun i => (P i.castSucc).comp (QProg.dephase cL)).eval := by
        rw [QProg.eval_comp]; exact ih (fun i => P i.castSucc)
      have hB : (((P (Fin.last m)).comp (QProg.dephase cL)).comp (QProg.dephase cL)).eval =
          ((P (Fin.last m)).comp (QProg.dephase cL)).eval := by
        rw [QProg.eval_comp, QProg.eval_comp, ← CPTPChannel.comp_assoc,
          QProg.eval_dephase_comp_dephase]
      simp only [QProg.eval_tensor, hA, hB, CPTPChannel.comp_assoc]
  dsimp only [encodeCoreProg, encOutLen]
  simp only [QProg.eval_comp]
  rw [← CPTPChannel.comp_assoc]
  have hten_id_l : ∀ {a₂ b₂ c₂ d : ℕ} (Q₂ : QProg b₂ c₂) (Q₁ : QProg a₂ b₂),
      ((QProg.id d).tensor Q₂).eval.comp ((QProg.id d).tensor Q₁).eval =
        ((QProg.id d).tensor (Q₁.comp Q₂)).eval := by
    intro a₂ b₂ c₂ d Q₂ Q₁
    apply CPTPChannel.ext; ext M u v
    simp only [QProg.eval_tensor, QProg.eval_comp, QProg.eval_id, CPTPChannel.tensor_id_left,
      CPTPChannel.comp_toLinearMap, LinearMap.comp_apply, CPTPChannel.reindex_toLinearMap_apply,
      CPTPChannel.onRight_toLinearMap_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
    rfl
  rw [hten_id_l]
  have hlab : ((((QProg.swap (ℓ_c * rL) ℓ_c).comp
        (((QProg.reindex (finCongr (Nat.mul_one ℓ_c).symm)).tensor (QProg.id (ℓ_c * rL))).comp
          (QProg.reindex (interleaveBlocksEquiv ℓ_c 1 rL)))).comp
        (QProg.foldTensor ℓ_c fun i => (D.labC n s ℓ_q ℓ_c ℓ_out i).comp (QProg.dephase cL))).comp
        (QProg.dephase (ℓ_c * cL))).eval =
      (((QProg.swap (ℓ_c * rL) ℓ_c).comp
        (((QProg.reindex (finCongr (Nat.mul_one ℓ_c).symm)).tensor (QProg.id (ℓ_c * rL))).comp
          (QProg.reindex (interleaveBlocksEquiv ℓ_c 1 rL)))).comp
        (QProg.foldTensor ℓ_c fun i =>
          (D.labC n s ℓ_q ℓ_c ℓ_out i).comp (QProg.dephase cL))).eval := by
    rw [QProg.eval_comp, QProg.eval_comp, ← CPTPChannel.comp_assoc, hfold]
  congr 1
  rw [QProg.eval_tensor, QProg.eval_tensor]
  exact congrArg (fun Φ => (CPTPChannel.reindex _).comp
    (((QProg.id _).eval.tensor Φ).comp (CPTPChannel.reindex _))) hlab

/-- Polynomial upper bound on the gate cost of `DQRE.encPrefixProg`. -/
theorem cost_encPrefixProg_le (D : DQRE) (n : ℕ) {k ℓ_q ℓ_c ℓ_out : ℕ}
    (U : QProg (k + (ℓ_q + ℓ_c)) ℓ_out) :
    let s := U.fixParamCost
    let rL := D.rLen n s ℓ_q ℓ_c ℓ_out
    let hC := D.hatCLen n s ℓ_q ℓ_c ℓ_out
    let res := D.resQ n s ℓ_q ℓ_c ℓ_out
    let qL := D.qLabQ n s ℓ_q ℓ_c ℓ_out
    (D.encPrefixProg n U).cost ≤
      D.encCostBound n s ℓ_q ℓ_c ℓ_out +
      ((ℓ_q + 1) * (ℓ_q + 1) + (ℓ_c + 1) * (ℓ_c + 1) + 2 * ℓ_q + 2 * ℓ_c + 7) * rL +
      (hC + (ℓ_q * rL + ℓ_c * rL) + ℓ_q * res + ℓ_q) +
      (ℓ_q * 1 + ℓ_q * rL + ℓ_q * res) +
      ℓ_q * D.labQCostBound n s ℓ_q ℓ_c ℓ_out +
      ℓ_q * (ℓ_q * (1 + rL + res) + ℓ_q * qL) := by
  dsimp only [encPrefixProg]
  simp only [QProg.cost_comp, QProg.cost_tensor, QProg.cost_id, QProg.cost_dephase,
    QProg.cost_copyBits, QProg.cost_reindex]
  have henc := D.enc_cost_le n U
  have hdq := QProg.cost_dupClassical_le (D.rLen n U.fixParamCost ℓ_q ℓ_c ℓ_out) ℓ_q
  have hdc := QProg.cost_dupClassical_le (D.rLen n U.fixParamCost ℓ_q ℓ_c ℓ_out) ℓ_c
  have hfold := QProg.cost_foldTensor ℓ_q (D.labQ n U.fixParamCost ℓ_q ℓ_c ℓ_out)
  have hsum : (∑ i : Fin ℓ_q, (D.labQ n U.fixParamCost ℓ_q ℓ_c ℓ_out i).cost) ≤
      ℓ_q * D.labQCostBound n U.fixParamCost ℓ_q ℓ_c ℓ_out := by
    calc ∑ i : Fin ℓ_q, (D.labQ n U.fixParamCost ℓ_q ℓ_c ℓ_out i).cost
        ≤ ∑ _i : Fin ℓ_q, D.labQCostBound n U.fixParamCost ℓ_q ℓ_c ℓ_out :=
          Finset.sum_le_sum fun i _ => D.labQ_cost_le _ _ _ _ _ i
      _ = ℓ_q * D.labQCostBound n U.fixParamCost ℓ_q ℓ_c ℓ_out := by simp
  nlinarith

/-- Polynomial upper bound on the gate cost of `DQRE.encodeCoreProg`. -/
theorem cost_encodeCoreProg_le (D : DQRE) (n : ℕ) {k ℓ_q ℓ_c ℓ_out : ℕ}
    (U : QProg (k + (ℓ_q + ℓ_c)) ℓ_out) :
    let s := U.fixParamCost
    let rL := D.rLen n s ℓ_q ℓ_c ℓ_out
    let hC := D.hatCLen n s ℓ_q ℓ_c ℓ_out
    let qL := D.qLabQ n s ℓ_q ℓ_c ℓ_out
    let cL := D.cLabLen n s ℓ_q ℓ_c ℓ_out
    (D.encodeCoreProg n U).cost ≤
      (D.encPrefixProg n U).cost + (k + ℓ_c + ℓ_q) + (hC + ℓ_q * qL + ℓ_c * rL + ℓ_c) +
      (2 * (ℓ_c * rL) + 3 * ℓ_c) +
      ℓ_c * (D.labCCostBound n s ℓ_q ℓ_c ℓ_out + cL) +
      ℓ_c * (ℓ_c * (1 + rL) + ℓ_c * cL) := by
  dsimp only [encodeCoreProg, encOutLen]
  simp only [QProg.cost_comp, QProg.cost_tensor, QProg.cost_id, QProg.cost_reindex,
    QProg.cost_assocLR, QProg.cost_swap]
  have hfold := QProg.cost_foldTensor ℓ_c
    (fun i => (D.labC n U.fixParamCost ℓ_q ℓ_c ℓ_out i).comp
      (QProg.dephase (D.cLabLen n U.fixParamCost ℓ_q ℓ_c ℓ_out)))
  have hsum : (∑ i : Fin ℓ_c,
      ((D.labC n U.fixParamCost ℓ_q ℓ_c ℓ_out i).comp
        (QProg.dephase (D.cLabLen n U.fixParamCost ℓ_q ℓ_c ℓ_out))).cost) ≤
      ℓ_c * (D.labCCostBound n U.fixParamCost ℓ_q ℓ_c ℓ_out +
        D.cLabLen n U.fixParamCost ℓ_q ℓ_c ℓ_out) := by
    calc ∑ i : Fin ℓ_c, _
        ≤ ∑ _i : Fin ℓ_c, (D.labCCostBound n U.fixParamCost ℓ_q ℓ_c ℓ_out +
            D.cLabLen n U.fixParamCost ℓ_q ℓ_c ℓ_out) :=
          Finset.sum_le_sum fun i _ => by
            simp only [QProg.cost_comp, QProg.cost_dephase]
            have := D.labC_cost_le n U.fixParamCost ℓ_q ℓ_c ℓ_out i
            omega
      _ = _ := by simp
  have hmul1 : ℓ_c * 1 = ℓ_c := Nat.mul_one ℓ_c
  nlinarith

/-- DQRE encoding `QProg` with hardwired circuit parameter `p`, classical input `x`, and
arbitrary entangled reference system `E`: maps `ρ_{I, E}` (`ℓ_q + E` qubits) to
`(Ĉ, ρ̂, x̂, ρ_E)` (`D.encOutLen ... + E` qubits). -/
noncomputable def encodeWithRefProg (D : DQRE) (n : ℕ) {k ℓ_q ℓ_c ℓ_out : ℕ}
    (U : QProg (k + (ℓ_q + ℓ_c)) ℓ_out) (p : Fin k → Bool) (x : Fin ℓ_c → Bool) (E : ℕ) :
    QProg (ℓ_q + E) (D.encOutLen n U.fixParamCost ℓ_q ℓ_c ℓ_out + E) :=
  ((D.encodeCoreProg n U).fixParam (appendBits p x)).onLeft E

/-- Equation lemma for `DQRE.encodeWithRefProg`. -/
theorem encodeWithRefProg_eq (D : DQRE) (n : ℕ) {k ℓ_q ℓ_c ℓ_out : ℕ}
    (U : QProg (k + (ℓ_q + ℓ_c)) ℓ_out) (p : Fin k → Bool) (x : Fin ℓ_c → Bool) (E : ℕ) :
    D.encodeWithRefProg n U p x E =
      ((D.encodeCoreProg n U).fixParam (appendBits p x)).onLeft E := by
  rfl

/-- Exact density-matrix correctness of a DQRE (`main.tex` Definition 3.2, L465–474):
decoding `(Ĉ, ρ̂, x̂)` alongside any entangled reference system `E` reproduces `(C(ρ_I, x), ρ_E)`
identically as density matrices. -/
@[expose]
def IsCorrect (D : DQRE) : Prop :=
  ∀ (n k ℓ_q ℓ_c ℓ_out : ℕ) (U : QProg (k + (ℓ_q + ℓ_c)) ℓ_out)
    (p : Fin k → Bool) (x : Fin ℓ_c → Bool) (E : ℕ) (ρ : QubitState (ℓ_q + E)),
    ((D.dec n U.fixParamCost ℓ_q ℓ_c ℓ_out).onLeft E).eval.applyState
        ((D.encodeWithRefProg n U p x E).eval.applyState ρ) =
      (evalWithClassicalAndRefProg (U.fixParam p) x E).eval.applyState ρ

/-- Simulation security of a DQRE against non-uniform QPT distinguishers with entangled quantum
side information `ρ_E` (`main.tex` Definition 3.2, L475–482). -/
@[expose]
def IsSecure (D : DQRE) : Prop :=
  ∃ (sim : ∀ (n s ℓ_q ℓ_c ℓ_out : ℕ), QProg ℓ_out (D.encOutLen n s ℓ_q ℓ_c ℓ_out))
    (simCost : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ),
    PolyIn5 simCost ∧
    (∀ n s ℓ_q ℓ_c ℓ_out, (sim n s ℓ_q ℓ_c ℓ_out).cost ≤ simCost n s ℓ_q ℓ_c ℓ_out) ∧
    ∀ (k ℓ_q ℓ_c ℓ_out E : ℕ → ℕ)
      (_hk : PolynomiallyBounded k) (_hℓq : PolynomiallyBounded ℓ_q)
      (_hℓc : PolynomiallyBounded ℓ_c) (_hℓout : PolynomiallyBounded ℓ_out)
      (_hE : PolynomiallyBounded E)
      (U : ∀ n, QProg (k n + (ℓ_q n + ℓ_c n)) (ℓ_out n))
      (_hU : PolynomiallyBounded fun n => (U n).cost)
      (p : ∀ n, Fin (k n) → Bool)
      (x : ∀ n, Fin (ℓ_c n) → Bool)
      (ρ : ∀ n, QubitState (ℓ_q n + E n))
      (A : QPTChannelFamily (fun n => D.encOutLen n (U n).fixParamCost (ℓ_q n) (ℓ_c n) (ℓ_out n) +
          E n) (fun _ => 1)),
      ∃ ε : ℕ → ℝ≥0, Negligible ε ∧ ∀ n,
        |(measureFirstBit (by omega) ((A.run n).applyState
            ((D.encodeWithRefProg n (U n) (p n) (x n) (E n)).eval.applyState (ρ n))) true).toReal -
         (measureFirstBit (by omega) ((A.run n).applyState
            (((sim n (U n).fixParamCost (ℓ_q n) (ℓ_c n) (ℓ_out n)).onLeft (E n)).eval.applyState
              ((evalWithClassicalAndRefProg ((U n).fixParam (p n)) (x n) (E n)).eval.applyState
                (ρ n)))) true).toReal| ≤ (ε n : ℝ)

end DQRE

/-- Existence of a correct and secure decomposable quantum randomized encoding. -/
@[expose]
def DQREExists : Prop :=
  ∃ D : DQRE, D.IsCorrect ∧ D.IsSecure

/-! ### Theorem 3.3 (`thm:simpdqre`) and Corollary 3.6 (`cor:dqre`) -/

/-- **Theorem 3.3 (`thm:simpdqre`, `main.tex` L489–499)**: If two equal-size quantum circuits
`U_C[p_C]` and `U_D[p_D]` produce identical joint mixed states `(C(ρ_I^C, x^C), ρ_E^C) =
(D(ρ_I^D, x^D), ρ_E^D)` alongside reference system `E`, then their DQRE encodings (together with
`ρ_E`) are computationally indistinguishable to every non-uniform QPT adversary `A`. -/
theorem dqre_indistinguishability
    (D : DQRE) (hsec : D.IsSecure)
    (kC kD ℓ_q ℓ_c ℓ_out E : ℕ → ℕ)
    (hkC : PolynomiallyBounded kC) (hkD : PolynomiallyBounded kD)
    (hℓq : PolynomiallyBounded ℓ_q) (hℓc : PolynomiallyBounded ℓ_c)
    (hℓout : PolynomiallyBounded ℓ_out) (hE : PolynomiallyBounded E)
    (UC : ∀ n, QProg (kC n + (ℓ_q n + ℓ_c n)) (ℓ_out n))
    (UD : ∀ n, QProg (kD n + (ℓ_q n + ℓ_c n)) (ℓ_out n))
    (hUC : PolynomiallyBounded fun n => (UC n).cost)
    (hUD : PolynomiallyBounded fun n => (UD n).cost)
    (hsize : ∀ n, (UC n).fixParamCost = (UD n).fixParamCost)
    (pC : ∀ n, Fin (kC n) → Bool) (pD : ∀ n, Fin (kD n) → Bool)
    (xC : ∀ n, Fin (ℓ_c n) → Bool) (xD : ∀ n, Fin (ℓ_c n) → Bool)
    (ρC : ∀ n, QubitState (ℓ_q n + E n)) (ρD : ∀ n, QubitState (ℓ_q n + E n))
    (heq : ∀ n,
      (evalWithClassicalAndRefProg ((UC n).fixParam (pC n)) (xC n) (E n)).eval.applyState (ρC n) =
      (evalWithClassicalAndRefProg ((UD n).fixParam (pD n)) (xD n) (E n)).eval.applyState (ρD n))
    (A : QPTChannelFamily (fun n => D.encOutLen n (UC n).fixParamCost (ℓ_q n) (ℓ_c n) (ℓ_out n) +
      E n) (fun _ => 1)) :
    ∃ ε : ℕ → ℝ≥0, Negligible ε ∧ ∀ n,
      |(measureFirstBit (by omega) ((A.run n).applyState
          ((D.encodeWithRefProg n (UC n) (pC n) (xC n) (E n)).eval.applyState (ρC n)))
            true).toReal -
       (measureFirstBit (by omega) ((A.run n).applyState
          (reindexState (bitEquiv (finCongr (by rw [hsize n])))
            ((D.encodeWithRefProg n (UD n) (pD n) (xD n) (E n)).eval.applyState (ρD n))))
            true).toReal| ≤ (ε n : ℝ) := by
  rcases hsec with ⟨sim, simCost, _, _, hsim⟩
  obtain ⟨εC, hεC, hbC⟩ := hsim kC ℓ_q ℓ_c ℓ_out E hkC hℓq hℓc hℓout hE UC hUC pC xC ρC A
  -- Transport `A` along the exact size equality `(UC n).fixParamCost = (UD n).fixParamCost`.
  let AD : QPTChannelFamily
      (fun n => D.encOutLen n (UD n).fixParamCost (ℓ_q n) (ℓ_c n) (ℓ_out n) + E n)
      (fun _ => 1) :=
    { adviceQ := A.adviceQ
      advice := A.advice
      prog := fun n =>
        ((QProg.reindex (finCongr (by rw [hsize n]))).onLeft (A.adviceQ n)).comp (A.prog n)
      polyAdvice := A.polyAdvice
      polyCost := by
        have hlen : PolynomiallyBounded fun n =>
            D.encOutLen n (UD n).fixParamCost (ℓ_q n) (ℓ_c n) (ℓ_out n) + E n := by
          have hsD : PolynomiallyBounded fun n => (UD n).fixParamCost := by
            have h1 := ((hℓq.add hℓc).add (hkD.mul (PolynomiallyBounded.const 5))).add hUD
            refine h1.mono_of_le fun n => ?_
            simp only [QProg.fixParamCost]
            omega
          exact (D.polyEncOutLen _ _ _ _ hsD hℓq hℓc hℓout).add hE
        refine (hlen.add A.polyCost).mono_of_le fun n => ?_
        simp only [QProg.cost_comp, QProg.cost_onLeft, QProg.cost_reindex]
        omega }
  obtain ⟨εD, hεD, hbD⟩ := hsim kD ℓ_q ℓ_c ℓ_out E hkD hℓq hℓc hℓout hE UD hUD pD xD ρD AD
  refine ⟨fun n => εC n + εD n, hεC.add hεD, fun n => ?_⟩
  have hAD_eq : ∀ τ : QubitState
      (D.encOutLen n (UD n).fixParamCost (ℓ_q n) (ℓ_c n) (ℓ_out n) + E n),
      (AD.run n).applyState τ =
        (A.run n).applyState (reindexState (bitEquiv (finCongr (by rw [hsize n]))) τ) := by
    intro τ
    rw [QPTChannelFamily.run_applyState, QPTChannelFamily.run_applyState]
    simp only [AD, QProg.eval_comp, CPTPChannel.comp_applyState, QProg.eval_onLeft_joinState,
      QProg.eval_reindex, CPTPChannel.reindex_applyState]
  have hsim_trans : ∀ (s₁ s₂ : ℕ) (hs : s₁ = s₂) (τ : QubitState (ℓ_out n + E n)),
      reindexState (bitEquiv (finCongr (by rw [hs])))
        (((sim n s₂ (ℓ_q n) (ℓ_c n) (ℓ_out n)).onLeft (E n)).eval.applyState τ) =
      ((sim n s₁ (ℓ_q n) (ℓ_c n) (ℓ_out n)).onLeft (E n)).eval.applyState τ := by
    intro s₁ s₂ hs τ; subst hs
    apply DensityState.ext; ext a b
    have hre : ∀ z : Fin (D.encOutLen n s₁ (ℓ_q n) (ℓ_c n) (ℓ_out n) + E n) → Bool,
        (bitEquiv (Equiv.refl _)).symm z = z := fun z => by
      ext i; rw [bitEquiv_symm_apply]; rfl
    simp [reindexState_mat, hre]
  have hsim_eq :
      (AD.run n).applyState
        (((sim n (UD n).fixParamCost (ℓ_q n) (ℓ_c n) (ℓ_out n)).onLeft (E n)).eval.applyState
          ((evalWithClassicalAndRefProg ((UD n).fixParam (pD n)) (xD n) (E n)).eval.applyState
            (ρD n))) =
      (A.run n).applyState
        (((sim n (UC n).fixParamCost (ℓ_q n) (ℓ_c n) (ℓ_out n)).onLeft (E n)).eval.applyState
          ((evalWithClassicalAndRefProg ((UC n).fixParam (pC n)) (xC n) (E n)).eval.applyState
            (ρC n))) := by
    rw [hAD_eq, ← heq n, hsim_trans (UC n).fixParamCost (UD n).fixParamCost (hsize n)]
  have h1 := hbC n; have h2 := hbD n
  rw [hAD_eq, hsim_eq] at h2
  have htri : ∀ x y z : ℝ, |x - y| ≤ |x - z| + |y - z| := fun x y z => by
    rw [show x - y = (x - z) - (y - z) by ring]; exact abs_sub _ _
  push_cast
  linarith [htri
    (measureFirstBit (by omega) ((A.run n).applyState
      ((D.encodeWithRefProg n (UC n) (pC n) (xC n) (E n)).eval.applyState (ρC n))) true).toReal
    (measureFirstBit (by omega) ((A.run n).applyState
      (reindexState (bitEquiv (finCongr (by rw [hsize n])))
        ((D.encodeWithRefProg n (UD n) (pD n) (xD n) (E n)).eval.applyState (ρD n)))) true).toReal
    (measureFirstBit (by omega) ((A.run n).applyState
      (((sim n (UC n).fixParamCost (ℓ_q n) (ℓ_c n) (ℓ_out n)).onLeft (E n)).eval.applyState
        ((evalWithClassicalAndRefProg ((UC n).fixParam (pC n)) (xC n) (E n)).eval.applyState
          (ρC n)))) true).toReal]

/-- **Corollary 3.6 (`cor:dqre`, `main.tex` L515–517)**: Combining `thm:dcre` (reusable IND-CPA
SKE implies DCRE, `C:AnaQiaYue22 §7.3`) and `thm:dqre` (DCRE implies DQRE, `STOC:BraYue22`),
existence of a reusable IND-CPA symmetric encryption scheme implies existence of a DQRE. -/
theorem cor_dqre
    (hthm_dcre : (∃ S : QuantumEncScheme, S.IsReusableINDCPA) → DCREExists)
    (hthm_dqre : DCREExists → DQREExists)
    (hSKE : ∃ S : QuantumEncScheme, S.IsReusableINDCPA) :
    DQREExists := hthm_dqre (hthm_dcre hSKE)

/-! ### Concrete Non-Degenerate Syntax Witnesses -/

/-- Concrete syntax witness for `DCRE` (verifying non-vacuity of all structural fields and
polynomial bounds). -/
noncomputable def trivialDCRECandidate : DCRE where
  rLen _ _ _ _ := 0; hatCLen _ _ _ _ := 0; cLabLen _ _ _ _ := 1
  polyR _ _ _ _ _ _ := PolynomiallyBounded.const 0
  polyHatC _ _ _ _ _ _ := PolynomiallyBounded.const 0
  polyCLab _ _ _ _ _ _ := PolynomiallyBounded.const 1
  enc _ {k _ _} _ := QProg.discard k
  labC _ _ _ _ _ := QProg.traceRight 1 0
  dec _ _ ℓ_c ℓ_out :=
    ((QProg.discard (0 + ℓ_c * 1)).comp (QProg.appendZero 0 ℓ_out)).comp
      (QProg.reindex (finCongr (Nat.zero_add ℓ_out)))
  encCostBound _ s _ _ := 2 * s; labCCostBound _ _ _ _ := 0
  decCostBound _ _ ℓ_c ℓ_out := 2 * ℓ_c + 2 * ℓ_out
  polyEncCost s _ _ hs _ _ := (PolynomiallyBounded.const 2).mul hs
  polyLabCCost _ _ _ _ _ _ := PolynomiallyBounded.const 0
  polyDecCost _ ℓ_c ℓ_out _ hc ho :=
    ((PolynomiallyBounded.const 2).mul hc).add ((PolynomiallyBounded.const 2).mul ho)
  enc_cost_le _ U := by simp only [QProg.cost_discard, QProg.fixParamCost]; omega
  labC_cost_le _ _ _ _ _ := by simp
  dec_cost_le _ _ ℓ_c ℓ_out := by
    simp only [QProg.cost_comp, QProg.cost_discard, QProg.cost_appendZero, QProg.cost_reindex]
    omega

/-- Concrete syntax witness for `DQRE` (verifying non-vacuity of all structural fields and
polynomial bounds). -/
noncomputable def trivialDQRECandidate : DQRE where
  rLen _ _ _ _ _ := 0; hatCLen _ _ _ _ _ := 0; resQ _ _ _ _ _ := 0
  qLabQ _ _ _ _ _ := 1; cLabLen _ _ _ _ _ := 1
  polyR _ _ _ _ _ _ _ _ := PolynomiallyBounded.const 0
  polyHatC _ _ _ _ _ _ _ _ := PolynomiallyBounded.const 0
  polyResQ _ _ _ _ _ _ _ _ := PolynomiallyBounded.const 0
  polyQLabQ _ _ _ _ _ _ _ _ := PolynomiallyBounded.const 1
  polyCLab _ _ _ _ _ _ _ _ := PolynomiallyBounded.const 1
  enc _ {k ℓ_q _ _} _ := (QProg.discard k).comp (QProg.appendZero 0 ((0 + 0) + ℓ_q * 0))
  labQ _ _ _ _ _ _ := QProg.traceRight (1 + 0) 0
  labC _ _ _ _ _ _ := QProg.traceRight 1 0
  dec _ _ ℓ_q ℓ_c ℓ_out :=
    ((QProg.discard ((0 + ℓ_q * 1) + ℓ_c * 1)).comp (QProg.appendZero 0 ℓ_out)).comp
      (QProg.reindex (finCongr (Nat.zero_add ℓ_out)))
  encCostBound _ s _ _ _ := 2 * s; labQCostBound _ _ _ _ _ := 0; labCCostBound _ _ _ _ _ := 0
  decCostBound _ _ ℓ_q ℓ_c ℓ_out := 2 * ℓ_q + 2 * ℓ_c + 2 * ℓ_out
  polyEncCost s _ _ _ hs _ _ _ := (PolynomiallyBounded.const 2).mul hs
  polyLabQCost _ _ _ _ _ _ _ _ := PolynomiallyBounded.const 0
  polyLabCCost _ _ _ _ _ _ _ _ := PolynomiallyBounded.const 0
  polyDecCost _ ℓ_q ℓ_c ℓ_out _ hq hc ho :=
    (((PolynomiallyBounded.const 2).mul hq).add ((PolynomiallyBounded.const 2).mul hc)).add
      ((PolynomiallyBounded.const 2).mul ho)
  enc_cost_le _ U := by
    simp only [QProg.cost_comp, QProg.cost_discard, QProg.cost_appendZero, QProg.fixParamCost]
    omega
  labQ_cost_le _ _ _ _ _ _ := by simp
  labC_cost_le _ _ _ _ _ _ := by simp
  dec_cost_le _ _ ℓ_q ℓ_c ℓ_out := by
    simp only [QProg.cost_comp, QProg.cost_discard, QProg.cost_appendZero, QProg.cost_reindex]
    omega

end

end Papers.arxiv_2605_27647
