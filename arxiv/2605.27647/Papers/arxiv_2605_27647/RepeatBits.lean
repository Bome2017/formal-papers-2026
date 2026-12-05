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

public import Papers.arxiv_2605_27647.ExpansionGadgets
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Bit-by-Bit Message Expansion (`repeatBits`) for Reusable SKE

Formalizes bit-by-bit message-length expansion `QuantumEncScheme.repeatBits` of any symmetric
encryption scheme with `1 ≤ ℓ_m(λ)` to any polynomial message length `L(λ)` (reusing the same
key pair `(ek, dk)` across all `L(λ)` encrypted bits), proving perfect correctness and normal form,
plus block-structured oracle-round helpers used in `RepeatBitsSecurity.lean` for reusable IND-CPA
and pseudorandomness preservation.

## Main definitions

* `padBitToMsg`, `padBitProg`, `unpadBitProg`.
* `foldTensorStates`.
* `QuantumEncScheme.repeatBits`.
* `repeatBlockFn`.

## Main results

* `QuantumEncScheme.repeatBits_encState`.
* `QuantumEncScheme.repeatBits_isCorrect`, `QuantumEncScheme.repeatBits_isNormalForm`.
* `runRounds_add`, `runRounds_sandwich`, `runRounds_repeatBlock`.
-/

namespace Papers.arxiv_2605_27647

open scoped Matrix ComplexOrder BigOperators NNReal ENNReal
open Matrix Cslib Cslib.Quantum Cslib.Crypto Cslib.Probability

public section

/-! ### Bit Padding and Parallel Tensor-Product States -/

/-- Pad a single bit `b` to an `m`-bit string `b || 0^{m - 1}` when `1 ≤ m`. -/
def padBitToMsg (m : ℕ) (_hm : 1 ≤ m) (b : Bool) : Fin m → Bool :=
  fun i => if i.val = 0 then b else false

/-- `QProg` embedding 1 bit into `m` bits as `|b, 0^{m-1}⟩` when `1 ≤ m`. -/
def padBitProg (m : ℕ) (hm : 1 ≤ m) : QProg 1 m :=
  (QProg.appendZero 1 (m - 1)).comp (QProg.reindex (finCongr (by omega)))

theorem cost_padBitProg (m : ℕ) (hm : 1 ≤ m) : (padBitProg m hm).cost ≤ 2 * m := by
  simp only [padBitProg, QProg.cost_comp, QProg.cost_appendZero, QProg.cost_reindex]
  omega

theorem eval_padBitProg_basisState (m : ℕ) (hm : 1 ≤ m) (b : Bool) :
    (padBitProg m hm).eval.applyState (basisState (fun _ : Fin 1 => b)) =
      basisState (padBitToMsg m hm b) := by
  simp only [padBitProg, QProg.eval_comp, CPTPChannel.comp_applyState,
    QProg.eval_appendZero_applyState, zeroState_eq, joinState_basisState,
    QProg.eval_reindex_basisState]
  congr 1; ext i
  rw [bitEquiv_apply, appendBits_apply]
  by_cases hi : i.val = 0
  · simp [padBitToMsg, hi]
  · have hn : ¬(i.val < 1) := by omega
    simp [padBitToMsg, hi, hn]

/-- `QProg` extracting the first bit of an `m`-bit register when `1 ≤ m`. -/
def unpadBitProg (m : ℕ) (hm : 1 ≤ m) : QProg m 1 :=
  (QProg.reindex (finCongr (by omega))).comp (QProg.traceRight 1 (m - 1))

theorem cost_unpadBitProg (m : ℕ) (hm : 1 ≤ m) : (unpadBitProg m hm).cost ≤ 2 * m := by
  simp only [unpadBitProg, QProg.cost_comp, QProg.cost_reindex, QProg.cost_traceRight]
  omega

theorem eval_unpadBitProg_basisState (m : ℕ) (hm : 1 ≤ m) (x : Fin m → Bool) :
    (unpadBitProg m hm).eval.applyState (basisState x) =
      basisState (fun _ : Fin 1 => x ⟨0, hm⟩) := by
  have hsplit : basisState (bitEquiv (finCongr (show m = 1 + (m - 1) by omega)) x) =
      joinState (basisState (fun _ : Fin 1 => x ⟨0, hm⟩))
        (basisState (fun i : Fin (m - 1) => x ⟨1 + i.val, by omega⟩)) := by
    rw [joinState_basisState]; congr 1; ext i
    rw [bitEquiv_apply, appendBits_apply]
    by_cases hi : i.val < 1
    · simp only [hi, ↓reduceDIte]; exact congrArg x (Fin.ext (by dsimp; omega))
    · simp only [hi, ↓reduceDIte]; exact congrArg x (Fin.ext (by dsimp; omega))
  simp only [unpadBitProg, QProg.eval_comp, CPTPChannel.comp_applyState,
    QProg.eval_reindex_basisState, hsplit, QProg.eval_traceRight_joinState]

/-- Parallel tensor-product state `⨂_{i : Fin k} ρ i` on `k * m` qubits. -/
noncomputable def foldTensorStates {m : ℕ} :
    (k : ℕ) → (Fin k → QubitState m) → QubitState (k * m)
  | 0, _ => reindexState (bitEquiv (finCongr (Nat.zero_mul m).symm)) (zeroState 0)
  | k + 1, ρ =>
      reindexState (bitEquiv (finCongr (Nat.succ_mul k m).symm))
        (joinState (foldTensorStates k (fun i => ρ i.castSucc)) (ρ (Fin.last k)))

/-- Explicit matrix entries of `foldTensorStates k τ`. -/
theorem foldTensorStates_mat {w : ℕ} (k : ℕ) (τ : Fin k → QubitState w)
    (u v : Fin (k * w) → Bool) :
    (foldTensorStates k τ).mat u v =
      ∏ i : Fin k, (τ i).mat
        (fun j : Fin w => u ⟨i.val * w + j.val, by have := i.isLt; have := j.isLt; nlinarith⟩)
        (fun j : Fin w => v ⟨i.val * w + j.val, by have := i.isLt; have := j.isLt; nlinarith⟩) := by
  induction k with
  | zero =>
    simp only [foldTensorStates, reindexState_mat, submatrix_apply, zeroState_eq,
      basisState_mat_apply, Finset.univ_eq_empty, Finset.prod_empty]
    have h1 : (bitEquiv (finCongr (Nat.zero_mul w).symm)).symm u = fun _ => false :=
      Subsingleton.elim _ _
    have h2 : (bitEquiv (finCongr (Nat.zero_mul w).symm)).symm v = fun _ => false :=
      Subsingleton.elim _ _
    simp [h1, h2]
  | succ k ih =>
    simp only [foldTensorStates, reindexState_mat, submatrix_apply, joinState_mat,
      kroneckerMap_apply, Fin.prod_univ_castSucc]
    rw [ih (fun i => τ i.castSucc)]
    congr 1
    · refine Finset.prod_congr rfl fun i _ => ?_
      congr 1 <;> ext j <;>
        simp [bitEquiv_symm_apply]
    · congr 1 <;> ext j <;>
        simp only [bitEquiv_symm_apply, splitBitsEquiv_snd,
          finCongr_apply, Fin.natAdd, Fin.last] <;>
        exact congrArg _ (Fin.ext (by simp))

/-- `zeroState (k * w)` equals `foldTensorStates k (fun _ => zeroState w)`. -/
theorem zeroState_eq_foldTensorStates (k w : ℕ) :
    zeroState (k * w) = foldTensorStates k (fun _ => zeroState w) := by
  apply DensityState.ext; ext u v
  rw [foldTensorStates_mat, zeroState_eq, basisState_mat_apply]
  by_cases h : u = (fun _ => false) ∧ v = (fun _ => false)
  · simp only [h]
    refine (Finset.prod_eq_one fun i _ => ?_).symm
    rw [zeroState_eq, basisState_mat_apply]
    simp
  · simp only [h, ite_false]
    symm
    have hex : ∃ idx : Fin (k * w), u idx ≠ false ∨ v idx ≠ false := by
      by_contra hall
      push Not at hall
      exact h ⟨funext fun i => (hall i).1, funext fun i => (hall i).2⟩
    rcases hex with ⟨idx, hidx⟩
    have hw : 0 < w := by
      by_contra hw0
      have h0 : w = 0 := by omega
      exact absurd idx.isLt (by simp [h0])
    have hiLt : idx.val / w < k :=
      Nat.div_lt_of_lt_mul (by have := idx.isLt; nlinarith)
    let i0 : Fin k := ⟨idx.val / w, hiLt⟩
    let j0 : Fin w := ⟨idx.val % w, Nat.mod_lt _ hw⟩
    refine Finset.prod_eq_zero (Finset.mem_univ i0) ?_
    rw [zeroState_eq, basisState_mat_apply]
    have hneq : ¬((fun j : Fin w => u ⟨i0.val * w + j.val, by
          have := i0.isLt; have := j.isLt; nlinarith⟩) = (fun _ => false) ∧
        (fun j : Fin w => v ⟨i0.val * w + j.val, by
          have := i0.isLt; have := j.isLt; nlinarith⟩) = (fun _ => false)) := by
      rintro ⟨hu, hv⟩
      have hdm : i0.val * w + j0.val = idx.val := by
        dsimp [i0, j0]; rw [Nat.mul_comm, Nat.div_add_mod]
      have hu' : u idx = false := by
        have := congrFun hu j0
        simpa [show (⟨i0.val * w + j0.val, _⟩ : Fin (k * w)) = idx from Fin.ext hdm] using this
      have hv' : v idx = false := by
        have := congrFun hv j0
        simpa [show (⟨i0.val * w + j0.val, _⟩ : Fin (k * w)) = idx from Fin.ext hdm] using this
      exact hidx.elim (fun h1 => h1 hu') (fun h2 => h2 hv')
    simp [hneq]

/-- `maxMixedQubits (k * w)` equals `foldTensorStates k (fun _ => maxMixedQubits w)`. -/
theorem maxMixedQubits_eq_foldTensorStates (k w : ℕ) :
    maxMixedQubits (k * w) = foldTensorStates k (fun _ => maxMixedQubits w) := by
  apply DensityState.ext; ext u v
  rw [foldTensorStates_mat, maxMixedQubits_mat, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  by_cases huv : u = v
  · subst huv
    simp only [↓reduceIte, mul_one, maxMixedQubits_mat, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← inv_pow, ← inv_pow, ← pow_mul, mul_comm]
  · simp only [huv, ↓reduceIte, mul_zero]
    symm
    have hex : ∃ idx : Fin (k * w), u idx ≠ v idx := by
      by_contra hall
      push Not at hall
      exact huv (funext hall)
    rcases hex with ⟨idx, hidx⟩
    have hw : 0 < w := by
      by_contra hw0
      have h0 : w = 0 := by omega
      exact absurd idx.isLt (by simp [h0])
    have hiLt : idx.val / w < k :=
      Nat.div_lt_of_lt_mul (by have := idx.isLt; nlinarith)
    let i0 : Fin k := ⟨idx.val / w, hiLt⟩
    let j0 : Fin w := ⟨idx.val % w, Nat.mod_lt _ hw⟩
    refine Finset.prod_eq_zero (Finset.mem_univ i0) ?_
    rw [maxMixedQubits_mat, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    have hneq : (fun j : Fin w => u ⟨i0.val * w + j.val, by
          have := i0.isLt; have := j.isLt; nlinarith⟩) ≠
        (fun j : Fin w => v ⟨i0.val * w + j.val, by
          have := i0.isLt; have := j.isLt; nlinarith⟩) := by
      intro heq
      have hdm : i0.val * w + j0.val = idx.val := by
        dsimp [i0, j0]; rw [Nat.mul_comm, Nat.div_add_mod]
      have := congrFun heq j0
      exact hidx (by
        simpa [show (⟨i0.val * w + j0.val, _⟩ : Fin (k * w)) = idx from Fin.ext hdm] using this)
    simp [hneq]

theorem foldTensorChannel_foldTensorStates {m n : ℕ} (k : ℕ)
    (Φ : Fin k → CPTPChannel (Fin m → Bool) (Fin n → Bool))
    (ρ : Fin k → QubitState m) :
    (foldTensorChannel k Φ).applyState (foldTensorStates k ρ) =
      foldTensorStates k (fun i => (Φ i).applyState (ρ i)) := by
  induction k with
  | zero =>
    apply DensityState.ext; ext a b
    simp only [foldTensorChannel_zero, foldTensorStates, CPTPChannel.reindex_applyState,
      reindexState_mat, submatrix_apply]
    have ha : (bitEquiv (finCongr (Nat.zero_mul m).symm)).symm
        ((bitEquiv (finCongr (by simp : 0 * m = 0 * n))).symm a) =
        (bitEquiv (finCongr (Nat.zero_mul n).symm)).symm a := by
      ext i; exact Fin.elim0 i
    have hb : (bitEquiv (finCongr (Nat.zero_mul m).symm)).symm
        ((bitEquiv (finCongr (by simp : 0 * m = 0 * n))).symm b) =
        (bitEquiv (finCongr (Nat.zero_mul n).symm)).symm b := by
      ext i; exact Fin.elim0 i
    rw [ha, hb]
  | succ k ih =>
    have hcancel : (CPTPChannel.reindex (bitEquiv (finCongr (Nat.succ_mul k m)))).applyState
        (reindexState (bitEquiv (finCongr (Nat.succ_mul k m).symm))
          (joinState (foldTensorStates k (fun i => ρ i.castSucc)) (ρ (Fin.last k)))) =
        joinState (foldTensorStates k (fun i => ρ i.castSucc)) (ρ (Fin.last k)) := by
      apply DensityState.ext; ext a b
      simp only [CPTPChannel.reindex_applyState, reindexState_mat, submatrix_apply]
      have ha : (bitEquiv (finCongr (Nat.succ_mul k m).symm)).symm
          ((bitEquiv (finCongr (Nat.succ_mul k m))).symm a) = a := by
        ext i; simp [bitEquiv_symm_apply]
      have hb : (bitEquiv (finCongr (Nat.succ_mul k m).symm)).symm
          ((bitEquiv (finCongr (Nat.succ_mul k m))).symm b) = b := by
        ext i; simp [bitEquiv_symm_apply]
      rw [ha, hb]
    have hsplit : (CPTPChannel.reindex (splitBitsEquiv (k * m) m)).applyState
        (joinState (foldTensorStates k (fun i => ρ i.castSucc)) (ρ (Fin.last k))) =
        tensorState (foldTensorStates k (fun i => ρ i.castSucc)) (ρ (Fin.last k)) := by
      apply DensityState.ext; ext p q
      simp [CPTPChannel.reindex_applyState, reindexState_mat, joinState_mat]
    have hjoin : reindexState (splitBitsEquiv (k * n) n).symm
        (tensorState (foldTensorStates k (fun i => (Φ i.castSucc).applyState (ρ i.castSucc)))
          ((Φ (Fin.last k)).applyState (ρ (Fin.last k)))) =
        joinState (foldTensorStates k (fun i => (Φ i.castSucc).applyState (ρ i.castSucc)))
          ((Φ (Fin.last k)).applyState (ρ (Fin.last k))) := by
      apply DensityState.ext; ext p q
      simp [joinState_mat, reindexState_mat]
    simp only [foldTensorChannel_succ, foldTensorStates, CPTPChannel.comp_applyState, hcancel,
      hsplit, CPTPChannel.tensor_tensorState, ih, CPTPChannel.reindex_applyState, hjoin]

/-- Reindexing `joinState (tensorPowQubits k (basisState x)) (foldTensorStates k ρ)` by
`interleaveBlocksEquiv k a b` gives `foldTensorStates k (fun i => joinState (basisState x) (ρ i))`.
-/
theorem reindex_interleaveBlocks_tensorPow {a b : ℕ} (k : ℕ) (x : Fin a → Bool)
    (ρ : Fin k → QubitState b) :
    (QProg.reindex (interleaveBlocksEquiv k a b)).eval.applyState
        (joinState (tensorPowQubits k (basisState x)) (foldTensorStates k ρ)) =
      foldTensorStates k (fun i => joinState (basisState x) (ρ i)) := by
  have hpow : ∀ m : ℕ,
      tensorPowQubits m (basisState x) = foldTensorStates m (fun _ => basisState x) := by
    intro m; induction m with
    | zero => rw [tensorPowQubits_zero]; rfl
    | succ m ih => rw [tensorPowQubits_succ, foldTensorStates, ih]
  rw [hpow k]
  apply DensityState.ext; ext u v
  rw [QProg.eval_reindex, CPTPChannel.reindex_applyState, reindexState_mat, submatrix_apply,
    joinState_mat, submatrix_apply, kroneckerMap_apply, foldTensorStates_mat, foldTensorStates_mat,
    foldTensorStates_mat, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [joinState_mat, submatrix_apply, kroneckerMap_apply]
  have h1 : ∀ (z : Fin (k * (a + b)) → Bool) (r : Fin a),
      (splitBitsEquiv (k * a) (k * b) ((bitEquiv (interleaveBlocksEquiv k a b)).symm z)).1
        ⟨i.val * a + r.val, by have := i.isLt; have := r.isLt; nlinarith⟩ =
      (splitBitsEquiv a b (fun j : Fin (a + b) =>
        z ⟨i.val * (a + b) + j.val, by have := i.isLt; have := j.isLt; nlinarith⟩)).1 r := by
    intro z r
    simp only [splitBitsEquiv_fst, bitEquiv_symm_apply]
    have hidx : interleaveBlocksEquiv k a b
        (Fin.castAdd (k * b) ⟨i.val * a + r.val, by have := i.isLt; have := r.isLt; nlinarith⟩) =
        ⟨i.val * (a + b) + r.val, by have := i.isLt; have := r.isLt; nlinarith⟩ :=
      interleaveBlocksEquiv_left i r
    rw [hidx]
    rfl
  have h2 : ∀ (z : Fin (k * (a + b)) → Bool) (r : Fin b),
      (splitBitsEquiv (k * a) (k * b) ((bitEquiv (interleaveBlocksEquiv k a b)).symm z)).2
        ⟨i.val * b + r.val, by have := i.isLt; have := r.isLt; nlinarith⟩ =
      (splitBitsEquiv a b (fun j : Fin (a + b) =>
        z ⟨i.val * (a + b) + j.val, by have := i.isLt; have := j.isLt; nlinarith⟩)).2 r := by
    intro z r
    simp only [splitBitsEquiv_snd, bitEquiv_symm_apply]
    have hidx : interleaveBlocksEquiv k a b
        (Fin.natAdd (k * a) ⟨i.val * b + r.val, by have := i.isLt; have := r.isLt; nlinarith⟩) =
        ⟨i.val * (a + b) + (a + r.val), by have := i.isLt; have := r.isLt; nlinarith⟩ :=
      interleaveBlocksEquiv_right i r
    rw [hidx]
    rfl
  have hu1 : (fun r : Fin a => (splitBitsEquiv (k * a) (k * b)
        ((bitEquiv (interleaveBlocksEquiv k a b)).symm u)).1
      ⟨i.val * a + r.val, by have := i.isLt; have := r.isLt; nlinarith⟩) = _ := funext (h1 u)
  have hv1 : (fun r : Fin a => (splitBitsEquiv (k * a) (k * b)
        ((bitEquiv (interleaveBlocksEquiv k a b)).symm v)).1
      ⟨i.val * a + r.val, by have := i.isLt; have := r.isLt; nlinarith⟩) = _ := funext (h1 v)
  have hu2 : (fun r : Fin b => (splitBitsEquiv (k * a) (k * b)
        ((bitEquiv (interleaveBlocksEquiv k a b)).symm u)).2
      ⟨i.val * b + r.val, by have := i.isLt; have := r.isLt; nlinarith⟩) = _ := funext (h2 u)
  have hv2 : (fun r : Fin b => (splitBitsEquiv (k * a) (k * b)
        ((bitEquiv (interleaveBlocksEquiv k a b)).symm v)).2
      ⟨i.val * b + r.val, by have := i.isLt; have := r.isLt; nlinarith⟩) = _ := funext (h2 v)
  rw [hu1, hv1, hu2, hv2]

/-! ### `QuantumEncScheme.repeatBits`: Definition, Correctness, and Normal Form -/

namespace QuantumEncScheme

/-- Bit-by-bit encryption of an `L n`-bit message using a reusable symmetric encryption scheme `S`
with `1 ≤ S.ℓ_m n`, reusing the same key pair `(ek, dk)` across all `L n` bits. -/
@[expose] noncomputable def repeatBits (S : QuantumEncScheme) (h1 : ∀ n, 1 ≤ S.ℓ_m n)
    (L : ℕ → ℕ) (hL : PolynomiallyBounded L) : QuantumEncScheme where
  ℓ_ek := S.ℓ_ek
  ℓ_dk := S.ℓ_dk
  ℓ_m := L
  ℓ_ct := fun n => L n * S.ℓ_ct n
  polyEk := S.polyEk
  polyDk := S.polyDk
  polyM := hL
  polyCt := hL.mul S.polyCt
  gen := S.gen
  enc n :=
    let dupEk : QProg (S.ℓ_ek n + L n) (L n * (S.ℓ_ek n + 1)) :=
      (((QProg.dephase (S.ℓ_ek n)).comp (QProg.dupClassical (S.ℓ_ek n) (L n))).tensor
        (QProg.reindex (finCongr (Nat.mul_one (L n)).symm))).comp
        (QProg.reindex (interleaveBlocksEquiv (L n) (S.ℓ_ek n) 1))
    let encOne : QProg (S.ℓ_ek n + 1) (S.ℓ_ct n) :=
      ((QProg.id (S.ℓ_ek n)).tensor (padBitProg (S.ℓ_m n) (h1 n))).comp (S.enc n)
    dupEk.comp (QProg.foldTensor (L n) fun _ => encOne)
  dec n :=
    let dupDk : QProg (S.ℓ_dk n + L n * S.ℓ_ct n) (L n * (S.ℓ_dk n + S.ℓ_ct n)) :=
      (((QProg.dephase (S.ℓ_dk n)).comp (QProg.dupClassical (S.ℓ_dk n) (L n))).tensor
        (QProg.id (L n * S.ℓ_ct n))).comp
        (QProg.reindex (interleaveBlocksEquiv (L n) (S.ℓ_dk n) (S.ℓ_ct n)))
    let decOne : QProg (S.ℓ_dk n + S.ℓ_ct n) 1 :=
      (S.dec n).comp (unpadBitProg (S.ℓ_m n) (h1 n))
    (dupDk.comp (QProg.foldTensor (L n) fun _ => decOne)).comp
      (QProg.reindex (finCongr (Nat.mul_one (L n))))
  polyGen := S.polyGen
  polyEnc := by
    have hbound : PolynomiallyBounded fun n =>
        S.ℓ_ek n + ((L n + 1) * (L n + 1) * S.ℓ_ek n + 2 * L n * S.ℓ_ek n + 2 * S.ℓ_ek n) +
        L n + (L n * S.ℓ_ek n + L n) +
        (L n * (2 * S.ℓ_m n + (S.enc n).cost) + L n * (L n * (S.ℓ_ek n + 1) + L n * S.ℓ_ct n)) :=
      ((((S.polyEk.add (((((hL.add (PolynomiallyBounded.const 1)).mul
        (hL.add (PolynomiallyBounded.const 1))).mul S.polyEk).add
        (((PolynomiallyBounded.const 2).mul hL).mul S.polyEk)).add
        ((PolynomiallyBounded.const 2).mul S.polyEk))).add hL).add
        ((hL.mul S.polyEk).add hL))).add
        ((hL.mul (((PolynomiallyBounded.const 2).mul S.polyM).add S.polyEnc)).add
          (hL.mul ((hL.mul (S.polyEk.add (PolynomiallyBounded.const 1))).add
            (hL.mul S.polyCt))))
    refine hbound.mono_of_le fun n => ?_
    simp only [QProg.cost_comp, QProg.cost_tensor, QProg.cost_dephase, QProg.cost_reindex]
    have hdup := QProg.cost_dupClassical_le (S.ℓ_ek n) (L n)
    have hfold := QProg.cost_foldTensor (L n)
      (fun _ : Fin (L n) => ((QProg.id (S.ℓ_ek n)).tensor (padBitProg (S.ℓ_m n) (h1 n))).comp
        (S.enc n))
    simp only [QProg.cost_comp, QProg.cost_tensor, QProg.cost_id, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.zero_add] at hfold
    have hpad := cost_padBitProg (S.ℓ_m n) (h1 n)
    have hm : L n * ((padBitProg (S.ℓ_m n) (h1 n)).cost + (S.enc n).cost) ≤
        L n * (2 * S.ℓ_m n + (S.enc n).cost) :=
      Nat.mul_le_mul_left _ (by omega)
    have hmul1 : L n * (S.ℓ_ek n + 1) = L n * S.ℓ_ek n + L n := by ring
    omega
  polyDec := by
    have hbound : PolynomiallyBounded fun n =>
        S.ℓ_dk n + ((L n + 1) * (L n + 1) * S.ℓ_dk n + 2 * L n * S.ℓ_dk n + 2 * S.ℓ_dk n) +
        (L n * S.ℓ_dk n + L n * S.ℓ_ct n) +
        (L n * ((S.dec n).cost + 2 * S.ℓ_m n) + L n * (L n * (S.ℓ_dk n + S.ℓ_ct n) + L n)) +
        L n :=
      ((((S.polyDk.add (((((hL.add (PolynomiallyBounded.const 1)).mul
        (hL.add (PolynomiallyBounded.const 1))).mul S.polyDk).add
        (((PolynomiallyBounded.const 2).mul hL).mul S.polyDk)).add
        ((PolynomiallyBounded.const 2).mul S.polyDk))).add
        ((hL.mul S.polyDk).add (hL.mul S.polyCt))).add
        ((hL.mul (S.polyDec.add ((PolynomiallyBounded.const 2).mul S.polyM))).add
          (hL.mul ((hL.mul (S.polyDk.add S.polyCt)).add hL)))).add hL)
    refine hbound.mono_of_le fun n => ?_
    simp only [QProg.cost_comp, QProg.cost_tensor, QProg.cost_dephase, QProg.cost_reindex,
      QProg.cost_id, Nat.mul_one]
    have hdup := QProg.cost_dupClassical_le (S.ℓ_dk n) (L n)
    have hfold := QProg.cost_foldTensor (L n)
      (fun _ : Fin (L n) => (S.dec n).comp (unpadBitProg (S.ℓ_m n) (h1 n)))
    simp only [QProg.cost_comp, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, Nat.mul_one] at hfold
    have hunpad := cost_unpadBitProg (S.ℓ_m n) (h1 n)
    have hm : L n * ((S.dec n).cost + (unpadBitProg (S.ℓ_m n) (h1 n)).cost) ≤
        L n * ((S.dec n).cost + 2 * S.ℓ_m n) :=
      Nat.mul_le_mul_left _ (by omega)
    omega

/-- `repeatBits` preserves the exact key-generation distribution `S.genDist`. -/
theorem repeatBits_genDist (S : QuantumEncScheme) (h1 : ∀ n, 1 ≤ S.ℓ_m n)
    (L : ℕ → ℕ) (hL : PolynomiallyBounded L) (n : ℕ) :
    (S.repeatBits h1 L hL).genDist n = S.genDist n := by
  rw [genDist_eq, genDist_eq]; rfl

/-- Exact ciphertext state of `S.repeatBits h1 L hL`: tensor product of single-bit encryptions. -/
theorem repeatBits_encState (S : QuantumEncScheme) (h1 : ∀ n, 1 ≤ S.ℓ_m n)
    (L : ℕ → ℕ) (hL : PolynomiallyBounded L) (n : ℕ)
    (ek : Fin (S.ℓ_ek n) → Bool) (m : Fin (L n) → Bool) :
    (S.repeatBits h1 L hL).encState n ek m =
      foldTensorStates (L n) fun i => S.encState n ek (padBitToMsg (S.ℓ_m n) (h1 n) (m i)) := by
  have hm_fold : (QProg.reindex (finCongr (Nat.mul_one (L n)).symm)).eval.applyState
      (basisState m) = foldTensorStates (L n) (fun i => basisState (fun _ : Fin 1 => m i)) := by
    have hgo : ∀ (k : ℕ) (x : Fin k → Bool),
        (QProg.reindex (finCongr (Nat.mul_one k).symm)).eval.applyState (basisState x) =
        foldTensorStates k (fun i => basisState (fun _ : Fin 1 => x i)) := by
      intro k x; induction k with
      | zero =>
        apply DensityState.ext; ext a b
        simp only [QProg.eval_reindex_basisState, foldTensorStates, reindexState_mat,
          submatrix_apply, zeroState_eq, basisState_mat_apply]
        have ha : a = bitEquiv (finCongr (Nat.mul_one 0).symm) x := by
          ext j; exact absurd j.isLt (by simp)
        have hb : b = bitEquiv (finCongr (Nat.mul_one 0).symm) x := by
          ext j; exact absurd j.isLt (by simp)
        have h0 : (bitEquiv (finCongr (Nat.zero_mul 1).symm)).symm
            (bitEquiv (finCongr (Nat.mul_one 0).symm) x) = fun _ => false := Subsingleton.elim _ _
        rw [ha, hb, h0]
        simp
      | succ k ih =>
        rw [QProg.eval_reindex_basisState]
        have hstep := ih (fun i => x i.castSucc)
        rw [QProg.eval_reindex_basisState] at hstep
        simp only [foldTensorStates, ← hstep, joinState_basisState]
        apply DensityState.ext; ext a b
        simp only [reindexState_mat, submatrix_apply, basisState_mat_apply]
        have hperm : ∀ z : Fin ((k + 1) * 1) → Bool,
            (bitEquiv (finCongr (Nat.succ_mul k 1).symm)).symm z =
              appendBits (bitEquiv (finCongr (Nat.mul_one k).symm) fun i => x i.castSucc)
                (fun _ : Fin 1 => x (Fin.last k)) ↔
            z = bitEquiv (finCongr (Nat.mul_one (k + 1)).symm) x := by
          intro z; constructor <;> intro hz
          · ext j
            have h' := congrFun hz (finCongr (Nat.succ_mul k 1) j)
            simp only [bitEquiv_symm_apply, finCongr_apply, Fin.cast_eq_self] at h'
            rw [h', appendBits_apply, bitEquiv_apply]
            by_cases hj : j.val < k * 1
            · simp only [hj, ↓reduceDIte, bitEquiv_apply]; exact congrArg x (Fin.ext (by simp))
            · simp only [hj, ↓reduceDIte, Fin.last]
              exact congrArg x (Fin.ext (by have := j.isLt; simp; omega))
          · subst hz; ext j
            rw [bitEquiv_symm_apply, bitEquiv_apply, appendBits_apply]
            by_cases hj : j.val < k * 1
            · simp only [hj, ↓reduceDIte, bitEquiv_apply]; exact congrArg x (Fin.ext (by simp))
            · simp only [hj, ↓reduceDIte, Fin.last]
              exact congrArg x (Fin.ext (by have := j.isLt; simp; omega))
        simp only [hperm]
    exact hgo (L n) m
  have henc := encState_eq (S.repeatBits h1 L hL) n ek m
  rw [henc]
  change (((((QProg.dephase (S.ℓ_ek n)).comp (QProg.dupClassical (S.ℓ_ek n) (L n))).tensor
      (QProg.reindex (finCongr (Nat.mul_one (L n)).symm))).comp
      (QProg.reindex (interleaveBlocksEquiv (L n) (S.ℓ_ek n) 1))).comp
      (QProg.foldTensor (L n) fun _ =>
        ((QProg.id (S.ℓ_ek n)).tensor
          (padBitProg (S.ℓ_m n) (h1 n))).comp (S.enc n))).eval.applyState
      (basisState (appendBits ek m)) = _
  rw [← joinState_basisState]
  simp only [QProg.eval_comp, CPTPChannel.comp_applyState, QProg.eval_tensor_joinState,
    QProg.eval_dephase_basisState, QProg.eval_dupClassical_basisState, hm_fold,
    reindex_interleaveBlocks_tensorPow, eval_foldTensor_eq, foldTensorChannel_foldTensorStates]
  congr 1; funext i
  simp only [QProg.eval_id, CPTPChannel.id_applyState, eval_padBitProg_basisState,
    joinState_basisState]
  rw [encState_eq]

/-- `repeatBits` preserves perfect correctness. -/
theorem repeatBits_isCorrect (S : QuantumEncScheme) (h1 : ∀ n, 1 ≤ S.ℓ_m n)
    (L : ℕ → ℕ) (hL : PolynomiallyBounded L) (hcorr : S.IsCorrect) :
    (S.repeatBits h1 L hL).IsCorrect := by
  rw [isCorrect_iff_support] at hcorr ⊢
  intro n m ek dk hsupp
  dsimp only [repeatBits] at m ek dk
  have hsupp' : (ek, dk) ∈ (S.genDist n).support := by
    rw [repeatBits_genDist] at hsupp; exact hsupp
  rw [repeatBits_encState S h1 L hL n ek m]
  have hbit_prob : ∀ i : Fin (L n),
      (((S.dec n).comp (unpadBitProg (S.ℓ_m n) (h1 n))).eval.applyState
        (joinState (basisState dk) (S.encState n ek (padBitToMsg (S.ℓ_m n) (h1 n) (m i))))).mat
        (fun _ => m i) (fun _ => m i) = 1 := by
    intro i
    have h1i : S.decDist n dk (S.encState n ek (padBitToMsg (S.ℓ_m n) (h1 n) (m i)))
        (padBitToMsg (S.ℓ_m n) (h1 n) (m i)) = 1 :=
      hcorr n (padBitToMsg (S.ℓ_m n) (h1 n) (m i)) ek dk hsupp'
    set σ := (S.dec n).eval.applyState
      (joinState (basisState dk) (S.encState n ek (padBitToMsg (S.ℓ_m n) (h1 n) (m i))))
    have hdiag_m : (σ.mat (padBitToMsg (S.ℓ_m n) (h1 n) (m i))
        (padBitToMsg (S.ℓ_m n) (h1 n) (m i))).re = 1 := by
      have h1' : ENNReal.ofReal (σ.mat (padBitToMsg (S.ℓ_m n) (h1 n) (m i))
          (padBitToMsg (S.ℓ_m n) (h1 n) (m i))).re = 1 := by
        simpa [decDist_eq, measureBasis_apply, σ] using h1i
      have hto := congrArg ENNReal.toReal h1'
      rw [ENNReal.toReal_ofReal (by
        simpa [POVM.densityProb_basis] using POVM.basis.densityProb_nonneg σ.posSemidef _),
        ENNReal.toReal_one] at hto
      exact hto
    have hdiag_nn : ∀ x, 0 ≤ (σ.mat x x).re := fun x => by
      simpa [POVM.densityProb_basis] using POVM.basis.densityProb_nonneg σ.posSemidef x
    have hdiag_other : ∀ x, x ≠ padBitToMsg (S.ℓ_m n) (h1 n) (m i) → (σ.mat x x).re = 0 := by
      intro x hx
      have hsum : ∑ y, (σ.mat y y).re = 1 := by
        have ht := congrArg Complex.re σ.trace_eq_one
        simpa [Matrix.trace, Matrix.diag_apply] using ht
      have hrest : ∑ y ∈ Finset.univ.erase (padBitToMsg (S.ℓ_m n) (h1 n) (m i)),
          (σ.mat y y).re = 0 := by
        have := Finset.add_sum_erase Finset.univ (fun y => (σ.mat y y).re)
          (Finset.mem_univ (padBitToMsg (S.ℓ_m n) (h1 n) (m i)))
        linarith
      exact (Finset.sum_eq_zero_iff_of_nonneg fun y _ => hdiag_nn y).mp hrest x
        (Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩)
    have hdiag_im : ∀ x, (σ.mat x x).im = 0 := fun x => by
      have hH := σ.posSemidef.isHermitian
      have hx := congrFun (congrFun hH x) x
      simp only [conjTranspose_apply, Complex.star_def] at hx
      exact Complex.conj_eq_iff_im.mp hx
    have hdiag_val : ∀ x, σ.mat x x =
        if x = padBitToMsg (S.ℓ_m n) (h1 n) (m i) then 1 else 0 := fun x => by
      by_cases hx : x = padBitToMsg (S.ℓ_m n) (h1 n) (m i)
      · subst hx; exact Complex.ext (by simp [hdiag_m]) (by simp [hdiag_im])
      · simp only [hx, ite_false]
        exact Complex.ext (by simp [hdiag_other x hx]) (by simp [hdiag_im])
    rw [QProg.eval_comp, CPTPChannel.comp_applyState]
    change ((unpadBitProg (S.ℓ_m n) (h1 n)).eval.applyState σ).mat (fun _ => m i) (fun _ => m i) = 1
    simp only [unpadBitProg, QProg.eval_comp, QProg.eval_traceRight, QProg.eval_reindex,
      CPTPChannel.applyState_mat, CPTPChannel.comp_toLinearMap, LinearMap.comp_apply,
      CPTPChannel.partialTraceRight_toLinearMap, CPTPChannel.reindex_toLinearMap_apply,
      partialTraceRight_apply, splitBitsEquiv_symm_apply]
    have hzero_rest : ∀ r : Fin (S.ℓ_m n - 1) → Bool,
        (bitEquiv (finCongr (show S.ℓ_m n = 1 + (S.ℓ_m n - 1) by have := h1 n; omega))).symm
          (appendBits (fun _ : Fin 1 => m i) r) = padBitToMsg (S.ℓ_m n) (h1 n) (m i) ↔
        r = fun _ => false := by
      intro r; constructor
      · intro he; ext j
        have := congrFun he ⟨1 + j.val, by have := h1 n; have := j.isLt; omega⟩
        rw [bitEquiv_symm_apply, appendBits_apply] at this
        have hne0 : 1 + j.val ≠ 0 := by omega
        simp only [padBitToMsg, hne0, ite_false] at this
        simpa using this
      · intro hr; subst hr; ext j
        rw [bitEquiv_symm_apply, appendBits_apply]
        by_cases hj : j.val < 1
        · have hj0 : j.val = 0 := by omega
          simp [padBitToMsg, hj0]
        · have hj0 : j.val ≠ 0 := by omega
          simp [hj, padBitToMsg, hj0]
    rw [Finset.sum_eq_single (fun _ : Fin (S.ℓ_m n - 1) => false)]
    · rw [hdiag_val]; simp [(hzero_rest _).mpr rfl]
    · intro r _ hr
      rw [hdiag_val]
      have hne : (bitEquiv (finCongr (show S.ℓ_m n = 1 + (S.ℓ_m n - 1) by
            have := h1 n; omega))).symm
          (appendBits (fun _ : Fin 1 => m i) r) ≠ padBitToMsg (S.ℓ_m n) (h1 n) (m i) :=
        fun h => hr ((hzero_rest r).mp h)
      simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hdec := decDist_eq (S.repeatBits h1 L hL) n dk
    (foldTensorStates (L n) fun i => S.encState n ek (padBitToMsg (S.ℓ_m n) (h1 n) (m i)))
  rw [hdec]
  change measureBasis
      (((((((QProg.dephase (S.ℓ_dk n)).comp (QProg.dupClassical (S.ℓ_dk n) (L n))).tensor
          (QProg.id (L n * S.ℓ_ct n))).comp
        (QProg.reindex (interleaveBlocksEquiv (L n) (S.ℓ_dk n) (S.ℓ_ct n)))).comp
        (QProg.foldTensor (L n) fun _ => (S.dec n).comp (unpadBitProg (S.ℓ_m n) (h1 n)))).comp
        (QProg.reindex (finCongr (Nat.mul_one (L n))))).eval.applyState
        (joinState (basisState dk)
          (foldTensorStates (L n) fun i => S.encState n ek (padBitToMsg (S.ℓ_m n) (h1 n) (m i)))))
      m = 1
  rw [measureBasis_apply]
  have hdec_mat : ∀ (k : ℕ) (τ : Fin k → QubitState 1) (x : Fin k → Bool),
      (∀ i, (τ i).mat (fun _ => x i) (fun _ => x i) = 1) →
      ((QProg.reindex (finCongr (Nat.mul_one k))).eval.applyState (foldTensorStates k τ)).mat x x =
        1 := by
    intro k τ x hτ
    rw [QProg.eval_reindex, CPTPChannel.reindex_applyState, reindexState_mat, submatrix_apply,
      foldTensorStates_mat]
    refine Finset.prod_eq_one fun i _ => ?_
    have heq : (fun j : Fin 1 => (bitEquiv (finCongr (Nat.mul_one k))).symm x
          ⟨i.val * 1 + j.val, by have := i.isLt; have := j.isLt; nlinarith⟩) =
        (fun _ : Fin 1 => x i) := by
      ext j; rw [bitEquiv_symm_apply]; exact congrArg x (Fin.ext (by
        rw [Subsingleton.elim j 0]; simp))
    rw [heq, hτ i]
  have hinner :
      (((((QProg.dephase (S.ℓ_dk n)).comp (QProg.dupClassical (S.ℓ_dk n) (L n))).tensor
          (QProg.id (L n * S.ℓ_ct n))).comp
        (QProg.reindex (interleaveBlocksEquiv (L n) (S.ℓ_dk n) (S.ℓ_ct n)))).comp
        (QProg.foldTensor (L n) fun _ =>
          (S.dec n).comp (unpadBitProg (S.ℓ_m n) (h1 n)))).eval.applyState
        (joinState (basisState dk)
          (foldTensorStates (L n) fun i => S.encState n ek (padBitToMsg (S.ℓ_m n) (h1 n) (m i)))) =
      foldTensorStates (L n) fun i =>
        ((S.dec n).comp (unpadBitProg (S.ℓ_m n) (h1 n))).eval.applyState
          (joinState (basisState dk)
            (S.encState n ek (padBitToMsg (S.ℓ_m n) (h1 n) (m i)))) := by
    simp only [QProg.eval_comp, CPTPChannel.comp_applyState, QProg.eval_tensor_joinState,
      QProg.eval_dephase_basisState, QProg.eval_dupClassical_basisState, QProg.eval_id,
      CPTPChannel.id_applyState, reindex_interleaveBlocks_tensorPow, eval_foldTensor_eq,
      foldTensorChannel_foldTensorStates]
  rw [QProg.eval_comp, CPTPChannel.comp_applyState, hinner]
  rw [hdec_mat (L n) _ m hbit_prob]
  simp

/-- `repeatBits` preserves normal form (`ek = dk` with probability `1`). -/
theorem repeatBits_isNormalForm (S : QuantumEncScheme) (h1 : ∀ n, 1 ≤ S.ℓ_m n)
    (L : ℕ → ℕ) (hL : PolynomiallyBounded L) (hnf : S.IsNormalForm) :
    (S.repeatBits h1 L hL).IsNormalForm := by
  rw [isNormalForm_iff_support] at hnf ⊢
  refine ⟨hnf.1, fun n ek dk hsupp => ?_⟩
  rw [repeatBits_genDist] at hsupp
  exact hnf.2 n ek dk hsupp

end QuantumEncScheme

/-! ### Block-Structured Oracle Rounds and Single-Query Bit-Expansion Compiler -/

/-- Concatenate two sequences of oracle rounds. -/
theorem runRounds_add {qIn qOut stateQ : ℕ} (a b : ℕ)
    (st₁ : Fin a → QProg stateQ (qIn + stateQ))
    (st₂ : Fin b → QProg stateQ (qIn + stateQ))
    (mg₁ : Fin a → QProg (qOut + stateQ) stateQ)
    (mg₂ : Fin b → QProg (qOut + stateQ) stateQ)
    (O₁ : Fin a → (Fin qIn → Bool) → QubitState qOut)
    (O₂ : Fin b → (Fin qIn → Bool) → QubitState qOut)
    (ρ : QubitState stateQ) :
    TwoPhaseOracleAdversary.runRounds (a + b)
        (Fin.addCases st₁ st₂) (Fin.addCases mg₁ mg₂) (Fin.addCases O₁ O₂) ρ =
      TwoPhaseOracleAdversary.runRounds b st₂ mg₂ O₂
        (TwoPhaseOracleAdversary.runRounds a st₁ mg₁ O₁ ρ) := by
  induction b with
  | zero =>
    rw [TwoPhaseOracleAdversary.runRounds_zero]
    refine MultiQueryAdversary.runRounds_congr_len (Nat.add_zero a) _ _ _ _ _ _
      (fun i => by
        have hi : i = Fin.castAdd 0 (finCongr (Nat.add_zero a) i) := Fin.ext rfl
        conv_lhs => rw [hi]
        rw [Fin.addCases_left])
      (fun i => by
        have hi : i = Fin.castAdd 0 (finCongr (Nat.add_zero a) i) := Fin.ext rfl
        conv_lhs => rw [hi]
        rw [Fin.addCases_left])
      (fun i => by
        have hi : i = Fin.castAdd 0 (finCongr (Nat.add_zero a) i) := Fin.ext rfl
        conv_lhs => rw [hi]
        rw [Fin.addCases_left]) _
  | succ b ih =>
    change TwoPhaseOracleAdversary.runRounds ((a + b) + 1) _ _ _ _ = _
    rw [TwoPhaseOracleAdversary.runRounds_succ (a + b), TwoPhaseOracleAdversary.runRounds_succ b]
    have hlast : (Fin.last (a + b) : Fin (a + b + 1)) = Fin.natAdd a (Fin.last b) :=
      Fin.ext (by simp [Fin.last])
    have hcs : ∀ {α : Type} (f : Fin a → α) (g : Fin (b + 1) → α) (i : Fin (a + b)),
        Fin.addCases (m := a) (n := b + 1) (motive := fun _ => α) f g i.castSucc =
          Fin.addCases (m := a) (n := b) (motive := fun _ => α) f (fun j => g j.castSucc) i := by
      intro α f g i
      by_cases hi : i.val < a
      · have h1 : i = Fin.castAdd b ⟨i.val, hi⟩ := Fin.ext rfl
        have h2 : i.castSucc = Fin.castAdd (b + 1) ⟨i.val, hi⟩ := Fin.ext rfl
        have hL := congrArg (Fin.addCases (m := a) (n := b + 1) (motive := fun _ => α) f g) h2
        have hR := congrArg
          (Fin.addCases (m := a) (n := b) (motive := fun _ => α) f (fun j => g j.castSucc)) h1
        rw [hL, hR, Fin.addCases_left, Fin.addCases_left]
      · have h1 : i = Fin.natAdd a ⟨i.val - a, by have := i.isLt; omega⟩ :=
          Fin.ext (by simp; omega)
        have h2 : i.castSucc =
            Fin.natAdd a (⟨i.val - a, by have := i.isLt; omega⟩ : Fin b).castSucc :=
          Fin.ext (by simp; omega)
        have hL := congrArg (Fin.addCases (m := a) (n := b + 1) (motive := fun _ => α) f g) h2
        have hR := congrArg
          (Fin.addCases (m := a) (n := b) (motive := fun _ => α) f (fun j => g j.castSucc)) h1
        rw [hL, hR, Fin.addCases_right, Fin.addCases_right]
    simp only [hlast, Fin.addCases_right]
    congr 3
    have hprev := MultiQueryAdversary.runRounds_congr_len rfl
      (fun i : Fin (a + b) => Fin.addCases (m := a) (n := b + 1) st₁ st₂ i.castSucc)
      (fun i : Fin (a + b) => Fin.addCases (m := a) (n := b + 1) mg₁ mg₂ i.castSucc)
      (fun i : Fin (a + b) =>
        Fin.addCases (m := a) (n := b + 1) (motive := fun _ => _) O₁ O₂ i.castSucc)
      (Fin.addCases st₁ (fun j => st₂ j.castSucc))
      (Fin.addCases mg₁ (fun j => mg₂ j.castSucc))
      (Fin.addCases (motive := fun _ => _) O₁ (fun j => O₂ j.castSucc))
      (fun i => by simpa using hcs st₁ st₂ i)
      (fun i => by simpa using hcs mg₁ mg₂ i)
      (fun i => by simpa using hcs O₁ O₂ i) ρ
    rw [hprev, ih (fun j => st₂ j.castSucc) (fun j => mg₂ j.castSucc) (fun j => O₂ j.castSucc)]

/-- Sandwiching a nonempty `L`-round block with `prep` before round `0` and `post` after round
`L - 1` factors cleanly out of `runRounds`. -/
theorem runRounds_sandwich {qIn qOut W : ℕ} {L : ℕ} (hL : 0 < L)
    (prep post : QProg W W)
    (st : Fin L → QProg W (qIn + W)) (mg : Fin L → QProg (qOut + W) W)
    (O : Fin L → (Fin qIn → Bool) → QubitState qOut) (ρ : QubitState W) :
    TwoPhaseOracleAdversary.runRounds L
        (fun j => if j.val = 0 then prep.comp (st j) else st j)
        (fun j => if j.val + 1 = L then (mg j).comp post else mg j) O ρ =
      post.eval.applyState
        (TwoPhaseOracleAdversary.runRounds L st mg O (prep.eval.applyState ρ)) := by
  have hprep : ∀ (m : ℕ) (hm : 0 < m)
      (st' : Fin m → QProg W (qIn + W)) (mg' : Fin m → QProg (qOut + W) W)
      (O' : Fin m → (Fin qIn → Bool) → QubitState qOut),
      TwoPhaseOracleAdversary.runRounds m
          (fun j => if j.val = 0 then prep.comp (st' j) else st' j) mg' O' ρ =
        TwoPhaseOracleAdversary.runRounds m st' mg' O' (prep.eval.applyState ρ) := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      intro st' mg' O'
      rw [TwoPhaseOracleAdversary.runRounds_succ, TwoPhaseOracleAdversary.runRounds_succ]
      cases m with
      | zero =>
        simp only [TwoPhaseOracleAdversary.runRounds_zero, Fin.val_last, ↓reduceIte,
          QProg.eval_comp, CPTPChannel.comp_applyState]
      | succ m =>
        have hne : ¬((Fin.last (m + 1)).val = 0) := by simp
        simp only [hne, ↓reduceIte]
        congr 3
        exact ih (Nat.succ_pos m) (fun i => st' i.castSucc) (fun i => mg' i.castSucc)
          (fun i => O' i.castSucc)
  cases L with
  | zero => omega
  | succ k =>
    rw [TwoPhaseOracleAdversary.runRounds_succ, TwoPhaseOracleAdversary.runRounds_succ]
    have hlast_eq : (Fin.last k).val + 1 = k + 1 := by simp
    simp only [hlast_eq, ↓reduceIte, QProg.eval_comp, CPTPChannel.comp_applyState]
    congr 1
    have hcast_ne : ∀ i : Fin k, ¬(i.castSucc.val + 1 = k + 1) := fun i => by
      have := i.isLt; simp; omega
    cases k with
    | zero =>
      simp only [TwoPhaseOracleAdversary.runRounds_zero, Fin.val_last, ↓reduceIte,
        QProg.eval_comp, CPTPChannel.comp_applyState]
    | succ k =>
      have hne0 : ¬((Fin.last (k + 1)).val = 0) := by simp
      simp only [hne0, ↓reduceIte]
      congr 3
      have hmg_eq : TwoPhaseOracleAdversary.runRounds (k + 1)
          (fun i : Fin (k + 1) => if i.castSucc.val = 0 then prep.comp (st i.castSucc)
            else st i.castSucc)
          (fun i : Fin (k + 1) => if i.castSucc.val + 1 = k + 2 then (mg i.castSucc).comp post
            else mg i.castSucc)
          (fun i => O i.castSucc) ρ =
          TwoPhaseOracleAdversary.runRounds (k + 1)
            (fun i : Fin (k + 1) => if i.val = 0 then prep.comp (st i.castSucc)
              else st i.castSucc)
            (fun i => mg i.castSucc) (fun i => O i.castSucc) ρ :=
        MultiQueryAdversary.runRounds_congr_len rfl _ _ _ _ _ _
          (fun _ => rfl)
          (fun i => by
            have hne : ¬(i.castSucc.val + 1 = k + 2) := by have := i.isLt; simp; omega
            simp only [hne, ↓reduceIte]; rfl)
          (fun _ => rfl) ρ
      rw [hmg_eq]
      exact hprep (k + 1) (Nat.succ_pos k) (fun i => st i.castSucc) (fun i => mg i.castSucc)
        (fun i => O i.castSucc)

/-- Flatten `k` blocks of length `L` into a single `Fin (k * L)`-indexed family. -/
def repeatBlockFn {α : Type*} {L : ℕ} :
    (k : ℕ) → (Fin k → Fin L → α) → Fin (k * L) → α
  | 0, _, i => Fin.elim0 (finCongr (Nat.zero_mul L) i)
  | k + 1, f, i =>
      Fin.addCases (repeatBlockFn k (fun r => f r.castSucc)) (f (Fin.last k))
        (finCongr (Nat.succ_mul k L) i)

/-- Flattening a constant block family returns that constant at every index. -/
theorem repeatBlockFn_const {α : Type*} {L : ℕ} (k : ℕ) (c : α) (j : Fin (k * L)) :
    repeatBlockFn k (fun (_ : Fin k) (_ : Fin L) => c) j = c := by
  induction k with
  | zero => exact absurd j.isLt (by simp)
  | succ k ih =>
    dsimp only [repeatBlockFn]
    refine Fin.addCases
      (motive := fun x =>
        Fin.addCases (repeatBlockFn k (fun (_ : Fin k) (_ : Fin L) => c)) (fun _ => c) x = c)
      (fun u => by simpa [Fin.addCases_left] using ih u)
      (fun _ => by simp)
      (finCongr (Nat.succ_mul k L) j)

/-- Sum over a flattened `k * L` block family equals the double sum over `Fin k` and `Fin L`. -/
theorem sum_repeatBlockFn {α : Type*} {L : ℕ} (k : ℕ) (f : Fin k → Fin L → α) (g : α → ℕ) :
    ∑ i : Fin (k * L), g (repeatBlockFn k f i) = ∑ r : Fin k, ∑ j : Fin L, g (f r j) := by
  induction k with
  | zero =>
    have h0 : 0 * L = 0 := Nat.zero_mul L
    rw [← (finCongr h0.symm).sum_comp]
    simp
  | succ k ih =>
    rw [← (finCongr (Nat.succ_mul k L).symm).sum_comp]
    have hcomp : ∀ x : Fin (k * L + L),
        g (repeatBlockFn (k + 1) f (finCongr (Nat.succ_mul k L).symm x)) =
        g (Fin.addCases (repeatBlockFn k (fun r => f r.castSucc)) (f (Fin.last k)) x) := by
      intro x; simp [repeatBlockFn]
    simp_rw [hcomp]
    rw [Fin.sum_univ_add, Fin.sum_univ_castSucc]
    simp only [Fin.addCases_left, Fin.addCases_right]
    rw [ih (fun r => f r.castSucc)]

/-- `runRounds` over `k * L` flattened blocks executes each `L`-round block in sequence,
matching an outer `k`-round oracle adversary under workspace embedding `pack`. -/
theorem runRounds_repeatBlock {qIn qOut W st qIn' qOut' L : ℕ} (k : ℕ)
    (pack : QubitState st → QubitState W)
    (stepIn : Fin k → Fin L → QProg W (qIn + W))
    (mergeIn : Fin k → Fin L → QProg (qOut + W) W)
    (OIn : Fin k → Fin L → (Fin qIn → Bool) → QubitState qOut)
    (outerStep : Fin k → QProg st (qIn' + st))
    (outerMerge : Fin k → QProg (qOut' + st) st)
    (outerO : Fin k → (Fin qIn' → Bool) → QubitState qOut')
    (hblock : ∀ (r : Fin k) (ρ : QubitState st),
      TwoPhaseOracleAdversary.runRounds L (stepIn r) (mergeIn r) (OIn r) (pack ρ) =
        pack ((outerMerge r).eval.applyState
          ((classicalOracleStep (stateQ := st) (outerO r)).applyState
            ((outerStep r).eval.applyState ρ))))
    (ρ : QubitState st) :
    TwoPhaseOracleAdversary.runRounds (k * L)
        (repeatBlockFn k stepIn) (repeatBlockFn k mergeIn) (repeatBlockFn k OIn) (pack ρ) =
      pack (TwoPhaseOracleAdversary.runRounds k outerStep outerMerge outerO ρ) := by
  induction k with
  | zero =>
    rw [TwoPhaseOracleAdversary.runRounds_zero]
    refine (MultiQueryAdversary.runRounds_congr_len (Nat.zero_mul L) _ _ _
      (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
      (fun i => absurd i.isLt (by simp))
      (fun i => absurd i.isLt (by simp))
      (fun i => absurd i.isLt (by simp)) (pack ρ)).trans ?_
    rw [TwoPhaseOracleAdversary.runRounds_zero]
  | succ k ih =>
    rw [TwoPhaseOracleAdversary.runRounds_succ]
    rw [MultiQueryAdversary.runRounds_congr_len (Nat.succ_mul k L)
      (repeatBlockFn (k + 1) stepIn) (repeatBlockFn (k + 1) mergeIn) (repeatBlockFn (k + 1) OIn)
      (Fin.addCases (repeatBlockFn k fun r => stepIn r.castSucc) (stepIn (Fin.last k)))
      (Fin.addCases (repeatBlockFn k fun r => mergeIn r.castSucc) (mergeIn (Fin.last k)))
      (Fin.addCases (repeatBlockFn k fun r => OIn r.castSucc) (OIn (Fin.last k)))
      (fun i => rfl) (fun i => rfl) (fun i => rfl) (pack ρ)]
    rw [runRounds_add (k * L) L]
    rw [ih (fun r => stepIn r.castSucc) (fun r => mergeIn r.castSucc) (fun r => OIn r.castSucc)
      (fun r => outerStep r.castSucc) (fun r => outerMerge r.castSucc) (fun r => outerO r.castSucc)
      (fun r => hblock r.castSucc)]
    exact hblock (Fin.last k) _

end

end Papers.arxiv_2605_27647
