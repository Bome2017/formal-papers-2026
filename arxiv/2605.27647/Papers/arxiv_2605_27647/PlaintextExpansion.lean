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

public import Papers.arxiv_2605_27647.RepeatBitsSecurity
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Plaintext Expansion and Reusable Security Construction (Section 3.2, Construction 1)

Construction 1 and supporting DQRE circuit-template and two-label encoding infrastructure for
Theorem 3.7 (`thm:expansion`, `main.tex` L521–606) of Bartusek–Goldin, *"A Note on Boosting
Uncloneable Encryption in Microcrypt"* (`arXiv:2605.27647`):

* General quantum program helpers: `eval_dephase_eq_basisState_of_measureBasis_eq_one`,
  `QProg.eval_foldTensor_eq_foldTensorChannel`, `packBlocksEquiv`, `foldTensorStates_basisState`,
  `eval_reindex_interleaveBlocks_foldTensorStates`, and `eval_dephase_checkAllEq_measureFirstBit`.
* Equal-size circuit templates `constMsgTemplate` ($C[m]$) and `decSelectTemplate` ($D[m_0, m_1]$)
  for `main.tex` L539 & L576–580, together with exact density-matrix equivalence
  `eval_decSelect_eq_constMsg` under perfect decryption of `S1`.
* Two-label DQRE encoding `DQRE.encodeBothLabelsProg` and exact label-selection reduction
  `DQRE.selectLabels_encodeBothLabelsProg` back to `DQRE.encodeWithRefProg`.
* **Construction 1 (`expandedScheme`, `main.tex` L527–556)**: transforms a one-time `t → t'`
  uncloneable bit `S1`, a DQRE `D`, and a reusable IND-CPA symmetric encryption scheme `S_re`
  (expanded to classical label length via `repeatBits`) into a reusable `ℓ_m`-bit symmetric
  encryption scheme, proved perfectly correct (`expandedScheme_isCorrect`).

## Main definitions

* `packBlocksEquiv`.
* `constMsgTemplate`, `decSelectTemplate`, `expSize`, `expPrefixW`, `expCLabLen`, `expLabScheme`.
* `DQRE.encodeBothLabelsProg`.
* `expandedScheme`, `expandedGenDistEquiv`.

## Main results

* `eval_dephase_eq_basisState_of_measureBasis_eq_one`.
* `fixParamCost_constMsg_eq_decSelect`, `eval_decSelect_eq_constMsg`.
* `DQRE.selectLabels_encodeBothLabelsProg`.
* `expandedScheme_genDist_eq`, `expandedScheme_encState_eq`, `expandedScheme_isCorrect`.
-/

namespace Papers.arxiv_2605_27647

open scoped Matrix ComplexOrder BigOperators NNReal ENNReal Kronecker
open Matrix Cslib Cslib.Quantum Cslib.Crypto Cslib.Probability

public section

/-! ### Dephasing, Block Packing, and `foldTensor` Helpers -/

/-- If a `d`-qubit state `σ` yields computational basis outcome `x` with probability `1`, then
dephasing `σ` yields the exact basis state `basisState x`. -/
theorem eval_dephase_eq_basisState_of_measureBasis_eq_one {d : ℕ}
    (σ : QubitState d) (x : Fin d → Bool) (h : measureBasis σ x = 1) :
    (QProg.dephase d).eval.applyState σ = basisState x := by
  have hre_nn : ∀ y : Fin d → Bool, 0 ≤ (σ.mat y y).re := fun y =>
    (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp σ.posSemidef).2
      (Pi.single y 1))).1 |> fun hp => by
      simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using hp
  have him_zero : ∀ y : Fin d → Bool, (σ.mat y y).im = 0 := fun y => by
    have hp := (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp σ.posSemidef).2
      (Pi.single y 1))).2
    simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using hp.symm
  have hsum_re : ∑ y : Fin d → Bool, (σ.mat y y).re = 1 := by
    have htr : (∑ y : Fin d → Bool, σ.mat y y) = 1 := σ.trace_eq_one
    have hre := congrArg Complex.re htr
    simpa [Complex.re_sum] using hre
  have hxx_re : (σ.mat x x).re = 1 := by
    rw [measureBasis_apply] at h
    have hto := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_ofReal (hre_nn x), ENNReal.toReal_one] at hto
    exact hto
  have hother : ∀ y : Fin d → Bool, y ≠ x → (σ.mat y y).re = 0 := by
    intro y hy
    have hle : (σ.mat x x).re + (σ.mat y y).re ≤ ∑ z : Fin d → Bool, (σ.mat z z).re := by
      have hpair : ({x, y} : Finset (Fin d → Bool)) ⊆ Finset.univ := Finset.subset_univ _
      have hsum_pair := Finset.sum_le_sum_of_subset_of_nonneg hpair (fun z _ _ => hre_nn z)
      rw [Finset.sum_pair (Ne.symm hy)] at hsum_pair
      exact hsum_pair
    linarith [hre_nn y]
  apply DensityState.ext; ext a b
  rw [CPTPChannel.applyState_mat, QProg.eval_dephase_toLinearMap_apply, basisState_mat_apply]
  by_cases hab : a = b
  · subst hab
    by_cases hax : a = x
    · subst hax
      simp only [↓reduceIte, and_self]
      exact Complex.ext hxx_re (him_zero a)
    · simp only [↓reduceIte, hax, and_self]
      exact Complex.ext (hother a hax) (him_zero a)
  · by_cases hax : a = x
    · subst hax; simp [hab, Ne.symm hab]
    · simp [hab, hax]

/-- `QProg.foldTensor k P` has the exact same CPTP channel semantics as `foldTensorChannel`. -/
theorem QProg.eval_foldTensor_eq_foldTensorChannel {m n : ℕ} (k : ℕ) (P : Fin k → QProg m n) :
    (QProg.foldTensor k P).eval = foldTensorChannel k (fun i => (P i).eval) := by
  induction k with
  | zero =>
    rw [QProg.foldTensor_zero, foldTensorChannel_zero, QProg.eval_reindex]
  | succ k ih =>
    rw [QProg.foldTensor_succ, foldTensorChannel_succ]
    simp only [QProg.eval_comp, QProg.eval_reindex, QProg.eval_tensor, ih, CPTPChannel.comp_assoc]

/-- Action of `QProg.foldTensor k P` on a tensor-product state `foldTensorStates k ρ`. -/
@[simp]
theorem QProg.eval_foldTensor_foldTensorStates {m n : ℕ} (k : ℕ) (P : Fin k → QProg m n)
    (ρ : Fin k → QubitState m) :
    (QProg.foldTensor k P).eval.applyState (foldTensorStates k ρ) =
      foldTensorStates k (fun i => (P i).eval.applyState (ρ i)) := by
  rw [QProg.eval_foldTensor_eq_foldTensorChannel, foldTensorChannel_foldTensorStates]

/-- Bijection packing `k` bit-strings of width `w` into a single `(k * w)`-bit string in row-major
block order `(i, j) ↦ i * w + j`. -/
def packBlocksEquiv (k w : ℕ) : (Fin k → Fin w → Bool) ≃ (Fin (k * w) → Bool) where
  toFun f idx :=
    if hw : 0 < w then
      f ⟨idx.val / w, Nat.div_lt_of_lt_mul (by have := idx.isLt; nlinarith)⟩
        ⟨idx.val % w, Nat.mod_lt _ hw⟩
    else False.elim (by have := idx.isLt; nlinarith)
  invFun x i j := x ⟨i.val * w + j.val, by have := i.isLt; have := j.isLt; nlinarith⟩
  left_inv f := by
    funext i j
    have hw : 0 < w := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
    have hdiv : (i.val * w + j.val) / w = i.val := by
      rw [Nat.mul_comm i.val w, Nat.mul_add_div hw, Nat.div_eq_of_lt j.isLt, add_zero]
    have hmod : (i.val * w + j.val) % w = j.val := by
      rw [Nat.mul_comm i.val w, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    simp only [hw, ↓reduceDIte]
    exact congrArg₂ f (Fin.ext hdiv) (Fin.ext hmod)
  right_inv x := by
    funext idx
    have hw : 0 < w := by
      by_contra h
      have := idx.isLt
      nlinarith
    simp only [hw, ↓reduceDIte]
    exact congrArg x (Fin.ext (by dsimp only; rw [Nat.mul_comm, Nat.div_add_mod]))

/-- Unpacking coordinate `(i, j)` of `packBlocksEquiv k w f` recovers `f i j`. -/
@[simp]
theorem packBlocksEquiv_apply_block {k w : ℕ} (f : Fin k → Fin w → Bool) (i : Fin k) (j : Fin w) :
    packBlocksEquiv k w f ⟨i.val * w + j.val, by have := i.isLt; have := j.isLt; nlinarith⟩ =
      f i j :=
  congrFun (congrFun ((packBlocksEquiv k w).left_inv f) i) j

/-- `foldTensorStates k` of computational basis states equals `basisState (packBlocksEquiv k w f)`.
-/
theorem foldTensorStates_basisState {w : ℕ} (k : ℕ) (f : Fin k → Fin w → Bool) :
    foldTensorStates k (fun i => basisState (f i)) = basisState (packBlocksEquiv k w f) := by
  apply DensityState.ext; ext u v
  rw [foldTensorStates_mat, basisState_mat_apply]
  have hu_iff : u = packBlocksEquiv k w f ↔
      ∀ i : Fin k, (fun j : Fin w => u ⟨i.val * w + j.val, by
        have := i.isLt; have := j.isLt; nlinarith⟩) = f i := by
    rw [← (packBlocksEquiv k w).symm_apply_eq]
    constructor
    · intro h i; exact congrFun h i
    · intro h; funext i; exact h i
  have hv_iff : v = packBlocksEquiv k w f ↔
      ∀ i : Fin k, (fun j : Fin w => v ⟨i.val * w + j.val, by
        have := i.isLt; have := j.isLt; nlinarith⟩) = f i := by
    rw [← (packBlocksEquiv k w).symm_apply_eq]
    constructor
    · intro h i; exact congrFun h i
    · intro h; funext i; exact h i
  by_cases h : u = packBlocksEquiv k w f ∧ v = packBlocksEquiv k w f
  · simp only [h, and_self, ↓reduceIte]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [basisState_mat_apply]
    simp only [packBlocksEquiv_apply_block, and_self, ↓reduceIte]
  · simp only [h, ↓reduceIte]
    have hex : ∃ i : Fin k,
        (fun j : Fin w => u ⟨i.val * w + j.val, by have := i.isLt; have := j.isLt; nlinarith⟩) ≠
          f i ∨
        (fun j : Fin w => v ⟨i.val * w + j.val, by have := i.isLt; have := j.isLt; nlinarith⟩) ≠
          f i := by
      by_contra hall; push Not at hall
      exact h ⟨hu_iff.mpr (fun i => (hall i).1), hv_iff.mpr (fun i => (hall i).2)⟩
    rcases hex with ⟨i0, hi0⟩
    refine Finset.prod_eq_zero (Finset.mem_univ i0) ?_
    rw [basisState_mat_apply]
    rcases hi0 with h1 | h1 <;> simp [h1]

/-- Interleaving two `foldTensorStates` blocks with `interleaveBlocksEquiv` produces
`foldTensorStates k (fun i => joinState (ρ i) (σ i))`. -/
theorem eval_reindex_interleaveBlocks_foldTensorStates {a b : ℕ} (k : ℕ)
    (ρ : Fin k → QubitState a) (σ : Fin k → QubitState b) :
    (QProg.reindex (interleaveBlocksEquiv k a b)).eval.applyState
        (joinState (foldTensorStates k ρ) (foldTensorStates k σ)) =
      foldTensorStates k (fun i => joinState (ρ i) (σ i)) := by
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
    rw [hidx]; rfl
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
    rw [hidx]; rfl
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

/-- Inverse of `eval_reindex_interleaveBlocks_foldTensorStates`: uninterleaving a blockwise product
splits it into `joinState (foldTensorStates k ρ) (foldTensorStates k σ)`. -/
theorem eval_reindex_interleaveBlocks_symm_foldTensorStates {a b : ℕ} (k : ℕ)
    (ρ : Fin k → QubitState a) (σ : Fin k → QubitState b) :
    (QProg.reindex (interleaveBlocksEquiv k a b).symm).eval.applyState
        (foldTensorStates k (fun i => joinState (ρ i) (σ i))) =
      joinState (foldTensorStates k ρ) (foldTensorStates k σ) := by
  rw [← eval_reindex_interleaveBlocks_foldTensorStates]
  apply DensityState.ext; ext u v
  simp only [QProg.eval_reindex, CPTPChannel.reindex_applyState, reindexState_mat, submatrix_apply]
  have hcancel : ∀ z : Fin (k * a + k * b) → Bool,
      (bitEquiv (interleaveBlocksEquiv k a b)).symm
        ((bitEquiv (interleaveBlocksEquiv k a b).symm).symm z) = z := fun z => by
    ext i; simp [bitEquiv_symm_apply]
  rw [hcancel u, hcancel v]

/-- Reindexing `basisState x` (`Fin k → Bool`) along `finCongr (Nat.mul_one k).symm` equals
`foldTensorStates k (fun i => basisState (fun _ : Fin 1 => x i))`. -/
theorem reindex_mul_one_basisState (k : ℕ) (x : Fin k → Bool) :
    (QProg.reindex (finCongr (Nat.mul_one k).symm)).eval.applyState (basisState x) =
      foldTensorStates k (fun i => basisState (fun _ : Fin 1 => x i)) := by
  rw [QProg.eval_reindex_basisState, foldTensorStates_basisState]
  congr 1; ext idx
  rw [bitEquiv_apply]
  have h1 : (⟨idx.val, by have := idx.isLt; omega⟩ : Fin k).val * 1 + (0 : Fin 1).val =
      idx.val := by simp
  have heq : idx = ⟨(⟨idx.val, by have := idx.isLt; omega⟩ : Fin k).val * 1 + (0 : Fin 1).val, by
      have := idx.isLt; omega⟩ := Fin.ext h1.symm
  conv_rhs => rw [heq]
  rw [packBlocksEquiv_apply_block]
  exact congrArg x (Fin.ext rfl)

/-- Measuring the output of `QProg.checkAllEq k` on `|b⟩ ⊗ dephase(τ)` equals the probability
`measureBasis τ (fun _ => b)` that all `k` qubits of `τ` equal `b`. -/
theorem eval_dephase_checkAllEq_measureFirstBit (k : ℕ) (b : Bool) (τ : QubitState k) :
    measureFirstBit (by omega)
        ((QProg.checkAllEq k).eval.applyState
          (joinState (basisState (fun _ : Fin 1 => b)) ((QProg.dephase k).eval.applyState τ)))
        true =
      measureBasis τ (fun _ : Fin k => b) := by
  have hdeph_mat : ((QProg.dephase k).eval.applyState τ).mat =
      ∑ y : Fin k → Bool, τ.mat y y • (basisState y).mat := by
    ext i j
    rw [CPTPChannel.applyState_mat, QProg.eval_dephase_toLinearMap_apply, Matrix.sum_apply]
    rw [Finset.sum_eq_single i]
    · by_cases hij : i = j
      · subst hij; simp [basisState_mat_apply]
      · simp [hij, Ne.symm hij, basisState_mat_apply]
    · intro y _ hy; simp [basisState_mat_apply, Ne.symm hy]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hjoin_mat : (joinState (basisState (fun _ : Fin 1 => b))
        ((QProg.dephase k).eval.applyState τ)).mat =
      ∑ y : Fin k → Bool, τ.mat y y • (basisState (appendBits (fun _ : Fin 1 => b) y)).mat := by
    ext p q
    rw [joinState_mat, submatrix_apply, kroneckerMap_apply, hdeph_mat, Matrix.sum_apply,
      Matrix.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, ← joinState_basisState,
      joinState_mat, submatrix_apply, kroneckerMap_apply]
    ring
  have hout_mat : ((QProg.checkAllEq k).eval.applyState
        (joinState (basisState (fun _ : Fin 1 => b)) ((QProg.dephase k).eval.applyState τ))).mat =
      ∑ y : Fin k → Bool,
        τ.mat y y • (basisState (fun _ : Fin 1 => decide (∀ i : Fin k, y i = b))).mat := by
    rw [CPTPChannel.applyState_mat, hjoin_mat, map_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [map_smul]
    congr 1
    simpa only [CPTPChannel.applyState_mat] using
      congrArg DensityState.mat (QProg.eval_checkAllEq_basisState b y)
  have hdiag : ((QProg.checkAllEq k).eval.applyState
        (joinState (basisState (fun _ : Fin 1 => b)) ((QProg.dephase k).eval.applyState τ))).mat
        (fun _ : Fin 1 => true) (fun _ : Fin 1 => true) =
      τ.mat (fun _ : Fin k => b) (fun _ : Fin k => b) := by
    rw [hout_mat, Matrix.sum_apply]
    rw [Finset.sum_eq_single (fun _ : Fin k => b)]
    · simp [basisState_mat_apply]
    · intro y _ hy
      have hnot : ¬(∀ i : Fin k, y i = b) := fun hall => hy (funext hall)
      have hne : (fun _ : Fin 1 => true) ≠ (fun _ : Fin 1 => decide (∀ i : Fin k, y i = b)) := by
        intro heq; have := congrFun heq 0; simp [hnot] at this
      simp [basisState_mat_apply, hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [measureFirstBit_eq, measureMap_apply, measureBasis_apply]
  rw [Finset.sum_eq_single (fun _ : Fin 1 => true)]
  · simp only [↓reduceIte]
    rw [hdiag]
  · intro x _ hx
    have hne : true ≠ x ⟨0, by omega⟩ := by
      intro h0
      apply hx; ext i; rw [Subsingleton.elim i ⟨0, by omega⟩]; exact h0.symm
    exact ite_eq_right_iff.mpr fun h => absurd h hne
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-! ### Equal-Size Circuit Templates `C[m]` and `D[m₀, m₁]` (`main.tex` L539, L576–580) -/

/-- Raw constant-message circuit template `C_raw[m](ρ, dk¹) = m` (`main.tex` L539). -/
def constMsgRaw (S1 : QuantumEncScheme) (ℓ_m : ℕ → ℕ) (n : ℕ) :
    QProg (ℓ_m n + (S1.ℓ_ct n + S1.ℓ_dk n)) (ℓ_m n) :=
  QProg.traceRight (ℓ_m n) (S1.ℓ_ct n + S1.ℓ_dk n)

/-- Decrypt-and-dephase subprogram mapping `(ρ, dk¹)` to the dephased 1-bit decryption outcome
`S1.dec(dk¹, ρ)` when `S1.ℓ_m = fun _ => 1`. -/
def decBitProg (S1 : QuantumEncScheme) (h1_m : S1.ℓ_m = fun _ => 1) (n : ℕ) :
    QProg (S1.ℓ_ct n + S1.ℓ_dk n) 1 :=
  ((QProg.swap (S1.ℓ_ct n) (S1.ℓ_dk n)).comp (S1.dec n)).comp
    ((QProg.reindex (finCongr (congrFun h1_m n))).comp (QProg.dephase 1))

/-- Raw decrypt-and-select circuit template `D_raw[m₀, m₁](ρ, dk¹) = m_{S1.dec(dk¹, ρ)}`
(`main.tex` L576–580). -/
def decSelectRaw (S1 : QuantumEncScheme) (h1_m : S1.ℓ_m = fun _ => 1) (ℓ_m : ℕ → ℕ) (n : ℕ) :
    QProg ((ℓ_m n + ℓ_m n) + (S1.ℓ_ct n + S1.ℓ_dk n)) (ℓ_m n) :=
  (((QProg.id (ℓ_m n + ℓ_m n)).tensor (decBitProg S1 h1_m n)).comp
    (QProg.swap (ℓ_m n + ℓ_m n) 1)).comp (QProg.cswapSelect (ℓ_m n))

/-- `constMsgRaw` always has `fixParamCost` at most `decSelectRaw`. -/
theorem fixParamCost_constMsgRaw_le_decSelectRaw (S1 : QuantumEncScheme)
    (h1_m : S1.ℓ_m = fun _ => 1) (ℓ_m : ℕ → ℕ) (n : ℕ) :
    (constMsgRaw S1 ℓ_m n).fixParamCost ≤ (decSelectRaw S1 h1_m ℓ_m n).fixParamCost := by
  simp only [QProg.fixParamCost_eq, constMsgRaw, decSelectRaw, decBitProg, QProg.cost_traceRight,
    QProg.cost_comp, QProg.cost_tensor, QProg.cost_id, QProg.cost_swap, QProg.cost_reindex,
    QProg.cost_dephase, QProg.cost_cswapSelect]
  omega

/-- Padded constant-message circuit template `C[m]` (`main.tex` L539), padded to match the exact
`fixParamCost` of `decSelectTemplate`. -/
def constMsgTemplate (S1 : QuantumEncScheme) (h1_m : S1.ℓ_m = fun _ => 1) (ℓ_m : ℕ → ℕ) (n : ℕ) :
    QProg (ℓ_m n + (S1.ℓ_ct n + S1.ℓ_dk n)) (ℓ_m n) :=
  (constMsgRaw S1 ℓ_m n).padCost
    ((decSelectRaw S1 h1_m ℓ_m n).fixParamCost - (constMsgRaw S1 ℓ_m n).fixParamCost)

/-- Padded decrypt-and-select circuit template `D[m₀, m₁]` (`main.tex` L576–580). -/
def decSelectTemplate (S1 : QuantumEncScheme) (h1_m : S1.ℓ_m = fun _ => 1) (ℓ_m : ℕ → ℕ) (n : ℕ) :
    QProg ((ℓ_m n + ℓ_m n) + (S1.ℓ_ct n + S1.ℓ_dk n)) (ℓ_m n) :=
  (decSelectRaw S1 h1_m ℓ_m n).padCost 0

/-- Exact hardwired-size equality between `constMsgTemplate` and `decSelectTemplate`. -/
theorem fixParamCost_constMsg_eq_decSelect (S1 : QuantumEncScheme)
    (h1_m : S1.ℓ_m = fun _ => 1) (ℓ_m : ℕ → ℕ) (n : ℕ) :
    (constMsgTemplate S1 h1_m ℓ_m n).fixParamCost =
      (decSelectTemplate S1 h1_m ℓ_m n).fixParamCost := by
  have hle := fixParamCost_constMsgRaw_le_decSelectRaw S1 h1_m ℓ_m n
  simp only [constMsgTemplate, decSelectTemplate, QProg.fixParamCost_eq,
    QProg.cost_padCost] at hle ⊢
  omega

/-- Polynomial bound on the cost of `decSelectRaw`. -/
theorem polyCost_decSelectRaw (S1 : QuantumEncScheme) (h1_m : S1.ℓ_m = fun _ => 1)
    (ℓ_m : ℕ → ℕ) (hℓm : PolynomiallyBounded ℓ_m) :
    PolynomiallyBounded fun n => (decSelectRaw S1 h1_m ℓ_m n).cost := by
  have hbound : PolynomiallyBounded fun n =>
      S1.ℓ_ct n + S1.ℓ_dk n + (S1.dec n).cost + S1.ℓ_m n + 8 * ℓ_m n + 4 :=
    ((((S1.polyCt.add S1.polyDk).add S1.polyDec).add S1.polyM).add
      ((PolynomiallyBounded.const 8).mul hℓm)).add (PolynomiallyBounded.const 4)
  refine hbound.mono_of_le fun n => ?_
  simp only [decSelectRaw, decBitProg, QProg.cost_comp, QProg.cost_tensor, QProg.cost_id,
    QProg.cost_swap, QProg.cost_reindex, QProg.cost_dephase, QProg.cost_cswapSelect]
  omega

/-- Polynomial bound on the cost of `decSelectTemplate`. -/
theorem polyCost_decSelectTemplate (S1 : QuantumEncScheme) (h1_m : S1.ℓ_m = fun _ => 1)
    (ℓ_m : ℕ → ℕ) (hℓm : PolynomiallyBounded ℓ_m) :
    PolynomiallyBounded fun n => (decSelectTemplate S1 h1_m ℓ_m n).cost := by
  refine ((polyCost_decSelectRaw S1 h1_m ℓ_m hℓm).add
    (PolynomiallyBounded.const 2)).mono_of_le fun n => ?_
  simp only [decSelectTemplate, QProg.cost_padCost]
  omega

/-- Polynomial bound on the cost of `constMsgTemplate`. -/
theorem polyCost_constMsgTemplate (S1 : QuantumEncScheme) (h1_m : S1.ℓ_m = fun _ => 1)
    (ℓ_m : ℕ → ℕ) (hℓm : PolynomiallyBounded ℓ_m) :
    PolynomiallyBounded fun n => (constMsgTemplate S1 h1_m ℓ_m n).cost := by
  have hfix : PolynomiallyBounded fun n => (decSelectRaw S1 h1_m ℓ_m n).fixParamCost := by
    refine (((S1.polyCt.add S1.polyDk).add ((PolynomiallyBounded.const 10).mul hℓm)).add
      (polyCost_decSelectRaw S1 h1_m ℓ_m hℓm)).mono_of_le fun n => ?_
    simp only [QProg.fixParamCost_eq]
    omega
  refine ((S1.polyCt.add S1.polyDk).add (hfix.add (PolynomiallyBounded.const 2))).mono_of_le
    fun n => ?_
  simp only [constMsgTemplate, constMsgRaw, QProg.cost_padCost, QProg.cost_traceRight]
  omega

/-- Hardwired size `s(λ)` shared by `constMsgTemplate` and `decSelectTemplate`. -/
@[expose]
def expSize (S1 : QuantumEncScheme) (h1_m : S1.ℓ_m = fun _ => 1) (ℓ_m : ℕ → ℕ) (n : ℕ) : ℕ :=
  (constMsgTemplate S1 h1_m ℓ_m n).fixParamCost

/-- Exact expansion of `expSize` as `fixParamCost` of `constMsgTemplate`. -/
theorem expSize_eq_fixParamCost (S1 : QuantumEncScheme) (h1_m : S1.ℓ_m = fun _ => 1)
    (ℓ_m : ℕ → ℕ) (n : ℕ) :
    expSize S1 h1_m ℓ_m n = (constMsgTemplate S1 h1_m ℓ_m n).fixParamCost := rfl

/-- Polynomial bound on `expSize`. -/
theorem polyExpSize (S1 : QuantumEncScheme) (h1_m : S1.ℓ_m = fun _ => 1)
    (ℓ_m : ℕ → ℕ) (hℓm : PolynomiallyBounded ℓ_m) :
    PolynomiallyBounded (expSize S1 h1_m ℓ_m) := by
  refine (((S1.polyCt.add S1.polyDk).add ((PolynomiallyBounded.const 5).mul hℓm)).add
    (polyCost_constMsgTemplate S1 h1_m ℓ_m hℓm)).mono_of_le fun n => ?_
  simp only [expSize, QProg.fixParamCost_eq]
  omega

/-- Exact semantics of `constMsgTemplate.fixParam m` on any `(ρ_q, dk¹)`: always outputs `|m⟩⟨m|`.
-/
theorem eval_constMsgTemplate_fixParam (S1 : QuantumEncScheme) (h1_m : S1.ℓ_m = fun _ => 1)
    (ℓ_m : ℕ → ℕ) (n : ℕ) (m : Fin (ℓ_m n) → Bool)
    (ρ_q : QubitState (S1.ℓ_ct n)) (dk1 : Fin (S1.ℓ_dk n) → Bool) :
    ((constMsgTemplate S1 h1_m ℓ_m n).fixParam m).eval.applyState
        (joinState ρ_q (basisState dk1)) =
      basisState m := by
  simp only [QProg.eval_fixParam_applyState, constMsgTemplate, QProg.eval_padCost, constMsgRaw,
    QProg.eval_traceRight_joinState]

/-- Exact density-matrix equivalence between `decSelectTemplate[m₀, m₁](ρ_ct, dk¹)` and
`constMsgTemplate[m_b](0, dk¹)` alongside any reference system `E`, whenever `S1.dec(dk¹, ρ_ct)`
outputs `b` with probability `1` (`main.tex` L598). -/
theorem eval_decSelect_eq_constMsg (S1 : QuantumEncScheme) (h1_m : S1.ℓ_m = fun _ => 1)
    (ℓ_m : ℕ → ℕ) (n : ℕ) (m0 m1 : Fin (ℓ_m n) → Bool)
    (dk1 : Fin (S1.ℓ_dk n) → Bool) (ρ_ct : QubitState (S1.ℓ_ct n)) (b : Bool)
    (hdec : measureBasis ((S1.dec n).eval.applyState (joinState (basisState dk1) ρ_ct))
      (bitEquiv (finCongr (congrFun h1_m n).symm) (fun _ : Fin 1 => b)) = 1)
    (E : ℕ) (ρ_E : QubitState E) :
    (evalWithClassicalAndRefProg
        ((decSelectTemplate S1 h1_m ℓ_m n).fixParam (appendBits m0 m1)) dk1 E).eval.applyState
        (joinState ρ_ct ρ_E) =
      (evalWithClassicalAndRefProg
        ((constMsgTemplate S1 h1_m ℓ_m n).fixParam (if b then m1 else m0)) dk1 E).eval.applyState
        (joinState (zeroState (S1.ℓ_ct n)) ρ_E) := by
  rw [evalWithClassicalAndRefProg_joinState, evalWithClassicalAndRefProg_joinState,
    eval_constMsgTemplate_fixParam]
  congr 1
  have hbit : (decBitProg S1 h1_m n).eval.applyState (joinState ρ_ct (basisState dk1)) =
      basisState (fun _ : Fin 1 => b) := by
    simp only [decBitProg, QProg.eval_comp, CPTPChannel.comp_applyState, QProg.eval_swap_joinState]
    refine eval_dephase_eq_basisState_of_measureBasis_eq_one _ _ ?_
    rw [QProg.eval_reindex, CPTPChannel.reindex_applyState, measureBasis_apply, reindexState_mat,
      submatrix_apply]
    rw [measureBasis_apply] at hdec
    have hsym : (bitEquiv (finCongr (congrFun h1_m n))).symm (fun _ : Fin 1 => b) =
        bitEquiv (finCongr (congrFun h1_m n).symm) (fun _ : Fin 1 => b) := by
      ext i; simp [bitEquiv_symm_apply, bitEquiv_apply]
    simpa only [hsym] using hdec
  simp only [QProg.eval_fixParam_applyState, decSelectTemplate, QProg.eval_padCost, decSelectRaw,
    QProg.eval_comp, CPTPChannel.comp_applyState, QProg.eval_tensor_joinState, QProg.eval_id,
    CPTPChannel.id_applyState, hbit, QProg.eval_swap_joinState, ← joinState_basisState,
    QProg.eval_cswapSelect_joinState]
  cases b <;> rfl

/-! ### Two-Label DQRE Program (`DQRE.encodeBothLabelsProg`) -/

namespace DQRE

/-- Prepend a constant classical bit `b` on the left of an `rL`-qubit register. -/
noncomputable def prependConstBit (b : Bool) (rL : ℕ) : QProg rL (1 + rL) :=
  (QProg.reindex (finCongr (Nat.zero_add rL).symm)).comp
    ((QProg.prepareBitFixed b).tensor (QProg.id rL))

theorem cost_prependConstBit (b : Bool) (rL : ℕ) :
    (prependConstBit b rL).cost = rL + 5 := by
  simp only [prependConstBit, QProg.cost_comp, QProg.cost_reindex, QProg.cost_tensor,
    QProg.cost_prepareBitFixed, QProg.cost_id]

theorem eval_prependConstBit_applyState (b : Bool) (rL : ℕ) (ρ : QubitState rL) :
    (prependConstBit b rL).eval.applyState ρ =
      joinState (basisState (fun _ : Fin 1 => b)) ρ := by
  have h0 : (QProg.reindex (finCongr (Nat.zero_add rL).symm)).eval.applyState ρ =
      joinState (zeroState 0) ρ := by
    apply DensityState.ext; ext a b'
    simp only [QProg.eval_reindex, CPTPChannel.reindex_applyState, reindexState_mat,
      submatrix_apply, joinState_mat, kroneckerMap_apply, zeroState_eq, basisState_mat_apply]
    have ha1 : (splitBitsEquiv 0 rL a).1 = fun _ => false := Subsingleton.elim _ _
    have hb1 : (splitBitsEquiv 0 rL b').1 = fun _ => false := Subsingleton.elim _ _
    have ha2 : (bitEquiv (finCongr (Nat.zero_add rL).symm)).symm a =
        (splitBitsEquiv 0 rL a).2 := by
      ext i; rw [bitEquiv_symm_apply, splitBitsEquiv_snd]
      exact congrArg a (Fin.ext (by simp))
    have hb2 : (bitEquiv (finCongr (Nat.zero_add rL).symm)).symm b' =
        (splitBitsEquiv 0 rL b').2 := by
      ext i; rw [bitEquiv_symm_apply, splitBitsEquiv_snd]
      exact congrArg b' (Fin.ext (by simp))
    simp [ha1, hb1, ha2, hb2]
  simp only [prependConstBit, QProg.eval_comp, CPTPChannel.comp_applyState, h0,
    QProg.eval_tensor_joinState, QProg.eval_prepareBitFixed, QProg.eval_id,
    CPTPChannel.id_applyState]

/-- Compute both classical labels `(Lab_i^c(0, r), Lab_i^c(1, r))` from a single dephased copy
of the DQRE randomness `r`. -/
@[expose]
noncomputable def bothLabelsProg (D : DQRE) (n s ℓ_q ℓ_c ℓ_out : ℕ) (i : Fin ℓ_c) :
    QProg (D.rLen n s ℓ_q ℓ_c ℓ_out)
      (D.cLabLen n s ℓ_q ℓ_c ℓ_out + D.cLabLen n s ℓ_q ℓ_c ℓ_out) :=
  let rL := D.rLen n s ℓ_q ℓ_c ℓ_out
  let cL := D.cLabLen n s ℓ_q ℓ_c ℓ_out
  (QProg.copyBits rL).comp
    (((prependConstBit false rL).comp ((D.labC n s ℓ_q ℓ_c ℓ_out i).comp (QProg.dephase cL))).tensor
     ((prependConstBit true rL).comp ((D.labC n s ℓ_q ℓ_c ℓ_out i).comp (QProg.dephase cL))))

/-- Channel semantics of `DQRE.bothLabelsProg`. -/
theorem eval_bothLabelsProg (D : DQRE) (n s ℓ_q ℓ_c ℓ_out : ℕ) (i : Fin ℓ_c) :
    let rL := D.rLen n s ℓ_q ℓ_c ℓ_out
    let cL := D.cLabLen n s ℓ_q ℓ_c ℓ_out
    (D.bothLabelsProg n s ℓ_q ℓ_c ℓ_out i).eval =
      (((prependConstBit false rL).comp
          ((D.labC n s ℓ_q ℓ_c ℓ_out i).comp (QProg.dephase cL))).tensor
       ((prependConstBit true rL).comp
          ((D.labC n s ℓ_q ℓ_c ℓ_out i).comp (QProg.dephase cL)))).eval.comp
        (QProg.copyBits rL).eval := by
  dsimp only [bothLabelsProg]; rw [QProg.eval_comp]

/-- Two-label DQRE encoding program mapping `(p, I)` to
`((Ĉ, ρ̂_1...ρ̂_{ℓ_q}), {(lab_{i, false}, lab_{i, true})}_{i < ℓ_c})` (`main.tex` L566–569,
L581–584). -/
@[expose]
noncomputable def encodeBothLabelsProg (D : DQRE) (n : ℕ) {k ℓ_q ℓ_c ℓ_out : ℕ}
    (U : QProg (k + (ℓ_q + ℓ_c)) ℓ_out) :
    QProg (k + ℓ_q)
      ((D.hatCLen n U.fixParamCost ℓ_q ℓ_c ℓ_out +
        ℓ_q * D.qLabQ n U.fixParamCost ℓ_q ℓ_c ℓ_out) +
        ℓ_c * (D.cLabLen n U.fixParamCost ℓ_q ℓ_c ℓ_out +
          D.cLabLen n U.fixParamCost ℓ_q ℓ_c ℓ_out)) :=
  let s := U.fixParamCost
  let hC := D.hatCLen n s ℓ_q ℓ_c ℓ_out
  let qL := D.qLabQ n s ℓ_q ℓ_c ℓ_out
  (D.encPrefixProg n U).comp
    ((QProg.id (hC + ℓ_q * qL)).tensor (QProg.foldTensor ℓ_c (D.bothLabelsProg n s ℓ_q ℓ_c ℓ_out)))

/-- Channel semantics of `DQRE.encodeBothLabelsProg`. -/
theorem eval_encodeBothLabelsProg (D : DQRE) (n : ℕ) {k ℓ_q ℓ_c ℓ_out : ℕ}
    (U : QProg (k + (ℓ_q + ℓ_c)) ℓ_out) :
    let s := U.fixParamCost
    let hC := D.hatCLen n s ℓ_q ℓ_c ℓ_out
    let qL := D.qLabQ n s ℓ_q ℓ_c ℓ_out
    (D.encodeBothLabelsProg n U).eval =
      ((QProg.id (hC + ℓ_q * qL)).tensor
        (QProg.foldTensor ℓ_c (D.bothLabelsProg n s ℓ_q ℓ_c ℓ_out))).eval.comp
        (D.encPrefixProg n U).eval := by
  dsimp only [encodeBothLabelsProg]; rw [QProg.eval_comp]

/-- Polynomial cost bound on `DQRE.encodeBothLabelsProg`. -/
theorem cost_encodeBothLabelsProg_le (D : DQRE) (n : ℕ) {k ℓ_q ℓ_c ℓ_out : ℕ}
    (U : QProg (k + (ℓ_q + ℓ_c)) ℓ_out) :
    let s := U.fixParamCost
    let rL := D.rLen n s ℓ_q ℓ_c ℓ_out
    let cL := D.cLabLen n s ℓ_q ℓ_c ℓ_out
    (D.encodeBothLabelsProg n U).cost ≤
      (D.encPrefixProg n U).cost +
      ℓ_c * (4 * rL + 10 + 2 * (D.labCCostBound n s ℓ_q ℓ_c ℓ_out + cL)) +
      ℓ_c * (ℓ_c * rL + ℓ_c * (cL + cL)) := by
  dsimp only [encodeBothLabelsProg]
  simp only [QProg.cost_comp, QProg.cost_tensor, QProg.cost_id]
  have hfold := QProg.cost_foldTensor ℓ_c (D.bothLabelsProg n U.fixParamCost ℓ_q ℓ_c ℓ_out)
  have hsum : (∑ i : Fin ℓ_c, (D.bothLabelsProg n U.fixParamCost ℓ_q ℓ_c ℓ_out i).cost) ≤
      ℓ_c * (4 * D.rLen n U.fixParamCost ℓ_q ℓ_c ℓ_out + 10 +
        2 * (D.labCCostBound n U.fixParamCost ℓ_q ℓ_c ℓ_out +
          D.cLabLen n U.fixParamCost ℓ_q ℓ_c ℓ_out)) := by
    calc ∑ i : Fin ℓ_c, _
        ≤ ∑ _i : Fin ℓ_c, (4 * D.rLen n U.fixParamCost ℓ_q ℓ_c ℓ_out + 10 +
            2 * (D.labCCostBound n U.fixParamCost ℓ_q ℓ_c ℓ_out +
              D.cLabLen n U.fixParamCost ℓ_q ℓ_c ℓ_out)) :=
          Finset.sum_le_sum fun i _ => by
            simp only [bothLabelsProg, QProg.cost_comp, QProg.cost_copyBits, QProg.cost_tensor,
              cost_prependConstBit, QProg.cost_dephase]
            have := D.labC_cost_le n U.fixParamCost ℓ_q ℓ_c ℓ_out i
            omega
      _ = _ := by simp
  nlinarith

/-- Selecting slot `x_i` from each label pair output by `encodeBothLabelsProg` recovers the exact
single-label DQRE encoding `encodeWithRefProg n U p x E` alongside any reference system `E`. -/
theorem selectLabels_encodeBothLabelsProg (D : DQRE) (n : ℕ) {k ℓ_q ℓ_c ℓ_out : ℕ}
    (U : QProg (k + (ℓ_q + ℓ_c)) ℓ_out) (p : Fin k → Bool) (x : Fin ℓ_c → Bool) (E : ℕ) :
    let s := U.fixParamCost
    let hC := D.hatCLen n s ℓ_q ℓ_c ℓ_out
    let qL := D.qLabQ n s ℓ_q ℓ_c ℓ_out
    let cL := D.cLabLen n s ℓ_q ℓ_c ℓ_out
    let selOne (b : Bool) : QProg (cL + cL) cL :=
      (prependConstBit b (cL + cL)).comp (QProg.cswapSelect cL)
    let selAll :=
      (QProg.id (hC + ℓ_q * qL)).tensor (QProg.foldTensor ℓ_c fun i => selOne (x i))
    (((D.encodeBothLabelsProg n U).fixParam p).comp selAll).onLeft E |>.eval =
      (D.encodeWithRefProg n U p x E).eval := by
  dsimp only
  let s := U.fixParamCost
  let rL := D.rLen n s ℓ_q ℓ_c ℓ_out
  let hC := D.hatCLen n s ℓ_q ℓ_c ℓ_out
  let qL := D.qLabQ n s ℓ_q ℓ_c ℓ_out
  let cL := D.cLabLen n s ℓ_q ℓ_c ℓ_out
  let selOne (b : Bool) : QProg (cL + cL) cL :=
    (prependConstBit b (cL + cL)).comp (QProg.cswapSelect cL)
  let selAll :=
    (QProg.id (hC + ℓ_q * qL)).tensor (QProg.foldTensor ℓ_c fun i => selOne (x i))
  -- It suffices to prove channel equality before `.onLeft E`.
  suffices hbase : (((D.encodeBothLabelsProg n U).fixParam p).comp selAll).eval =
      ((D.encodeCoreProg n U).fixParam (appendBits p x)).eval by
    rw [encodeWithRefProg_eq, QProg.eval_onLeft, QProg.eval_onLeft]
    exact congrArg
      (fun Φ : CPTPChannel (Fin ℓ_q → Bool) (Fin (D.encOutLen n s ℓ_q ℓ_c ℓ_out) → Bool) =>
        (CPTPChannel.reindex (splitBitsEquiv (D.encOutLen n s ℓ_q ℓ_c ℓ_out) E).symm).comp
          ((Φ.onLeft (Fin E → Bool)).comp (CPTPChannel.reindex (splitBitsEquiv ℓ_q E)))) hbase
  -- Step 1: on any dephased `ℓ_c * rL` register, `bothLabelsProg` followed by `selOne (x i)`
  -- equals `prependConstBit (x i)` followed by `(D.labC i).comp (dephase cL)`.
  have hlab_eq : ((QProg.dephase (ℓ_c * rL)).comp
        ((QProg.foldTensor ℓ_c (D.bothLabelsProg n s ℓ_q ℓ_c ℓ_out)).comp
          (QProg.foldTensor ℓ_c fun i => selOne (x i)))).eval =
      ((QProg.dephase (ℓ_c * rL)).comp
        (QProg.foldTensor ℓ_c fun i =>
          (prependConstBit (x i) rL).comp
            ((D.labC n s ℓ_q ℓ_c ℓ_out i).comp (QProg.dephase cL)))).eval := by
    refine QProg.eval_dephase_comp_eq_of_basisState _ _ fun rVec => ?_
    set rBlk : Fin ℓ_c → Fin rL → Bool := (packBlocksEquiv ℓ_c rL).symm rVec
    have hr : basisState rVec = foldTensorStates ℓ_c (fun i => basisState (rBlk i)) := by
      rw [foldTensorStates_basisState]
      simp [rBlk]
    rw [hr, QProg.eval_comp, CPTPChannel.comp_applyState, QProg.eval_foldTensor_foldTensorStates,
      QProg.eval_foldTensor_foldTensorStates, QProg.eval_foldTensor_foldTensorStates]
    congr 1; funext i
    simp only [bothLabelsProg, selOne, QProg.eval_comp, CPTPChannel.comp_applyState,
      QProg.eval_copyBits_basisState, ← joinState_basisState, QProg.eval_tensor_joinState]
    rw [eval_prependConstBit_applyState, eval_prependConstBit_applyState,
      eval_prependConstBit_applyState, eval_prependConstBit_applyState,
      QProg.eval_cswapSelect_joinState]
    cases x i <;> rfl
  -- Step 2: prove `((encCore).fixParam (appendBits p x)).eval` equals running `encPrefixProg`
  -- on `(p, ·)` followed by `id ⊗ foldTensor (prependConstBit (x i) ∘ labC i ∘ dephase cL)`.
  let appendConstRight {m d : ℕ} (y : Fin d → Bool) : QProg m (m + d) :=
    (QProg.reindex (finCongr (Nat.add_zero m).symm)).comp
      ((QProg.id m).tensor (QProg.prepareBitsFixed y))
  have h_appR_mat : ∀ {m d : ℕ} (y : Fin d → Bool) (M : Matrix (Fin m → Bool) (Fin m → Bool) ℂ)
      (a b : Fin (m + d) → Bool),
      (appendConstRight y).eval.toLinearMap M a b =
        M (splitBitsEquiv m d a).1 (splitBitsEquiv m d b).1 *
          (basisState y).mat (splitBitsEquiv m d a).2 (splitBitsEquiv m d b).2 := by
    intro m d y M a b
    have h0 : (QProg.prepareBitsFixed y).eval.toLinearMap
        (Matrix.of fun (_ _ : Fin 0 → Bool) => (1 : ℂ)) = (basisState y).mat := by
      have h1 : (Matrix.of fun (_ _ : Fin 0 → Bool) => (1 : ℂ)) = (zeroState 0).mat := by
        ext u v
        have hu : u = fun _ => false := Subsingleton.elim _ _
        have hv : v = fun _ => false := Subsingleton.elim _ _
        subst hu; subst hv; simp [zeroState_eq, basisState_mat_apply]
      rw [h1, ← CPTPChannel.applyState_mat, QProg.eval_prepareBitsFixed]
    simp only [appendConstRight, QProg.eval_comp, QProg.eval_tensor, QProg.eval_reindex,
      QProg.eval_id, CPTPChannel.comp_toLinearMap, LinearMap.comp_apply,
      CPTPChannel.reindex_toLinearMap_apply, CPTPChannel.tensor_eq,
      CPTPChannel.onRight_toLinearMap_apply, CPTPChannel.onLeft_toLinearMap_apply,
      CPTPChannel.id_toLinearMap, LinearMap.id_apply, Equiv.symm_symm, Matrix.of_apply]
    have hmat : (Matrix.of fun (i i' : Fin 0 → Bool) =>
        M ((bitEquiv (finCongr (Nat.add_zero m).symm)).symm
            ((splitBitsEquiv m 0).symm ((splitBitsEquiv m d a).1, i)))
          ((bitEquiv (finCongr (Nat.add_zero m).symm)).symm
            ((splitBitsEquiv m 0).symm ((splitBitsEquiv m d b).1, i')))) =
        M (splitBitsEquiv m d a).1 (splitBitsEquiv m d b).1 •
          (Matrix.of fun (_ _ : Fin 0 → Bool) => (1 : ℂ)) := by
      ext i i'
      have hleft : ∀ (u : Fin m → Bool) (z : Fin 0 → Bool),
          (bitEquiv (Equiv.refl (Fin m))).symm ((splitBitsEquiv m 0).symm (u, z)) = u :=
        fun u z => by
          ext j
          rw [bitEquiv_symm_apply, splitBitsEquiv_symm_apply, appendBits_apply]
          simp [j.isLt]
      simp [hleft]
    rw [hmat, map_smul, h0, Matrix.smul_apply, smul_eq_mul]
  have h_appR_applyState : ∀ {m d : ℕ} (y : Fin d → Bool) (ρ : QubitState m),
      (appendConstRight y).eval.applyState ρ = joinState ρ (basisState y) := by
    intro m d y ρ; apply DensityState.ext; ext a b
    rw [CPTPChannel.applyState_mat, h_appR_mat, joinState_mat, submatrix_apply, kroneckerMap_apply]
  have hten_id_l : ∀ {a₂ b₂ c₂ d : ℕ} (Q₂ : QProg b₂ c₂) (Q₁ : QProg a₂ b₂),
      ((QProg.id d).tensor Q₂).eval.comp ((QProg.id d).tensor Q₁).eval =
        ((QProg.id d).tensor (Q₁.comp Q₂)).eval := by
    intro a₂ b₂ c₂ d Q₂ Q₁
    apply CPTPChannel.ext; ext M u v
    simp only [QProg.eval_tensor, QProg.eval_comp, QProg.eval_id, CPTPChannel.tensor_id_left,
      CPTPChannel.comp_toLinearMap, LinearMap.comp_apply, CPTPChannel.reindex_toLinearMap_apply,
      CPTPChannel.onRight_toLinearMap_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
    rfl
  have hdeph_fix : ((QProg.id (hC + ℓ_q * qL)).tensor (QProg.dephase (ℓ_c * rL))).eval.comp
      ((D.encPrefixProg n U).fixParam p).eval = ((D.encPrefixProg n U).fixParam p).eval := by
    simp only [QProg.fixParam_eq, QProg.eval_comp, ← CPTPChannel.comp_assoc]
    rw [D.eval_encPrefixProg_dephase_rc n U]
  have hcore_eq : ((D.encodeCoreProg n U).fixParam (appendBits p x)).eval =
      (((D.encPrefixProg n U).fixParam p).comp
        ((QProg.id (hC + ℓ_q * qL)).tensor
          (QProg.foldTensor ℓ_c fun i =>
            (prependConstBit (x i) rL).comp
              ((D.labC n s ℓ_q ℓ_c ℓ_out i).comp (QProg.dephase cL))))).eval := by
    have hstep1 : (((QProg.reindex (insertMidEquiv k ℓ_c ℓ_q)).comp
          (((D.encPrefixProg n U).tensor (QProg.id ℓ_c)).comp
            (QProg.assocLR (hC + ℓ_q * qL) (ℓ_c * rL) ℓ_c))).fixParam (appendBits p x)).eval =
        ((QProg.id (hC + ℓ_q * qL)).tensor (appendConstRight (m := ℓ_c * rL) x)).eval.comp
          ((D.encPrefixProg n U).fixParam p).eval := by
      have hsep : ((QProg.reindex (insertMidEquiv k ℓ_c ℓ_q)).fixParam (appendBits p x)).eval =
          (appendConstRight (m := k + ℓ_q) x).eval.comp ((QProg.id (k + ℓ_q)).fixParam p).eval := by
        apply CPTPChannel.ext; ext M a b
        have hprep : ∀ {d : ℕ} (y : Fin d → Bool),
            (QProg.prepareBitsFixed y).eval.toLinearMap
              (Matrix.of fun (_ _ : Fin 0 → Bool) => (1 : ℂ)) = (basisState y).mat := fun y => by
          have h1 : (Matrix.of fun (_ _ : Fin 0 → Bool) => (1 : ℂ)) = (zeroState 0).mat := by
            ext u v
            have hu : u = fun _ => false := Subsingleton.elim _ _
            have hv : v = fun _ => false := Subsingleton.elim _ _
            subst hu; subst hv; simp [zeroState_eq, basisState_mat_apply]
          rw [h1, ← CPTPChannel.applyState_mat, QProg.eval_prepareBitsFixed]
        have hfix_mat : ∀ {d m : ℕ} (y : Fin d → Bool) (N : Matrix (Fin m → Bool) (Fin m → Bool) ℂ)
            (u v : Fin (d + m) → Bool),
            ((QProg.id (d + m)).fixParam y).eval.toLinearMap N u v =
              (basisState y).mat (splitBitsEquiv d m u).1 (splitBitsEquiv d m v).1 *
                N (splitBitsEquiv d m u).2 (splitBitsEquiv d m v).2 := by
          intro d m y N u v
          rw [QProg.fixParam_eq]
          simp only [QProg.eval_comp, QProg.eval_id, QProg.eval_tensor,
            QProg.eval_reindex, CPTPChannel.id_comp, CPTPChannel.comp_toLinearMap,
            LinearMap.comp_apply, CPTPChannel.reindex_toLinearMap_apply, CPTPChannel.tensor_eq,
            CPTPChannel.onRight_toLinearMap_apply, CPTPChannel.onLeft_toLinearMap_apply,
            CPTPChannel.id_toLinearMap, LinearMap.id_apply, Equiv.symm_symm, Matrix.of_apply]
          have hmat : (Matrix.of fun (i i' : Fin 0 → Bool) =>
              N ((bitEquiv (finCongr (Nat.zero_add m).symm)).symm
                  ((splitBitsEquiv 0 m).symm (i, (splitBitsEquiv d m u).2)))
                ((bitEquiv (finCongr (Nat.zero_add m).symm)).symm
                  ((splitBitsEquiv 0 m).symm (i', (splitBitsEquiv d m v).2)))) =
              N (splitBitsEquiv d m u).2 (splitBitsEquiv d m v).2 •
                (Matrix.of fun (_ _ : Fin 0 → Bool) => (1 : ℂ)) := by
            ext i i'
            have hright : ∀ (z : Fin 0 → Bool) (w : Fin m → Bool),
                (bitEquiv (finCongr (Nat.zero_add m).symm)).symm
                  ((splitBitsEquiv 0 m).symm (z, w)) = w := fun z w => by
              ext j; rw [bitEquiv_symm_apply, splitBitsEquiv_symm_apply, appendBits_apply]
              simp
            simp [hright]
          rw [hmat, map_smul, hprep y, Matrix.smul_apply, smul_eq_mul, mul_comm]
        have hL_rew : ((QProg.reindex (insertMidEquiv k ℓ_c ℓ_q)).fixParam (appendBits p x)).eval =
            (QProg.reindex (insertMidEquiv k ℓ_c ℓ_q)).eval.comp
              ((QProg.id ((k + ℓ_c) + ℓ_q)).fixParam (appendBits p x)).eval := by
          simp only [QProg.fixParam_eq, QProg.eval_comp, QProg.eval_id, CPTPChannel.id_comp,
            CPTPChannel.comp_assoc]
        rw [hL_rew, CPTPChannel.comp_toLinearMap, CPTPChannel.comp_toLinearMap,
          LinearMap.comp_apply, LinearMap.comp_apply, QProg.eval_reindex,
          CPTPChannel.reindex_toLinearMap_apply, hfix_mat, h_appR_mat, hfix_mat]
        rcases insertMidEquiv_eval k ℓ_c ℓ_q with ⟨him1, him2, him3⟩
        have hsp : ∀ z : Fin ((k + ℓ_q) + ℓ_c) → Bool,
            let w := (bitEquiv (insertMidEquiv k ℓ_c ℓ_q)).symm z
            (splitBitsEquiv k ℓ_c (splitBitsEquiv (k + ℓ_c) ℓ_q w).1).1 =
              (splitBitsEquiv k ℓ_q (splitBitsEquiv (k + ℓ_q) ℓ_c z).1).1 ∧
            (splitBitsEquiv k ℓ_c (splitBitsEquiv (k + ℓ_c) ℓ_q w).1).2 =
              (splitBitsEquiv (k + ℓ_q) ℓ_c z).2 ∧
            (splitBitsEquiv (k + ℓ_c) ℓ_q w).2 =
              (splitBitsEquiv k ℓ_q (splitBitsEquiv (k + ℓ_q) ℓ_c z).1).2 := by
          intro z; refine ⟨?_, ?_, ?_⟩ <;> ext i
          · simp only [bitEquiv_symm_apply, splitBitsEquiv_fst,
              him1]
          · simp only [bitEquiv_symm_apply, splitBitsEquiv_fst,
              splitBitsEquiv_snd, him2]
          · simp only [bitEquiv_symm_apply, splitBitsEquiv_fst,
              splitBitsEquiv_snd, him3]
        have hb_app : ∀ (u v : Fin (k + ℓ_c) → Bool),
            (basisState (appendBits p x)).mat u v =
              (basisState p).mat (splitBitsEquiv k ℓ_c u).1 (splitBitsEquiv k ℓ_c v).1 *
                (basisState x).mat (splitBitsEquiv k ℓ_c u).2 (splitBitsEquiv k ℓ_c v).2 := by
          intro u v; rw [← joinState_basisState, joinState_mat, submatrix_apply, kroneckerMap_apply]
        rw [hb_app]
        rcases hsp a with ⟨ha1, ha2, ha3⟩
        rcases hsp b with ⟨hb1, hb2, hb3⟩
        rw [ha1, ha2, ha3, hb1, hb2, hb3]; ring
      have hcomm_app : ((D.encPrefixProg n U).tensor (QProg.id ℓ_c)).eval.comp
            (appendConstRight (m := k + ℓ_q) x).eval =
          (appendConstRight (m := (hC + ℓ_q * qL) + ℓ_c * rL) x).eval.comp
            (D.encPrefixProg n U).eval := by
        apply CPTPChannel.ext; ext M a b
        simp only [QProg.eval_tensor, QProg.eval_id, CPTPChannel.tensor_id_right,
          CPTPChannel.comp_toLinearMap, LinearMap.comp_apply,
          CPTPChannel.reindex_toLinearMap_apply, CPTPChannel.onLeft_toLinearMap_apply,
          Equiv.symm_symm, h_appR_mat, splitBitsEquiv_symm_apply, splitBitsEquiv_appendBits]
        have hmat : (Matrix.of fun i i' =>
            M i i' * (basisState x).mat
              (splitBitsEquiv ((hC + ℓ_q * qL) + ℓ_c * rL) ℓ_c a).2
              (splitBitsEquiv ((hC + ℓ_q * qL) + ℓ_c * rL) ℓ_c b).2) =
            (basisState x).mat
              (splitBitsEquiv ((hC + ℓ_q * qL) + ℓ_c * rL) ℓ_c a).2
              (splitBitsEquiv ((hC + ℓ_q * qL) + ℓ_c * rL) ℓ_c b).2 • M := by
          ext i i'; simp [mul_comm]
        rw [hmat, map_smul, Matrix.smul_apply, smul_eq_mul, mul_comm]
      have hassoc_app : (QProg.assocLR (hC + ℓ_q * qL) (ℓ_c * rL) ℓ_c).eval.comp
            (appendConstRight (m := (hC + ℓ_q * qL) + ℓ_c * rL) x).eval =
          ((QProg.id (hC + ℓ_q * qL)).tensor (appendConstRight (m := ℓ_c * rL) x)).eval := by
        apply CPTPChannel.ext; ext M a b
        simp only [QProg.eval_assocLR, QProg.eval_tensor, QProg.eval_id, CPTPChannel.tensor_id_left,
          CPTPChannel.comp_toLinearMap, LinearMap.comp_apply,
          CPTPChannel.reindex_toLinearMap_apply, CPTPChannel.onRight_toLinearMap_apply,
          Equiv.symm_symm, h_appR_mat, Matrix.of_apply]
        have hsp : ∀ z : Fin ((hC + ℓ_q * qL) + (ℓ_c * rL + ℓ_c)) → Bool,
            let u := (bitEquiv (finCongr (Nat.add_assoc (hC + ℓ_q * qL) (ℓ_c * rL) ℓ_c))).symm z
            (splitBitsEquiv ((hC + ℓ_q * qL) + ℓ_c * rL) ℓ_c u).1 =
              (splitBitsEquiv (hC + ℓ_q * qL) (ℓ_c * rL)).symm
                ((splitBitsEquiv (hC + ℓ_q * qL) (ℓ_c * rL + ℓ_c) z).1,
                 (splitBitsEquiv (ℓ_c * rL) ℓ_c
                   (splitBitsEquiv (hC + ℓ_q * qL) (ℓ_c * rL + ℓ_c) z).2).1) ∧
            (splitBitsEquiv ((hC + ℓ_q * qL) + ℓ_c * rL) ℓ_c u).2 =
              (splitBitsEquiv (ℓ_c * rL) ℓ_c
                (splitBitsEquiv (hC + ℓ_q * qL) (ℓ_c * rL + ℓ_c) z).2).2 := by
          intro z; constructor <;> ext i
          · simp only [splitBitsEquiv_symm_apply, splitBitsEquiv_fst,
              splitBitsEquiv_snd, bitEquiv_symm_apply, appendBits_apply]
            by_cases hi : i.val < hC + ℓ_q * qL
            · simp only [hi, ↓reduceDIte]
              exact congrArg z (Fin.ext (by simp))
            · simp only [hi, ↓reduceDIte]
              exact congrArg z (Fin.ext (by simp; omega))
          · simp only [splitBitsEquiv_snd, bitEquiv_symm_apply]
            exact congrArg z (Fin.ext (by simp [Nat.add_assoc]))
        rcases hsp a with ⟨ha1, ha2⟩
        rcases hsp b with ⟨hb1, hb2⟩
        rw [ha1, ha2, hb1, hb2]
      have hfix_id : (D.encPrefixProg n U).eval.comp ((QProg.id (k + ℓ_q)).fixParam p).eval =
          ((D.encPrefixProg n U).fixParam p).eval := by
        simp only [QProg.fixParam_eq, QProg.eval_comp, QProg.eval_id, CPTPChannel.id_comp,
          CPTPChannel.comp_assoc]
      have hfix_split : (((QProg.reindex (insertMidEquiv k ℓ_c ℓ_q)).comp
            (((D.encPrefixProg n U).tensor (QProg.id ℓ_c)).comp
              (QProg.assocLR (hC + ℓ_q * qL) (ℓ_c * rL) ℓ_c))).fixParam (appendBits p x)).eval =
          (QProg.assocLR (hC + ℓ_q * qL) (ℓ_c * rL) ℓ_c).eval.comp
            (((D.encPrefixProg n U).tensor (QProg.id ℓ_c)).eval.comp
              ((QProg.reindex (insertMidEquiv k ℓ_c ℓ_q)).fixParam (appendBits p x)).eval) := by
        simp only [QProg.fixParam_eq, QProg.eval_comp, CPTPChannel.comp_assoc]
      rw [hfix_split, hsep, ← CPTPChannel.comp_assoc ((D.encPrefixProg n U).tensor _).eval,
        hcomm_app, CPTPChannel.comp_assoc,
        ← CPTPChannel.comp_assoc (QProg.assocLR _ _ _).eval, hassoc_app, hfix_id]
    have hlab_basis : ((QProg.dephase (ℓ_c * rL)).comp
          ((appendConstRight (m := ℓ_c * rL) x).comp
            (((QProg.swap (ℓ_c * rL) ℓ_c).comp
              (((QProg.reindex (finCongr (Nat.mul_one ℓ_c).symm)).tensor (QProg.id (ℓ_c * rL))).comp
                (QProg.reindex (interleaveBlocksEquiv ℓ_c 1 rL)))).comp
              (QProg.foldTensor ℓ_c fun i =>
                (D.labC n s ℓ_q ℓ_c ℓ_out i).comp (QProg.dephase cL))))).eval =
        ((QProg.dephase (ℓ_c * rL)).comp
          (QProg.foldTensor ℓ_c fun i =>
            (prependConstBit (x i) rL).comp
              ((D.labC n s ℓ_q ℓ_c ℓ_out i).comp (QProg.dephase cL)))).eval := by
      refine QProg.eval_dephase_comp_eq_of_basisState _ _ fun rVec => ?_
      set rBlk : Fin ℓ_c → Fin rL → Bool := (packBlocksEquiv ℓ_c rL).symm rVec
      have hr : basisState rVec = foldTensorStates ℓ_c (fun i => basisState (rBlk i)) := by
        rw [foldTensorStates_basisState]; simp [rBlk]
      simp only [QProg.eval_comp, CPTPChannel.comp_applyState, h_appR_applyState,
        QProg.eval_swap_joinState, QProg.eval_tensor_joinState, reindex_mul_one_basisState,
        QProg.eval_id, CPTPChannel.id_applyState, hr,
        eval_reindex_interleaveBlocks_foldTensorStates, QProg.eval_foldTensor_foldTensorStates]
      congr 1; funext i
      rw [eval_prependConstBit_applyState]
    rw [encodeCoreProg_eq_encPrefix]
    change ((((QProg.reindex (insertMidEquiv k ℓ_c ℓ_q)).comp
          (((D.encPrefixProg n U).tensor (QProg.id ℓ_c)).comp
            (QProg.assocLR (hC + ℓ_q * qL) (ℓ_c * rL) ℓ_c))).comp
          ((QProg.id (hC + ℓ_q * qL)).tensor
            (((QProg.swap (ℓ_c * rL) ℓ_c).comp
              (((QProg.reindex (finCongr (Nat.mul_one ℓ_c).symm)).tensor (QProg.id (ℓ_c * rL))).comp
                (QProg.reindex (interleaveBlocksEquiv ℓ_c 1 rL)))).comp
              (QProg.foldTensor ℓ_c fun i =>
                (D.labC n s ℓ_q ℓ_c ℓ_out i).comp (QProg.dephase cL))))).fixParam
          (appendBits p x)).eval = _
    have hfix_outer : ((((QProg.reindex (insertMidEquiv k ℓ_c ℓ_q)).comp
          (((D.encPrefixProg n U).tensor (QProg.id ℓ_c)).comp
            (QProg.assocLR (hC + ℓ_q * qL) (ℓ_c * rL) ℓ_c))).comp
          ((QProg.id (hC + ℓ_q * qL)).tensor
            (((QProg.swap (ℓ_c * rL) ℓ_c).comp
              (((QProg.reindex (finCongr (Nat.mul_one ℓ_c).symm)).tensor (QProg.id (ℓ_c * rL))).comp
                (QProg.reindex (interleaveBlocksEquiv ℓ_c 1 rL)))).comp
              (QProg.foldTensor ℓ_c fun i =>
                (D.labC n s ℓ_q ℓ_c ℓ_out i).comp (QProg.dephase cL))))).fixParam
          (appendBits p x)).eval =
        ((QProg.id (hC + ℓ_q * qL)).tensor
          (((QProg.swap (ℓ_c * rL) ℓ_c).comp
            (((QProg.reindex (finCongr (Nat.mul_one ℓ_c).symm)).tensor (QProg.id (ℓ_c * rL))).comp
              (QProg.reindex (interleaveBlocksEquiv ℓ_c 1 rL)))).comp
            (QProg.foldTensor ℓ_c fun i =>
              (D.labC n s ℓ_q ℓ_c ℓ_out i).comp (QProg.dephase cL)))).eval.comp
          ((((QProg.reindex (insertMidEquiv k ℓ_c ℓ_q)).comp
            (((D.encPrefixProg n U).tensor (QProg.id ℓ_c)).comp
              (QProg.assocLR (hC + ℓ_q * qL) (ℓ_c * rL) ℓ_c))).fixParam
                (appendBits p x)).eval) := by
      simp only [QProg.fixParam_eq, QProg.eval_comp, CPTPChannel.comp_assoc]
    rw [hfix_outer, hstep1, ← CPTPChannel.comp_assoc, hten_id_l]
    conv_lhs => rw [← hdeph_fix]
    rw [← CPTPChannel.comp_assoc, hten_id_l, QProg.eval_comp]
    conv_rhs => rw [← hdeph_fix]
    rw [← CPTPChannel.comp_assoc, hten_id_l]
    congr 1
    rw [QProg.eval_tensor, QProg.eval_tensor]
    exact congrArg (fun Φ => (CPTPChannel.reindex _).comp
      (((QProg.id _).eval.tensor Φ).comp (CPTPChannel.reindex _))) hlab_basis
  -- Combine Step 1, Step 2, and `eval_encPrefixProg_dephase_rc`.
  rw [hcore_eq]
  have hLHS : (((D.encodeBothLabelsProg n U).fixParam p).comp selAll).eval =
      ((QProg.id (hC + ℓ_q * qL)).tensor
        ((QProg.dephase (ℓ_c * rL)).comp
          ((QProg.foldTensor ℓ_c (D.bothLabelsProg n s ℓ_q ℓ_c ℓ_out)).comp
            (QProg.foldTensor ℓ_c fun i => selOne (x i))))).eval.comp
        ((D.encPrefixProg n U).fixParam p).eval := by
    change ((((D.encPrefixProg n U).comp
          ((QProg.id (hC + ℓ_q * qL)).tensor
            (QProg.foldTensor ℓ_c (D.bothLabelsProg n s ℓ_q ℓ_c ℓ_out)))).fixParam p).comp
          ((QProg.id (hC + ℓ_q * qL)).tensor (QProg.foldTensor ℓ_c fun i => selOne (x i)))).eval = _
    have hfix_comp : (((D.encPrefixProg n U).comp
          ((QProg.id (hC + ℓ_q * qL)).tensor
            (QProg.foldTensor ℓ_c (D.bothLabelsProg n s ℓ_q ℓ_c ℓ_out)))).fixParam p).eval =
        ((QProg.id (hC + ℓ_q * qL)).tensor
          (QProg.foldTensor ℓ_c (D.bothLabelsProg n s ℓ_q ℓ_c ℓ_out))).eval.comp
          ((D.encPrefixProg n U).fixParam p).eval := by
      simp only [QProg.fixParam_eq, QProg.eval_comp, CPTPChannel.comp_assoc]
    rw [QProg.eval_comp, hfix_comp, ← CPTPChannel.comp_assoc, hten_id_l]
    conv_lhs => rw [← hdeph_fix]
    rw [← CPTPChannel.comp_assoc, hten_id_l]
  have hRHS : (((D.encPrefixProg n U).fixParam p).comp
        ((QProg.id (hC + ℓ_q * qL)).tensor
          (QProg.foldTensor ℓ_c fun i =>
            (prependConstBit (x i) rL).comp
              ((D.labC n s ℓ_q ℓ_c ℓ_out i).comp (QProg.dephase cL))))).eval =
      ((QProg.id (hC + ℓ_q * qL)).tensor
        ((QProg.dephase (ℓ_c * rL)).comp
          (QProg.foldTensor ℓ_c fun i =>
            (prependConstBit (x i) rL).comp
              ((D.labC n s ℓ_q ℓ_c ℓ_out i).comp (QProg.dephase cL))))).eval.comp
        ((D.encPrefixProg n U).fixParam p).eval := by
    rw [QProg.eval_comp]
    conv_lhs => rw [← hdeph_fix]
    rw [← CPTPChannel.comp_assoc, hten_id_l]
  rw [hLHS, hRHS]
  congr 1
  rw [QProg.eval_tensor, QProg.eval_tensor]
  exact congrArg (fun Φ => (CPTPChannel.reindex _).comp
    (((QProg.id _).eval.tensor Φ).comp (CPTPChannel.reindex _))) hlab_eq

end DQRE

/-! ### Finite Product PMFs and Mixture-Tensor Commutation -/

/-- Independent product `PMF` over a finite index type `ι`. -/
noncomputable def prodPMF {ι α : Type*} [Fintype ι] [Fintype α] (p : PMF α) : PMF (ι → α) :=
  ⟨fun f => ∏ i : ι, p (f i), by
    classical
    have hp : ∑ a : α, p a = 1 := (tsum_fintype p).symm.trans p.tsum_coe
    have hsum : (∑ f : ι → α, ∏ i : ι, p (f i)) = 1 := by
      rw [← Fintype.prod_sum]
      exact Finset.prod_eq_one fun _ _ => hp
    rw [← hsum]
    exact hasSum_fintype _⟩

/-- Pointwise value of `prodPMF`. -/
@[simp]
theorem prodPMF_apply {ι α : Type*} [Fintype ι] [Fintype α] (p : PMF α) (f : ι → α) :
    prodPMF p f = ∏ i : ι, p (f i) := by
  rfl

/-- Real-valued probability mass of `prodPMF`. -/
theorem prodPMF_toReal {ι α : Type*} [Fintype ι] [Fintype α] (p : PMF α) (f : ι → α) :
    (prodPMF p f).toReal = ∏ i : ι, (p (f i)).toReal := by
  rw [prodPMF_apply, ENNReal.toReal_prod]

/-- Support characterization of `prodPMF`. -/
theorem mem_support_prodPMF {ι α : Type*} [Fintype ι] [Fintype α] (p : PMF α) (f : ι → α) :
    f ∈ (prodPMF p).support ↔ ∀ i : ι, f i ∈ p.support := by
  simp only [PMF.mem_support_iff, prodPMF_apply, Finset.prod_ne_zero_iff, Finset.mem_univ,
    true_implies]

/-- Independent product `PMF` of two finite `PMF`s `p` and `q`. -/
noncomputable def pairPMF {α β : Type*} [Fintype α] [Fintype β] (p : PMF α) (q : PMF β) :
    PMF (α × β) :=
  ⟨fun x => p x.1 * q x.2, by
    have hp : ∑ a : α, p a = 1 := (tsum_fintype p).symm.trans p.tsum_coe
    have hq : ∑ b : β, q b = 1 := (tsum_fintype q).symm.trans q.tsum_coe
    have hsum : (∑ x : α × β, p x.1 * q x.2) = 1 := by
      rw [Fintype.sum_prod_type]
      have h1 : ∀ a : α, ∑ b : β, p a * q b = p a * ∑ b : β, q b := fun a =>
        (Finset.mul_sum _ _ _).symm
      simp_rw [h1, hq, mul_one]
      exact hp
    rw [← hsum]
    exact hasSum_fintype _⟩

/-- Pointwise value of `pairPMF`. -/
@[simp]
theorem pairPMF_apply {α β : Type*} [Fintype α] [Fintype β] (p : PMF α) (q : PMF β) (x : α × β) :
    pairPMF p q x = p x.1 * q x.2 := by
  rfl

/-- Real-valued probability mass of `pairPMF`. -/
theorem pairPMF_toReal {α β : Type*} [Fintype α] [Fintype β] (p : PMF α) (q : PMF β) (x : α × β) :
    (pairPMF p q x).toReal = (p x.1).toReal * (q x.2).toReal := by
  rw [pairPMF_apply, ENNReal.toReal_mul]

/-- Support characterization of `pairPMF`. -/
theorem mem_support_pairPMF {α β : Type*} [Fintype α] [Fintype β] (p : PMF α) (q : PMF β)
    (x : α × β) :
    x ∈ (pairPMF p q).support ↔ x.1 ∈ p.support ∧ x.2 ∈ q.support := by
  simp only [PMF.mem_support_iff, pairPMF_apply, mul_ne_zero_iff]

/-- Joining two mixed states equals mixing over `pairPMF`. -/
theorem joinState_mixState {α β : Type*} [Fintype α] [Fintype β] {a b : ℕ}
    (p : PMF α) (q : PMF β) (f : α → QubitState a) (g : β → QubitState b) :
    joinState (mixState p f) (mixState q g) =
      mixState (pairPMF p q) (fun x => joinState (f x.1) (g x.2)) := by
  apply DensityState.ext; ext u v
  rw [joinState_mat, submatrix_apply, kroneckerMap_apply, mixState_mat, mixState_mat,
    mixState_mat, Matrix.sum_apply, Matrix.sum_apply, Matrix.sum_apply, Fintype.sum_prod_type,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Matrix.smul_apply, Complex.real_smul, joinState_mat, submatrix_apply,
    kroneckerMap_apply, pairPMF_toReal, Complex.ofReal_mul]
  ring

/-- `foldTensorStates k` of identical mixed basis states equals a `prodPMF` mixture of packed
basis states. -/
theorem foldTensorStates_mixState {α : Type*} [Fintype α] {w : ℕ} (k : ℕ)
    (p : PMF α) (g : α → Fin w → Bool) :
    foldTensorStates k (fun _ => mixState p (fun a => basisState (g a))) =
      mixState (prodPMF (ι := Fin k) p)
        (fun f => basisState (packBlocksEquiv k w (fun i => g (f i)))) := by
  apply DensityState.ext; ext u v
  rw [foldTensorStates_mat]
  conv_rhs => rw [mixState_mat, Matrix.sum_apply]
  have hL : (∏ i : Fin k, (mixState p fun a => basisState (g a)).mat
        (fun j : Fin w => u ⟨i.val * w + j.val, by have := i.isLt; have := j.isLt; nlinarith⟩)
        (fun j : Fin w => v ⟨i.val * w + j.val, by have := i.isLt; have := j.isLt; nlinarith⟩)) =
      ∑ f : Fin k → α,
        ∏ i : Fin k, (((p (f i)).toReal : ℂ) *
          (basisState (g (f i))).mat
            (fun j : Fin w => u ⟨i.val * w + j.val, by have := i.isLt; have := j.isLt; nlinarith⟩)
            (fun j : Fin w =>
              v ⟨i.val * w + j.val, by have := i.isLt; have := j.isLt; nlinarith⟩)) := by
    let A : Fin k → α → ℂ := fun i a =>
      ((p a).toReal : ℂ) *
        (basisState (g a)).mat
          (fun j : Fin w => u ⟨i.val * w + j.val, by have := i.isLt; have := j.isLt; nlinarith⟩)
          (fun j : Fin w => v ⟨i.val * w + j.val, by have := i.isLt; have := j.isLt; nlinarith⟩)
    have hrow : ∀ i : Fin k, (mixState p fun a => basisState (g a)).mat
          (fun j : Fin w => u ⟨i.val * w + j.val, by have := i.isLt; have := j.isLt; nlinarith⟩)
          (fun j : Fin w => v ⟨i.val * w + j.val, by have := i.isLt; have := j.isLt; nlinarith⟩) =
        ∑ a : α, A i a := fun i => by
      rw [mixState_mat, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun a _ => by simp [A, Complex.real_smul]
    simp_rw [hrow]
    exact Fintype.prod_sum A
  rw [hL]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.prod_mul_distrib, Matrix.smul_apply, Complex.real_smul, prodPMF_toReal,
    Complex.ofReal_prod, ← foldTensorStates_basisState, foldTensorStates_mat]

/-- Expectation of a real function under a pushforward `PMF.map`. -/
theorem sum_pmf_map_toReal {α β : Type*} [Fintype α] [Fintype β]
    (μ : PMF α) (K : α → β) (F : β → ℝ) :
    (∑ b : β, ((μ.map K) b).toReal * F b) = ∑ a : α, (μ a).toReal * F (K a) := by
  classical
  have h1 : ∀ b : β, ((μ.map K) b).toReal * F b =
      ∑ a : α, if b = K a then (μ a).toReal * F b else 0 := by
    intro b
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun a _ => by
      split_ifs
      · exact PMF.apply_ne_top μ a
      · exact ENNReal.zero_ne_top)]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (K a)]
  · simp
  · intro b _ hb; simp [hb]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Measuring a `mixState μ (fun ω => basisState (appendBits (K ω).1 (K ω).2))` via
`splitBitsEquiv` yields `μ.map K`. -/
theorem measureMap_splitBits_mixState {α : Type*} [Fintype α] {a b : ℕ}
    (μ : PMF α) (K : α → (Fin a → Bool) × (Fin b → Bool)) :
    measureMap (splitBitsEquiv a b)
        (mixState μ fun ω => basisState (appendBits (K ω).1 (K ω).2)) =
      μ.map K := by
  rw [measureMap_mixState, PMF.map]
  congr 1; funext ω
  ext p
  simp only [measureMap_apply, basisState_mat_apply]
  rw [Finset.sum_eq_single (appendBits (K ω).1 (K ω).2)]
  · simp [splitBitsEquiv_appendBits]
  · intro x _ hx; simp [hx]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Dephasing a scheme's key-generation output produces the exact `genDist` mixture of basis
states `|ek, dk⟩`. -/
theorem eval_gen_dephase_eq_mixState (S : QuantumEncScheme) (n : ℕ) :
    ((S.gen n).comp (QProg.dephase (S.ℓ_ek n + S.ℓ_dk n))).eval.applyState (zeroState 0) =
      mixState (S.genDist n) (fun p => basisState (appendBits p.1 p.2)) := by
  apply DensityState.ext; ext u v
  rw [QProg.eval_comp, CPTPChannel.comp_applyState, CPTPChannel.applyState_mat,
    QProg.eval_dephase_toLinearMap_apply, mixState_mat, Matrix.sum_apply]
  have hgd : ∀ z : Fin (S.ℓ_ek n + S.ℓ_dk n) → Bool,
      ((S.genDist n) (splitBitsEquiv (S.ℓ_ek n) (S.ℓ_dk n) z)).toReal =
        (((S.gen n).eval.applyState (zeroState 0)).mat z z).re := by
    intro z
    rw [QuantumEncScheme.genDist_eq, measureMap_apply]
    rw [Finset.sum_eq_single z]
    · simp only [↓reduceIte]
      exact ENNReal.toReal_ofReal <|
        (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp
          ((S.gen n).eval.applyState (zeroState 0)).posSemidef).2 (Pi.single z 1))).1 |>
            fun hp => by simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using hp
    · intro x _ hx
      have hne : splitBitsEquiv (S.ℓ_ek n) (S.ℓ_dk n) z ≠
          splitBitsEquiv (S.ℓ_ek n) (S.ℓ_dk n) x := fun h =>
        hx ((splitBitsEquiv (S.ℓ_ek n) (S.ℓ_dk n)).injective h).symm
      simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have him : ∀ z : Fin (S.ℓ_ek n + S.ℓ_dk n) → Bool,
      (((S.gen n).eval.applyState (zeroState 0)).mat z z).im = 0 := fun z => by
    have hp := (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp
      ((S.gen n).eval.applyState (zeroState 0)).posSemidef).2 (Pi.single z 1))).2
    simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using hp.symm
  by_cases huv : u = v
  · subst huv
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single (splitBitsEquiv (S.ℓ_ek n) (S.ℓ_dk n) u)]
    · have happ : appendBits (splitBitsEquiv (S.ℓ_ek n) (S.ℓ_dk n) u).1
          (splitBitsEquiv (S.ℓ_ek n) (S.ℓ_dk n) u).2 = u := by
        rw [← splitBitsEquiv_symm_apply]
        exact (splitBitsEquiv (S.ℓ_ek n) (S.ℓ_dk n)).symm_apply_apply u
      simp only [Matrix.smul_apply, Complex.real_smul, happ, basisState_mat_apply, and_self,
        ↓reduceIte, mul_one, hgd]
      exact Complex.ext rfl (him u)
    · intro p _ hp
      have hne : u ≠ appendBits p.1 p.2 := fun h => hp (by rw [h, splitBitsEquiv_appendBits])
      simp [basisState_mat_apply, hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · simp only [huv, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun p _ => ?_
    by_cases hu : u = appendBits p.1 p.2
    · subst hu; simp [basisState_mat_apply, Ne.symm huv]
    · simp [basisState_mat_apply, hu]

end

end Papers.arxiv_2605_27647
