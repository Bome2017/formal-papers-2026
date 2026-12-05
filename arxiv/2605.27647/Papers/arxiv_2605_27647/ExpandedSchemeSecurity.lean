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

public import Papers.arxiv_2605_27647.ExpandedSchemeINDCPA
import Mathlib.Data.Fintype.BigOperators

/-!
# Reusable Uncloneable Security of Construction 1 (Theorem 3.7)

This file completes the security proof of Construction 1 (`expandedScheme`) from Section 3 of
Bartusek and Goldin (`main.tex` Theorem 3.7, `thm:expansion`, L521–606):

* **Step C (Reduction to one-time uncloneable bit `S1`)**: given an adaptive adversary `adv`
  against `expandedScheme` and an optimal key-tuple `keysStar n` obtained by averaging over
  the independent `S_re` key pairs in `allRealWinProb`, constructs a one-time (`q₁ = q₂ = 0`)
  cloning adversary `oneTimeCloneAdv : CloneAdversary S1 t t'` (`C¹, A₁¹, …, A_{t'}¹`) whose
  cloning probability satisfies `allRealWinProb ... adv n ≤ S1.cloneProb oneTimeCloneAdv n`.
* **Theorem 3.7 (`expandedScheme_isReusableUncloneable`, `thm_expansion`)**: combines
  `expandedScheme_isCorrect`, Step A (`abs_cloneProb_sub_hybWinProb_le_negl`), Step B
  (`abs_hybWinProb_sub_allRealWinProb_le_negl`), and Step C via `cor_dqre` to establish
  reusable `t → t'` uncloneable security for `ℓ_m(λ)`-bit messages.

## Main definitions

* `fanoutWrapProg`: fans out a classical `mmW`-bit string across `k` quantum inputs and applies
  `W1 : QProg (mmW + rIn) rOut` to each copy.
* `selectExpandedDkProg`: maps a one-bit-scheme decryption key `dk¹` to the expanded decryption
  key `(dk_{1, dk¹_1}, …, dk_{ℓ, dk¹_ℓ}, dk¹)` using fixed key pairs and `QProg.cswapSelect`.
* `oneTimeCloneAdv`: the one-time cloning adversary `(C¹, A₁¹, …, A_{t'}¹)` against `S1`.

## Main results

* `cloneProb_oneTimeCloneAdv_eq`: exact winning probability of `oneTimeCloneAdv` against `S1`.
* `expandedScheme_isReusableUncloneable`: Construction 1 satisfies reusable `t → t'` security.
* `thm_expansion`: Theorem 3.7 (`thm:expansion`, `main.tex` L521–606).

## References

* J. Bartusek and E. Goldin, *A Note on Boosting Uncloneable Encryption in Microcrypt*,
  arXiv:2605.27647, Section 3 (Theorem 3.7, `thm:expansion`).
-/

namespace Papers.arxiv_2605_27647

open scoped Matrix ComplexOrder BigOperators NNReal ENNReal Kronecker
open Matrix Cslib Cslib.Quantum Cslib.Crypto Cslib.Probability QuantumEncScheme

public section

/-! ### Reusable Fanout-Wrapper, Entangled-Lift, and Key-Selection Gadgets -/

/-- Wire bijection routing `((a, a), (b, c)) ↦ ((a, b), (a, c))`. -/
def splitCopyPairEquiv (a b c : ℕ) :
    Fin ((a + a) + (b + c)) ≃ Fin ((a + b) + (a + c)) :=
  let e1 := finSumFinEquiv.symm.trans (Equiv.sumCongr finSumFinEquiv.symm finSumFinEquiv.symm)
  let e2 : (Fin a ⊕ Fin a) ⊕ (Fin b ⊕ Fin c) ≃ (Fin a ⊕ Fin b) ⊕ (Fin a ⊕ Fin c) :=
    { toFun
        | Sum.inl (Sum.inl x) => Sum.inl (Sum.inl x)
        | Sum.inl (Sum.inr x) => Sum.inr (Sum.inl x)
        | Sum.inr (Sum.inl y) => Sum.inl (Sum.inr y)
        | Sum.inr (Sum.inr z) => Sum.inr (Sum.inr z)
      invFun
        | Sum.inl (Sum.inl x) => Sum.inl (Sum.inl x)
        | Sum.inl (Sum.inr y) => Sum.inr (Sum.inl y)
        | Sum.inr (Sum.inl x) => Sum.inl (Sum.inr x)
        | Sum.inr (Sum.inr z) => Sum.inr (Sum.inr z)
      left_inv := fun z => by rcases z with (x | x) | (y | z) <;> rfl
      right_inv := fun z => by rcases z with (x | y) | (x | z) <;> rfl }
  let e3 := (Equiv.sumCongr finSumFinEquiv finSumFinEquiv).trans finSumFinEquiv
  (e1.trans e2).trans e3

/-- Action of `splitCopyPairEquiv` on product states `((ρ₁ ⊗ ρ₂) ⊗ (σ ⊗ τ))`. -/
theorem eval_reindex_splitCopyPairEquiv {a b c : ℕ}
    (ρ₁ ρ₂ : QubitState a) (σ : QubitState b) (τ : QubitState c) :
    (QProg.reindex (splitCopyPairEquiv a b c)).eval.applyState
        (joinState (joinState ρ₁ ρ₂) (joinState σ τ)) =
      joinState (joinState ρ₁ σ) (joinState ρ₂ τ) := by
  apply DensityState.ext; ext u v
  simp only [QProg.eval_reindex, CPTPChannel.reindex_applyState, reindexState_mat, submatrix_apply,
    joinState_mat, kroneckerMap_apply]
  have hsp : ∀ z : Fin ((a + b) + (a + c)) → Bool,
      let w := (bitEquiv (splitCopyPairEquiv a b c)).symm z
      (splitBitsEquiv a a (splitBitsEquiv (a + a) (b + c) w).1).1 =
        (splitBitsEquiv a b (splitBitsEquiv (a + b) (a + c) z).1).1 ∧
      (splitBitsEquiv a a (splitBitsEquiv (a + a) (b + c) w).1).2 =
        (splitBitsEquiv a c (splitBitsEquiv (a + b) (a + c) z).2).1 ∧
      (splitBitsEquiv b c (splitBitsEquiv (a + a) (b + c) w).2).1 =
        (splitBitsEquiv a b (splitBitsEquiv (a + b) (a + c) z).1).2 ∧
      (splitBitsEquiv b c (splitBitsEquiv (a + a) (b + c) w).2).2 =
        (splitBitsEquiv a c (splitBitsEquiv (a + b) (a + c) z).2).2 := fun z => by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i <;>
      simp only [bitEquiv_symm_apply, splitCopyPairEquiv, splitBitsEquiv_fst, splitBitsEquiv_snd,
        Equiv.trans_apply, Equiv.sumCongr_apply, Equiv.coe_fn_mk,
        Sum.map_inl, Sum.map_inr,
        finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
        finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
  rcases hsp u with ⟨hu1, hu2, hu3, hu4⟩
  rcases hsp v with ⟨hv1, hv2, hv3, hv4⟩
  rw [hu1, hu2, hu3, hu4, hv1, hv2, hv3, hv4]
  ring

/-- Fan out a classical `mmW`-bit string across `k` quantum inputs of width `rIn`, applying `W1`
to each `(mm, ρ_j)` copy (`mmW + k * rIn → k * rOut`). -/
noncomputable def fanoutWrapProg {mmW rIn rOut : ℕ} :
    (k : ℕ) → QProg (mmW + rIn) rOut → QProg (mmW + k * rIn) (k * rOut)
  | 0, _ =>
      ((QProg.discard mmW).tensor (QProg.id (0 * rIn))).comp
        (QProg.reindex (finCongr (by simp)))
  | k + 1, W1 =>
      ((((QProg.copyBits mmW).tensor (QProg.reindex (finCongr (Nat.succ_mul k rIn)))).comp
        (QProg.reindex (splitCopyPairEquiv mmW (k * rIn) rIn))).comp
        ((fanoutWrapProg k W1).tensor W1)).comp
        (QProg.reindex (finCongr (Nat.succ_mul k rOut).symm))

/-- Polynomial cost bound for `fanoutWrapProg k W1`. -/
theorem cost_fanoutWrapProg_le {mmW rIn rOut : ℕ} (k : ℕ) (W1 : QProg (mmW + rIn) rOut) :
    (fanoutWrapProg k W1).cost ≤
      k * W1.cost + 8 * (k + 1) * (mmW + k * rIn + k * rOut + 1) := by
  induction k with
  | zero =>
    simp only [fanoutWrapProg, QProg.cost_comp, QProg.cost_tensor, QProg.cost_discard,
      QProg.cost_id, QProg.cost_reindex, Nat.zero_mul]
    omega
  | succ k ih =>
    simp only [fanoutWrapProg, QProg.cost_comp, QProg.cost_tensor, QProg.cost_copyBits,
      QProg.cost_reindex, Nat.succ_eq_add_one]
    have hmul : (k + 1) * W1.cost = k * W1.cost + W1.cost := Nat.succ_mul k W1.cost
    have hrin : (k + 1) * rIn = k * rIn + rIn := Nat.succ_mul k rIn
    have hrout : (k + 1) * rOut = k * rOut + rOut := Nat.succ_mul k rOut
    have hgrow : 8 * (k + 1) * (mmW + k * rIn + k * rOut + 1) +
        (2 * mmW + (k * rIn + rIn) + (mmW + mmW + (k * rIn + rIn)) + (k * rOut + rOut)) ≤
        8 * (k + 1 + 1) * (mmW + (k + 1) * rIn + (k + 1) * rOut + 1) := by
      rw [hrin, hrout]
      have h1 : 8 * (k + 1) * (mmW + k * rIn + k * rOut + 1) ≤
          8 * (k + 1) * (mmW + (k * rIn + rIn) + (k * rOut + rOut) + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      have h2 : 8 * (k + 1 + 1) * (mmW + (k * rIn + rIn) + (k * rOut + rOut) + 1) =
          8 * (k + 1) * (mmW + (k * rIn + rIn) + (k * rOut + rOut) + 1) +
          8 * (mmW + (k * rIn + rIn) + (k * rOut + rOut) + 1) := by ring
      omega
    omega

/-- Exact action of `fanoutWrapProg k W1` on `joinState (basisState mm) (tensorPowQubits k ρ1)`. -/
theorem eval_fanoutWrapProg_tensorPow {mmW rIn rOut : ℕ} (k : ℕ) (W1 : QProg (mmW + rIn) rOut)
    (mm : Fin mmW → Bool) (ρ1 : QubitState rIn) :
    (fanoutWrapProg k W1).eval.applyState (joinState (basisState mm) (tensorPowQubits k ρ1)) =
      tensorPowQubits k (W1.eval.applyState (joinState (basisState mm) ρ1)) := by
  induction k with
  | zero =>
    have : Subsingleton (Fin (0 * rOut) → Bool) :=
      ⟨fun f g => funext fun i => absurd i.isLt (by simp)⟩
    apply DensityState.ext; ext a b
    have ha : a = fun _ => false := Subsingleton.elim _ _
    have hb : b = fun _ => false := Subsingleton.elim _ _
    subst ha; subst hb
    have htr : ∀ σ : QubitState (0 * rOut), σ.mat (fun _ => false) (fun _ => false) = 1 := by
      intro σ
      have ht := σ.trace_eq_one
      rw [Matrix.trace, Finset.sum_eq_single (fun _ => false)] at ht
      · exact ht
      · intro x _ hx; exact absurd (Subsingleton.elim x _) hx
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [htr, htr]
  | succ k ih =>
    simp only [fanoutWrapProg, QProg.eval_comp, CPTPChannel.comp_applyState,
      QProg.eval_tensor_joinState, QProg.eval_copyBits_basisState, ← joinState_basisState]
    have hre_cancel :
        (QProg.reindex (finCongr (Nat.succ_mul k rIn))).eval.applyState
          (tensorPowQubits (k + 1) ρ1) = joinState (tensorPowQubits k ρ1) ρ1 := by
      rw [tensorPowQubits_succ, QProg.eval_reindex, CPTPChannel.reindex_applyState]
      apply DensityState.ext; ext a b
      simp only [reindexState_mat, submatrix_apply]
      congr 1 <;> funext i <;> simp [bitEquiv_symm_apply]
    rw [hre_cancel, eval_reindex_splitCopyPairEquiv, QProg.eval_tensor_joinState, ih,
      QProg.eval_reindex, CPTPChannel.reindex_applyState, tensorPowQubits_succ]

/-- Wire bijection routing `(rIn, (mmW, st)) ↦ ((mmW, rIn), st)`. -/
def liftJoinEquiv (rIn mmW st : ℕ) :
    Fin (rIn + (mmW + st)) ≃ Fin ((mmW + rIn) + st) :=
  let e1 := finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv.symm)
  let e2 : Fin rIn ⊕ (Fin mmW ⊕ Fin st) ≃ (Fin mmW ⊕ Fin rIn) ⊕ Fin st :=
    { toFun
        | Sum.inl r => Sum.inl (Sum.inr r)
        | Sum.inr (Sum.inl m) => Sum.inl (Sum.inl m)
        | Sum.inr (Sum.inr s) => Sum.inr s
      invFun
        | Sum.inl (Sum.inl m) => Sum.inr (Sum.inl m)
        | Sum.inl (Sum.inr r) => Sum.inl r
        | Sum.inr s => Sum.inr (Sum.inr s)
      left_inv := fun z => by rcases z with r | (m | s) <;> rfl
      right_inv := fun z => by rcases z with (m | r) | s <;> rfl }
  let e3 := (Equiv.sumCongr finSumFinEquiv (Equiv.refl _)).trans finSumFinEquiv
  (e1.trans e2).trans e3

/-- Entangled-reference challenge wrapping identity: given a program `W : QProg (mmW + rIn) rOut`
and a fixed state `ρ_in : QubitState rIn`, routing `(ρ_in, σ_{mm, st}) ↦ ((mm, ρ_in), st)`,
dephasing `mm`, and running `W` on `(mm, ρ_in)` implements
`classicalOracleStep (fun mm => W(mm, ρ_in))` identically on every entangled state `σ`. -/
theorem eval_liftAndWrap_joinState {mmW rIn rOut st : ℕ}
    (W : QProg (mmW + rIn) rOut) (ρ_in : QubitState rIn) (σ : QubitState (mmW + st)) :
    ((QProg.reindex (liftJoinEquiv rIn mmW st)).comp
        ((((QProg.dephase mmW).onLeft rIn).comp W).onLeft st)).eval.applyState
        (joinState ρ_in σ) =
      (classicalOracleStep (stateQ := st)
        (fun mm => W.eval.applyState (joinState (basisState mm) ρ_in))).applyState σ := by
  have honLeft_lm : ∀ {a b m : ℕ} (P : QProg a b)
      (M : Matrix (Fin (a + m) → Bool) (Fin (a + m) → Bool) ℂ) (p q : Fin (b + m) → Bool),
      (P.onLeft m).eval.toLinearMap M p q =
        P.eval.toLinearMap (Matrix.of fun i i' =>
          M (appendBits i (splitBitsEquiv b m p).2) (appendBits i' (splitBitsEquiv b m q).2))
          (splitBitsEquiv b m p).1 (splitBitsEquiv b m q).1 := fun P M p q => by
    simp only [QProg.eval_onLeft, CPTPChannel.comp_toLinearMap, LinearMap.comp_apply,
      CPTPChannel.reindex_toLinearMap_apply, CPTPChannel.onLeft_toLinearMap_apply,
      Equiv.symm_symm, splitBitsEquiv_symm_apply]
  have hstep1 :
      (((QProg.reindex (liftJoinEquiv rIn mmW st)).comp
          (((QProg.dephase mmW).onLeft rIn).onLeft st)).eval.applyState (joinState ρ_in σ)).mat =
        ∑ x : Fin mmW → Bool,
          (Matrix.kroneckerMap (· * ·) (joinState (basisState x) ρ_in).mat
            (Matrix.of fun s₁ s₂ : Fin st → Bool =>
              σ.mat (appendBits x s₁) (appendBits x s₂))).submatrix
            (splitBitsEquiv (mmW + rIn) st) (splitBitsEquiv (mmW + rIn) st) := by
    ext p q
    simp only [QProg.eval_comp, CPTPChannel.comp_applyState, CPTPChannel.applyState_mat,
      honLeft_lm, QProg.eval_dephase, CPTPChannel.measureAndApply_toLinearMap_apply,
      CPTPChannel.id_toLinearMap, LinearMap.id_apply, classicalDensityBranch_apply, id_eq,
      QProg.eval_reindex, CPTPChannel.reindex_toLinearMap_apply, joinState_mat, submatrix_apply,
      kroneckerMap_apply, Matrix.of_apply, Matrix.sum_apply, basisState_mat_apply]
    have hsp : ∀ (x : Fin mmW → Bool) (r : Fin rIn → Bool) (s : Fin st → Bool),
        let w := (bitEquiv (liftJoinEquiv rIn mmW st)).symm (appendBits (appendBits x r) s)
        (splitBitsEquiv rIn (mmW + st) w).1 = r ∧
        (splitBitsEquiv rIn (mmW + st) w).2 = appendBits x s := fun x r s => by
      refine ⟨funext fun i => ?_, funext fun j => ?_⟩
      · simp only [bitEquiv_symm_apply, liftJoinEquiv, splitBitsEquiv_fst, Equiv.trans_apply,
          Equiv.sumCongr_apply,
          Equiv.coe_fn_mk, Sum.map_inl, Equiv.refl_apply,
          finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_apply_left,
          finSumFinEquiv_apply_right, appendBits_fst, appendBits_snd]
      · revert j
        refine Fin.addCases (fun a => ?_) (fun b => ?_)
        · simp only [bitEquiv_symm_apply, liftJoinEquiv, splitBitsEquiv_snd, Equiv.trans_apply,
            Equiv.sumCongr_apply,
            Equiv.coe_fn_mk, Sum.map_inl, Sum.map_inr,
            finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
            finSumFinEquiv_apply_left, appendBits_fst]
        · simp only [bitEquiv_symm_apply, liftJoinEquiv, splitBitsEquiv_snd, Equiv.trans_apply,
            Equiv.sumCongr_apply,
            Equiv.coe_fn_mk, Sum.map_inr, Equiv.refl_apply,
            finSumFinEquiv_symm_apply_natAdd, finSumFinEquiv_apply_right, appendBits_snd]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs with h
    · rcases h with ⟨h1, h2⟩
      have hp := hsp x (splitBitsEquiv mmW rIn (splitBitsEquiv (mmW + rIn) st p).1).2
        (splitBitsEquiv (mmW + rIn) st p).2
      have hq := hsp x (splitBitsEquiv mmW rIn (splitBitsEquiv (mmW + rIn) st q).1).2
        (splitBitsEquiv (mmW + rIn) st q).2
      rw [h1, h2, hp.1, hp.2, hq.1, hq.2]
      simp
    · simp
  apply DensityState.ext; ext p q
  have hsplit_comp :
      ((QProg.reindex (liftJoinEquiv rIn mmW st)).comp
          ((((QProg.dephase mmW).onLeft rIn).comp W).onLeft st)).eval.applyState
          (joinState ρ_in σ) =
        (W.onLeft st).eval.applyState
          (((QProg.reindex (liftJoinEquiv rIn mmW st)).comp
            (((QProg.dephase mmW).onLeft rIn).onLeft st)).eval.applyState (joinState ρ_in σ)) := by
    have honLeft_comp : ∀ {a b c : ℕ} (A : QProg a b) (B : QProg b c),
        ((A.comp B).onLeft st).eval = (B.onLeft st).eval.comp (A.onLeft st).eval := by
      intro a b c A B
      apply CPTPChannel.ext; ext M x y
      simp only [CPTPChannel.comp_toLinearMap, LinearMap.comp_apply, honLeft_lm, QProg.eval_comp]
      have hmat :
          (Matrix.of fun i i' =>
            A.eval.toLinearMap
              (Matrix.of fun j j' =>
                M (appendBits j (splitBitsEquiv b st (appendBits i (splitBitsEquiv c st x).2)).2)
                  (appendBits j' (splitBitsEquiv b st (appendBits i' (splitBitsEquiv c st y).2)).2))
              (splitBitsEquiv b st (appendBits i (splitBitsEquiv c st x).2)).1
              (splitBitsEquiv b st (appendBits i' (splitBitsEquiv c st y).2)).1) =
          A.eval.toLinearMap
            (Matrix.of fun i i' =>
              M (appendBits i (splitBitsEquiv c st x).2)
                (appendBits i' (splitBitsEquiv c st y).2)) := by
        ext i i'
        simp only [Matrix.of_apply, splitBitsEquiv_appendBits]
      rw [hmat]
    rw [QProg.eval_comp, honLeft_comp, QProg.eval_comp, CPTPChannel.comp_applyState,
      CPTPChannel.comp_applyState, CPTPChannel.comp_applyState]
  rw [hsplit_comp, CPTPChannel.applyState_mat, hstep1, map_sum, Matrix.sum_apply,
    CPTPChannel.applyState_mat, classicalOracleStep_toLinearMap_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hkron : ∀ (A : Matrix (Fin (mmW + rIn) → Bool) (Fin (mmW + rIn) → Bool) ℂ)
      (B : Matrix (Fin st → Bool) (Fin st → Bool) ℂ),
      (W.onLeft st).eval.toLinearMap
        ((Matrix.kroneckerMap (· * ·) A B).submatrix
          (splitBitsEquiv (mmW + rIn) st) (splitBitsEquiv (mmW + rIn) st)) p q =
      (W.eval.toLinearMap A) (splitBitsEquiv rOut st p).1 (splitBitsEquiv rOut st q).1 *
        B (splitBitsEquiv rOut st p).2 (splitBitsEquiv rOut st q).2 := fun A B => by
    rw [honLeft_lm]
    simp only [submatrix_apply, splitBitsEquiv_appendBits, kroneckerMap_apply]
    have hsm : (Matrix.of fun i i' => A i i' * B (splitBitsEquiv rOut st p).2
        (splitBitsEquiv rOut st q).2) =
        B (splitBitsEquiv rOut st p).2 (splitBitsEquiv rOut st q).2 • A := by
      ext i i'; simp [mul_comm]
    rw [hsm, map_smul, Matrix.smul_apply, smul_eq_mul, mul_comm]
  rw [hkron]
  simp only [Matrix.of_apply, CPTPChannel.applyState_mat]

/-- Classical key-selection program (`ℓ → ℓ * dkW + ℓ`): given `dk¹ : Fin ℓ → Bool` and fixed
key pairs `dkPairs`, outputs `((dk_{0, dk¹_0}, …, dk_{ℓ - 1, dk¹_{ℓ - 1}}), dk¹)`. -/
noncomputable def selectExpandedDkProg (ℓ dkW : ℕ)
    (dkPairs : Fin ℓ → (Fin dkW → Bool) × (Fin dkW → Bool)) : QProg ℓ (ℓ * dkW + ℓ) :=
  let selSlot (i : Fin ℓ) : QProg 1 dkW :=
    ((QProg.reindex (finCongr (Nat.add_zero 1).symm)).comp
      ((QProg.id 1).tensor (QProg.prepareBitsFixed (appendBits (dkPairs i).1 (dkPairs i).2)))).comp
      (QProg.cswapSelect dkW)
  let selAll : QProg ℓ (ℓ * dkW) :=
    (QProg.reindex (finCongr (Nat.mul_one ℓ).symm)).comp (QProg.foldTensor ℓ selSlot)
  (QProg.copyBits ℓ).comp (selAll.onLeft ℓ)

/-- Polynomial cost bound for `selectExpandedDkProg`. -/
theorem cost_selectExpandedDkProg_le (ℓ dkW : ℕ)
    (dkPairs : Fin ℓ → (Fin dkW → Bool) × (Fin dkW → Bool)) :
    (selectExpandedDkProg ℓ dkW dkPairs).cost ≤ 20 * (ℓ + 1) * (ℓ + 1) * (dkW + 1) := by
  dsimp only [selectExpandedDkProg]
  simp only [QProg.cost_comp, QProg.cost_copyBits, QProg.cost_onLeft, QProg.cost_reindex]
  let selSlot (i : Fin ℓ) : QProg 1 dkW :=
    ((QProg.reindex (finCongr (Nat.add_zero 1).symm)).comp
      ((QProg.id 1).tensor (QProg.prepareBitsFixed (appendBits (dkPairs i).1 (dkPairs i).2)))).comp
      (QProg.cswapSelect dkW)
  have hslot : ∀ i : Fin ℓ, (selSlot i).cost ≤ 16 * (dkW + 1) := fun i => by
    dsimp only [selSlot]
    simp only [QProg.cost_comp, QProg.cost_reindex, QProg.cost_tensor, QProg.cost_id,
      QProg.cost_prepareBitsFixed, QProg.cost_cswapSelect]
    omega
  have hfold := QProg.cost_foldTensor ℓ selSlot
  have hsum : (∑ i : Fin ℓ, (selSlot i).cost) ≤ ℓ * (16 * (dkW + 1)) := by
    calc ∑ i : Fin ℓ, (selSlot i).cost
        ≤ ∑ _i : Fin ℓ, (16 * (dkW + 1)) := Finset.sum_le_sum fun i _ => hslot i
      _ = ℓ * (16 * (dkW + 1)) := by simp
  let Q := (ℓ + 1) * (ℓ + 1) * (dkW + 1)
  have hℓ_le : ℓ ≤ (ℓ + 1) * (ℓ + 1) :=
    le_trans (Nat.le_succ ℓ) (Nat.le_mul_of_pos_right _ (Nat.succ_pos ℓ))
  have hℓℓ_le : ℓ * ℓ ≤ (ℓ + 1) * (ℓ + 1) :=
    Nat.mul_le_mul (Nat.le_succ ℓ) (Nat.le_succ ℓ)
  have hℓQ : ℓ * (dkW + 1) ≤ Q := Nat.mul_le_mul_right (dkW + 1) hℓ_le
  have hℓℓQ : ℓ * ℓ * (dkW + 1) ≤ Q := Nat.mul_le_mul_right (dkW + 1) hℓℓ_le
  have h1 : ℓ * (ℓ * 1 + ℓ * dkW) ≤ Q :=
    calc ℓ * (ℓ * 1 + ℓ * dkW)
        = ℓ * ℓ * (dkW + 1) := by ring
      _ ≤ Q := hℓℓQ
  have h2 : ℓ * (16 * (dkW + 1)) ≤ 16 * Q :=
    calc ℓ * (16 * (dkW + 1))
        = 16 * (ℓ * (dkW + 1)) := by ring
      _ ≤ 16 * Q := Nat.mul_le_mul_left 16 hℓQ
  have h3 : ℓ ≤ Q := le_trans (Nat.le_mul_of_pos_right ℓ (Nat.succ_pos dkW)) hℓQ
  have h20 : 20 * (ℓ + 1) * (ℓ + 1) * (dkW + 1) = 20 * Q := by dsimp only [Q]; ring
  change 2 * ℓ + (ℓ + (QProg.foldTensor ℓ selSlot).cost) ≤ 20 * (ℓ + 1) * (ℓ + 1) * (dkW + 1)
  rw [h20]
  omega

/-- Exact action of `selectExpandedDkProg` on computational basis states `basisState dk1`. -/
theorem eval_selectExpandedDkProg_basisState (ℓ dkW : ℕ)
    (dkPairs : Fin ℓ → (Fin dkW → Bool) × (Fin dkW → Bool)) (dk1 : Fin ℓ → Bool) :
    (selectExpandedDkProg ℓ dkW dkPairs).eval.applyState (basisState dk1) =
      basisState (appendBits
        (packBlocksEquiv ℓ dkW fun i => if dk1 i then (dkPairs i).2 else (dkPairs i).1) dk1) := by
  dsimp only [selectExpandedDkProg]
  rw [QProg.eval_comp, CPTPChannel.comp_applyState, QProg.eval_copyBits_basisState,
    ← joinState_basisState, QProg.eval_onLeft_joinState, QProg.eval_comp,
    CPTPChannel.comp_applyState, reindex_mul_one_basisState, QProg.eval_foldTensor_foldTensorStates]
  have hslot : ∀ i : Fin ℓ,
      (((QProg.reindex (finCongr (Nat.add_zero 1).symm)).comp
        ((QProg.id 1).tensor
          (QProg.prepareBitsFixed (appendBits (dkPairs i).1 (dkPairs i).2)))).comp
        (QProg.cswapSelect dkW)).eval.applyState (basisState (fun _ : Fin 1 => dk1 i)) =
      basisState (if dk1 i then (dkPairs i).2 else (dkPairs i).1) := fun i => by
    have hzero : (QProg.reindex (finCongr (Nat.add_zero 1).symm)).eval.applyState
          (basisState (fun _ : Fin 1 => dk1 i)) =
        joinState (basisState (fun _ : Fin 1 => dk1 i)) (zeroState 0) := by
      apply DensityState.ext; ext a b
      simp only [QProg.eval_reindex, CPTPChannel.reindex_applyState, reindexState_mat,
        submatrix_apply, joinState_mat, kroneckerMap_apply, zeroState_eq, basisState_mat_apply]
      have h1 : ∀ z : Fin (1 + 0) → Bool,
          (bitEquiv (finCongr (Nat.add_zero 1).symm)).symm z =
            (splitBitsEquiv 1 0 z).1 := fun z => by
        ext j; simp only [bitEquiv_symm_apply, splitBitsEquiv_fst]
        exact congrArg z (Fin.ext (by simp))
      have h2 : ∀ z : Fin (1 + 0) → Bool, (splitBitsEquiv 1 0 z).2 = fun _ => false := fun _ =>
        Subsingleton.elim _ _
      rw [h1 a, h1 b, h2 a, h2 b]; simp
    rw [QProg.eval_comp, CPTPChannel.comp_applyState, QProg.eval_comp, CPTPChannel.comp_applyState,
      hzero, QProg.eval_tensor_joinState, QProg.eval_id, CPTPChannel.id_applyState,
      QProg.eval_prepareBitsFixed, ← joinState_basisState, QProg.eval_cswapSelect_joinState]
    cases dk1 i <;> rfl
  simp_rw [hslot]
  rw [foldTensorStates_basisState, joinState_basisState]

/-! ### Step C: One-Time Cloning Adversary `oneTimeCloneAdv` (`C¹, A₁¹, …, A_{t'}¹`) -/

/-- Auxiliary polynomial cost bound for `D.encodeBothLabelsProg n (U n)` used by `oneTimeCloneAdv`.
-/
private theorem polyCost_encodeBothLabelsProg
    (S1 : QuantumEncScheme) (D : DQRE) (ℓ_m : ℕ → ℕ) (hℓm : PolynomiallyBounded ℓ_m)
    (k : ℕ → ℕ) (hk : PolynomiallyBounded k)
    (U : ∀ n, QProg (k n + (S1.ℓ_ct n + S1.ℓ_dk n)) (ℓ_m n))
    (hU : PolynomiallyBounded fun n => (U n).cost) :
    PolynomiallyBounded fun n => (D.encodeBothLabelsProg n (U n)).cost := by
  have hS : PolynomiallyBounded fun n => (U n).fixParamCost := by
    have hbd := ((S1.polyCt.add S1.polyDk).add ((PolynomiallyBounded.const 5).mul hk)).add hU
    refine hbd.mono_of_le fun n => ?_
    rw [QProg.fixParamCost_eq]
  have hec := D.polyEncCost _ _ _ _ hS S1.polyCt S1.polyDk hℓm
  have hr := D.polyR _ _ _ _ hS S1.polyCt S1.polyDk hℓm
  have hhc := D.polyHatC _ _ _ _ hS S1.polyCt S1.polyDk hℓm
  have hres := D.polyResQ _ _ _ _ hS S1.polyCt S1.polyDk hℓm
  have hql := D.polyQLabQ _ _ _ _ hS S1.polyCt S1.polyDk hℓm
  have hlq := D.polyLabQCost _ _ _ _ hS S1.polyCt S1.polyDk hℓm
  have hc := D.polyCLab _ _ _ _ hS S1.polyCt S1.polyDk hℓm
  have hlc := D.polyLabCCost _ _ _ _ hS S1.polyCt S1.polyDk hℓm
  have hpre : PolynomiallyBounded fun n => (D.encPrefixProg n (U n)).cost := by
    have hq1 := S1.polyCt.add (PolynomiallyBounded.const 1)
    have hc1 := S1.polyDk.add (PolynomiallyBounded.const 1)
    have hcoeff := ((((hq1.mul hq1).add (hc1.mul hc1)).add
      ((PolynomiallyBounded.const 2).mul S1.polyCt)).add
      ((PolynomiallyBounded.const 2).mul S1.polyDk)).add (PolynomiallyBounded.const 7)
    have hbd := ((((hec.add (hcoeff.mul hr)).add
      (((hhc.add ((S1.polyCt.mul hr).add (S1.polyDk.mul hr))).add
        (S1.polyCt.mul hres)).add S1.polyCt)).add
      (((S1.polyCt.mul (PolynomiallyBounded.const 1)).add (S1.polyCt.mul hr)).add
        (S1.polyCt.mul hres))).add (S1.polyCt.mul hlq)).add
      (S1.polyCt.mul ((S1.polyCt.mul (((PolynomiallyBounded.const 1).add hr).add hres)).add
        (S1.polyCt.mul hql)))
    exact hbd.mono_of_le fun n => DQRE.cost_encPrefixProg_le D n (U n)
  have hbd := (hpre.add (S1.polyDk.mul ((((PolynomiallyBounded.const 4).mul hr).add
    (PolynomiallyBounded.const 10)).add ((PolynomiallyBounded.const 2).mul (hlc.add hc))))).add
    (S1.polyDk.mul ((S1.polyDk.mul hr).add (S1.polyDk.mul (hc.add hc))))
  exact hbd.mono_of_le fun n => DQRE.cost_encodeBothLabelsProg_le D n (U n)

/-- Uniform polynomial cost bound for `hybWrapProg` at `k = S1.ℓ_dk n`. -/
private theorem polyCost_hybWrapProg_full
    (S1 : QuantumEncScheme) (h1_m : S1.ℓ_m = fun _ => 1)
    (D : DQRE) (S_re : QuantumEncScheme) (h1_re : ∀ n, 1 ≤ S_re.ℓ_m n)
    (ℓ_m : ℕ → ℕ) (hℓm : PolynomiallyBounded ℓ_m)
    (ekPairs : ∀ n, Fin (S1.ℓ_dk n) →
      (Fin ((expLabScheme S1 h1_m D S_re h1_re ℓ_m hℓm).ℓ_ek n) → Bool) ×
      (Fin ((expLabScheme S1 h1_m D S_re h1_re ℓ_m hℓm).ℓ_ek n) → Bool)) :
    PolynomiallyBounded fun n =>
      (hybWrapProg (expLabScheme S1 h1_m D S_re h1_re ℓ_m hℓm) n (S1.ℓ_dk n)
        (expPrefixW S1 h1_m D ℓ_m n) (ekPairs n) (fun _ => false) (S1.ℓ_dk n)).cost := by
  let S_lab := expLabScheme S1 h1_m D S_re h1_re ℓ_m hℓm
  have hM : PolynomiallyBounded fun n =>
      S_lab.ℓ_ek n + S_lab.ℓ_m n + S_lab.ℓ_ct n + (S_lab.enc n).cost + 1 :=
    (((S_lab.polyEk.add S_lab.polyM).add S_lab.polyCt).add S_lab.polyEnc).add
      (PolynomiallyBounded.const 1)
  have hd1 := S1.polyDk.add (PolynomiallyBounded.const 1)
  have hbd := (((PolynomiallyBounded.const 20).mul hd1).mul hd1).mul hM
  refine hbd.mono_of_le fun n => ?_
  rw [cost_hybWrapProg]
  set d := S1.ℓ_dk n
  set M := S_lab.ℓ_ek n + S_lab.ℓ_m n + S_lab.ℓ_ct n + (S_lab.enc n).cost + 1
  have hfold := QProg.cost_foldTensor d (fun i : Fin d =>
    slotWrapOne S_lab n false (decide (i.val < d)) (ekPairs n i).1 (ekPairs n i).2)
  have hsum : (∑ i : Fin d,
      (slotWrapOne S_lab n false (decide (i.val < d)) (ekPairs n i).1 (ekPairs n i).2).cost) ≤
      d * (12 * M) := by
    calc ∑ i : Fin d, _
        ≤ ∑ _i : Fin d, (12 * M) := Finset.sum_le_sum fun i _ =>
            le_trans (cost_slotWrapOne_le _ _ _ _ _ _) (by omega)
      _ = d * (12 * M) := by simp
  let Q := (d + 1) * (d + 1) * M
  have hd_le : d ≤ (d + 1) * (d + 1) :=
    le_trans (Nat.le_succ d) (Nat.le_mul_of_pos_right _ (Nat.succ_pos d))
  have hdd_le : d * d ≤ (d + 1) * (d + 1) := Nat.mul_le_mul (Nat.le_succ d) (Nat.le_succ d)
  have hdQ : d * M ≤ Q := Nat.mul_le_mul_right M hd_le
  have hddQ : d * d * M ≤ Q := Nat.mul_le_mul_right M hdd_le
  have h1 : d * (12 * M) ≤ 12 * Q :=
    calc d * (12 * M) = 12 * (d * M) := by ring
      _ ≤ 12 * Q := Nat.mul_le_mul_left 12 hdQ
  have h2 : d * (d * (S_lab.ℓ_m n + S_lab.ℓ_m n) + d * (S_lab.ℓ_ct n + S_lab.ℓ_ct n)) ≤ 4 * Q :=
    calc d * (d * (S_lab.ℓ_m n + S_lab.ℓ_m n) + d * (S_lab.ℓ_ct n + S_lab.ℓ_ct n))
        ≤ d * (d * (2 * M) + d * (2 * M)) := by
            refine Nat.mul_le_mul_left d (Nat.add_le_add ?_ ?_)
            · exact Nat.mul_le_mul_left d (by omega)
            · exact Nat.mul_le_mul_left d (by omega)
      _ = 4 * (d * d * M) := by ring
      _ ≤ 4 * Q := Nat.mul_le_mul_left 4 hddQ
  have h20 : 20 * (d + 1) * (d + 1) * M = 20 * Q := by dsimp only [Q]; ring
  change (QProg.foldTensor d fun i : Fin d =>
      slotWrapOne S_lab n false (decide (i.val < d)) (ekPairs n i).1 (ekPairs n i).2).cost ≤
    20 * (d + 1) * (d + 1) * M
  rw [h20]
  omega

/-- Width equality between `D.encodeBothLabelsProg n (constMsgTemplate ...)` output and
`hybWrapProg` input. -/
private theorem encBothOutW_eq
    (S1 : QuantumEncScheme) (h1_m : S1.ℓ_m = fun _ => 1)
    (D : DQRE) (S_re : QuantumEncScheme) (h1_re : ∀ n, 1 ≤ S_re.ℓ_m n)
    (ℓ_m : ℕ → ℕ) (hℓm : PolynomiallyBounded ℓ_m) (n : ℕ) :
    D.hatCLen n (constMsgTemplate S1 h1_m ℓ_m n).fixParamCost (S1.ℓ_ct n) (S1.ℓ_dk n) (ℓ_m n) +
      S1.ℓ_ct n * D.qLabQ n (constMsgTemplate S1 h1_m ℓ_m n).fixParamCost
        (S1.ℓ_ct n) (S1.ℓ_dk n) (ℓ_m n) +
      S1.ℓ_dk n * (D.cLabLen n (constMsgTemplate S1 h1_m ℓ_m n).fixParamCost
          (S1.ℓ_ct n) (S1.ℓ_dk n) (ℓ_m n) +
        D.cLabLen n (constMsgTemplate S1 h1_m ℓ_m n).fixParamCost
          (S1.ℓ_ct n) (S1.ℓ_dk n) (ℓ_m n)) =
    expPrefixW S1 h1_m D ℓ_m n +
      S1.ℓ_dk n * ((expLabScheme S1 h1_m D S_re h1_re ℓ_m hℓm).ℓ_m n +
        (expLabScheme S1 h1_m D S_re h1_re ℓ_m hℓm).ℓ_m n) := rfl

/-- Width equality between `D.encodeBothLabelsProg n (decSelectTemplate ...)` output and
`hybWrapProg` input. -/
private theorem chalBothOutW_eq
    (S1 : QuantumEncScheme) (h1_m : S1.ℓ_m = fun _ => 1)
    (D : DQRE) (S_re : QuantumEncScheme) (h1_re : ∀ n, 1 ≤ S_re.ℓ_m n)
    (ℓ_m : ℕ → ℕ) (hℓm : PolynomiallyBounded ℓ_m) (n : ℕ) :
    D.hatCLen n (decSelectTemplate S1 h1_m ℓ_m n).fixParamCost (S1.ℓ_ct n) (S1.ℓ_dk n) (ℓ_m n) +
      S1.ℓ_ct n * D.qLabQ n (decSelectTemplate S1 h1_m ℓ_m n).fixParamCost
        (S1.ℓ_ct n) (S1.ℓ_dk n) (ℓ_m n) +
      S1.ℓ_dk n * (D.cLabLen n (decSelectTemplate S1 h1_m ℓ_m n).fixParamCost
          (S1.ℓ_ct n) (S1.ℓ_dk n) (ℓ_m n) +
        D.cLabLen n (decSelectTemplate S1 h1_m ℓ_m n).fixParamCost
          (S1.ℓ_ct n) (S1.ℓ_dk n) (ℓ_m n)) =
    expPrefixW S1 h1_m D ℓ_m n +
      S1.ℓ_dk n * ((expLabScheme S1 h1_m D S_re h1_re ℓ_m hℓm).ℓ_m n +
        (expLabScheme S1 h1_m D S_re h1_re ℓ_m hℓm).ℓ_m n) := by
  change _ = (D.hatCLen n (constMsgTemplate S1 h1_m ℓ_m n).fixParamCost
        (S1.ℓ_ct n) (S1.ℓ_dk n) (ℓ_m n) +
      S1.ℓ_ct n * D.qLabQ n (constMsgTemplate S1 h1_m ℓ_m n).fixParamCost
        (S1.ℓ_ct n) (S1.ℓ_dk n) (ℓ_m n)) +
      S1.ℓ_dk n * (D.cLabLen n (constMsgTemplate S1 h1_m ℓ_m n).fixParamCost
          (S1.ℓ_ct n) (S1.ℓ_dk n) (ℓ_m n) +
        D.cLabLen n (constMsgTemplate S1 h1_m ℓ_m n).fixParamCost
          (S1.ℓ_ct n) (S1.ℓ_dk n) (ℓ_m n))
  rw [fixParamCost_constMsg_eq_decSelect S1 h1_m ℓ_m n]

/-- Width equality between `hybWrapProg` output and `(expandedScheme ...).ℓ_ct n`. -/
private theorem hybWrapOutW_eq
    (S1 : QuantumEncScheme) (h1_m : S1.ℓ_m = fun _ => 1)
    (D : DQRE) (S_re : QuantumEncScheme) (h1_re : ∀ n, 1 ≤ S_re.ℓ_m n)
    (ℓ_m : ℕ → ℕ) (hℓm : PolynomiallyBounded ℓ_m) (n : ℕ) :
    expPrefixW S1 h1_m D ℓ_m n +
      S1.ℓ_dk n * ((expLabScheme S1 h1_m D S_re h1_re ℓ_m hℓm).ℓ_ct n +
        (expLabScheme S1 h1_m D S_re h1_re ℓ_m hℓm).ℓ_ct n) =
    (expandedScheme S1 h1_m D S_re h1_re ℓ_m hℓm).ℓ_ct n := rfl

/-- Message-length equality for `expandedScheme`. -/
private theorem expM_eq
    (S1 : QuantumEncScheme) (h1_m : S1.ℓ_m = fun _ => 1)
    (D : DQRE) (S_re : QuantumEncScheme) (h1_re : ∀ n, 1 ≤ S_re.ℓ_m n)
    (ℓ_m : ℕ → ℕ) (hℓm : PolynomiallyBounded ℓ_m) (n : ℕ) :
    (expandedScheme S1 h1_m D S_re h1_re ℓ_m hℓm).ℓ_m n = ℓ_m n := rfl

/-- Decryption-key-length equality for `expandedScheme`. -/
private theorem expDk_eq
    (S1 : QuantumEncScheme) (h1_m : S1.ℓ_m = fun _ => 1)
    (D : DQRE) (S_re : QuantumEncScheme) (h1_re : ∀ n, 1 ≤ S_re.ℓ_m n)
    (ℓ_m : ℕ → ℕ) (hℓm : PolynomiallyBounded ℓ_m) (n : ℕ) :
    S1.ℓ_dk n * S_re.ℓ_dk n + S1.ℓ_dk n =
      (expandedScheme S1 h1_m D S_re h1_re ℓ_m hℓm).ℓ_dk n := rfl

/-- Challenge-pair + state width equality for `expandedScheme`. -/
private theorem expMMState_eq
    (S1 : QuantumEncScheme) (h1_m : S1.ℓ_m = fun _ => 1)
    (D : DQRE) (S_re : QuantumEncScheme) (h1_re : ∀ n, 1 ≤ S_re.ℓ_m n)
    (ℓ_m : ℕ → ℕ) (hℓm : PolynomiallyBounded ℓ_m) (n st : ℕ) :
    ((expandedScheme S1 h1_m D S_re h1_re ℓ_m hℓm).ℓ_m n +
        (expandedScheme S1 h1_m D S_re h1_re ℓ_m hℓm).ℓ_m n) + st =
      (ℓ_m n + ℓ_m n) + st := rfl

/-- Encryption-oracle simulator program with exact `(expandedScheme ...).ℓ_m / ℓ_ct` widths. -/
private noncomputable def encSimProg
    (S1 : QuantumEncScheme) (h1_m : S1.ℓ_m = fun _ => 1)
    (D : DQRE) (S_re : QuantumEncScheme) (h1_re : ∀ n, 1 ≤ S_re.ℓ_m n)
    (ℓ_m : ℕ → ℕ) (hℓm : PolynomiallyBounded ℓ_m)
    (ekPairs : ∀ n, Fin (S1.ℓ_dk n) →
      (Fin ((expLabScheme S1 h1_m D S_re h1_re ℓ_m hℓm).ℓ_ek n) → Bool) ×
      (Fin ((expLabScheme S1 h1_m D S_re h1_re ℓ_m hℓm).ℓ_ek n) → Bool))
    (n : ℕ) :
    QProg ((expandedScheme S1 h1_m D S_re h1_re ℓ_m hℓm).ℓ_m n)
      ((expandedScheme S1 h1_m D S_re h1_re ℓ_m hℓm).ℓ_ct n) :=
  (((((QProg.reindex (finCongr (expM_eq S1 h1_m D S_re h1_re ℓ_m hℓm n))).comp
      (QProg.appendZero (ℓ_m n) (S1.ℓ_ct n))).comp
      (D.encodeBothLabelsProg n (constMsgTemplate S1 h1_m ℓ_m n))).comp
      (QProg.reindex (finCongr (encBothOutW_eq S1 h1_m D S_re h1_re ℓ_m hℓm n)))).comp
      (hybWrapProg (expLabScheme S1 h1_m D S_re h1_re ℓ_m hℓm) n (S1.ℓ_dk n)
        (expPrefixW S1 h1_m D ℓ_m n) (ekPairs n) (fun _ => false) (S1.ℓ_dk n))).comp
      (QProg.reindex (finCongr (hybWrapOutW_eq S1 h1_m D S_re h1_re ℓ_m hℓm n)))

/-- Challenge-copy wrapper program with exact `(expandedScheme ...).ℓ_ct` output width. -/
private noncomputable def chalSimProg
    (S1 : QuantumEncScheme) (h1_m : S1.ℓ_m = fun _ => 1)
    (D : DQRE) (S_re : QuantumEncScheme) (h1_re : ∀ n, 1 ≤ S_re.ℓ_m n)
    (ℓ_m : ℕ → ℕ) (hℓm : PolynomiallyBounded ℓ_m)
    (ekPairs : ∀ n, Fin (S1.ℓ_dk n) →
      (Fin ((expLabScheme S1 h1_m D S_re h1_re ℓ_m hℓm).ℓ_ek n) → Bool) ×
      (Fin ((expLabScheme S1 h1_m D S_re h1_re ℓ_m hℓm).ℓ_ek n) → Bool))
    (n : ℕ) :
    QProg ((ℓ_m n + ℓ_m n) + S1.ℓ_ct n)
      ((expandedScheme S1 h1_m D S_re h1_re ℓ_m hℓm).ℓ_ct n) :=
  (((D.encodeBothLabelsProg n (decSelectTemplate S1 h1_m ℓ_m n)).comp
      (QProg.reindex (finCongr (chalBothOutW_eq S1 h1_m D S_re h1_re ℓ_m hℓm n)))).comp
      (hybWrapProg (expLabScheme S1 h1_m D S_re h1_re ℓ_m hℓm) n (S1.ℓ_dk n)
        (expPrefixW S1 h1_m D ℓ_m n) (ekPairs n) (fun _ => false) (S1.ℓ_dk n))).comp
      (QProg.reindex (finCongr (hybWrapOutW_eq S1 h1_m D S_re h1_re ℓ_m hℓm n)))

/-- Pirate decryption-key selector with exact `(expandedScheme ...).ℓ_dk` output width. -/
private noncomputable def selExpandedDkProg
    (S1 : QuantumEncScheme) (h1_m : S1.ℓ_m = fun _ => 1)
    (D : DQRE) (S_re : QuantumEncScheme) (h1_re : ∀ n, 1 ≤ S_re.ℓ_m n)
    (ℓ_m : ℕ → ℕ) (hℓm : PolynomiallyBounded ℓ_m)
    (dkPairs : ∀ n, Fin (S1.ℓ_dk n) → (Fin (S_re.ℓ_dk n) → Bool) × (Fin (S_re.ℓ_dk n) → Bool))
    (n : ℕ) :
    QProg (S1.ℓ_dk n) ((expandedScheme S1 h1_m D S_re h1_re ℓ_m hℓm).ℓ_dk n) :=
  (selectExpandedDkProg (S1.ℓ_dk n) (S_re.ℓ_dk n) (dkPairs n)).comp
    (QProg.reindex (finCongr (expDk_eq S1 h1_m D S_re h1_re ℓ_m hℓm n)))

private theorem reindex_finCongr_rfl_applyState {w₁ w₂ : ℕ} (h : w₁ = w₂) (ρ : QubitState w₁) :
    (QProg.reindex (finCongr h)).eval.applyState ρ = h ▸ ρ := by
  subst h
  apply DensityState.ext; ext a b
  simp only [QProg.eval_reindex, CPTPChannel.reindex_applyState, reindexState_mat, submatrix_apply]
  congr 1 <;> funext i <;> rw [bitEquiv_symm_apply] <;> rfl

private theorem polyCost_encSimProg
    (S1 : QuantumEncScheme) (h1_m : S1.ℓ_m = fun _ => 1)
    (D : DQRE) (S_re : QuantumEncScheme) (h1_re : ∀ n, 1 ≤ S_re.ℓ_m n)
    (ℓ_m : ℕ → ℕ) (hℓm : PolynomiallyBounded ℓ_m)
    (ekPairs : ∀ n, Fin (S1.ℓ_dk n) →
      (Fin ((expLabScheme S1 h1_m D S_re h1_re ℓ_m hℓm).ℓ_ek n) → Bool) ×
      (Fin ((expLabScheme S1 h1_m D S_re h1_re ℓ_m hℓm).ℓ_ek n) → Bool)) :
    PolynomiallyBounded fun n => (encSimProg S1 h1_m D S_re h1_re ℓ_m hℓm ekPairs n).cost := by
  have h1 := polyCost_encodeBothLabelsProg S1 D ℓ_m hℓm ℓ_m hℓm
    (constMsgTemplate S1 h1_m ℓ_m) (polyCost_constMsgTemplate S1 h1_m ℓ_m hℓm)
  have hPW := polyExpPrefixW S1 h1_m D ℓ_m hℓm
  have hW := polyCost_hybWrapProg_full S1 h1_m D S_re h1_re ℓ_m hℓm ekPairs
  have hLM := (expLabScheme S1 h1_m D S_re h1_re ℓ_m hℓm).polyM
  have hLC := (expLabScheme S1 h1_m D S_re h1_re ℓ_m hℓm).polyCt
  have hbd := ((((hℓm.add S1.polyCt).add h1).add
    (hPW.add (S1.polyDk.mul (hLM.add hLM)))).add hW).add
    (hPW.add (S1.polyDk.mul (hLC.add hLC)))
  refine hbd.mono_of_le fun n => ?_
  dsimp only [encSimProg]
  simp only [QProg.cost_comp, QProg.cost_appendZero, QProg.cost_reindex]
  have hse := encBothOutW_eq S1 h1_m D S_re h1_re ℓ_m hℓm n
  have hlm := expM_eq S1 h1_m D S_re h1_re ℓ_m hℓm n
  omega

private theorem polyCost_chalSimProg
    (S1 : QuantumEncScheme) (h1_m : S1.ℓ_m = fun _ => 1)
    (D : DQRE) (S_re : QuantumEncScheme) (h1_re : ∀ n, 1 ≤ S_re.ℓ_m n)
    (ℓ_m : ℕ → ℕ) (hℓm : PolynomiallyBounded ℓ_m)
    (ekPairs : ∀ n, Fin (S1.ℓ_dk n) →
      (Fin ((expLabScheme S1 h1_m D S_re h1_re ℓ_m hℓm).ℓ_ek n) → Bool) ×
      (Fin ((expLabScheme S1 h1_m D S_re h1_re ℓ_m hℓm).ℓ_ek n) → Bool)) :
    PolynomiallyBounded fun n => (chalSimProg S1 h1_m D S_re h1_re ℓ_m hℓm ekPairs n).cost := by
  have h1 := polyCost_encodeBothLabelsProg S1 D ℓ_m hℓm (fun n => ℓ_m n + ℓ_m n) (hℓm.add hℓm)
    (decSelectTemplate S1 h1_m ℓ_m) (polyCost_decSelectTemplate S1 h1_m ℓ_m hℓm)
  have hPW := polyExpPrefixW S1 h1_m D ℓ_m hℓm
  have hW := polyCost_hybWrapProg_full S1 h1_m D S_re h1_re ℓ_m hℓm ekPairs
  have hLM := (expLabScheme S1 h1_m D S_re h1_re ℓ_m hℓm).polyM
  have hLC := (expLabScheme S1 h1_m D S_re h1_re ℓ_m hℓm).polyCt
  have hbd := ((h1.add (hPW.add (S1.polyDk.mul (hLM.add hLM)))).add hW).add
    (hPW.add (S1.polyDk.mul (hLC.add hLC)))
  refine hbd.mono_of_le fun n => ?_
  dsimp only [chalSimProg]
  simp only [QProg.cost_comp, QProg.cost_reindex]
  have hsc := chalBothOutW_eq S1 h1_m D S_re h1_re ℓ_m hℓm n
  omega

private theorem eval_encSimProg_basisState
    (S1 : QuantumEncScheme) (h1_m : S1.ℓ_m = fun _ => 1)
    (D : DQRE) (S_re : QuantumEncScheme) (h1_re : ∀ n, 1 ≤ S_re.ℓ_m n)
    (ℓ_m : ℕ → ℕ) (hℓm : PolynomiallyBounded ℓ_m)
    (ekPairs : ∀ n, Fin (S1.ℓ_dk n) → (Fin (S_re.ℓ_ek n) → Bool) × (Fin (S_re.ℓ_ek n) → Bool))
    (n : ℕ) (m : Fin ((expandedScheme S1 h1_m D S_re h1_re ℓ_m hℓm).ℓ_m n) → Bool) :
    (encSimProg S1 h1_m D S_re h1_re ℓ_m hℓm ekPairs n).eval.applyState (basisState m) =
      allRealEncOracle S1 h1_m D S_re h1_re ℓ_m hℓm n (ekPairs n) m := by
  erw [allRealEncOracle_apply]
  dsimp only [encSimProg]
  simp only [QProg.eval_comp, CPTPChannel.comp_applyState]
  rw [reindex_finCongr_rfl_applyState (hybWrapOutW_eq S1 h1_m D S_re h1_re ℓ_m hℓm n),
    reindex_finCongr_rfl_applyState (encBothOutW_eq S1 h1_m D S_re h1_re ℓ_m hℓm n),
    reindex_finCongr_rfl_applyState (expM_eq S1 h1_m D S_re h1_re ℓ_m hℓm n)]
  change (hybWrapProg (expLabScheme S1 h1_m D S_re h1_re ℓ_m hℓm) n (S1.ℓ_dk n)
      (expPrefixW S1 h1_m D ℓ_m n) (ekPairs n) (fun _ => false) (S1.ℓ_dk n)).eval.applyState
    ((D.encodeBothLabelsProg n (constMsgTemplate S1 h1_m ℓ_m n)).eval.applyState
      ((QProg.appendZero (ℓ_m n) (S1.ℓ_ct n)).eval.applyState (basisState m))) = _
  rw [QProg.eval_appendZero_applyState]

private theorem eval_chalSimProg_joinState
    (S1 : QuantumEncScheme) (h1_m : S1.ℓ_m = fun _ => 1)
    (D : DQRE) (S_re : QuantumEncScheme) (h1_re : ∀ n, 1 ≤ S_re.ℓ_m n)
    (ℓ_m : ℕ → ℕ) (hℓm : PolynomiallyBounded ℓ_m)
    (ekPairs : ∀ n, Fin (S1.ℓ_dk n) → (Fin (S_re.ℓ_ek n) → Bool) × (Fin (S_re.ℓ_ek n) → Bool))
    (n : ℕ) (ek1 : Fin (S1.ℓ_ek n) → Bool) (b : Bool) (mm : Fin (ℓ_m n + ℓ_m n) → Bool) :
    (chalSimProg S1 h1_m D S_re h1_re ℓ_m hℓm ekPairs n).eval.applyState
        (joinState (basisState mm)
          (S1.encState n ek1 (bitEquiv (finCongr (congrFun h1_m n).symm) (fun _ => b)))) =
      allRealChalCt S1 h1_m D S_re h1_re ℓ_m hℓm n ek1 (ekPairs n) b mm := by
  rw [allRealChalCt_apply (hsz := by
    rw [← fixParamCost_constMsg_eq_decSelect S1 h1_m ℓ_m n]; rfl)]
  dsimp only [chalSimProg]
  simp only [QProg.eval_comp, CPTPChannel.comp_applyState]
  rw [reindex_finCongr_rfl_applyState (hybWrapOutW_eq S1 h1_m D S_re h1_re ℓ_m hℓm n),
    QProg.eval_reindex, CPTPChannel.reindex_applyState]

/-- Construction of the one-time cloning adversary `(C¹, A₁¹, …, A_{t'}¹)` against `S1`
(`main.tex` L560–591), derandomized to fixed optimal `S_re` key pairs `keysStar n`. -/
noncomputable def oneTimeCloneAdv
    (S1 : QuantumEncScheme) (h1_m : S1.ℓ_m = fun _ => 1)
    (D : DQRE) (S_re : QuantumEncScheme) (h1_re : ∀ n, 1 ≤ S_re.ℓ_m n)
    (ℓ_m t t' : ℕ → ℕ) (hℓm : PolynomiallyBounded ℓ_m)
    (ht : PolynomiallyBounded t) (ht' : PolynomiallyBounded t')
    (adv : CloneAdversary (expandedScheme S1 h1_m D S_re h1_re ℓ_m hℓm) t t')
    (keysStar : ∀ n, Fin (S1.ℓ_dk n) →
      ((Fin (S_re.ℓ_ek n) → Bool) × (Fin (S_re.ℓ_dk n) → Bool)) ×
      ((Fin (S_re.ℓ_ek n) → Bool) × (Fin (S_re.ℓ_dk n) → Bool))) :
    CloneAdversary S1 t t' :=
  let ekPairsOf (n : ℕ) : Fin (S1.ℓ_dk n) →
      (Fin ((expLabScheme S1 h1_m D S_re h1_re ℓ_m hℓm).ℓ_ek n) → Bool) ×
      (Fin ((expLabScheme S1 h1_m D S_re h1_re ℓ_m hℓm).ℓ_ek n) → Bool) :=
    fun i => ((keysStar n i).1.1, (keysStar n i).2.1)
  let dkPairsOf (n : ℕ) : Fin (S1.ℓ_dk n) →
      (Fin (S_re.ℓ_dk n) → Bool) × (Fin (S_re.ℓ_dk n) → Bool) :=
    fun i => ((keysStar n i).1.2, (keysStar n i).2.2)
  let encProg := encSimProg S1 h1_m D S_re h1_re ℓ_m hℓm ekPairsOf
  let chalOneProg := chalSimProg S1 h1_m D S_re h1_re ℓ_m hℓm ekPairsOf
  let selDk := selExpandedDkProg S1 h1_m D S_re h1_re ℓ_m hℓm dkPairsOf
  let bit0 (n : ℕ) : Fin (S1.ℓ_m n) → Bool :=
    bitEquiv (finCongr (congrFun h1_m n).symm) (fun _ : Fin 1 => false)
  let bit1 (n : ℕ) : Fin (S1.ℓ_m n) → Bool :=
    bitEquiv (finCongr (congrFun h1_m n).symm) (fun _ : Fin 1 => true)
  let preFinishP (n : ℕ) :
      QProg ((ℓ_m n + ℓ_m n) + adv.C.stateQ n)
        ((S1.ℓ_m n + S1.ℓ_m n) + ((ℓ_m n + ℓ_m n) + adv.C.stateQ n)) :=
    let dropLeft : QProg ((ℓ_m n + ℓ_m n) + adv.C.stateQ n) (adv.C.stateQ n) :=
      ((QProg.discard (ℓ_m n + ℓ_m n)).onLeft (adv.C.stateQ n)).comp
        (QProg.reindex (finCongr (Nat.zero_add (adv.C.stateQ n))))
    let simPre : QProg (adv.C.stateQ n) ((ℓ_m n + ℓ_m n) + adv.C.stateQ n) :=
      ((TwoPhaseOracleAdversary.compileRounds (adv.C.q₁ n) (adv.C.preStep n) (adv.C.preMerge n)
        (fun _ => encProg n)).comp (adv.C.preFinish n)).comp
        (QProg.reindex (finCongr (expMMState_eq S1 h1_m D S_re h1_re ℓ_m hℓm n (adv.C.stateQ n))))
    let prep01 :
        QProg ((ℓ_m n + ℓ_m n) + adv.C.stateQ n)
          ((S1.ℓ_m n + S1.ℓ_m n) + ((ℓ_m n + ℓ_m n) + adv.C.stateQ n)) :=
      (QProg.reindex (finCongr (Nat.zero_add ((ℓ_m n + ℓ_m n) + adv.C.stateQ n)).symm)).comp
        ((QProg.prepareBitsFixed (appendBits (bit0 n) (bit1 n))).tensor
          (QProg.id ((ℓ_m n + ℓ_m n) + adv.C.stateQ n)))
    (dropLeft.comp simPre).comp prep01
  let postInitP (n : ℕ) :
      QProg (t n * S1.ℓ_ct n + ((ℓ_m n + ℓ_m n) + adv.C.stateQ n))
        ((ℓ_m n + ℓ_m n) + adv.C.stateQ n) :=
    let wrapChal :
        QProg (t n * S1.ℓ_ct n + ((ℓ_m n + ℓ_m n) + adv.C.stateQ n))
          (t n * (expandedScheme S1 h1_m D S_re h1_re ℓ_m hℓm).ℓ_ct n + adv.C.stateQ n) :=
      (QProg.reindex (liftJoinEquiv (t n * S1.ℓ_ct n) (ℓ_m n + ℓ_m n) (adv.C.stateQ n))).comp
        ((((QProg.dephase (ℓ_m n + ℓ_m n)).onLeft (t n * S1.ℓ_ct n)).comp
          (fanoutWrapProg (t n) (chalOneProg n))).onLeft (adv.C.stateQ n))
    let simPost :
        QProg (t n * (expandedScheme S1 h1_m D S_re h1_re ℓ_m hℓm).ℓ_ct n + adv.C.stateQ n)
          (adv.C.stateQ n) :=
      (adv.C.postInit n).comp
        (TwoPhaseOracleAdversary.compileRounds (adv.C.q₂ n) (adv.C.postStep n)
          (adv.C.postMerge n) (fun _ => encProg n))
    let padLeft : QProg (adv.C.stateQ n) ((ℓ_m n + ℓ_m n) + adv.C.stateQ n) :=
      (QProg.reindex (finCongr (Nat.zero_add (adv.C.stateQ n)).symm)).comp
        ((prepareZeros (ℓ_m n + ℓ_m n)).tensor (QProg.id (adv.C.stateQ n)))
    (wrapChal.comp simPost).comp padLeft
  let postFinishP (n : ℕ) :
      QProg ((ℓ_m n + ℓ_m n) + adv.C.stateQ n) (t' n * adv.regQ n) :=
    (((QProg.discard (ℓ_m n + ℓ_m n)).onLeft (adv.C.stateQ n)).comp
      (QProg.reindex (finCongr (Nat.zero_add (adv.C.stateQ n))))).comp (adv.C.postFinish n)
  let hEncPoly : PolynomiallyBounded fun n => (encProg n).cost :=
    polyCost_encSimProg S1 h1_m D S_re h1_re ℓ_m hℓm ekPairsOf
  let hChalOnePoly : PolynomiallyBounded fun n => (chalOneProg n).cost :=
    polyCost_chalSimProg S1 h1_m D S_re h1_re ℓ_m hℓm ekPairsOf
  { regQ := adv.regQ
    polyReg := adv.polyReg
    C :=
      { q₁ := fun _ => 0
        q₂ := fun _ => 0
        polyQ₁ := PolynomiallyBounded.const 0
        polyQ₂ := PolynomiallyBounded.const 0
        stateQ := fun n => (ℓ_m n + ℓ_m n) + adv.C.stateQ n
        polyState := (hℓm.add hℓm).add adv.C.polyState
        initState := fun n => joinState (zeroState (ℓ_m n + ℓ_m n)) (adv.C.initState n)
        preStep := fun _ i => Fin.elim0 i
        preMerge := fun _ i => Fin.elim0 i
        preFinish := preFinishP
        postInit := postInitP
        postStep := fun _ i => Fin.elim0 i
        postMerge := fun _ i => Fin.elim0 i
        postFinish := postFinishP
        polyCost := by
          have hst := adv.C.polyState
          have hq1 := adv.C.polyQ₁
          have hq2 := adv.C.polyQ₂
          have hadvC := adv.C.polyCost
          have hpreF : PolynomiallyBounded fun n => (preFinishP n).cost := by
            have hbd := ((((((PolynomiallyBounded.const 8).mul (hℓm.add hℓm)).add
              ((PolynomiallyBounded.const 4).mul hst)).add hadvC).add
              (hq1.mul (hℓm.add hEncPoly))).add
              ((PolynomiallyBounded.const 5).mul (S1.polyM.add S1.polyM))).add
              (PolynomiallyBounded.const 4)
            refine hbd.mono_of_le fun n => ?_
            dsimp only [preFinishP]
            simp only [QProg.cost_comp, QProg.cost_onLeft, QProg.cost_discard, QProg.cost_reindex,
              QProg.cost_tensor, QProg.cost_prepareBitsFixed, QProg.cost_id,
              TwoPhaseOracleAdversary.cost_compileRounds]
            have hsum_split :
                (∑ i : Fin (adv.C.q₁ n),
                  ((adv.C.preStep n i).cost +
                    (expandedScheme S1 h1_m D S_re h1_re ℓ_m hℓm).ℓ_m n + (encProg n).cost +
                    (adv.C.preMerge n i).cost)) =
                (∑ i : Fin (adv.C.q₁ n),
                  ((adv.C.preStep n i).cost + (adv.C.preMerge n i).cost)) +
                adv.C.q₁ n * (ℓ_m n + (encProg n).cost) := by
              have h1 : ∀ i : Fin (adv.C.q₁ n),
                  (adv.C.preStep n i).cost +
                    (expandedScheme S1 h1_m D S_re h1_re ℓ_m hℓm).ℓ_m n + (encProg n).cost +
                    (adv.C.preMerge n i).cost =
                  ((adv.C.preStep n i).cost + (adv.C.preMerge n i).cost) +
                    (ℓ_m n + (encProg n).cost) := fun i => by
                have hm := expM_eq S1 h1_m D S_re h1_re ℓ_m hℓm n
                omega
              simp_rw [h1]
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                smul_eq_mul]
            have hm := expM_eq S1 h1_m D S_re h1_re ℓ_m hℓm n
            rw [hsum_split]
            omega
          have hpostI : PolynomiallyBounded fun n => (postInitP n).cost := by
            have hfw : PolynomiallyBounded fun n => (fanoutWrapProg (t n) (chalOneProg n)).cost :=
              ((ht.mul hChalOnePoly).add
                (((PolynomiallyBounded.const 8).mul (ht.add (PolynomiallyBounded.const 1))).mul
                  ((((hℓm.add hℓm).add (ht.mul S1.polyCt)).add
                    (ht.mul (expandedScheme S1 h1_m D S_re h1_re ℓ_m hℓm).polyCt)).add
                    (PolynomiallyBounded.const 1)))).mono_of_le fun n =>
                cost_fanoutWrapProg_le (t n) (chalOneProg n)
            have hbd := (((((((PolynomiallyBounded.const 8).mul (ht.mul S1.polyCt)).add
              ((PolynomiallyBounded.const 8).mul (hℓm.add hℓm))).add
              ((PolynomiallyBounded.const 6).mul hst)).add hfw).add hadvC).add
              (hq2.mul (hℓm.add hEncPoly))).add (PolynomiallyBounded.const 4)
            refine hbd.mono_of_le fun n => ?_
            dsimp only [postInitP]
            simp only [QProg.cost_comp, QProg.cost_reindex, QProg.cost_onLeft,
              QProg.cost_dephase, QProg.cost_tensor, cost_prepareZeros, QProg.cost_id,
              TwoPhaseOracleAdversary.cost_compileRounds]
            have hsum_split :
                (∑ i : Fin (adv.C.q₂ n),
                  ((adv.C.postStep n i).cost +
                    (expandedScheme S1 h1_m D S_re h1_re ℓ_m hℓm).ℓ_m n + (encProg n).cost +
                    (adv.C.postMerge n i).cost)) =
                (∑ i : Fin (adv.C.q₂ n),
                  ((adv.C.postStep n i).cost + (adv.C.postMerge n i).cost)) +
                adv.C.q₂ n * (ℓ_m n + (encProg n).cost) := by
              have h1 : ∀ i : Fin (adv.C.q₂ n),
                  (adv.C.postStep n i).cost +
                    (expandedScheme S1 h1_m D S_re h1_re ℓ_m hℓm).ℓ_m n + (encProg n).cost +
                    (adv.C.postMerge n i).cost =
                  ((adv.C.postStep n i).cost + (adv.C.postMerge n i).cost) +
                    (ℓ_m n + (encProg n).cost) := fun i => by
                have hm : (expandedScheme S1 h1_m D S_re h1_re ℓ_m hℓm).ℓ_m n = ℓ_m n := rfl
                omega
              simp_rw [h1]
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                smul_eq_mul]
            rw [hsum_split]
            omega
          have hpostF : PolynomiallyBounded fun n => (postFinishP n).cost := by
            have hbd := (((PolynomiallyBounded.const 4).mul (hℓm.add hℓm)).add hst).add hadvC
            refine hbd.mono_of_le fun n => ?_
            dsimp only [postFinishP]
            simp only [QProg.cost_comp, QProg.cost_onLeft, QProg.cost_discard, QProg.cost_reindex]
            omega
          have htot := (hpreF.add hpostI).add hpostF
          refine htot.mono_of_le fun n => ?_
          simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add]
          omega }
    pirateAdviceQ := adv.pirateAdviceQ
    polyPirateAdvice := adv.polyPirateAdvice
    pirateAdvice := adv.pirateAdvice
    pirateProg := fun n j =>
      (((selDk n).onLeft (adv.regQ n)).onLeft (adv.pirateAdviceQ n)).comp (adv.pirateProg n j)
    polyPirateCost := by
      have hsel := (((PolynomiallyBounded.const 24).mul
        (S1.polyDk.add (PolynomiallyBounded.const 1))).mul
        (S1.polyDk.add (PolynomiallyBounded.const 1))).mul
        (S_re.polyDk.add (PolynomiallyBounded.const 1))
      have hbd := (ht'.mul hsel).add adv.polyPirateCost
      refine hbd.mono_of_le fun n => ?_
      have hsel_le : (selDk n).cost ≤
          24 * (S1.ℓ_dk n + 1) * (S1.ℓ_dk n + 1) * (S_re.ℓ_dk n + 1) := by
        dsimp only [selDk, selExpandedDkProg]
        simp only [QProg.cost_comp, QProg.cost_reindex]
        have h1 := cost_selectExpandedDkProg_le (S1.ℓ_dk n) (S_re.ℓ_dk n) (dkPairsOf n)
        have h2 : S1.ℓ_dk n * S_re.ℓ_dk n + S1.ℓ_dk n ≤
            (S1.ℓ_dk n + 1) * (S1.ℓ_dk n + 1) * (S_re.ℓ_dk n + 1) := by
          have ha : S1.ℓ_dk n * (S_re.ℓ_dk n + 1) ≤ (S1.ℓ_dk n + 1) * (S_re.ℓ_dk n + 1) :=
            Nat.mul_le_mul_right _ (Nat.le_succ _)
          have hb : (S1.ℓ_dk n + 1) * (S_re.ℓ_dk n + 1) ≤
              (S1.ℓ_dk n + 1) * (S1.ℓ_dk n + 1) * (S_re.ℓ_dk n + 1) :=
            Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
          have heq : S1.ℓ_dk n * S_re.ℓ_dk n + S1.ℓ_dk n = S1.ℓ_dk n * (S_re.ℓ_dk n + 1) := by ring
          omega
        have h24 : 24 * (S1.ℓ_dk n + 1) * (S1.ℓ_dk n + 1) * (S_re.ℓ_dk n + 1) =
            20 * (S1.ℓ_dk n + 1) * (S1.ℓ_dk n + 1) * (S_re.ℓ_dk n + 1) +
            4 * ((S1.ℓ_dk n + 1) * (S1.ℓ_dk n + 1) * (S_re.ℓ_dk n + 1)) := by ring
        omega
      calc ∑ j : Fin (t' n),
            ((((selDk n).onLeft (adv.regQ n)).onLeft (adv.pirateAdviceQ n)).comp
              (adv.pirateProg n j)).cost
          = ∑ j : Fin (t' n), ((selDk n).cost + (adv.pirateProg n j).cost) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              simp only [QProg.cost_comp, QProg.cost_onLeft]
        _ = t' n * (selDk n).cost + ∑ j : Fin (t' n), (adv.pirateProg n j).cost := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                smul_eq_mul]
        _ ≤ t' n * (24 * (S1.ℓ_dk n + 1) * (S1.ℓ_dk n + 1) * (S_re.ℓ_dk n + 1)) +
              ∑ j : Fin (t' n), (adv.pirateProg n j).cost :=
              Nat.add_le_add_right (Nat.mul_le_mul_left (t' n) hsel_le) _ }

/-- Exact winning probability identity for `oneTimeCloneAdv` against `S1`: it equals the
all-real two-label winning probability conditioned on the fixed `S_re` key pairs `keysStar n`. -/
theorem cloneProb_oneTimeCloneAdv_eq
    (S1 : QuantumEncScheme) (h1_m : S1.ℓ_m = fun _ => 1)
    (D : DQRE) (S_re : QuantumEncScheme) (h1_re : ∀ n, 1 ≤ S_re.ℓ_m n)
    (ℓ_m t t' : ℕ → ℕ) (hℓm : PolynomiallyBounded ℓ_m)
    (ht : PolynomiallyBounded t) (ht' : PolynomiallyBounded t')
    (adv : CloneAdversary (expandedScheme S1 h1_m D S_re h1_re ℓ_m hℓm) t t')
    (keysStar : ∀ n, Fin (S1.ℓ_dk n) →
      ((Fin (S_re.ℓ_ek n) → Bool) × (Fin (S_re.ℓ_dk n) → Bool)) ×
      ((Fin (S_re.ℓ_ek n) → Bool) × (Fin (S_re.ℓ_dk n) → Bool)))
    (n : ℕ) :
    S1.cloneProb (oneTimeCloneAdv S1 h1_m D S_re h1_re ℓ_m t t' hℓm ht ht' adv keysStar) n =
      ∑ p1 : (Fin (S1.ℓ_ek n) → Bool) × (Fin (S1.ℓ_dk n) → Bool), (S1.genDist n p1).toReal *
        (let K := expandedKeyMap S1 S_re n p1 (keysStar n)
         let ekPairs := fun i => ((keysStar n i).1.1, (keysStar n i).2.1)
         (1 / 2 : ℝ) * piratesWinProb adv n K.2 false
            (adv.C.runTwoPhase n (allRealEncOracle S1 h1_m D S_re h1_re ℓ_m hℓm n ekPairs)
              (fun mm => tensorPowQubits (t n)
                (allRealChalCt S1 h1_m D S_re h1_re ℓ_m hℓm n p1.1 ekPairs false mm))) +
         (1 / 2 : ℝ) * piratesWinProb adv n K.2 true
            (adv.C.runTwoPhase n (allRealEncOracle S1 h1_m D S_re h1_re ℓ_m hℓm n ekPairs)
              (fun mm => tensorPowQubits (t n)
                (allRealChalCt S1 h1_m D S_re h1_re ℓ_m hℓm n p1.1 ekPairs true mm)))) := by
  let adv1 := oneTimeCloneAdv S1 h1_m D S_re h1_re ℓ_m t t' hℓm ht ht' adv keysStar
  let ekPairsFn : ∀ k, Fin (S1.ℓ_dk k) →
      (Fin (S_re.ℓ_ek k) → Bool) × (Fin (S_re.ℓ_ek k) → Bool) :=
    fun k i => ((keysStar k i).1.1, (keysStar k i).2.1)
  rw [QuantumEncScheme.cloneProb_eq]
  refine Finset.sum_congr rfl fun p1 _ => ?_
  congr 1
  -- (1) Pirates of `adv1` with `p1.2` match pirates of `adv` with `(expandedKeyMap ...).2`.
  have hpir : ∀ (b : Bool) (σ : QubitState (t' n * adv.regQ n)),
      piratesWinProb adv1 n p1.2 b σ =
        piratesWinProb adv n (expandedKeyMap S1 S_re n p1 (keysStar n)).2 b σ := by
    intro b σ
    have h1 := piratesWinProb_eq adv1 n p1.2 b σ
    have h2 := piratesWinProb_eq adv n (expandedKeyMap S1 S_re n p1 (keysStar n)).2 b σ
    refine h1.trans (Eq.trans ?_ h2.symm)
    have hch : piratesChannel adv1 n p1.2 =
        piratesChannel adv n (expandedKeyMap S1 S_re n p1 (keysStar n)).2 := by
      refine (piratesChannel_eq adv1 n p1.2).trans
        (Eq.trans ?_ (piratesChannel_eq adv n
          (expandedKeyMap S1 S_re n p1 (keysStar n)).2).symm)
      congr 1; congr 1; funext j
      apply CPTPChannel.ext_of_applyState; intro ρ
      let ρ' : QubitState (adv.regQ n) := ρ
      refine (pirateChannel_applyState adv1 n p1.2 j ρ).trans
        (Eq.trans ?_ (pirateChannel_applyState adv n
          (expandedKeyMap S1 S_re n p1 (keysStar n)).2 j ρ').symm)
      have hdk : (selExpandedDkProg S1 h1_m D S_re h1_re ℓ_m hℓm
          (fun k i => ((keysStar k i).1.2, (keysStar k i).2.2)) n).eval.applyState
            (basisState p1.2) =
          basisState (expandedKeyMap S1 S_re n p1 (keysStar n)).2 := by
        dsimp only [selExpandedDkProg]
        rw [QProg.eval_comp, CPTPChannel.comp_applyState, eval_selectExpandedDkProg_basisState,
          reindex_finCongr_rfl_applyState]
        exact congrArg basisState (expandedKeyMap_snd S1 S_re n p1 (keysStar n)).symm
      have hlhs : ((((selExpandedDkProg S1 h1_m D S_re h1_re ℓ_m hℓm
          (fun k i => ((keysStar k i).1.2, (keysStar k i).2.2)) n).onLeft (adv.regQ n)).onLeft
          (adv.pirateAdviceQ n)).comp (adv.pirateProg n j)).eval.applyState
          (joinState (joinState (basisState p1.2) ρ') (adv.pirateAdvice n j)) =
        (adv.pirateProg n j).eval.applyState
          (joinState (joinState
            ((selExpandedDkProg S1 h1_m D S_re h1_re ℓ_m hℓm
              (fun k i => ((keysStar k i).1.2, (keysStar k i).2.2)) n).eval.applyState
              (basisState p1.2)) ρ') (adv.pirateAdvice n j)) := by
        rw [QProg.eval_comp, CPTPChannel.comp_applyState, QProg.eval_onLeft_joinState,
          QProg.eval_onLeft_joinState]
      exact hlhs.trans (congrArg (fun s => (adv.pirateProg n j).eval.applyState
        (joinState (joinState s ρ') (adv.pirateAdvice n j))) hdk)
    exact congrArg (fun ch => (measureBasis (ch.applyState σ) (fun _ => b)).toReal) hch
  -- (2) Cloning state produced by `adv1.C.runTwoPhase` matches `adv.C.runTwoPhase` on all-real.
  have hrun : ∀ b : Bool,
      adv1.C.runTwoPhase n (S1.encState n p1.1) (fun mm =>
        tensorPowQubits (t n) (S1.encState n p1.1
          (if b then (splitBitsEquiv (S1.ℓ_m n) (S1.ℓ_m n) mm).2
           else (splitBitsEquiv (S1.ℓ_m n) (S1.ℓ_m n) mm).1))) =
      adv.C.runTwoPhase n (allRealEncOracle S1 h1_m D S_re h1_re ℓ_m hℓm n (ekPairsFn n))
        (fun mm => tensorPowQubits (t n)
          (allRealChalCt S1 h1_m D S_re h1_re ℓ_m hℓm n p1.1 (ekPairsFn n) b mm)) := by
    intro b
    have hdrop0 : ∀ {w : ℕ} (ρ : QubitState w),
        (((QProg.discard (ℓ_m n + ℓ_m n)).onLeft w).comp
          (QProg.reindex (finCongr (Nat.zero_add w)))).eval.applyState
          (joinState (zeroState (ℓ_m n + ℓ_m n)) ρ) = ρ := fun {w} ρ => by
      rw [QProg.eval_comp, CPTPChannel.comp_applyState, QProg.eval_onLeft_joinState,
        QProg.eval_discard_applyState]
      apply DensityState.ext; ext a b'
      simp only [QProg.eval_reindex, CPTPChannel.reindex_applyState, reindexState_mat,
        submatrix_apply, joinState_mat, kroneckerMap_apply, zeroState_eq, basisState_mat_apply]
      have h1 : ∀ z : Fin w → Bool,
          (splitBitsEquiv 0 w ((bitEquiv (finCongr (Nat.zero_add w))).symm z)).1 =
            fun _ => false := fun _ => Subsingleton.elim _ _
      have h2 : ∀ z : Fin w → Bool,
          (splitBitsEquiv 0 w ((bitEquiv (finCongr (Nat.zero_add w))).symm z)).2 = z :=
        fun z => funext fun i => by
          simp only [splitBitsEquiv_snd, bitEquiv_symm_apply]
          exact congrArg z (Fin.ext (by simp))
      rw [h1 a, h1 b', h2 a, h2 b']; simp
    have hpad0 : ∀ {w : ℕ} (ρ : QubitState w),
        ((QProg.reindex (finCongr (Nat.zero_add w).symm)).comp
          ((prepareZeros (ℓ_m n + ℓ_m n)).tensor (QProg.id w))).eval.applyState ρ =
        joinState (zeroState (ℓ_m n + ℓ_m n)) ρ := fun {w} ρ => by
      have hre : (QProg.reindex (finCongr (Nat.zero_add w).symm)).eval.applyState ρ =
          joinState (zeroState 0) ρ := by
        apply DensityState.ext; ext a b'
        simp only [QProg.eval_reindex, CPTPChannel.reindex_applyState, reindexState_mat,
          submatrix_apply, joinState_mat, kroneckerMap_apply, zeroState_eq, basisState_mat_apply]
        have h1 : ∀ z : Fin (0 + w) → Bool, (splitBitsEquiv 0 w z).1 = fun _ => false :=
          fun _ => Subsingleton.elim _ _
        have h2 : ∀ z : Fin (0 + w) → Bool,
            (bitEquiv (finCongr (Nat.zero_add w).symm)).symm z = (splitBitsEquiv 0 w z).2 :=
          fun z => funext fun i => by
            simp only [bitEquiv_symm_apply, splitBitsEquiv_snd]
            exact congrArg z (Fin.ext (by simp))
        rw [h1 a, h1 b', h2 a, h2 b']; simp
      rw [QProg.eval_comp, CPTPChannel.comp_applyState, hre, QProg.eval_tensor_joinState,
        eval_prepareZeros, QProg.eval_id, CPTPChannel.id_applyState]
    have hprep01 : ∀ {w : ℕ} (p : Fin (S1.ℓ_m n + S1.ℓ_m n) → Bool) (ρ : QubitState w),
        ((QProg.reindex (finCongr (Nat.zero_add w).symm)).comp
          ((QProg.prepareBitsFixed p).tensor (QProg.id w))).eval.applyState ρ =
        joinState (basisState p) ρ := fun {w} p ρ => by
      have hre : (QProg.reindex (finCongr (Nat.zero_add w).symm)).eval.applyState ρ =
          joinState (zeroState 0) ρ := by
        apply DensityState.ext; ext a b'
        simp only [QProg.eval_reindex, CPTPChannel.reindex_applyState, reindexState_mat,
          submatrix_apply, joinState_mat, kroneckerMap_apply, zeroState_eq, basisState_mat_apply]
        have h1 : ∀ z : Fin (0 + w) → Bool, (splitBitsEquiv 0 w z).1 = fun _ => false :=
          fun _ => Subsingleton.elim _ _
        have h2 : ∀ z : Fin (0 + w) → Bool,
            (bitEquiv (finCongr (Nat.zero_add w).symm)).symm z = (splitBitsEquiv 0 w z).2 :=
          fun z => funext fun i => by
            simp only [bitEquiv_symm_apply, splitBitsEquiv_snd]
            exact congrArg z (Fin.ext (by simp))
        rw [h1 a, h1 b', h2 a, h2 b']; simp
      rw [QProg.eval_comp, CPTPChannel.comp_applyState, hre, QProg.eval_tensor_joinState,
        QProg.eval_prepareBitsFixed, QProg.eval_id, CPTPChannel.id_applyState]
    let O_all : (Fin ((expandedScheme S1 h1_m D S_re h1_re ℓ_m hℓm).ℓ_m n) → Bool) →
        QubitState ((expandedScheme S1 h1_m D S_re h1_re ℓ_m hℓm).ℓ_ct n) :=
      allRealEncOracle S1 h1_m D S_re h1_re ℓ_m hℓm n (ekPairsFn n)
    have hEncOk : ∀ (m : Fin ((expandedScheme S1 h1_m D S_re h1_re ℓ_m hℓm).ℓ_m n) → Bool),
        (encSimProg S1 h1_m D S_re h1_re ℓ_m hℓm ekPairsFn n).eval.applyState (basisState m) =
          O_all m :=
      eval_encSimProg_basisState S1 h1_m D S_re h1_re ℓ_m hℓm ekPairsFn n
    rw [TwoPhaseOracleAdversary.runTwoPhase_eq, TwoPhaseOracleAdversary.runTwoPhaseSeq_eq]
    have hrhs := TwoPhaseOracleAdversary.runTwoPhase_eq adv.C n O_all
      (fun mm => tensorPowQubits (t n)
        (allRealChalCt S1 h1_m D S_re h1_re ℓ_m hℓm n p1.1 (ekPairsFn n) b mm))
    have hrhs2 := TwoPhaseOracleAdversary.runTwoPhaseSeq_eq adv.C n
      (fun _ => O_all)
      (fun mm => tensorPowQubits (t n)
        (allRealChalCt S1 h1_m D S_re h1_re ℓ_m hℓm n p1.1 (ekPairsFn n) b mm))
      (fun _ => O_all)
    refine Eq.trans ?_ (hrhs.trans hrhs2).symm
    have hr1 : TwoPhaseOracleAdversary.runRounds (adv1.C.q₁ n) (adv1.C.preStep n)
        (adv1.C.preMerge n) (fun _ => S1.encState n p1.1) (adv1.C.initState n) =
        joinState (zeroState (ℓ_m n + ℓ_m n)) (adv.C.initState n) :=
      TwoPhaseOracleAdversary.runRounds_zero _ _ _ _
    have hr2 : ∀ σ, TwoPhaseOracleAdversary.runRounds (adv1.C.q₂ n) (adv1.C.postStep n)
        (adv1.C.postMerge n) (fun _ => S1.encState n p1.1) σ = σ := fun σ =>
      TwoPhaseOracleAdversary.runRounds_zero _ _ _ σ
    rw [hr1, hr2]
    let encP := encSimProg S1 h1_m D S_re h1_re ℓ_m hℓm ekPairsFn n
    let chalP := chalSimProg S1 h1_m D S_re h1_re ℓ_m hℓm ekPairsFn n
    let bit0 : Fin (S1.ℓ_m n) → Bool :=
      bitEquiv (finCongr (congrFun h1_m n).symm) (fun _ : Fin 1 => false)
    let bit1 : Fin (S1.ℓ_m n) → Bool :=
      bitEquiv (finCongr (congrFun h1_m n).symm) (fun _ : Fin 1 => true)
    let dropLeft : QProg ((ℓ_m n + ℓ_m n) + adv.C.stateQ n) (adv.C.stateQ n) :=
      ((QProg.discard (ℓ_m n + ℓ_m n)).onLeft (adv.C.stateQ n)).comp
        (QProg.reindex (finCongr (Nat.zero_add (adv.C.stateQ n))))
    let padLeft : QProg (adv.C.stateQ n) ((ℓ_m n + ℓ_m n) + adv.C.stateQ n) :=
      (QProg.reindex (finCongr (Nat.zero_add (adv.C.stateQ n)).symm)).comp
        ((prepareZeros (ℓ_m n + ℓ_m n)).tensor (QProg.id (adv.C.stateQ n)))
    let prep01 : QProg ((ℓ_m n + ℓ_m n) + adv.C.stateQ n)
        ((S1.ℓ_m n + S1.ℓ_m n) + ((ℓ_m n + ℓ_m n) + adv.C.stateQ n)) :=
      (QProg.reindex (finCongr (Nat.zero_add ((ℓ_m n + ℓ_m n) + adv.C.stateQ n)).symm)).comp
        ((QProg.prepareBitsFixed (appendBits bit0 bit1)).tensor
          (QProg.id ((ℓ_m n + ℓ_m n) + adv.C.stateQ n)))
    let wrapChal : QProg (t n * S1.ℓ_ct n + ((ℓ_m n + ℓ_m n) + adv.C.stateQ n))
        (t n * (expandedScheme S1 h1_m D S_re h1_re ℓ_m hℓm).ℓ_ct n + adv.C.stateQ n) :=
      (QProg.reindex (liftJoinEquiv (t n * S1.ℓ_ct n) (ℓ_m n + ℓ_m n) (adv.C.stateQ n))).comp
        ((((QProg.dephase (ℓ_m n + ℓ_m n)).onLeft (t n * S1.ℓ_ct n)).comp
          (fanoutWrapProg (t n) chalP)).onLeft (adv.C.stateQ n))
    change (dropLeft.comp (adv.C.postFinish n)).eval.applyState
      (((wrapChal.comp
          ((adv.C.postInit n).comp
            (TwoPhaseOracleAdversary.compileRounds (adv.C.q₂ n) (adv.C.postStep n)
              (adv.C.postMerge n) (fun _ => encP)))).comp padLeft).eval.applyState
        ((classicalOracleStep (stateQ := (ℓ_m n + ℓ_m n) + adv.C.stateQ n) fun mm =>
            tensorPowQubits (t n) (S1.encState n p1.1
              (if b then (splitBitsEquiv (S1.ℓ_m n) (S1.ℓ_m n) mm).2
               else (splitBitsEquiv (S1.ℓ_m n) (S1.ℓ_m n) mm).1))).applyState
          (((dropLeft.comp
              (((TwoPhaseOracleAdversary.compileRounds (adv.C.q₁ n) (adv.C.preStep n)
                (adv.C.preMerge n) (fun _ => encP)).comp (adv.C.preFinish n)).comp
                (QProg.reindex (finCongr
                  (expMMState_eq S1 h1_m D S_re h1_re ℓ_m hℓm n (adv.C.stateQ n)))))).comp
              prep01).eval.applyState
            (joinState (zeroState (ℓ_m n + ℓ_m n)) (adv.C.initState n))))) = _
    simp only [QProg.eval_comp, CPTPChannel.comp_applyState]
    rw [hdrop0, hprep01, classicalOracleStep_applyState_joinState_basisState,
      splitBitsEquiv_appendBits]
    have hbit_sel :
        (if b = true then bit1 else bit0) =
        (bitEquiv (finCongr (congrFun h1_m n).symm)) (fun _ : Fin 1 => b) := by
      cases b <;> rfl
    rw [hbit_sel]
    dsimp only [wrapChal]
    rw [eval_liftAndWrap_joinState, hpad0, hdrop0,
      TwoPhaseOracleAdversary.eval_compileRounds_applyState _ _ _ _ (fun _ => O_all)
        (fun _ => hEncOk),
      TwoPhaseOracleAdversary.eval_compileRounds_applyState _ _ _ _ (fun _ => O_all)
        (fun _ => hEncOk)]
    have hchal_fn :
        (fun mm => (fanoutWrapProg (t n) chalP).eval.applyState
          (joinState (basisState mm)
            (tensorPowQubits (t n)
              (S1.encState n p1.1 ((bitEquiv (finCongr (congrFun h1_m n).symm)) fun _ => b))))) =
        (fun mm => tensorPowQubits (t n)
          (allRealChalCt S1 h1_m D S_re h1_re ℓ_m hℓm n p1.1 (ekPairsFn n) b mm)) := by
      funext mm
      rw [eval_fanoutWrapProg_tensorPow]
      exact congrArg (tensorPowQubits (t n))
        (eval_chalSimProg_joinState S1 h1_m D S_re h1_re ℓ_m hℓm ekPairsFn n p1.1 b mm)
    rw [hchal_fn]
    congr 1; congr 1; congr 1
    have hre_pre := reindex_finCongr_rfl_applyState
      (expMMState_eq S1 h1_m D S_re h1_re ℓ_m hℓm n (adv.C.stateQ n))
      ((adv.C.preFinish n).eval.applyState
        (TwoPhaseOracleAdversary.runRounds (adv.C.q₁ n) (adv.C.preStep n) (adv.C.preMerge n)
          (fun _ => O_all) (adv.C.initState n)))
    exact congrArg (classicalOracleStep (stateQ := adv.C.stateQ n) _).applyState hre_pre
  have hrunF := hrun false
  have hrunT := hrun true
  simp only [Bool.false_eq_true, ↓reduceIte] at hrunF
  simp only [↓reduceIte] at hrunT
  exact congrArg₂ (fun x y : ℝ => (1 / 2 : ℝ) * x + (1 / 2 : ℝ) * y)
    ((hpir false _).trans (congrArg _ hrunF))
    ((hpir true _).trans (congrArg _ hrunT))

/-! ### Main Result: Construction 1 Security and Theorem 3.7 (`thm:expansion`) -/

/-- Construction 1 (`expandedScheme`) satisfies reusable `t → t'` uncloneable security whenever
`S1` is a `t → t'` uncloneable bit, `D` is a correct & secure DQRE, and `S_re` is a reusable
IND-CPA secure SKE with non-empty message space (`∀ n, 1 ≤ S_re.ℓ_m n`). -/
theorem expandedScheme_isReusableUncloneable
    (S1 : QuantumEncScheme) (t t' : ℕ → ℕ) (h1_sec : S1.IsUncloneableBit t t')
    (D : DQRE) (hD_corr : D.IsCorrect) (hD_sec : D.IsSecure)
    (S_re : QuantumEncScheme) (h1_re : ∀ n, 1 ≤ S_re.ℓ_m n) (hre : S_re.IsReusableINDCPA)
    (ℓ_m : ℕ → ℕ) (hℓm : PolynomiallyBounded ℓ_m)
    (ht : PolynomiallyBounded t) (ht' : PolynomiallyBounded t') :
    (expandedScheme S1 h1_sec.1 D S_re h1_re ℓ_m hℓm).IsReusableUncloneable t t' := by
  refine ⟨expandedScheme_isCorrect S1 h1_sec.1 D hD_corr S_re h1_re hre.1 ℓ_m hℓm,
    fun adv => ?_⟩
  -- Step A (DQRE hybrid): `|cloneProb - hybWinProb| ≤ ε₁`.
  obtain ⟨ε₁, hε₁, hbd₁⟩ := abs_cloneProb_sub_hybWinProb_le_negl S1 h1_sec.1 h1_sec.2.1 D hD_sec
    S_re h1_re ℓ_m t t' hℓm ht ht' adv
  -- Step B (IND-CPA hybrid): `|hybWinProb - allRealWinProb| ≤ ε₂`.
  obtain ⟨ε₂, hε₂, hbd₂⟩ := abs_hybWinProb_sub_allRealWinProb_le_negl S1 h1_sec.1 D S_re h1_re hre
    ℓ_m t t' hℓm ht ht' adv
  -- Step C (Averaging over `S_re` key pairs + one-time security of `S1`):
  let KeysTy (n : ℕ) := Fin (S1.ℓ_dk n) →
    ((Fin (S_re.ℓ_ek n) → Bool) × (Fin (S_re.ℓ_dk n) → Bool)) ×
    ((Fin (S_re.ℓ_ek n) → Bool) × (Fin (S_re.ℓ_dk n) → Bool))
  let keyVal (n : ℕ) (keys : KeysTy n) : ℝ :=
    ∑ p1 : (Fin (S1.ℓ_ek n) → Bool) × (Fin (S1.ℓ_dk n) → Bool), (S1.genDist n p1).toReal *
      (let K := expandedKeyMap S1 S_re n p1 keys
       let ekPairs := fun i => ((keys i).1.1, (keys i).2.1)
       (1 / 2 : ℝ) * piratesWinProb adv n K.2 false
          (adv.C.runTwoPhase n (allRealEncOracle S1 h1_sec.1 D S_re h1_re ℓ_m hℓm n ekPairs)
            (fun mm => tensorPowQubits (t n)
              (allRealChalCt S1 h1_sec.1 D S_re h1_re ℓ_m hℓm n p1.1 ekPairs false mm))) +
       (1 / 2 : ℝ) * piratesWinProb adv n K.2 true
          (adv.C.runTwoPhase n (allRealEncOracle S1 h1_sec.1 D S_re h1_re ℓ_m hℓm n ekPairs)
            (fun mm => tensorPowQubits (t n)
              (allRealChalCt S1 h1_sec.1 D S_re h1_re ℓ_m hℓm n p1.1 ekPairs true mm))))
  have hpick : ∀ n, ∃ keys : KeysTy n,
      allRealWinProb S1 h1_sec.1 D S_re h1_re ℓ_m hℓm adv n ≤ keyVal n keys := by
    intro n
    have hne : (Finset.univ : Finset (KeysTy n)).Nonempty :=
      ⟨fun _ => ((fun _ => false, fun _ => false), (fun _ => false, fun _ => false)),
        Finset.mem_univ _⟩
    obtain ⟨kStar, _, hkMax⟩ := Finset.exists_max_image Finset.univ (keyVal n) hne
    refine ⟨kStar, ?_⟩
    have hrew : allRealWinProb S1 h1_sec.1 D S_re h1_re ℓ_m hℓm adv n =
        ∑ keys : KeysTy n,
          (prodPMF (ι := Fin (S1.ℓ_dk n)) (pairPMF (S_re.genDist n) (S_re.genDist n)) keys).toReal *
            keyVal n keys := by
      rw [allRealWinProb_sum]
      dsimp only [keyVal]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun keys _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p1 _ => ?_
      rw [pairPMF_toReal]; ring
    rw [hrew]
    calc ∑ keys : KeysTy n,
          (prodPMF (ι := Fin (S1.ℓ_dk n)) (pairPMF (S_re.genDist n) (S_re.genDist n)) keys).toReal *
            keyVal n keys
        ≤ ∑ keys : KeysTy n,
          (prodPMF (ι := Fin (S1.ℓ_dk n)) (pairPMF (S_re.genDist n) (S_re.genDist n)) keys).toReal *
            keyVal n kStar := Finset.sum_le_sum fun keys _ =>
          mul_le_mul_of_nonneg_left (hkMax keys (Finset.mem_univ _)) ENNReal.toReal_nonneg
      _ = (∑ keys : KeysTy n,
            (prodPMF (ι := Fin (S1.ℓ_dk n))
              (pairPMF (S_re.genDist n) (S_re.genDist n)) keys).toReal) * keyVal n kStar :=
          (Finset.sum_mul _ _ _).symm
      _ = keyVal n kStar := by rw [sum_pmf_toReal, one_mul]
  choose keysStar hAvg using hpick
  let adv1 := oneTimeCloneAdv S1 h1_sec.1 D S_re h1_re ℓ_m t t' hℓm ht ht' adv keysStar
  obtain ⟨ε₃, hε₃, hbd₃⟩ := h1_sec.2.2 adv1 rfl rfl
  refine ⟨fun n => ε₁ n + ε₂ n + ε₃ n, (hε₁.add hε₂).add hε₃, fun n => ?_⟩
  have h1 := hbd₁ n
  have h2 := hbd₂ n
  have h3 := hbd₃ n
  have h4 := hAvg n
  have h5 := cloneProb_oneTimeCloneAdv_eq S1 h1_sec.1 D S_re h1_re ℓ_m t t' hℓm ht ht'
    adv keysStar n
  have h1' : (expandedScheme S1 h1_sec.1 D S_re h1_re ℓ_m hℓm).cloneProb adv n -
      hybWinProb S1 h1_sec.1 D S_re h1_re ℓ_m hℓm adv n ≤ (ε₁ n : ℝ) :=
    le_trans (le_abs_self _) h1
  have h2' : hybWinProb S1 h1_sec.1 D S_re h1_re ℓ_m hℓm adv n -
      allRealWinProb S1 h1_sec.1 D S_re h1_re ℓ_m hℓm adv n ≤ (ε₂ n : ℝ) :=
    le_trans (le_abs_self _) h2
  have h3' : keyVal n (keysStar n) ≤ 1 / 2 + (ε₃ n : ℝ) := by
    dsimp only [keyVal]
    rw [← h5]; exact h3
  have hcast : ((ε₁ n + ε₂ n + ε₃ n : ℝ≥0) : ℝ) = (ε₁ n : ℝ) + (ε₂ n : ℝ) + (ε₃ n : ℝ) := by
    push_cast; ring
  linarith

/-- **Theorem 3.7 (`thm:expansion`, `main.tex` L521–606)**: Let `t(λ), t'(λ), ℓ_m(λ)` be
polynomials. Assuming the cited DCRE and DQRE existence theorems (`thm:dcre` and `thm:dqre` via
`cor_dqre`), if there exists a `t → t'` uncloneable bit and a reusable IND-CPA secure symmetric
encryption scheme (with non-empty message length `∀ n, 1 ≤ S_re.ℓ_m n`), then there exists a
reusable `t → t'` uncloneable symmetric encryption scheme for `ℓ_m(λ)`-bit messages. -/
theorem thm_expansion
    (hthm_dcre : (∃ S : QuantumEncScheme, S.IsReusableINDCPA) → DCREExists)
    (hthm_dqre : DCREExists → DQREExists)
    (t t' ℓ_m : ℕ → ℕ)
    (ht : PolynomiallyBounded t) (ht' : PolynomiallyBounded t') (hℓm : PolynomiallyBounded ℓ_m)
    (h1 : ∃ S1 : QuantumEncScheme, S1.IsUncloneableBit t t')
    (hSKE : ∃ S_re : QuantumEncScheme, (∀ n, 1 ≤ S_re.ℓ_m n) ∧ S_re.IsReusableINDCPA) :
    ∃ S : QuantumEncScheme, S.ℓ_m = ℓ_m ∧ S.IsReusableUncloneable t t' := by
  rcases h1 with ⟨S1, hS1⟩
  rcases hSKE with ⟨S_re, h1_re, hre⟩
  obtain ⟨D, hD_corr, hD_sec⟩ := cor_dqre hthm_dcre hthm_dqre ⟨S_re, hre⟩
  exact ⟨expandedScheme S1 hS1.1 D S_re h1_re ℓ_m hℓm, rfl,
    expandedScheme_isReusableUncloneable S1 t t' hS1 D hD_corr hD_sec S_re h1_re hre ℓ_m hℓm ht ht'⟩

end

end Papers.arxiv_2605_27647
