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

public import Papers.arxiv_2605_27647.PlaintextExpansion
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Construction 1: Plaintext-Expanded Reusable Uncloneable Encryption (`expandedScheme`)

Formalizes Construction 1 (`main.tex` L527–556) of Bartusek–Goldin, *"A Note on Boosting
Uncloneable Encryption in Microcrypt"* (`arXiv:2605.27647`), together with exact product-PMF
key-generation characterization, ciphertext factorization through `DQRE.encodeWithRefProg`, and
perfect correctness (`expandedScheme_isCorrect`).

## Main definitions

* `prodPMF`, `pairPMF`: finite product and pair `PMF` constructors with `foldTensorStates`
  mixture commutation.
* `expCLabLen`, `expPrefixW`, `expLabScheme`.
* `encSlotPairProg`, `decSlotPairProg`, `encWrapLabelsProg`, `decUnwrapLabelsProg`.
* `expandedKeyMap`, `expandedScheme`: Construction 1 (`main.tex` L527–556).

## Main results

* `foldTensorStates_mixState`, `sum_pmf_map_toReal`.
* `expandedScheme_genDist_eq`, `expandedScheme_encState_eq`, `expandedScheme_isCorrect`.
-/

namespace Papers.arxiv_2605_27647

open scoped Matrix ComplexOrder BigOperators NNReal ENNReal Kronecker
open Matrix Cslib Cslib.Quantum Cslib.Crypto Cslib.Probability

public section

/-! ### Construction 1 Parameter Helpers (`expCLabLen`, `expPrefixW`, `expLabScheme`) -/

/-- Classical DQRE label width `cL(λ)` for Construction 1 (`main.tex` L543). -/
@[expose]
def expCLabLen (S1 : QuantumEncScheme) (h1_m : S1.ℓ_m = fun _ => 1) (D : DQRE)
    (ℓ_m : ℕ → ℕ) (n : ℕ) : ℕ :=
  D.cLabLen n (expSize S1 h1_m ℓ_m n) (S1.ℓ_ct n) (S1.ℓ_dk n) (ℓ_m n)

/-- Expansion of `expCLabLen` in terms of `D.cLabLen`. -/
theorem expCLabLen_eq (S1 : QuantumEncScheme) (h1_m : S1.ℓ_m = fun _ => 1) (D : DQRE)
    (ℓ_m : ℕ → ℕ) (n : ℕ) :
    expCLabLen S1 h1_m D ℓ_m n =
      D.cLabLen n (constMsgTemplate S1 h1_m ℓ_m n).fixParamCost
        (S1.ℓ_ct n) (S1.ℓ_dk n) (ℓ_m n) := rfl

/-- Polynomial bound on `expCLabLen`. -/
theorem polyExpCLabLen (S1 : QuantumEncScheme) (h1_m : S1.ℓ_m = fun _ => 1) (D : DQRE)
    (ℓ_m : ℕ → ℕ) (hℓm : PolynomiallyBounded ℓ_m) :
    PolynomiallyBounded (expCLabLen S1 h1_m D ℓ_m) :=
  D.polyCLab _ _ _ _ (polyExpSize S1 h1_m ℓ_m hℓm) S1.polyCt S1.polyDk hℓm

/-- DQRE prefix width `hatCLen + ℓ_ct^1 * qLabQ` (for `(Ĉ, ρ̂)`) in Construction 1. -/
@[expose]
def expPrefixW (S1 : QuantumEncScheme) (h1_m : S1.ℓ_m = fun _ => 1) (D : DQRE)
    (ℓ_m : ℕ → ℕ) (n : ℕ) : ℕ :=
  D.hatCLen n (expSize S1 h1_m ℓ_m n) (S1.ℓ_ct n) (S1.ℓ_dk n) (ℓ_m n) +
    S1.ℓ_ct n * D.qLabQ n (expSize S1 h1_m ℓ_m n) (S1.ℓ_ct n) (S1.ℓ_dk n) (ℓ_m n)

/-- Expansion of `expPrefixW` as `hatCLen + ℓ_ct^1 * qLabQ`. -/
theorem expPrefixW_eq (S1 : QuantumEncScheme) (h1_m : S1.ℓ_m = fun _ => 1) (D : DQRE)
    (ℓ_m : ℕ → ℕ) (n : ℕ) :
    expPrefixW S1 h1_m D ℓ_m n =
      D.hatCLen n (constMsgTemplate S1 h1_m ℓ_m n).fixParamCost
          (S1.ℓ_ct n) (S1.ℓ_dk n) (ℓ_m n) +
        S1.ℓ_ct n * D.qLabQ n (constMsgTemplate S1 h1_m ℓ_m n).fixParamCost
          (S1.ℓ_ct n) (S1.ℓ_dk n) (ℓ_m n) := rfl

/-- Polynomial bound on `expPrefixW`. -/
theorem polyExpPrefixW (S1 : QuantumEncScheme) (h1_m : S1.ℓ_m = fun _ => 1) (D : DQRE)
    (ℓ_m : ℕ → ℕ) (hℓm : PolynomiallyBounded ℓ_m) :
    PolynomiallyBounded (expPrefixW S1 h1_m D ℓ_m) :=
  (D.polyHatC _ _ _ _ (polyExpSize S1 h1_m ℓ_m hℓm) S1.polyCt S1.polyDk hℓm).add
    (S1.polyCt.mul (D.polyQLabQ _ _ _ _ (polyExpSize S1 h1_m ℓ_m hℓm) S1.polyCt S1.polyDk hℓm))

/-- Reusable SKE expanded via `repeatBits` to encrypt `expCLabLen`-bit DQRE classical labels. -/
@[expose]
noncomputable def expLabScheme (S1 : QuantumEncScheme) (h1_m : S1.ℓ_m = fun _ => 1) (D : DQRE)
    (S_re : QuantumEncScheme) (h1_re : ∀ n, 1 ≤ S_re.ℓ_m n)
    (ℓ_m : ℕ → ℕ) (hℓm : PolynomiallyBounded ℓ_m) : QuantumEncScheme :=
  S_re.repeatBits h1_re (expCLabLen S1 h1_m D ℓ_m) (polyExpCLabLen S1 h1_m D ℓ_m hℓm)

/-- Key-generation distribution of `expLabScheme` equals that of `S_re`. -/
theorem expLabScheme_genDist (S1 : QuantumEncScheme) (h1_m : S1.ℓ_m = fun _ => 1) (D : DQRE)
    (S_re : QuantumEncScheme) (h1_re : ∀ n, 1 ≤ S_re.ℓ_m n)
    (ℓ_m : ℕ → ℕ) (hℓm : PolynomiallyBounded ℓ_m) (n : ℕ) :
    (expLabScheme S1 h1_m D S_re h1_re ℓ_m hℓm).genDist n = S_re.genDist n := by
  dsimp only [expLabScheme]; exact S_re.repeatBits_genDist h1_re _ _ n

/-! ### Key-Generation, Encryption, and Decryption Routing Gadgets for Construction 1 -/

/-- Wire bijection routing `(b, ((ek0, dk0), (ek1, dk1))) ↦ ((ek0, ek1), (b, (dk0, dk1)))`. -/
def genRouteBitEquiv (ekW dkW : ℕ) :
    Fin (1 + ((ekW + dkW) + (ekW + dkW))) ≃ Fin ((ekW + ekW) + (1 + (dkW + dkW))) :=
  let e1 : Fin (1 + ((ekW + dkW) + (ekW + dkW))) ≃
      (Fin 1 ⊕ ((Fin ekW ⊕ Fin dkW) ⊕ (Fin ekW ⊕ Fin dkW))) :=
    finSumFinEquiv.symm.trans
      (Equiv.sumCongr (Equiv.refl _)
        (finSumFinEquiv.symm.trans (Equiv.sumCongr finSumFinEquiv.symm finSumFinEquiv.symm)))
  let e2 : (Fin 1 ⊕ ((Fin ekW ⊕ Fin dkW) ⊕ (Fin ekW ⊕ Fin dkW))) ≃
      ((Fin ekW ⊕ Fin ekW) ⊕ (Fin 1 ⊕ (Fin dkW ⊕ Fin dkW))) :=
    { toFun
        | Sum.inl b => Sum.inr (Sum.inl b)
        | Sum.inr (Sum.inl (Sum.inl e0)) => Sum.inl (Sum.inl e0)
        | Sum.inr (Sum.inl (Sum.inr d0)) => Sum.inr (Sum.inr (Sum.inl d0))
        | Sum.inr (Sum.inr (Sum.inl e1)) => Sum.inl (Sum.inr e1)
        | Sum.inr (Sum.inr (Sum.inr d1)) => Sum.inr (Sum.inr (Sum.inr d1))
      invFun
        | Sum.inl (Sum.inl e0) => Sum.inr (Sum.inl (Sum.inl e0))
        | Sum.inl (Sum.inr e1) => Sum.inr (Sum.inr (Sum.inl e1))
        | Sum.inr (Sum.inl b) => Sum.inl b
        | Sum.inr (Sum.inr (Sum.inl d0)) => Sum.inr (Sum.inl (Sum.inr d0))
        | Sum.inr (Sum.inr (Sum.inr d1)) => Sum.inr (Sum.inr (Sum.inr d1))
      left_inv := fun x => by rcases x with b | ((e0 | d0) | (e1 | d1)) <;> rfl
      right_inv := fun y => by rcases y with (e0 | e1) | (b | (d0 | d1)) <;> rfl }
  let e3 : ((Fin ekW ⊕ Fin ekW) ⊕ (Fin 1 ⊕ (Fin dkW ⊕ Fin dkW))) ≃
      Fin ((ekW + ekW) + (1 + (dkW + dkW))) :=
    (Equiv.sumCongr finSumFinEquiv
      ((Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv)).trans finSumFinEquiv
  (e1.trans e2).trans e3

/-- Per-bit key selection `QProg`: given `(b, ((ek0, dk0), (ek1, dk1)))`, outputs
`((ek0, ek1), if b then dk1 else dk0)`. -/
def genRouteBitProg (ekW dkW : ℕ) :
    QProg (1 + ((ekW + dkW) + (ekW + dkW))) ((ekW + ekW) + dkW) :=
  (QProg.reindex (genRouteBitEquiv ekW dkW)).comp
    ((QProg.id (ekW + ekW)).tensor (QProg.cswapSelect dkW))

theorem eval_genRouteBitProg_basisState {ekW dkW : ℕ} (b : Bool)
    (ek0 ek1 : Fin ekW → Bool) (dk0 dk1 : Fin dkW → Bool) :
    (genRouteBitProg ekW dkW).eval.applyState
        (joinState (basisState (fun _ : Fin 1 => b))
          (joinState (basisState (appendBits ek0 dk0)) (basisState (appendBits ek1 dk1)))) =
      joinState (basisState (appendBits ek0 ek1)) (basisState (if b then dk1 else dk0)) := by
  have hre : (QProg.reindex (genRouteBitEquiv ekW dkW)).eval.applyState
      (joinState (basisState (fun _ : Fin 1 => b))
        (joinState (basisState (appendBits ek0 dk0)) (basisState (appendBits ek1 dk1)))) =
      joinState (basisState (appendBits ek0 ek1))
        (joinState (basisState (fun _ : Fin 1 => b))
          (joinState (basisState dk0) (basisState dk1))) := by
    simp only [joinState_basisState, QProg.eval_reindex_basisState]
    congr 1; ext i
    rw [bitEquiv_apply]
    revert i
    refine Fin.addCases (fun j => ?_) (fun j => ?_)
    · rw [appendBits_fst]
      revert j
      refine Fin.addCases (fun u => ?_) (fun u => ?_)
      · simp only [genRouteBitEquiv, Equiv.symm_trans_apply, Equiv.symm_symm,
          Equiv.sumCongr_symm, Equiv.sumCongr_apply, Equiv.refl_symm,
          Sum.map_inl, Sum.map_inr, Equiv.coe_fn_symm_mk, finSumFinEquiv_symm_apply_castAdd,
          finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, appendBits_fst, appendBits_snd]
      · simp only [genRouteBitEquiv, Equiv.symm_trans_apply, Equiv.symm_symm,
          Equiv.sumCongr_symm, Equiv.sumCongr_apply, Equiv.refl_symm,
          Sum.map_inl, Sum.map_inr, Equiv.coe_fn_symm_mk, finSumFinEquiv_symm_apply_castAdd,
          finSumFinEquiv_symm_apply_natAdd, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
          appendBits_fst, appendBits_snd]
    · rw [appendBits_snd]
      revert j
      refine Fin.addCases (fun u => ?_) (fun u => ?_)
      · simp only [genRouteBitEquiv, Equiv.symm_trans_apply, Equiv.symm_symm,
          Equiv.sumCongr_symm, Equiv.sumCongr_apply, Equiv.refl_symm, Equiv.refl_apply,
          Sum.map_inl, Sum.map_inr, Equiv.coe_fn_symm_mk, finSumFinEquiv_symm_apply_castAdd,
          finSumFinEquiv_symm_apply_natAdd, finSumFinEquiv_apply_left, appendBits_fst]
      · rw [appendBits_snd]
        revert u
        refine Fin.addCases (fun v => ?_) (fun v => ?_)
        · simp only [genRouteBitEquiv, Equiv.symm_trans_apply, Equiv.symm_symm,
            Equiv.sumCongr_symm, Equiv.sumCongr_apply, Equiv.refl_symm,
            Sum.map_inl, Sum.map_inr, Equiv.coe_fn_symm_mk, finSumFinEquiv_symm_apply_castAdd,
            finSumFinEquiv_symm_apply_natAdd, finSumFinEquiv_apply_left,
            finSumFinEquiv_apply_right, appendBits_fst, appendBits_snd]
        · simp only [genRouteBitEquiv, Equiv.symm_trans_apply, Equiv.symm_symm,
            Equiv.sumCongr_symm, Equiv.sumCongr_apply, Equiv.refl_symm,
            Sum.map_inr, Equiv.coe_fn_symm_mk, finSumFinEquiv_symm_apply_natAdd,
            finSumFinEquiv_apply_right, appendBits_snd]
  simp only [genRouteBitProg, QProg.eval_comp, CPTPChannel.comp_applyState, hre,
    QProg.eval_tensor_joinState, QProg.eval_id, CPTPChannel.id_applyState,
    QProg.eval_cswapSelect_joinState]
  cases b <;> rfl

/-- Wire bijection pairing `((allEk, activeDk), (dk1_a, dk1_b))` to
`((allEk, dk1_a), (activeDk, dk1_b))`. -/
def genFinEquiv (a b c : ℕ) : Fin ((a + b) + (c + c)) ≃ Fin ((a + c) + (b + c)) :=
  let e1 := finSumFinEquiv.symm.trans (Equiv.sumCongr finSumFinEquiv.symm finSumFinEquiv.symm)
  let e2 : (Fin a ⊕ Fin b) ⊕ (Fin c ⊕ Fin c) ≃ (Fin a ⊕ Fin c) ⊕ (Fin b ⊕ Fin c) :=
    { toFun
        | Sum.inl (Sum.inl x) => Sum.inl (Sum.inl x)
        | Sum.inl (Sum.inr y) => Sum.inr (Sum.inl y)
        | Sum.inr (Sum.inl z1) => Sum.inl (Sum.inr z1)
        | Sum.inr (Sum.inr z2) => Sum.inr (Sum.inr z2)
      invFun
        | Sum.inl (Sum.inl x) => Sum.inl (Sum.inl x)
        | Sum.inl (Sum.inr z1) => Sum.inr (Sum.inl z1)
        | Sum.inr (Sum.inl y) => Sum.inl (Sum.inr y)
        | Sum.inr (Sum.inr z2) => Sum.inr (Sum.inr z2)
      left_inv := fun x => by rcases x with (x | y) | (z1 | z2) <;> rfl
      right_inv := fun y => by rcases y with (x | z1) | (y | z2) <;> rfl }
  let e3 := (Equiv.sumCongr finSumFinEquiv finSumFinEquiv).trans finSumFinEquiv
  (e1.trans e2).trans e3

theorem eval_reindex_genFinEquiv_basisState {a b c : ℕ}
    (x : Fin a → Bool) (y : Fin b → Bool) (z1 z2 : Fin c → Bool) :
    (QProg.reindex (genFinEquiv a b c)).eval.applyState
        (basisState (appendBits (appendBits x y) (appendBits z1 z2))) =
      basisState (appendBits (appendBits x z1) (appendBits y z2)) := by
  rw [QProg.eval_reindex_basisState]; congr 1; ext i; rw [bitEquiv_apply]
  revert i
  refine Fin.addCases (fun j => ?_) (fun j => ?_)
  · rw [appendBits_fst]
    revert j
    refine Fin.addCases (fun u => ?_) (fun u => ?_)
    · simp [genFinEquiv, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_apply_left,
        appendBits_fst]
    · simp [genFinEquiv, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
        finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, appendBits_fst, appendBits_snd]
  · rw [appendBits_snd]
    revert j
    refine Fin.addCases (fun u => ?_) (fun u => ?_)
    · simp only [genFinEquiv, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.sumCongr_symm,
        Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.coe_fn_symm_mk,
        finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
        finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, appendBits_fst, appendBits_snd]
    · simp only [genFinEquiv, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.sumCongr_symm,
        Equiv.sumCongr_apply, Sum.map_inr, Equiv.coe_fn_symm_mk,
        finSumFinEquiv_symm_apply_natAdd, finSumFinEquiv_apply_right, appendBits_snd]

/-- Wire bijection routing `(((ekAll, (dk1_a, dk1_b)), m), q) ↦ ((ekAll, dk1_a), ((m, dk1_b), q))`.
-/
def encSplitKeyMsgEquiv (ekAll ℓ mW qW : ℕ) :
    Fin (((ekAll + (ℓ + ℓ)) + mW) + qW) ≃ Fin ((ekAll + ℓ) + ((mW + ℓ) + qW)) :=
  let e1 : Fin (((ekAll + (ℓ + ℓ)) + mW) + qW) ≃
      (((Fin ekAll ⊕ (Fin ℓ ⊕ Fin ℓ)) ⊕ Fin mW) ⊕ Fin qW) :=
    finSumFinEquiv.symm.trans
      (Equiv.sumCongr
        (finSumFinEquiv.symm.trans
          (Equiv.sumCongr
            (finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv.symm))
            (Equiv.refl _)))
        (Equiv.refl _))
  let e2 : (((Fin ekAll ⊕ (Fin ℓ ⊕ Fin ℓ)) ⊕ Fin mW) ⊕ Fin qW) ≃
      ((Fin ekAll ⊕ Fin ℓ) ⊕ ((Fin mW ⊕ Fin ℓ) ⊕ Fin qW)) :=
    { toFun
        | Sum.inl (Sum.inl (Sum.inl e)) => Sum.inl (Sum.inl e)
        | Sum.inl (Sum.inl (Sum.inr (Sum.inl d1))) => Sum.inl (Sum.inr d1)
        | Sum.inl (Sum.inl (Sum.inr (Sum.inr d2))) => Sum.inr (Sum.inl (Sum.inr d2))
        | Sum.inl (Sum.inr m) => Sum.inr (Sum.inl (Sum.inl m))
        | Sum.inr q => Sum.inr (Sum.inr q)
      invFun
        | Sum.inl (Sum.inl e) => Sum.inl (Sum.inl (Sum.inl e))
        | Sum.inl (Sum.inr d1) => Sum.inl (Sum.inl (Sum.inr (Sum.inl d1)))
        | Sum.inr (Sum.inl (Sum.inl m)) => Sum.inl (Sum.inr m)
        | Sum.inr (Sum.inl (Sum.inr d2)) => Sum.inl (Sum.inl (Sum.inr (Sum.inr d2)))
        | Sum.inr (Sum.inr q) => Sum.inr q
      left_inv := fun x => by rcases x with (((e | (d1 | d2)) | m) | q) <;> rfl
      right_inv := fun y => by rcases y with ((e | d1) | ((m | d2) | q)) <;> rfl }
  let e3 : ((Fin ekAll ⊕ Fin ℓ) ⊕ ((Fin mW ⊕ Fin ℓ) ⊕ Fin qW)) ≃
      Fin ((ekAll + ℓ) + ((mW + ℓ) + qW)) :=
    (Equiv.sumCongr finSumFinEquiv
      ((Equiv.sumCongr finSumFinEquiv (Equiv.refl _)).trans finSumFinEquiv)).trans finSumFinEquiv
  (e1.trans e2).trans e3

/-- Wire bijection routing `((a, b), (pref, c)) ↦ (pref, ((a, b), c))`. -/
def liftPrefixEquiv (a b pref c : ℕ) :
    Fin ((a + b) + (pref + c)) ≃ Fin (pref + ((a + b) + c)) :=
  let e1 := finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv.symm)
  let e2 : Fin (a + b) ⊕ (Fin pref ⊕ Fin c) ≃ Fin pref ⊕ (Fin (a + b) ⊕ Fin c) :=
    { toFun
        | Sum.inl ab => Sum.inr (Sum.inl ab)
        | Sum.inr (Sum.inl p) => Sum.inl p
        | Sum.inr (Sum.inr x) => Sum.inr (Sum.inr x)
      invFun
        | Sum.inl p => Sum.inr (Sum.inl p)
        | Sum.inr (Sum.inl ab) => Sum.inl ab
        | Sum.inr (Sum.inr x) => Sum.inr (Sum.inr x)
      left_inv := fun x => by rcases x with ab | (p | c) <;> rfl
      right_inv := fun y => by rcases y with p | (ab | c) <;> rfl }
  let e3 := (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv
  (e1.trans e2).trans e3

theorem eval_reindex_liftPrefixEquiv_joinState {a b pref c : ℕ}
    (ρ : QubitState (a + b)) (σ : QubitState pref) (τ : QubitState c) :
    (QProg.reindex (liftPrefixEquiv a b pref c)).eval.applyState (joinState ρ (joinState σ τ)) =
      joinState σ (joinState ρ τ) := by
  apply DensityState.ext; ext u v
  simp only [QProg.eval_reindex, CPTPChannel.reindex_applyState, reindexState_mat, submatrix_apply,
    joinState_mat, kroneckerMap_apply]
  have hsp : ∀ z : Fin (pref + ((a + b) + c)) → Bool,
      let w := (bitEquiv (liftPrefixEquiv a b pref c)).symm z
      (splitBitsEquiv (a + b) (pref + c) w).1 =
        (splitBitsEquiv (a + b) c (splitBitsEquiv pref ((a + b) + c) z).2).1 ∧
      (splitBitsEquiv pref c (splitBitsEquiv (a + b) (pref + c) w).2).1 =
        (splitBitsEquiv pref ((a + b) + c) z).1 ∧
      (splitBitsEquiv pref c (splitBitsEquiv (a + b) (pref + c) w).2).2 =
        (splitBitsEquiv (a + b) c (splitBitsEquiv pref ((a + b) + c) z).2).2 := by
    intro z; refine ⟨?_, ?_, ?_⟩ <;> ext i
    · simp [bitEquiv_symm_apply, liftPrefixEquiv,
        finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
    · simp [bitEquiv_symm_apply, liftPrefixEquiv,
        finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
        finSumFinEquiv_apply_left]
    · simp [bitEquiv_symm_apply, liftPrefixEquiv,
        finSumFinEquiv_symm_apply_natAdd,
        finSumFinEquiv_apply_right]
  rcases hsp u with ⟨hu1, hu2, hu3⟩
  rcases hsp v with ⟨hv1, hv2, hv3⟩
  rw [hu1, hu2, hu3, hv1, hv2, hv3]; ring

/-- Wire bijection routing `((ek0, ek1), (m0, m1)) ↦ ((ek0, m0), (ek1, m1))`. -/
def encSlotEquiv (ekW cL : ℕ) :
    Fin ((ekW + ekW) + (cL + cL)) ≃ Fin ((ekW + cL) + (ekW + cL)) :=
  genFinEquiv ekW ekW cL

/-- Single-bit label-pair encryption `QProg`: given `(((ek0, ek1), b), lab)`, places `lab` in
slot `b` and `0^{cL}` in slot `!b` via `cswapPair`, then encrypts both slots under `ek0` and `ek1`.
-/
def encSlotPairProg (S_lab : QuantumEncScheme) (n : ℕ) :
    QProg (((S_lab.ℓ_ek n + S_lab.ℓ_ek n) + 1) + S_lab.ℓ_m n) (S_lab.ℓ_ct n + S_lab.ℓ_ct n) :=
  let ekW := S_lab.ℓ_ek n
  let cL := S_lab.ℓ_m n
  let placeSlots : QProg (1 + cL) (cL + cL) :=
    ((QProg.appendZero (1 + cL) cL).comp (QProg.assocLR 1 cL cL)).comp (QProg.cswapPair cL)
  ((QProg.assocLR (ekW + ekW) 1 cL).comp ((QProg.id (ekW + ekW)).tensor placeSlots)).comp
    ((QProg.reindex (encSlotEquiv ekW cL)).comp ((S_lab.enc n).tensor (S_lab.enc n)))

theorem eval_encSlotPairProg_basisState (S_lab : QuantumEncScheme) (n : ℕ)
    (ek0 ek1 : Fin (S_lab.ℓ_ek n) → Bool) (b : Bool) (lab : Fin (S_lab.ℓ_m n) → Bool) :
    (encSlotPairProg S_lab n).eval.applyState
        (joinState (joinState (basisState (appendBits ek0 ek1)) (basisState (fun _ : Fin 1 => b)))
          (basisState lab)) =
      if b then
        joinState (S_lab.encState n ek0 (fun _ => false)) (S_lab.encState n ek1 lab)
      else
        joinState (S_lab.encState n ek0 lab) (S_lab.encState n ek1 (fun _ => false)) := by
  have hplace : (((QProg.appendZero (1 + S_lab.ℓ_m n) (S_lab.ℓ_m n)).comp
        (QProg.assocLR 1 (S_lab.ℓ_m n) (S_lab.ℓ_m n))).comp
        (QProg.cswapPair (S_lab.ℓ_m n))).eval.applyState
        (joinState (basisState (fun _ : Fin 1 => b)) (basisState lab)) =
      if b then joinState (basisState (fun _ => false)) (basisState lab)
      else joinState (basisState lab) (basisState (fun _ => false)) := by
    simp only [QProg.eval_comp, CPTPChannel.comp_applyState, QProg.eval_appendZero_applyState,
      zeroState_eq, QProg.eval_assocLR_joinState, QProg.eval_cswapPair_joinState]
  dsimp only [encSlotPairProg]
  rw [QProg.eval_comp, CPTPChannel.comp_applyState, QProg.eval_comp, CPTPChannel.comp_applyState,
    QProg.eval_comp, CPTPChannel.comp_applyState, QProg.eval_assocLR_joinState,
    QProg.eval_tensor_joinState, QProg.eval_id, CPTPChannel.id_applyState, hplace]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [joinState_basisState, joinState_basisState, encSlotEquiv,
      eval_reindex_genFinEquiv_basisState, ← joinState_basisState, QProg.eval_tensor_joinState,
      QuantumEncScheme.encState_eq, QuantumEncScheme.encState_eq]
  · simp only [↓reduceIte]
    rw [joinState_basisState, joinState_basisState, encSlotEquiv,
      eval_reindex_genFinEquiv_basisState, ← joinState_basisState, QProg.eval_tensor_joinState,
      QuantumEncScheme.encState_eq, QuantumEncScheme.encState_eq]

/-- Single-bit ciphertext-pair decryption `QProg`: given `((dk, b), (ct0, ct1))`, selects `ct_b`
via `cswapSelect` and runs `(S_lab.dec n).comp (QProg.dephase cL)`. -/
def decSlotPairProg (S_lab : QuantumEncScheme) (n : ℕ) :
    QProg ((S_lab.ℓ_dk n + 1) + (S_lab.ℓ_ct n + S_lab.ℓ_ct n)) (S_lab.ℓ_m n) :=
  ((QProg.assocLR (S_lab.ℓ_dk n) 1 (S_lab.ℓ_ct n + S_lab.ℓ_ct n)).comp
    ((QProg.id (S_lab.ℓ_dk n)).tensor (QProg.cswapSelect (S_lab.ℓ_ct n)))).comp
    ((S_lab.dec n).comp (QProg.dephase (S_lab.ℓ_m n)))

theorem eval_decSlotPairProg_joinState (S_lab : QuantumEncScheme) (n : ℕ)
    (dk : Fin (S_lab.ℓ_dk n) → Bool) (b : Bool) (ct0 ct1 : QubitState (S_lab.ℓ_ct n)) :
    (decSlotPairProg S_lab n).eval.applyState
        (joinState (joinState (basisState dk) (basisState (fun _ : Fin 1 => b)))
          (joinState ct0 ct1)) =
      (QProg.dephase (S_lab.ℓ_m n)).eval.applyState
        ((S_lab.dec n).eval.applyState (joinState (basisState dk) (if b then ct1 else ct0))) := by
  simp only [decSlotPairProg, QProg.eval_comp, CPTPChannel.comp_applyState,
    QProg.eval_assocLR_joinState, QProg.eval_tensor_joinState, QProg.eval_id,
    CPTPChannel.id_applyState, QProg.eval_cswapSelect_joinState]

/-- Wrap active classical labels output by a DQRE into encrypted label pairs
`{(ct_{i, false}, ct_{i, true})}_{i < ℓ}` (`main.tex` L543–545), leaving the DQRE prefix `(Ĉ, ρ̂)`
untouched. -/
@[expose]
def encWrapLabelsProg (S_lab : QuantumEncScheme) (n ℓ prefW : ℕ) :
    QProg ((ℓ * (S_lab.ℓ_ek n + S_lab.ℓ_ek n) + ℓ) + (prefW + ℓ * S_lab.ℓ_m n))
      (prefW + ℓ * (S_lab.ℓ_ct n + S_lab.ℓ_ct n)) :=
  let ekW := S_lab.ℓ_ek n
  let cL := S_lab.ℓ_m n
  let routeRight : QProg ((ℓ * (ekW + ekW) + ℓ) + ℓ * cL) (ℓ * (S_lab.ℓ_ct n + S_lab.ℓ_ct n)) :=
    ((((QProg.id (ℓ * (ekW + ekW))).tensor (QProg.reindex (finCongr (Nat.mul_one ℓ).symm))).tensor
        (QProg.id (ℓ * cL))).comp
      (QProg.reindex (interleaveTriplesEquiv ℓ (ekW + ekW) 1 cL))).comp
      (QProg.foldTensor ℓ fun _ => encSlotPairProg S_lab n)
  (QProg.reindex (liftPrefixEquiv (ℓ * (ekW + ekW)) ℓ prefW (ℓ * cL))).comp
    ((QProg.id prefW).tensor routeRight)

/-- Channel semantics of `(encWrapLabelsProg ...).fixParam p`. -/
theorem eval_encWrapLabelsProg_fixParam (S_lab : QuantumEncScheme) (n ℓ prefW : ℕ)
    (p : Fin (ℓ * (S_lab.ℓ_ek n + S_lab.ℓ_ek n) + ℓ) → Bool) :
    ((encWrapLabelsProg S_lab n ℓ prefW).fixParam p).eval =
      (((QProg.reindex (liftPrefixEquiv (ℓ * (S_lab.ℓ_ek n + S_lab.ℓ_ek n)) ℓ prefW
          (ℓ * S_lab.ℓ_m n))).comp
        ((QProg.id prefW).tensor
          (((((QProg.id (ℓ * (S_lab.ℓ_ek n + S_lab.ℓ_ek n))).tensor
                (QProg.reindex (finCongr (Nat.mul_one ℓ).symm))).tensor
              (QProg.id (ℓ * S_lab.ℓ_m n))).comp
            (QProg.reindex (interleaveTriplesEquiv ℓ (S_lab.ℓ_ek n + S_lab.ℓ_ek n) 1
              (S_lab.ℓ_m n)))).comp
            (QProg.foldTensor ℓ fun _ => encSlotPairProg S_lab n)))).fixParam p).eval := rfl

/-- Unwrap and decrypt active ciphertext slots `ct_{i, dk¹_i}` back into classical labels
`{lab_i}_{i < ℓ}` (`main.tex` L551), leaving the DQRE prefix `(Ĉ, ρ̂)` untouched. -/
@[expose]
def decUnwrapLabelsProg (S_lab : QuantumEncScheme) (n ℓ prefW : ℕ) :
    QProg ((ℓ * S_lab.ℓ_dk n + ℓ) + (prefW + ℓ * (S_lab.ℓ_ct n + S_lab.ℓ_ct n)))
      (prefW + ℓ * S_lab.ℓ_m n) :=
  let dkW := S_lab.ℓ_dk n
  let ctW := S_lab.ℓ_ct n
  let routeRight : QProg ((ℓ * dkW + ℓ) + ℓ * (ctW + ctW)) (ℓ * S_lab.ℓ_m n) :=
    ((((QProg.id (ℓ * dkW)).tensor (QProg.reindex (finCongr (Nat.mul_one ℓ).symm))).tensor
        (QProg.id (ℓ * (ctW + ctW)))).comp
      (QProg.reindex (interleaveTriplesEquiv ℓ dkW 1 (ctW + ctW)))).comp
      (QProg.foldTensor ℓ fun _ => decSlotPairProg S_lab n)
  (QProg.reindex (liftPrefixEquiv (ℓ * dkW) ℓ prefW (ℓ * (ctW + ctW)))).comp
    ((QProg.id prefW).tensor routeRight)

/-- Channel semantics of `(decUnwrapLabelsProg ...).fixParam p`. -/
theorem eval_decUnwrapLabelsProg_fixParam (S_lab : QuantumEncScheme) (n ℓ prefW : ℕ)
    (p : Fin (ℓ * S_lab.ℓ_dk n + ℓ) → Bool) :
    ((decUnwrapLabelsProg S_lab n ℓ prefW).fixParam p).eval =
      (((QProg.reindex (liftPrefixEquiv (ℓ * S_lab.ℓ_dk n) ℓ prefW
          (ℓ * (S_lab.ℓ_ct n + S_lab.ℓ_ct n)))).comp
        ((QProg.id prefW).tensor
          (((((QProg.id (ℓ * S_lab.ℓ_dk n)).tensor
                (QProg.reindex (finCongr (Nat.mul_one ℓ).symm))).tensor
              (QProg.id (ℓ * (S_lab.ℓ_ct n + S_lab.ℓ_ct n)))).comp
            (QProg.reindex (interleaveTriplesEquiv ℓ (S_lab.ℓ_dk n) 1
              (S_lab.ℓ_ct n + S_lab.ℓ_ct n)))).comp
            (QProg.foldTensor ℓ fun _ => decSlotPairProg S_lab n)))).fixParam p).eval := rfl

/-- Cost upper bound for `encWrapLabelsProg`. -/
theorem cost_encWrapLabelsProg_le (S_lab : QuantumEncScheme) (n ℓ prefW : ℕ) :
    (encWrapLabelsProg S_lab n ℓ prefW).cost ≤
      50 * (ℓ + 1) * (ℓ + 1) *
        (S_lab.ℓ_ek n + S_lab.ℓ_m n + S_lab.ℓ_ct n + (S_lab.enc n).cost + prefW + 1) := by
  dsimp only [encWrapLabelsProg]
  simp only [QProg.cost_comp, QProg.cost_reindex, QProg.cost_tensor, QProg.cost_id]
  set M := S_lab.ℓ_ek n + S_lab.ℓ_m n + S_lab.ℓ_ct n + (S_lab.enc n).cost + prefW + 1 with hM
  have hsp : (encSlotPairProg S_lab n).cost ≤ 15 * M := by
    simp only [encSlotPairProg, QProg.cost_comp, QProg.cost_assocLR, QProg.cost_tensor,
      QProg.cost_id, QProg.cost_appendZero, QProg.cost_cswapPair, QProg.cost_reindex]
    omega
  have hfold : (QProg.foldTensor ℓ fun _ => encSlotPairProg S_lab n).cost ≤
      15 * (ℓ * M) + 6 * (ℓ * ℓ * M) := by
    have hf := QProg.cost_foldTensor ℓ (fun _ => encSlotPairProg S_lab n)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hf
    have ha : ℓ * (encSlotPairProg S_lab n).cost ≤ 15 * (ℓ * M) := by
      calc ℓ * (encSlotPairProg S_lab n).cost ≤ ℓ * (15 * M) := Nat.mul_le_mul_left ℓ hsp
        _ = 15 * (ℓ * M) := by ring
    have hb : ℓ * (ℓ * (S_lab.ℓ_ek n + S_lab.ℓ_ek n + 1 + S_lab.ℓ_m n) +
        ℓ * (S_lab.ℓ_ct n + S_lab.ℓ_ct n)) ≤ 6 * (ℓ * ℓ * M) := by
      have h1 : ℓ * (S_lab.ℓ_ek n + S_lab.ℓ_ek n + 1 + S_lab.ℓ_m n) ≤ ℓ * (4 * M) :=
        Nat.mul_le_mul_left ℓ (by omega)
      have h2 : ℓ * (S_lab.ℓ_ct n + S_lab.ℓ_ct n) ≤ ℓ * (2 * M) :=
        Nat.mul_le_mul_left ℓ (by omega)
      calc ℓ * _ ≤ ℓ * (6 * (ℓ * M)) := Nat.mul_le_mul_left ℓ (by linarith)
        _ = 6 * (ℓ * ℓ * M) := by ring
    omega
  have hL : ℓ * (S_lab.ℓ_ek n + S_lab.ℓ_ek n) ≤ 2 * (ℓ * M) := by
    calc ℓ * _ ≤ ℓ * (2 * M) := Nat.mul_le_mul_left ℓ (by omega)
      _ = 2 * (ℓ * M) := by ring
  have hLm : ℓ * S_lab.ℓ_m n ≤ ℓ * M := Nat.mul_le_mul_left ℓ (by omega)
  have h1 : ℓ * M ≤ (ℓ + 1) * (ℓ + 1) * M := Nat.mul_le_mul_right M (by nlinarith)
  have h2 : ℓ * ℓ * M ≤ (ℓ + 1) * (ℓ + 1) * M := Nat.mul_le_mul_right M (by nlinarith)
  have h3 : M ≤ (ℓ + 1) * (ℓ + 1) * M := by
    simpa using Nat.mul_le_mul_right M (by nlinarith : 1 ≤ (ℓ + 1) * (ℓ + 1))
  have h4 : ℓ ≤ ℓ * M := Nat.le_mul_of_pos_right ℓ (by omega)
  have hgoal : 50 * (ℓ + 1) * (ℓ + 1) * M = 50 * ((ℓ + 1) * (ℓ + 1) * M) := by ring
  rw [hgoal]; omega

/-- Cost upper bound for `decUnwrapLabelsProg`. -/
theorem cost_decUnwrapLabelsProg_le (S_lab : QuantumEncScheme) (n ℓ prefW : ℕ) :
    (decUnwrapLabelsProg S_lab n ℓ prefW).cost ≤
      50 * (ℓ + 1) * (ℓ + 1) *
        (S_lab.ℓ_dk n + S_lab.ℓ_m n + S_lab.ℓ_ct n + (S_lab.dec n).cost + prefW + 1) := by
  dsimp only [decUnwrapLabelsProg]
  simp only [QProg.cost_comp, QProg.cost_reindex, QProg.cost_tensor, QProg.cost_id]
  set M := S_lab.ℓ_dk n + S_lab.ℓ_m n + S_lab.ℓ_ct n + (S_lab.dec n).cost + prefW + 1 with hM
  have hsp : (decSlotPairProg S_lab n).cost ≤ 12 * M := by
    simp only [decSlotPairProg, QProg.cost_comp, QProg.cost_assocLR, QProg.cost_tensor,
      QProg.cost_id, QProg.cost_cswapSelect, QProg.cost_dephase]
    omega
  have hfold : (QProg.foldTensor ℓ fun _ => decSlotPairProg S_lab n).cost ≤
      12 * (ℓ * M) + 6 * (ℓ * ℓ * M) := by
    have hf := QProg.cost_foldTensor ℓ (fun _ => decSlotPairProg S_lab n)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hf
    have ha : ℓ * (decSlotPairProg S_lab n).cost ≤ 12 * (ℓ * M) := by
      calc ℓ * (decSlotPairProg S_lab n).cost ≤ ℓ * (12 * M) := Nat.mul_le_mul_left ℓ hsp
        _ = 12 * (ℓ * M) := by ring
    have hb : ℓ * (ℓ * (S_lab.ℓ_dk n + 1 + (S_lab.ℓ_ct n + S_lab.ℓ_ct n)) + ℓ * S_lab.ℓ_m n) ≤
        6 * (ℓ * ℓ * M) := by
      have h1 : ℓ * (S_lab.ℓ_dk n + 1 + (S_lab.ℓ_ct n + S_lab.ℓ_ct n)) ≤ ℓ * (4 * M) :=
        Nat.mul_le_mul_left ℓ (by omega)
      have h2 : ℓ * S_lab.ℓ_m n ≤ ℓ * M := Nat.mul_le_mul_left ℓ (by omega)
      calc ℓ * _ ≤ ℓ * (5 * (ℓ * M)) := Nat.mul_le_mul_left ℓ (by linarith)
        _ ≤ 6 * (ℓ * ℓ * M) := by ring_nf; omega
    omega
  have hL : ℓ * S_lab.ℓ_dk n ≤ ℓ * M := Nat.mul_le_mul_left ℓ (by omega)
  have hLc : ℓ * (S_lab.ℓ_ct n + S_lab.ℓ_ct n) ≤ 2 * (ℓ * M) := by
    calc ℓ * _ ≤ ℓ * (2 * M) := Nat.mul_le_mul_left ℓ (by omega)
      _ = 2 * (ℓ * M) := by ring
  have h1 : ℓ * M ≤ (ℓ + 1) * (ℓ + 1) * M := Nat.mul_le_mul_right M (by nlinarith)
  have h2 : ℓ * ℓ * M ≤ (ℓ + 1) * (ℓ + 1) * M := Nat.mul_le_mul_right M (by nlinarith)
  have h3 : M ≤ (ℓ + 1) * (ℓ + 1) * M := by
    simpa using Nat.mul_le_mul_right M (by nlinarith : 1 ≤ (ℓ + 1) * (ℓ + 1))
  have h4 : ℓ ≤ ℓ * M := Nat.le_mul_of_pos_right ℓ (by omega)
  have hgoal : 50 * (ℓ + 1) * (ℓ + 1) * M = 50 * ((ℓ + 1) * (ℓ + 1) * M) := by ring
  rw [hgoal]; omega

/-- Action of `interleaveTriplesEquiv` on three `foldTensorStates`. -/
theorem eval_reindex_interleaveTriples_foldTensorStates {a b c : ℕ} (k : ℕ)
    (ρ : Fin k → QubitState a) (σ : Fin k → QubitState b) (τ : Fin k → QubitState c) :
    (QProg.reindex (interleaveTriplesEquiv k a b c)).eval.applyState
        (joinState (joinState (foldTensorStates k ρ) (foldTensorStates k σ))
          (foldTensorStates k τ)) =
      foldTensorStates k (fun i => joinState (joinState (ρ i) (σ i)) (τ i)) := by
  have h1 : (QProg.reindex (interleaveTriplesEquiv k a b c)).eval =
      (QProg.reindex (interleaveBlocksEquiv k (a + b) c)).eval.comp
        ((QProg.reindex (interleaveBlocksEquiv k a b)).tensor (QProg.id (k * c))).eval := by
    apply CPTPChannel.ext; ext M u v
    simp only [QProg.eval_reindex, QProg.eval_tensor, QProg.eval_id, CPTPChannel.tensor_id_right,
      CPTPChannel.comp_toLinearMap, LinearMap.comp_apply, CPTPChannel.reindex_toLinearMap_apply,
      CPTPChannel.onLeft_toLinearMap_apply, Equiv.symm_symm, Matrix.of_apply]
    have heq : ∀ z : Fin (k * ((a + b) + c)) → Bool,
        (splitBitsEquiv (k * a + k * b) (k * c)).symm
          ((bitEquiv (interleaveBlocksEquiv k a b)).symm
            (splitBitsEquiv (k * (a + b)) (k * c)
              ((bitEquiv (interleaveBlocksEquiv k (a + b) c)).symm z)).1,
           (splitBitsEquiv (k * (a + b)) (k * c)
              ((bitEquiv (interleaveBlocksEquiv k (a + b) c)).symm z)).2) =
          (bitEquiv (interleaveTriplesEquiv k a b c)).symm z := fun z => by
      ext i
      simp only [splitBitsEquiv_symm_apply, bitEquiv_symm_apply, interleaveTriplesEquiv_eq,
        Equiv.trans_apply, appendBits_apply, splitBitsEquiv_fst,
        splitBitsEquiv_snd]
      by_cases hi : i.val < k * a + k * b
      · simp only [hi, ↓reduceDIte]
        have h1' : finSumFinEquiv.symm i = Sum.inl ⟨i.val, hi⟩ := by
          have hcast : i = Fin.castAdd (k * c) ⟨i.val, hi⟩ := Fin.ext rfl
          conv_lhs => rw [hcast]
          exact finSumFinEquiv_symm_apply_castAdd ⟨i.val, hi⟩
        rw [h1']
        simp [finSumFinEquiv_apply_left]
      · simp only [hi, ↓reduceDIte]
        have h1' : finSumFinEquiv.symm i = Sum.inr ⟨i.val - (k * a + k * b), by
            have := i.isLt; omega⟩ := by
          have hnat : i = Fin.natAdd (k * a + k * b) ⟨i.val - (k * a + k * b), by
              have := i.isLt; omega⟩ := Fin.ext (by simp; omega)
          conv_lhs => rw [hnat]
          exact finSumFinEquiv_symm_apply_natAdd
            ⟨i.val - (k * a + k * b), by have := i.isLt; omega⟩
        rw [h1']
        simp [finSumFinEquiv_apply_right]
    rw [heq u, heq v]
  rw [h1, CPTPChannel.comp_applyState, QProg.eval_tensor_joinState,
    eval_reindex_interleaveBlocks_foldTensorStates, QProg.eval_id, CPTPChannel.id_applyState,
    eval_reindex_interleaveBlocks_foldTensorStates]

/-! ### Construction 1: `expandedScheme` (`main.tex` L527–556) -/

/-- Classical key-assembly map for Construction 1 (`main.tex` L530–535): given `p1 = (ek¹, dk¹)`
and `keys i = ((ek_{i, false}, dk_{i, false}), (ek_{i, true}, dk_{i, true}))`, outputs
`(ek^exp, dk^exp)`. -/
def expandedKeyMap (S1 S_re : QuantumEncScheme) (n : ℕ)
    (p1 : (Fin (S1.ℓ_ek n) → Bool) × (Fin (S1.ℓ_dk n) → Bool))
    (keys : Fin (S1.ℓ_dk n) →
      ((Fin (S_re.ℓ_ek n) → Bool) × (Fin (S_re.ℓ_dk n) → Bool)) ×
      ((Fin (S_re.ℓ_ek n) → Bool) × (Fin (S_re.ℓ_dk n) → Bool))) :
    (Fin (S1.ℓ_dk n * (S_re.ℓ_ek n + S_re.ℓ_ek n) + S1.ℓ_dk n) → Bool) ×
    (Fin (S1.ℓ_dk n * S_re.ℓ_dk n + S1.ℓ_dk n) → Bool) :=
  (appendBits (packBlocksEquiv (S1.ℓ_dk n) (S_re.ℓ_ek n + S_re.ℓ_ek n)
      (fun i => appendBits (keys i).1.1 (keys i).2.1)) p1.2,
   appendBits (packBlocksEquiv (S1.ℓ_dk n) (S_re.ℓ_dk n)
      (fun i => if p1.2 i then (keys i).2.2 else (keys i).1.2)) p1.2)

/-- First projection (`ek^exp`) of `expandedKeyMap`. -/
theorem expandedKeyMap_fst (S1 S_re : QuantumEncScheme) (n : ℕ)
    (p1 : (Fin (S1.ℓ_ek n) → Bool) × (Fin (S1.ℓ_dk n) → Bool))
    (keys : Fin (S1.ℓ_dk n) →
      ((Fin (S_re.ℓ_ek n) → Bool) × (Fin (S_re.ℓ_dk n) → Bool)) ×
      ((Fin (S_re.ℓ_ek n) → Bool) × (Fin (S_re.ℓ_dk n) → Bool))) :
    (expandedKeyMap S1 S_re n p1 keys).1 =
      appendBits (packBlocksEquiv (S1.ℓ_dk n) (S_re.ℓ_ek n + S_re.ℓ_ek n)
        (fun i => appendBits (keys i).1.1 (keys i).2.1)) p1.2 := by
  rfl

/-- Second projection (`dk^exp`) of `expandedKeyMap`. -/
theorem expandedKeyMap_snd (S1 S_re : QuantumEncScheme) (n : ℕ)
    (p1 : (Fin (S1.ℓ_ek n) → Bool) × (Fin (S1.ℓ_dk n) → Bool))
    (keys : Fin (S1.ℓ_dk n) →
      ((Fin (S_re.ℓ_ek n) → Bool) × (Fin (S_re.ℓ_dk n) → Bool)) ×
      ((Fin (S_re.ℓ_ek n) → Bool) × (Fin (S_re.ℓ_dk n) → Bool))) :
    (expandedKeyMap S1 S_re n p1 keys).2 =
      appendBits (packBlocksEquiv (S1.ℓ_dk n) (S_re.ℓ_dk n)
        (fun i => if p1.2 i then (keys i).2.2 else (keys i).1.2)) p1.2 := by
  rfl

/-- Key-generation `QProg` for Construction 1 (`main.tex` L530–535). -/
noncomputable def expandedGenProg (S1 S_re : QuantumEncScheme) (n : ℕ) :
    QProg 0 ((S1.ℓ_dk n * (S_re.ℓ_ek n + S_re.ℓ_ek n) + S1.ℓ_dk n) +
      (S1.ℓ_dk n * S_re.ℓ_dk n + S1.ℓ_dk n)) :=
  let ℓ := S1.ℓ_dk n
  let ekW := S_re.ℓ_ek n
  let dkW := S_re.ℓ_dk n
  let sampleDk1 : QProg 0 ℓ :=
    (S1.gen n).comp ((QProg.swap (S1.ℓ_ek n) ℓ).comp
      ((QProg.traceRight ℓ (S1.ℓ_ek n)).comp (QProg.dephase ℓ)))
  let genPairRe : QProg 0 ((ekW + dkW) + (ekW + dkW)) :=
    (QProg.reindex (finCongr (by simp : 0 = 0 + 0))).comp
      (((S_re.gen n).comp (QProg.dephase (ekW + dkW))).tensor
        ((S_re.gen n).comp (QProg.dephase (ekW + dkW))))
  let sampleKeys : QProg 0 (ℓ * ((ekW + dkW) + (ekW + dkW))) :=
    (QProg.reindex (finCongr (Nat.mul_zero ℓ).symm)).comp
      (QProg.foldTensor ℓ fun _ => genPairRe)
  let prepAll : QProg 0 ((ℓ + (ℓ + ℓ)) + ℓ * ((ekW + dkW) + (ekW + dkW))) :=
    (QProg.reindex (finCongr (by simp : 0 = 0 + 0))).comp
      ((sampleDk1.comp ((QProg.copyBits ℓ).comp ((QProg.id ℓ).tensor (QProg.copyBits ℓ)))).tensor
        sampleKeys)
  let routeToSel : QProg ((ℓ + (ℓ + ℓ)) + ℓ * ((ekW + dkW) + (ekW + dkW)))
      ((ℓ * 1 + ℓ * ((ekW + dkW) + (ekW + dkW))) + (ℓ + ℓ)) :=
    ((QProg.reindex (insertMidEquiv ℓ (ℓ + ℓ) (ℓ * ((ekW + dkW) + (ekW + dkW))))).comp
      (((QProg.reindex (finCongr (Nat.mul_one ℓ).symm)).tensor
          (QProg.id (ℓ * ((ekW + dkW) + (ekW + dkW))))).tensor (QProg.id (ℓ + ℓ))))
  let selectBlock : QProg (ℓ * 1 + ℓ * ((ekW + dkW) + (ekW + dkW)))
      (ℓ * (ekW + ekW) + ℓ * dkW) :=
    ((QProg.reindex (interleaveBlocksEquiv ℓ 1 ((ekW + dkW) + (ekW + dkW)))).comp
      (QProg.foldTensor ℓ fun _ => genRouteBitProg ekW dkW)).comp
      (QProg.reindex (interleaveBlocksEquiv ℓ (ekW + ekW) dkW).symm)
  (prepAll.comp (routeToSel.comp (selectBlock.tensor (QProg.id (ℓ + ℓ))))).comp
    (QProg.reindex (genFinEquiv (ℓ * (ekW + ekW)) (ℓ * dkW) ℓ))

/-- Encryption `QProg` for Construction 1 (`main.tex` L536–546). -/
noncomputable def expandedEncProg (S1 : QuantumEncScheme) (h1_m : S1.ℓ_m = fun _ => 1)
    (D : DQRE) (S_re : QuantumEncScheme) (h1_re : ∀ n, 1 ≤ S_re.ℓ_m n)
    (ℓ_m : ℕ → ℕ) (hℓm : PolynomiallyBounded ℓ_m) (n : ℕ) :
    QProg ((S1.ℓ_dk n * (S_re.ℓ_ek n + S_re.ℓ_ek n) + S1.ℓ_dk n) + ℓ_m n)
      (expPrefixW S1 h1_m D ℓ_m n +
        S1.ℓ_dk n * ((expLabScheme S1 h1_m D S_re h1_re ℓ_m hℓm).ℓ_ct n +
          (expLabScheme S1 h1_m D S_re h1_re ℓ_m hℓm).ℓ_ct n)) :=
  let ℓ := S1.ℓ_dk n
  let ekW := S_re.ℓ_ek n
  let S_lab := expLabScheme S1 h1_m D S_re h1_re ℓ_m hℓm
  let prefW := expPrefixW S1 h1_m D ℓ_m n
  let dupAndZero : QProg ((ℓ * (ekW + ekW) + ℓ) + ℓ_m n)
      ((ℓ * (ekW + ekW) + ℓ) + ((ℓ_m n + ℓ) + S1.ℓ_ct n)) :=
    ((((QProg.id (ℓ * (ekW + ekW))).tensor (QProg.copyBits ℓ)).tensor (QProg.id (ℓ_m n))).comp
      (QProg.appendZero ((ℓ * (ekW + ekW) + (ℓ + ℓ)) + ℓ_m n) (S1.ℓ_ct n))).comp
      (QProg.reindex (encSplitKeyMsgEquiv (ℓ * (ekW + ekW)) ℓ (ℓ_m n) (S1.ℓ_ct n)))
  (dupAndZero.comp
    ((QProg.id (ℓ * (ekW + ekW) + ℓ)).tensor
      (D.encodeCoreProg n (constMsgTemplate S1 h1_m ℓ_m n)))).comp
    (encWrapLabelsProg S_lab n ℓ prefW)

/-- Decryption `QProg` for Construction 1 (`main.tex` L547–554). -/
noncomputable def expandedDecProg (S1 : QuantumEncScheme) (h1_m : S1.ℓ_m = fun _ => 1)
    (D : DQRE) (S_re : QuantumEncScheme) (h1_re : ∀ n, 1 ≤ S_re.ℓ_m n)
    (ℓ_m : ℕ → ℕ) (hℓm : PolynomiallyBounded ℓ_m) (n : ℕ) :
    QProg ((S1.ℓ_dk n * S_re.ℓ_dk n + S1.ℓ_dk n) +
      (expPrefixW S1 h1_m D ℓ_m n +
        S1.ℓ_dk n * ((expLabScheme S1 h1_m D S_re h1_re ℓ_m hℓm).ℓ_ct n +
          (expLabScheme S1 h1_m D S_re h1_re ℓ_m hℓm).ℓ_ct n)))
      (ℓ_m n) :=
  let ℓ := S1.ℓ_dk n
  let S_lab := expLabScheme S1 h1_m D S_re h1_re ℓ_m hℓm
  let prefW := expPrefixW S1 h1_m D ℓ_m n
  (decUnwrapLabelsProg S_lab n ℓ prefW).comp
    (D.dec n (expSize S1 h1_m ℓ_m n) (S1.ℓ_ct n) ℓ (ℓ_m n))

/-- **Construction 1 (`expandedScheme`, `main.tex` L527–556)**: plaintext-expanded reusable
uncloneable encryption scheme built from a one-bit scheme `S1`, a DQRE `D`, and a reusable SKE
`S_re`. -/
@[expose]
noncomputable def expandedScheme (S1 : QuantumEncScheme) (h1_m : S1.ℓ_m = fun _ => 1)
    (D : DQRE) (S_re : QuantumEncScheme) (h1_re : ∀ n, 1 ≤ S_re.ℓ_m n)
    (ℓ_m : ℕ → ℕ) (hℓm : PolynomiallyBounded ℓ_m) : QuantumEncScheme where
  ℓ_ek n := S1.ℓ_dk n * (S_re.ℓ_ek n + S_re.ℓ_ek n) + S1.ℓ_dk n
  ℓ_dk n := S1.ℓ_dk n * S_re.ℓ_dk n + S1.ℓ_dk n
  ℓ_m := ℓ_m
  ℓ_ct n := expPrefixW S1 h1_m D ℓ_m n +
    S1.ℓ_dk n * ((expLabScheme S1 h1_m D S_re h1_re ℓ_m hℓm).ℓ_ct n +
      (expLabScheme S1 h1_m D S_re h1_re ℓ_m hℓm).ℓ_ct n)
  polyEk := (S1.polyDk.mul (S_re.polyEk.add S_re.polyEk)).add S1.polyDk
  polyDk := (S1.polyDk.mul S_re.polyDk).add S1.polyDk
  polyM := hℓm
  polyCt :=
    let S_lab := expLabScheme S1 h1_m D S_re h1_re ℓ_m hℓm
    (polyExpPrefixW S1 h1_m D ℓ_m hℓm).add (S1.polyDk.mul (S_lab.polyCt.add S_lab.polyCt))
  gen := expandedGenProg S1 S_re
  enc := expandedEncProg S1 h1_m D S_re h1_re ℓ_m hℓm
  dec := expandedDecProg S1 h1_m D S_re h1_re ℓ_m hℓm
  polyGen := by
    have hbd2 : PolynomiallyBounded fun n =>
        (S1.gen n).cost +
        100 * (S1.ℓ_ek n + S1.ℓ_dk n + 1) * (S1.ℓ_dk n + 1) *
          (S_re.ℓ_ek n + S_re.ℓ_dk n + (S_re.gen n).cost + 1) := by
      have h2 := (S1.polyEk.add S1.polyDk).add (PolynomiallyBounded.const 1)
      have h3 := S1.polyDk.add (PolynomiallyBounded.const 1)
      have h4 := ((S_re.polyEk.add S_re.polyDk).add S_re.polyGen).add (PolynomiallyBounded.const 1)
      exact S1.polyGen.add ((((PolynomiallyBounded.const 100).mul h2).mul h3).mul h4)
    refine hbd2.mono_of_le fun n => ?_
    dsimp only [expandedGenProg]
    simp only [QProg.cost_comp, QProg.cost_tensor, QProg.cost_id, QProg.cost_swap,
      QProg.cost_traceRight, QProg.cost_dephase, QProg.cost_copyBits, QProg.cost_reindex]
    have hfold1 := QProg.cost_foldTensor (S1.ℓ_dk n) (fun _ =>
      (QProg.reindex (finCongr (by simp : 0 = 0 + 0))).comp
        (((S_re.gen n).comp (QProg.dephase (S_re.ℓ_ek n + S_re.ℓ_dk n))).tensor
          ((S_re.gen n).comp (QProg.dephase (S_re.ℓ_ek n + S_re.ℓ_dk n)))))
    have hfold2 := QProg.cost_foldTensor (S1.ℓ_dk n)
      (fun _ => genRouteBitProg (S_re.ℓ_ek n) (S_re.ℓ_dk n))
    have hrb : (genRouteBitProg (S_re.ℓ_ek n) (S_re.ℓ_dk n)).cost =
        (1 + ((S_re.ℓ_ek n + S_re.ℓ_dk n) + (S_re.ℓ_ek n + S_re.ℓ_dk n))) +
          (6 * S_re.ℓ_dk n + 2) := by
      simp only [genRouteBitProg, QProg.cost_comp, QProg.cost_reindex, QProg.cost_tensor,
        QProg.cost_id, QProg.cost_cswapSelect]
      omega
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      QProg.cost_comp, QProg.cost_reindex, QProg.cost_tensor, QProg.cost_dephase, hrb]
      at hfold1 hfold2
    set d := S1.ℓ_dk n with hd
    set M := S_re.ℓ_ek n + S_re.ℓ_dk n + (S_re.gen n).cost + 1 with hM
    set B := (S1.ℓ_ek n + d + 1) * (d + 1) with hB
    have h1 : d * M ≤ B * M := Nat.mul_le_mul_right M (by rw [hB]; nlinarith)
    have h2 : d * d * M ≤ B * M := Nat.mul_le_mul_right M (by rw [hB]; nlinarith)
    have h3 : S1.ℓ_ek n + d ≤ B * M := by
      have ha : S1.ℓ_ek n + d ≤ B := by rw [hB]; nlinarith
      exact ha.trans (Nat.le_mul_of_pos_right B (by omega))
    have h4 : d ≤ d * M := Nat.le_mul_of_pos_right d (by omega)
    have hf1 : (QProg.foldTensor d fun _ =>
        (QProg.reindex (finCongr (by simp : 0 = 0 + 0))).comp
          (((S_re.gen n).comp (QProg.dephase (S_re.ℓ_ek n + S_re.ℓ_dk n))).tensor
            ((S_re.gen n).comp (QProg.dephase (S_re.ℓ_ek n + S_re.ℓ_dk n))))).cost ≤
        4 * (d * M) + 4 * (d * d * M) := by
      have ha : d * (0 + ((S_re.gen n).cost + (S_re.ℓ_ek n + S_re.ℓ_dk n) +
          ((S_re.gen n).cost + (S_re.ℓ_ek n + S_re.ℓ_dk n)))) ≤ 4 * (d * M) := by
        calc d * _ ≤ d * (4 * M) := Nat.mul_le_mul_left d (by omega)
          _ = 4 * (d * M) := by ring
      have hb : d * (d * 0 + d * (S_re.ℓ_ek n + S_re.ℓ_dk n + (S_re.ℓ_ek n + S_re.ℓ_dk n))) ≤
          4 * (d * d * M) := by
        have h' : d * (S_re.ℓ_ek n + S_re.ℓ_dk n + (S_re.ℓ_ek n + S_re.ℓ_dk n)) ≤ 4 * (d * M) := by
          calc d * _ ≤ d * (4 * M) := Nat.mul_le_mul_left d (by omega)
            _ = 4 * (d * M) := by ring
        calc d * _ ≤ d * (4 * (d * M)) := Nat.mul_le_mul_left d (by omega)
          _ = 4 * (d * d * M) := by ring
      omega
    have hf2 : (QProg.foldTensor d fun _ => genRouteBitProg (S_re.ℓ_ek n) (S_re.ℓ_dk n)).cost ≤
        12 * (d * M) + 8 * (d * d * M) := by
      have ha : d * (1 + (S_re.ℓ_ek n + S_re.ℓ_dk n + (S_re.ℓ_ek n + S_re.ℓ_dk n)) +
          (6 * S_re.ℓ_dk n + 2)) ≤ 12 * (d * M) := by
        calc d * _ ≤ d * (12 * M) := Nat.mul_le_mul_left d (by omega)
          _ = 12 * (d * M) := by ring
      have hb : d * (d * (1 + (S_re.ℓ_ek n + S_re.ℓ_dk n + (S_re.ℓ_ek n + S_re.ℓ_dk n))) +
          d * (S_re.ℓ_ek n + S_re.ℓ_ek n + S_re.ℓ_dk n)) ≤ 8 * (d * d * M) := by
        have h' : d * (1 + (S_re.ℓ_ek n + S_re.ℓ_dk n + (S_re.ℓ_ek n + S_re.ℓ_dk n))) ≤
            5 * (d * M) := by
          calc d * _ ≤ d * (5 * M) := Nat.mul_le_mul_left d (by omega)
            _ = 5 * (d * M) := by ring
        have h'' : d * (S_re.ℓ_ek n + S_re.ℓ_ek n + S_re.ℓ_dk n) ≤ 3 * (d * M) := by
          calc d * _ ≤ d * (3 * M) := Nat.mul_le_mul_left d (by omega)
            _ = 3 * (d * M) := by ring
        calc d * _ ≤ d * (8 * (d * M)) := Nat.mul_le_mul_left d (by omega)
          _ = 8 * (d * d * M) := by ring
      omega
    have hK1 : d * (S_re.ℓ_ek n + S_re.ℓ_dk n + (S_re.ℓ_ek n + S_re.ℓ_dk n)) ≤ 4 * (d * M) := by
      calc d * _ ≤ d * (4 * M) := Nat.mul_le_mul_left d (by omega)
        _ = 4 * (d * M) := by ring
    have hK2 : d * (S_re.ℓ_ek n + S_re.ℓ_ek n + S_re.ℓ_dk n) ≤ 3 * (d * M) := by
      calc d * _ ≤ d * (3 * M) := Nat.mul_le_mul_left d (by omega)
        _ = 3 * (d * M) := by ring
    have hK3 : d * (S_re.ℓ_ek n + S_re.ℓ_ek n) ≤ 2 * (d * M) := by
      calc d * _ ≤ d * (2 * M) := Nat.mul_le_mul_left d (by omega)
        _ = 2 * (d * M) := by ring
    have hK4 : d * S_re.ℓ_dk n ≤ d * M := Nat.mul_le_mul_left d (by omega)
    have hgoal : 100 * (S1.ℓ_ek n + d + 1) * (d + 1) * M = 100 * (B * M) := by rw [hB]; ring
    dsimp only [d] at h1 h2 h3 h4 hf1 hf2 hK1 hK2 hK3 hK4 hgoal
    simp only [mul_one]
    rw [hgoal]; omega
  polyEnc := by
    let S_lab := expLabScheme S1 h1_m D S_re h1_re ℓ_m hℓm
    have hS := polyExpSize S1 h1_m ℓ_m hℓm
    have hR := D.polyR _ _ _ _ hS S1.polyCt S1.polyDk hℓm
    have hH := D.polyHatC _ _ _ _ hS S1.polyCt S1.polyDk hℓm
    have hRes := D.polyResQ _ _ _ _ hS S1.polyCt S1.polyDk hℓm
    have hQL := D.polyQLabQ _ _ _ _ hS S1.polyCt S1.polyDk hℓm
    have hCL := polyExpCLabLen S1 h1_m D ℓ_m hℓm
    have hEC := D.polyEncCost _ _ _ _ hS S1.polyCt S1.polyDk hℓm
    have hLQC := D.polyLabQCost _ _ _ _ hS S1.polyCt S1.polyDk hℓm
    have hLCC := D.polyLabCCost _ _ _ _ hS S1.polyCt S1.polyDk hℓm
    have hPW := polyExpPrefixW S1 h1_m D ℓ_m hℓm
    have hcore_poly : PolynomiallyBounded fun n =>
        (D.encodeCoreProg n (constMsgTemplate S1 h1_m ℓ_m n)).cost := by
      let rF (n : ℕ) := D.rLen n (expSize S1 h1_m ℓ_m n) (S1.ℓ_ct n) (S1.ℓ_dk n) (ℓ_m n)
      let hF (n : ℕ) := D.hatCLen n (expSize S1 h1_m ℓ_m n) (S1.ℓ_ct n) (S1.ℓ_dk n) (ℓ_m n)
      let resF (n : ℕ) := D.resQ n (expSize S1 h1_m ℓ_m n) (S1.ℓ_ct n) (S1.ℓ_dk n) (ℓ_m n)
      let qLF (n : ℕ) := D.qLabQ n (expSize S1 h1_m ℓ_m n) (S1.ℓ_ct n) (S1.ℓ_dk n) (ℓ_m n)
      let ecF (n : ℕ) := D.encCostBound n (expSize S1 h1_m ℓ_m n) (S1.ℓ_ct n) (S1.ℓ_dk n) (ℓ_m n)
      let lqF (n : ℕ) := D.labQCostBound n (expSize S1 h1_m ℓ_m n) (S1.ℓ_ct n) (S1.ℓ_dk n) (ℓ_m n)
      let lcF (n : ℕ) := D.labCCostBound n (expSize S1 h1_m ℓ_m n) (S1.ℓ_ct n) (S1.ℓ_dk n) (ℓ_m n)
      have h1 : PolynomiallyBounded fun n =>
          ecF n + ((S1.ℓ_ct n + 1) * (S1.ℓ_ct n + 1) + (S1.ℓ_dk n + 1) * (S1.ℓ_dk n + 1) +
            2 * S1.ℓ_ct n + 2 * S1.ℓ_dk n + 7) * rF n +
          (hF n + (S1.ℓ_ct n * rF n + S1.ℓ_dk n * rF n) + S1.ℓ_ct n * resF n + S1.ℓ_ct n) +
          (S1.ℓ_ct n * 1 + S1.ℓ_ct n * rF n + S1.ℓ_ct n * resF n) + S1.ℓ_ct n * lqF n +
          S1.ℓ_ct n * (S1.ℓ_ct n * (1 + rF n + resF n) + S1.ℓ_ct n * qLF n) +
          (ℓ_m n + S1.ℓ_dk n + S1.ℓ_ct n) +
          (expPrefixW S1 h1_m D ℓ_m n + S1.ℓ_dk n * rF n + S1.ℓ_dk n) +
          (2 * (S1.ℓ_dk n * rF n) + 3 * S1.ℓ_dk n) +
          S1.ℓ_dk n * (lcF n + expCLabLen S1 h1_m D ℓ_m n) +
          S1.ℓ_dk n * (S1.ℓ_dk n * (1 + rF n) + S1.ℓ_dk n * expCLabLen S1 h1_m D ℓ_m n) := by
        have hp1 := S1.polyCt.add (PolynomiallyBounded.const 1)
        have hp2 := S1.polyDk.add (PolynomiallyBounded.const 1)
        exact (((((((((hEC.add ((((((hp1.mul hp1).add (hp2.mul hp2)).add
          ((PolynomiallyBounded.const 2).mul S1.polyCt)).add
          ((PolynomiallyBounded.const 2).mul S1.polyDk)).add
          (PolynomiallyBounded.const 7)).mul hR)).add
          (((hH.add ((S1.polyCt.mul hR).add (S1.polyDk.mul hR))).add (S1.polyCt.mul hRes)).add
            S1.polyCt)).add
          (((S1.polyCt.mul (PolynomiallyBounded.const 1)).add (S1.polyCt.mul hR)).add
            (S1.polyCt.mul hRes))).add (S1.polyCt.mul hLQC)).add
          (S1.polyCt.mul ((S1.polyCt.mul (((PolynomiallyBounded.const 1).add hR).add hRes)).add
            (S1.polyCt.mul hQL)))).add ((hℓm.add S1.polyDk).add S1.polyCt)).add
          ((hPW.add (S1.polyDk.mul hR)).add S1.polyDk)).add
          (((PolynomiallyBounded.const 2).mul (S1.polyDk.mul hR)).add
            ((PolynomiallyBounded.const 3).mul S1.polyDk))).add (S1.polyDk.mul (hLCC.add hCL))).add
          (S1.polyDk.mul ((S1.polyDk.mul ((PolynomiallyBounded.const 1).add hR)).add
            (S1.polyDk.mul hCL)))
      refine h1.mono_of_le fun n => ?_
      have hc1 := D.cost_encPrefixProg_le n (constMsgTemplate S1 h1_m ℓ_m n)
      have hc2 := D.cost_encodeCoreProg_le n (constMsgTemplate S1 h1_m ℓ_m n)
      dsimp only at hc1 hc2
      exact Nat.le_trans hc2 (by
        dsimp only [rF, hF, resF, qLF, ecF, lqF, lcF, expPrefixW, expCLabLen]
        simp only [expSize_eq_fixParamCost]; omega)
    have hbd : PolynomiallyBounded fun n =>
        (D.encodeCoreProg n (constMsgTemplate S1 h1_m ℓ_m n)).cost +
        100 * (S1.ℓ_dk n + 1) * (S1.ℓ_dk n + 1) *
          (S_re.ℓ_ek n + S_lab.ℓ_m n + S_lab.ℓ_ct n + (S_lab.enc n).cost +
            ℓ_m n + S1.ℓ_ct n + expPrefixW S1 h1_m D ℓ_m n + 1) := by
      have hd1 := S1.polyDk.add (PolynomiallyBounded.const 1)
      have hbig := ((((((S_re.polyEk.add S_lab.polyM).add S_lab.polyCt).add S_lab.polyEnc).add
        hℓm).add S1.polyCt).add hPW).add (PolynomiallyBounded.const 1)
      exact hcore_poly.add ((((PolynomiallyBounded.const 100).mul hd1).mul hd1).mul hbig)
    refine hbd.mono_of_le fun n => ?_
    have hwrap := cost_encWrapLabelsProg_le S_lab n (S1.ℓ_dk n) (expPrefixW S1 h1_m D ℓ_m n)
    change (encWrapLabelsProg S_lab n (S1.ℓ_dk n) (expPrefixW S1 h1_m D ℓ_m n)).cost ≤
      50 * (S1.ℓ_dk n + 1) * (S1.ℓ_dk n + 1) *
        (S_re.ℓ_ek n + S_lab.ℓ_m n + S_lab.ℓ_ct n + (S_lab.enc n).cost +
          expPrefixW S1 h1_m D ℓ_m n + 1) at hwrap
    dsimp only [expandedEncProg]
    erw [QProg.cost_comp]
    refine (Nat.add_le_add_left hwrap _).trans ?_
    simp only [QProg.cost_comp, QProg.cost_tensor, QProg.cost_id, QProg.cost_copyBits,
      QProg.cost_appendZero, QProg.cost_reindex]
    set d := S1.ℓ_dk n with hd
    set M := S_re.ℓ_ek n + S_lab.ℓ_m n + S_lab.ℓ_ct n + (S_lab.enc n).cost +
      ℓ_m n + S1.ℓ_ct n + expPrefixW S1 h1_m D ℓ_m n + 1 with hM
    have h1 : d * (S_re.ℓ_ek n + S_re.ℓ_ek n) ≤ 2 * ((d + 1) * (d + 1) * M) := by
      calc d * (S_re.ℓ_ek n + S_re.ℓ_ek n) ≤ d * (2 * M) := Nat.mul_le_mul_left d (by omega)
        _ = 2 * (d * M) := by ring
        _ ≤ 2 * ((d + 1) * (d + 1) * M) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right M (by nlinarith))
    have h2 : d ≤ (d + 1) * (d + 1) * M :=
      (by nlinarith : d ≤ (d + 1) * (d + 1)).trans (Nat.le_mul_of_pos_right _ (by omega))
    have h3 : M ≤ (d + 1) * (d + 1) * M := by
      simpa using Nat.mul_le_mul_right M (by nlinarith : 1 ≤ (d + 1) * (d + 1))
    have h4 : 50 * (d + 1) * (d + 1) *
        (S_re.ℓ_ek n + S_lab.ℓ_m n + S_lab.ℓ_ct n + (S_lab.enc n).cost +
          expPrefixW S1 h1_m D ℓ_m n + 1) ≤ 50 * ((d + 1) * (d + 1) * M) := by
      have : 50 * (d + 1) * (d + 1) *
          (S_re.ℓ_ek n + S_lab.ℓ_m n + S_lab.ℓ_ct n + (S_lab.enc n).cost +
            expPrefixW S1 h1_m D ℓ_m n + 1) ≤ 50 * (d + 1) * (d + 1) * M :=
        Nat.mul_le_mul_left _ (by omega)
      linarith
    have hgoal : 100 * (d + 1) * (d + 1) * M = 100 * ((d + 1) * (d + 1) * M) := by ring
    dsimp only [d] at h1 h2 h3 h4 hgoal
    rw [hgoal]; omega
  polyDec := by
    let S_lab := expLabScheme S1 h1_m D S_re h1_re ℓ_m hℓm
    have hS := polyExpSize S1 h1_m ℓ_m hℓm
    have hDC := D.polyDecCost _ _ _ _ hS S1.polyCt S1.polyDk hℓm
    have hPW := polyExpPrefixW S1 h1_m D ℓ_m hℓm
    have hbd : PolynomiallyBounded fun n =>
        D.decCostBound n (expSize S1 h1_m ℓ_m n) (S1.ℓ_ct n) (S1.ℓ_dk n) (ℓ_m n) +
        50 * (S1.ℓ_dk n + 1) * (S1.ℓ_dk n + 1) *
          (S_re.ℓ_dk n + S_lab.ℓ_m n + S_lab.ℓ_ct n + (S_lab.dec n).cost +
            expPrefixW S1 h1_m D ℓ_m n + 1) := by
      have hd1 := S1.polyDk.add (PolynomiallyBounded.const 1)
      have hbig := ((((S_re.polyDk.add S_lab.polyM).add S_lab.polyCt).add S_lab.polyDec).add
        hPW).add (PolynomiallyBounded.const 1)
      exact hDC.add ((((PolynomiallyBounded.const 50).mul hd1).mul hd1).mul hbig)
    refine hbd.mono_of_le fun n => ?_
    have hunwrap := cost_decUnwrapLabelsProg_le S_lab n (S1.ℓ_dk n) (expPrefixW S1 h1_m D ℓ_m n)
    change (decUnwrapLabelsProg S_lab n (S1.ℓ_dk n) (expPrefixW S1 h1_m D ℓ_m n)).cost ≤
      50 * (S1.ℓ_dk n + 1) * (S1.ℓ_dk n + 1) *
        (S_re.ℓ_dk n + S_lab.ℓ_m n + S_lab.ℓ_ct n + (S_lab.dec n).cost +
          expPrefixW S1 h1_m D ℓ_m n + 1) at hunwrap
    have hdecD := D.dec_cost_le n (expSize S1 h1_m ℓ_m n) (S1.ℓ_ct n) (S1.ℓ_dk n) (ℓ_m n)
    dsimp only [expandedDecProg]
    erw [QProg.cost_comp]
    exact (Nat.add_le_add hunwrap hdecD).trans (le_of_eq (Nat.add_comm _ _))

/-! ### Exact Key Distribution, Encryption Factorization, and Perfect Correctness -/

/-- Exact key-generation distribution of Construction 1: pushforward of `pairPMF (S1.genDist n)
(prodPMF (pairPMF (S_re.genDist n) (S_re.genDist n)))` along `expandedKeyMap`. -/
theorem expandedScheme_genDist_eq (S1 : QuantumEncScheme) (h1_m : S1.ℓ_m = fun _ => 1)
    (D : DQRE) (S_re : QuantumEncScheme) (h1_re : ∀ n, 1 ≤ S_re.ℓ_m n)
    (ℓ_m : ℕ → ℕ) (hℓm : PolynomiallyBounded ℓ_m) (n : ℕ) :
    (expandedScheme S1 h1_m D S_re h1_re ℓ_m hℓm).genDist n =
      (pairPMF (S1.genDist n)
        (prodPMF (ι := Fin (S1.ℓ_dk n)) (pairPMF (S_re.genDist n) (S_re.genDist n)))).map
        (fun ω => expandedKeyMap S1 S_re n ω.1 ω.2) := by
  set ℓ := S1.ℓ_dk n
  set ekW := S_re.ℓ_ek n
  set dkW := S_re.ℓ_dk n
  rw [QuantumEncScheme.genDist_eq]
  change measureMap (splitBitsEquiv (ℓ * (ekW + ekW) + ℓ) (ℓ * dkW + ℓ))
      ((expandedGenProg S1 S_re n).eval.applyState (zeroState 0)) = _
  rw [← measureMap_splitBits_mixState]
  congr 1
  -- Evaluate `expandedGenProg S1 S_re n` on `zeroState 0` as a `mixState`.
  have h0_0 : (QProg.reindex (finCongr (by simp : 0 = 0 + 0))).eval.applyState (zeroState 0) =
      joinState (zeroState 0) (zeroState 0) := by
    apply DensityState.ext; ext a b
    simp [QProg.eval_reindex, CPTPChannel.reindex_applyState, reindexState_mat, zeroState_eq,
      basisState_mat_apply, Subsingleton.elim _ (fun _ : Fin 0 => false)]
  have hdk1 : ((S1.gen n).comp ((QProg.swap (S1.ℓ_ek n) ℓ).comp
        ((QProg.traceRight ℓ (S1.ℓ_ek n)).comp (QProg.dephase ℓ)))).eval.applyState
        (zeroState 0) =
      mixState (S1.genDist n) (fun p1 => basisState p1.2) := by
    have htr_deph : ((QProg.swap (S1.ℓ_ek n) ℓ).comp
          ((QProg.traceRight ℓ (S1.ℓ_ek n)).comp (QProg.dephase ℓ))).eval =
        ((QProg.dephase (S1.ℓ_ek n + ℓ)).comp
          ((QProg.swap (S1.ℓ_ek n) ℓ).comp (QProg.traceRight ℓ (S1.ℓ_ek n)))).eval := by
      apply CPTPChannel.ext; ext M a b
      simp only [QProg.eval_comp, QProg.eval_swap, QProg.eval_traceRight,
        CPTPChannel.comp_toLinearMap, LinearMap.comp_apply,
        CPTPChannel.partialTraceRight_toLinearMap,
        CPTPChannel.reindex_toLinearMap_apply, partialTraceRight_apply,
        QProg.eval_dephase_toLinearMap_apply, splitBitsEquiv_symm_apply]
      by_cases hab : a = b
      · subst hab
        simp only [↓reduceIte]
      · simp only [hab, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun k _ => ?_
        have hne : (bitEquiv ((finSumFinEquiv.symm.trans
            (Equiv.sumComm (Fin (S1.ℓ_ek n)) (Fin ℓ))).trans finSumFinEquiv)).symm
              (appendBits a k) ≠
            (bitEquiv ((finSumFinEquiv.symm.trans
              (Equiv.sumComm (Fin (S1.ℓ_ek n)) (Fin ℓ))).trans finSumFinEquiv)).symm
              (appendBits b k) := fun h => by
          have h1 := (bitEquiv _).symm.injective h
          have h2 := congrArg (fun z => (splitBitsEquiv ℓ (S1.ℓ_ek n) z).1) h1
          rw [splitBitsEquiv_appendBits, splitBitsEquiv_appendBits] at h2
          exact hab h2
        simp [hne]
    have hcomp : ((S1.gen n).comp ((QProg.swap (S1.ℓ_ek n) ℓ).comp
          ((QProg.traceRight ℓ (S1.ℓ_ek n)).comp (QProg.dephase ℓ)))).eval =
        (((S1.gen n).comp (QProg.dephase (S1.ℓ_ek n + ℓ))).comp
          ((QProg.swap (S1.ℓ_ek n) ℓ).comp (QProg.traceRight ℓ (S1.ℓ_ek n)))).eval := by
      simp only [QProg.eval_comp, ← CPTPChannel.comp_assoc] at htr_deph ⊢
      rw [htr_deph]
    rw [hcomp, QProg.eval_comp, CPTPChannel.comp_applyState, eval_gen_dephase_eq_mixState,
      CPTPChannel.applyState_mixState]
    congr 1; funext p1
    rw [QProg.eval_comp, CPTPChannel.comp_applyState, QProg.eval_swap_basisState,
      ← joinState_basisState, QProg.eval_traceRight_joinState]
  have hpair : ((QProg.reindex (finCongr (by simp : 0 = 0 + 0))).comp
        (((S_re.gen n).comp (QProg.dephase (ekW + dkW))).tensor
          ((S_re.gen n).comp (QProg.dephase (ekW + dkW))))).eval.applyState (zeroState 0) =
      mixState (pairPMF (S_re.genDist n) (S_re.genDist n))
        (fun q => basisState (appendBits (appendBits q.1.1 q.1.2) (appendBits q.2.1 q.2.2))) := by
    rw [QProg.eval_comp, CPTPChannel.comp_applyState, h0_0, QProg.eval_tensor_joinState,
      eval_gen_dephase_eq_mixState, joinState_mixState]
    congr 1; funext q; rw [joinState_basisState]
  have hkeys : ((QProg.reindex (finCongr (Nat.mul_zero ℓ).symm)).comp
        (QProg.foldTensor ℓ fun _ =>
          (QProg.reindex (finCongr (by simp : 0 = 0 + 0))).comp
            (((S_re.gen n).comp (QProg.dephase (ekW + dkW))).tensor
              ((S_re.gen n).comp (QProg.dephase (ekW + dkW)))))).eval.applyState (zeroState 0) =
      mixState (prodPMF (ι := Fin ℓ) (pairPMF (S_re.genDist n) (S_re.genDist n)))
        (fun f => basisState (packBlocksEquiv ℓ ((ekW + dkW) + (ekW + dkW))
          (fun i => appendBits (appendBits (f i).1.1 (f i).1.2)
            (appendBits (f i).2.1 (f i).2.2)))) := by
    have h0_l : (QProg.reindex (finCongr (Nat.mul_zero ℓ).symm)).eval.applyState (zeroState 0) =
        foldTensorStates ℓ (fun _ => zeroState 0) := by
      apply DensityState.ext; ext a b
      have ha : a = b := funext fun i => absurd i.isLt (by simp)
      subst ha
      rw [foldTensorStates_mat, QProg.eval_reindex, CPTPChannel.reindex_applyState,
        reindexState_mat, submatrix_apply, zeroState_eq, basisState_mat_apply]
      have h1 : (bitEquiv (finCongr (Nat.mul_zero ℓ).symm)).symm a = fun _ => false :=
        Subsingleton.elim _ _
      simp only [h1, and_self, ↓reduceIte]
      refine (Finset.prod_eq_one fun i _ => ?_).symm
      rw [basisState_mat_apply]
      simp [Subsingleton.elim _ (fun _ : Fin 0 => false)]
    rw [QProg.eval_comp, CPTPChannel.comp_applyState, h0_l, QProg.eval_foldTensor_foldTensorStates]
    simp_rw [hpair]
    exact foldTensorStates_mixState ℓ (pairPMF (S_re.genDist n) (S_re.genDist n))
      (fun q => appendBits (appendBits q.1.1 q.1.2) (appendBits q.2.1 q.2.2))
  have hprep : ((QProg.reindex (finCongr (by simp : 0 = 0 + 0))).comp
        ((((S1.gen n).comp ((QProg.swap (S1.ℓ_ek n) ℓ).comp
          ((QProg.traceRight ℓ (S1.ℓ_ek n)).comp (QProg.dephase ℓ)))).comp
            ((QProg.copyBits ℓ).comp ((QProg.id ℓ).tensor (QProg.copyBits ℓ)))).tensor
          ((QProg.reindex (finCongr (Nat.mul_zero ℓ).symm)).comp
            (QProg.foldTensor ℓ fun _ =>
              (QProg.reindex (finCongr (by simp : 0 = 0 + 0))).comp
                (((S_re.gen n).comp (QProg.dephase (ekW + dkW))).tensor
                  ((S_re.gen n).comp (QProg.dephase (ekW + dkW)))))))).eval.applyState
        (zeroState 0) =
      mixState (pairPMF (S1.genDist n)
          (prodPMF (ι := Fin ℓ) (pairPMF (S_re.genDist n) (S_re.genDist n))))
        (fun ω =>
          joinState (basisState (appendBits ω.1.2 (appendBits ω.1.2 ω.1.2)))
            (basisState (packBlocksEquiv ℓ ((ekW + dkW) + (ekW + dkW))
              (fun i => appendBits (appendBits (ω.2 i).1.1 (ω.2 i).1.2)
                (appendBits (ω.2 i).2.1 (ω.2 i).2.2))))) := by
    rw [QProg.eval_comp, CPTPChannel.comp_applyState, h0_0, QProg.eval_tensor_joinState,
      QProg.eval_comp, CPTPChannel.comp_applyState, hdk1, hkeys,
      CPTPChannel.applyState_mixState, joinState_mixState]
    congr 1; funext ω
    congr 1
    rw [QProg.eval_comp, CPTPChannel.comp_applyState, QProg.eval_copyBits_basisState,
      ← joinState_basisState, QProg.eval_tensor_joinState, QProg.eval_id, CPTPChannel.id_applyState,
      QProg.eval_copyBits_basisState, joinState_basisState]
  dsimp only [expandedGenProg]
  rw [QProg.eval_comp, CPTPChannel.comp_applyState, QProg.eval_comp, CPTPChannel.comp_applyState,
    hprep, CPTPChannel.applyState_mixState, CPTPChannel.applyState_mixState]
  congr 1; funext ω
  rw [QProg.eval_comp, CPTPChannel.comp_applyState, QProg.eval_comp, CPTPChannel.comp_applyState]
  have hmid : (QProg.reindex
      (insertMidEquiv ℓ (ℓ + ℓ) (ℓ * ((ekW + dkW) + (ekW + dkW))))).eval.applyState
      (joinState (basisState (appendBits ω.1.2 (appendBits ω.1.2 ω.1.2)))
        (basisState (packBlocksEquiv ℓ ((ekW + dkW) + (ekW + dkW))
          (fun i => appendBits (appendBits (ω.2 i).1.1 (ω.2 i).1.2)
            (appendBits (ω.2 i).2.1 (ω.2 i).2.2))))) =
      joinState
        (joinState (basisState ω.1.2)
          (basisState (packBlocksEquiv ℓ ((ekW + dkW) + (ekW + dkW))
            (fun i => appendBits (appendBits (ω.2 i).1.1 (ω.2 i).1.2)
              (appendBits (ω.2 i).2.1 (ω.2 i).2.2)))))
        (basisState (appendBits ω.1.2 ω.1.2)) := by
    simp only [joinState_basisState, QProg.eval_reindex_basisState]
    congr 1; ext i; rw [bitEquiv_apply]
    rcases insertMidEquiv_eval ℓ (ℓ + ℓ) (ℓ * ((ekW + dkW) + (ekW + dkW))) with ⟨h1, h2, h3⟩
    have h1' : ∀ u : Fin ℓ,
        (insertMidEquiv ℓ (ℓ + ℓ) (ℓ * ((ekW + dkW) + (ekW + dkW)))).symm
          (Fin.castAdd (ℓ + ℓ) (Fin.castAdd (ℓ * ((ekW + dkW) + (ekW + dkW))) u)) =
          Fin.castAdd (ℓ * ((ekW + dkW) + (ekW + dkW))) (Fin.castAdd (ℓ + ℓ) u) := fun u =>
      (Equiv.symm_apply_eq _).mpr (h1 u).symm
    have h2' : ∀ u : Fin (ℓ + ℓ),
        (insertMidEquiv ℓ (ℓ + ℓ) (ℓ * ((ekW + dkW) + (ekW + dkW)))).symm
          (Fin.natAdd (ℓ + ℓ * ((ekW + dkW) + (ekW + dkW))) u) =
          Fin.castAdd (ℓ * ((ekW + dkW) + (ekW + dkW))) (Fin.natAdd ℓ u) := fun u =>
      (Equiv.symm_apply_eq _).mpr (h2 u).symm
    have h3' : ∀ u : Fin (ℓ * ((ekW + dkW) + (ekW + dkW))),
        (insertMidEquiv ℓ (ℓ + ℓ) (ℓ * ((ekW + dkW) + (ekW + dkW)))).symm
          (Fin.castAdd (ℓ + ℓ) (Fin.natAdd ℓ u)) =
          Fin.natAdd (ℓ + (ℓ + ℓ)) u := fun u =>
      (Equiv.symm_apply_eq _).mpr (h3 u).symm
    revert i
    refine Fin.addCases (fun j => ?_) (fun j => ?_)
    · rw [appendBits_fst]
      revert j
      refine Fin.addCases (fun u => ?_) (fun u => ?_)
      · simp only [h1', appendBits_fst]
      · rw [h3', appendBits_snd]
        exact (appendBits_snd (m := ℓ) ω.1.2 _ u).symm
    · rw [h2', appendBits_fst, appendBits_snd]
      exact (appendBits_snd (m := ℓ + ℓ * ((ekW + dkW) + (ekW + dkW))) _ _ j).symm
  rw [hmid, QProg.eval_tensor_joinState, QProg.eval_tensor_joinState, QProg.eval_tensor_joinState,
    reindex_mul_one_basisState]
  simp only [QProg.eval_id, CPTPChannel.id_applyState]
  rw [← foldTensorStates_basisState, QProg.eval_comp, CPTPChannel.comp_applyState,
    QProg.eval_comp, CPTPChannel.comp_applyState, eval_reindex_interleaveBlocks_foldTensorStates,
    QProg.eval_foldTensor_foldTensorStates]
  have hsel : (fun i : Fin ℓ => (genRouteBitProg ekW dkW).eval.applyState
        (joinState (basisState (fun _ : Fin 1 => ω.1.2 i))
          (basisState (appendBits (appendBits (ω.2 i).1.1 (ω.2 i).1.2)
            (appendBits (ω.2 i).2.1 (ω.2 i).2.2))))) =
      (fun i : Fin ℓ => joinState
        (basisState (appendBits (ω.2 i).1.1 (ω.2 i).2.1))
        (basisState (if ω.1.2 i then (ω.2 i).2.2 else (ω.2 i).1.2))) := by
    funext i
    rw [← joinState_basisState]
    exact eval_genRouteBitProg_basisState (ω.1.2 i) (ω.2 i).1.1 (ω.2 i).2.1 (ω.2 i).1.2 (ω.2 i).2.2
  rw [hsel, eval_reindex_interleaveBlocks_symm_foldTensorStates, foldTensorStates_basisState,
    foldTensorStates_basisState, joinState_basisState, joinState_basisState,
    eval_reindex_genFinEquiv_basisState]
  rfl

/-- Exact ciphertext factorization of Construction 1 through `DQRE.encodeWithRefProg` and
`encWrapLabelsProg`. -/
theorem expandedScheme_encState_eq (S1 : QuantumEncScheme) (h1_m : S1.ℓ_m = fun _ => 1)
    (D : DQRE) (S_re : QuantumEncScheme) (h1_re : ∀ n, 1 ≤ S_re.ℓ_m n)
    (ℓ_m : ℕ → ℕ) (hℓm : PolynomiallyBounded ℓ_m) (n : ℕ)
    (ekPairs : Fin (S1.ℓ_dk n * (S_re.ℓ_ek n + S_re.ℓ_ek n)) → Bool)
    (dk1 : Fin (S1.ℓ_dk n) → Bool) (m : Fin (ℓ_m n) → Bool) :
    (expandedScheme S1 h1_m D S_re h1_re ℓ_m hℓm).encState n (appendBits ekPairs dk1) m =
      (encWrapLabelsProg (expLabScheme S1 h1_m D S_re h1_re ℓ_m hℓm) n (S1.ℓ_dk n)
          (expPrefixW S1 h1_m D ℓ_m n)).eval.applyState
        (joinState (basisState (appendBits ekPairs dk1))
          ((D.encodeCoreProg n (constMsgTemplate S1 h1_m ℓ_m n)).eval.applyState
            (joinState (basisState (appendBits m dk1)) (zeroState (S1.ℓ_ct n))))) := by
  erw [QuantumEncScheme.encState_eq]
  let ℓ := S1.ℓ_dk n
  let ekW := S_re.ℓ_ek n
  change (expandedEncProg S1 h1_m D S_re h1_re ℓ_m hℓm n).eval.applyState
      (basisState (appendBits (appendBits ekPairs dk1) m)) = _
  have hdup : ((((QProg.id (ℓ * (ekW + ekW))).tensor (QProg.copyBits ℓ)).tensor
        (QProg.id (ℓ_m n))).comp
        (QProg.appendZero ((ℓ * (ekW + ekW) + (ℓ + ℓ)) + ℓ_m n) (S1.ℓ_ct n))).eval.applyState
        (basisState (appendBits (appendBits ekPairs dk1) m)) =
      joinState (basisState (appendBits (appendBits ekPairs (appendBits dk1 dk1)) m))
        (zeroState (S1.ℓ_ct n)) := by
    rw [QProg.eval_comp, CPTPChannel.comp_applyState, QProg.eval_appendZero_applyState]
    congr 1
    rw [← joinState_basisState (appendBits ekPairs dk1) m, ← joinState_basisState ekPairs dk1,
      QProg.eval_tensor_joinState, QProg.eval_tensor_joinState, QProg.eval_id,
      CPTPChannel.id_applyState, QProg.eval_id, CPTPChannel.id_applyState,
      QProg.eval_copyBits_basisState, joinState_basisState, joinState_basisState]
  have hsp : (QProg.reindex (encSplitKeyMsgEquiv (ℓ * (ekW + ekW)) ℓ (ℓ_m n)
        (S1.ℓ_ct n))).eval.applyState
      (joinState (basisState (appendBits (appendBits ekPairs (appendBits dk1 dk1)) m))
        (zeroState (S1.ℓ_ct n))) =
      joinState (basisState (appendBits ekPairs dk1))
        (joinState (basisState (appendBits m dk1)) (zeroState (S1.ℓ_ct n))) := by
    simp only [zeroState_eq, joinState_basisState, QProg.eval_reindex_basisState]
    congr 1; ext i; rw [bitEquiv_apply]
    revert i
    refine Fin.addCases (fun j => ?_) (fun j => ?_)
    · rw [appendBits_fst]
      revert j
      refine Fin.addCases (fun u => ?_) (fun u => ?_)
      · simp only [encSplitKeyMsgEquiv, Equiv.symm_trans_apply, Equiv.symm_symm,
          Equiv.sumCongr_symm, Equiv.sumCongr_apply, Equiv.refl_symm, Equiv.refl_apply,
          Sum.map_inl, Equiv.coe_fn_symm_mk, finSumFinEquiv_symm_apply_castAdd,
          finSumFinEquiv_apply_left, appendBits_fst]
        exact (appendBits_fst (m := ℓ * (ekW + ekW)) ekPairs dk1 u).symm
      · simp only [encSplitKeyMsgEquiv, Equiv.symm_trans_apply, Equiv.symm_symm,
          Equiv.sumCongr_symm, Equiv.sumCongr_apply, Equiv.refl_symm,
          Sum.map_inl, Sum.map_inr, Equiv.coe_fn_symm_mk, finSumFinEquiv_symm_apply_castAdd,
          finSumFinEquiv_symm_apply_natAdd, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
          appendBits_fst, appendBits_snd]
        exact (appendBits_snd (m := ℓ * (ekW + ekW)) ekPairs dk1 u).symm
    · rw [appendBits_snd]
      revert j
      refine Fin.addCases (fun u => ?_) (fun u => ?_)
      · rw [appendBits_fst]
        revert u
        refine Fin.addCases (fun v => ?_) (fun v => ?_)
        · simp only [encSplitKeyMsgEquiv, Equiv.symm_trans_apply, Equiv.symm_symm,
            Equiv.sumCongr_symm, Equiv.sumCongr_apply, Equiv.refl_symm, Equiv.refl_apply,
            Sum.map_inl, Sum.map_inr, Equiv.coe_fn_symm_mk, finSumFinEquiv_symm_apply_castAdd,
            finSumFinEquiv_symm_apply_natAdd, finSumFinEquiv_apply_left,
            finSumFinEquiv_apply_right, appendBits_fst, appendBits_snd]
          exact (appendBits_fst (m := ℓ_m n) m dk1 v).symm
        · simp only [encSplitKeyMsgEquiv, Equiv.symm_trans_apply, Equiv.symm_symm,
            Equiv.sumCongr_symm, Equiv.sumCongr_apply, Equiv.refl_symm,
            Sum.map_inl, Sum.map_inr, Equiv.coe_fn_symm_mk, finSumFinEquiv_symm_apply_castAdd,
            finSumFinEquiv_symm_apply_natAdd, finSumFinEquiv_apply_left,
            finSumFinEquiv_apply_right, appendBits_fst, appendBits_snd]
      · simp only [encSplitKeyMsgEquiv, Equiv.symm_trans_apply, Equiv.symm_symm,
          Equiv.sumCongr_symm, Equiv.sumCongr_apply, Equiv.refl_symm, Equiv.refl_apply,
          Sum.map_inr, Equiv.coe_fn_symm_mk, finSumFinEquiv_symm_apply_natAdd,
          finSumFinEquiv_apply_right, appendBits_snd]
        exact (appendBits_snd (m := ℓ_m n + ℓ) (appendBits m dk1) (fun _ => false) u).symm
  dsimp only [expandedEncProg]
  erw [QProg.eval_comp, CPTPChannel.comp_applyState]
  congr 1
  rw [QProg.eval_comp, CPTPChannel.comp_applyState, QProg.eval_comp, CPTPChannel.comp_applyState,
    hdup, hsp, QProg.eval_tensor_joinState, QProg.eval_id, CPTPChannel.id_applyState]
  rfl

/-- **Perfect correctness of Construction 1 (`main.tex` L558)**: if `D` is a correct DQRE and
`S_re` is a correct SKE, then `expandedScheme S1 h1_m D S_re h1_re ℓ_m hℓm` is perfectly correct.
-/
theorem expandedScheme_isCorrect (S1 : QuantumEncScheme) (h1_m : S1.ℓ_m = fun _ => 1)
    (D : DQRE) (hD : D.IsCorrect)
    (S_re : QuantumEncScheme) (h1_re : ∀ n, 1 ≤ S_re.ℓ_m n) (hSre : S_re.IsCorrect)
    (ℓ_m : ℕ → ℕ) (hℓm : PolynomiallyBounded ℓ_m) :
    (expandedScheme S1 h1_m D S_re h1_re ℓ_m hℓm).IsCorrect := by
  let S_lab := expLabScheme S1 h1_m D S_re h1_re ℓ_m hℓm
  have hSlab : S_lab.IsCorrect := S_re.repeatBits_isCorrect h1_re _ _ hSre
  rw [QuantumEncScheme.isCorrect_iff_support] at hSlab ⊢
  intro n m ek dk hsupp
  change Fin (ℓ_m n) → Bool at m
  rw [expandedScheme_genDist_eq] at hsupp
  erw [PMF.mem_support_map_iff] at hsupp
  rcases hsupp with ⟨⟨p1, keys⟩, hωsupp, hKeq⟩
  rw [mem_support_pairPMF, mem_support_prodPMF] at hωsupp
  rcases hωsupp with ⟨_, hkeysSupp⟩
  have hkeyActive : ∀ i : Fin (S1.ℓ_dk n),
      (if p1.2 i then (keys i).2 else (keys i).1) ∈ (S_lab.genDist n).support := fun i => by
    have hi := (mem_support_pairPMF _ _ _).mp (hkeysSupp i)
    cases hbit : p1.2 i
    · dsimp only [S_lab, expLabScheme]; rw [S_re.repeatBits_genDist]; exact hi.1
    · dsimp only [S_lab, expLabScheme]; rw [S_re.repeatBits_genDist]; exact hi.2
  have hek : ek = appendBits (packBlocksEquiv (S1.ℓ_dk n) (S_re.ℓ_ek n + S_re.ℓ_ek n)
      (fun i => appendBits (keys i).1.1 (keys i).2.1)) p1.2 := (congrArg Prod.fst hKeq).symm
  have hdk : dk = appendBits (packBlocksEquiv (S1.ℓ_dk n) (S_re.ℓ_dk n)
      (fun i => if p1.2 i then (keys i).2.2 else (keys i).1.2)) p1.2 :=
    (congrArg Prod.snd hKeq).symm
  rw [hek, hdk]
  erw [expandedScheme_encState_eq, QuantumEncScheme.decDist_eq]
  let ℓ := S1.ℓ_dk n
  let ekW := S_re.ℓ_ek n
  let dkW := S_re.ℓ_dk n
  let cL := expCLabLen S1 h1_m D ℓ_m n
  let prefW := expPrefixW S1 h1_m D ℓ_m n
  let ekPairs := packBlocksEquiv ℓ (ekW + ekW) (fun i => appendBits (keys i).1.1 (keys i).2.1)
  let dkAct := packBlocksEquiv ℓ dkW (fun i => if p1.2 i then (keys i).2.2 else (keys i).1.2)
  change measureBasis ((expandedDecProg S1 h1_m D S_re h1_re ℓ_m hℓm n).eval.applyState
      (joinState (basisState (appendBits dkAct p1.2))
        ((encWrapLabelsProg S_lab n ℓ prefW).eval.applyState
          (joinState (basisState (appendBits ekPairs p1.2))
            ((D.encodeCoreProg n (constMsgTemplate S1 h1_m ℓ_m n)).eval.applyState
              (joinState (basisState (appendBits m p1.2)) (zeroState (S1.ℓ_ct n)))))))) m = 1
  -- Show that `decUnwrapLabelsProg` composed with `encWrapLabelsProg` acts as `id ⊗ dephase` on
  -- any state whose label register is already dephased!
  let wrapLabels : QProg (ℓ * cL) (ℓ * (S_lab.ℓ_ct n + S_lab.ℓ_ct n)) :=
    ((QProg.id (ℓ * (ekW + ekW))).tensor (QProg.reindex (finCongr (Nat.mul_one ℓ).symm))).tensor
      (QProg.id (ℓ * cL)) |> fun prep =>
    ((prep.comp (QProg.reindex (interleaveTriplesEquiv ℓ (ekW + ekW) 1 cL))).comp
      (QProg.foldTensor ℓ fun _ => encSlotPairProg S_lab n)).fixParam (appendBits ekPairs p1.2)
  let unwrapLabels : QProg (ℓ * (S_lab.ℓ_ct n + S_lab.ℓ_ct n)) (ℓ * cL) :=
    ((QProg.id (ℓ * dkW)).tensor (QProg.reindex (finCongr (Nat.mul_one ℓ).symm))).tensor
      (QProg.id (ℓ * (S_lab.ℓ_ct n + S_lab.ℓ_ct n))) |> fun prep =>
    ((prep.comp (QProg.reindex (interleaveTriplesEquiv ℓ dkW 1 (S_lab.ℓ_ct n + S_lab.ℓ_ct n)))).comp
      (QProg.foldTensor ℓ fun _ => decSlotPairProg S_lab n)).fixParam (appendBits dkAct p1.2)
  have hroundtrip : ((QProg.dephase (ℓ * cL)).comp (wrapLabels.comp unwrapLabels)).eval =
      (QProg.dephase (ℓ * cL)).eval := by
    have h1 : ((QProg.dephase (ℓ * cL)).comp (wrapLabels.comp unwrapLabels)).eval =
        ((QProg.dephase (ℓ * cL)).comp (QProg.id (ℓ * cL))).eval := by
      refine QProg.eval_dephase_comp_eq_of_basisState _ _ fun labVec => ?_
      set labBlk : Fin ℓ → Fin cL → Bool := (packBlocksEquiv ℓ cL).symm labVec
      have hlv : basisState labVec = foldTensorStates ℓ (fun i => basisState (labBlk i)) := by
        rw [foldTensorStates_basisState]; simp [labBlk]
      have hwrap : wrapLabels.eval.applyState (basisState labVec) =
          foldTensorStates ℓ (fun i =>
            if p1.2 i then
              joinState (S_lab.encState n (keys i).1.1 (fun _ => false))
                (S_lab.encState n (keys i).2.1 (labBlk i))
            else
              joinState (S_lab.encState n (keys i).1.1 (labBlk i))
                (S_lab.encState n (keys i).2.1 (fun _ => false))) := by
        dsimp only [wrapLabels, ekPairs]
        erw [QProg.eval_fixParam_applyState, QProg.eval_comp, CPTPChannel.comp_applyState,
          QProg.eval_comp, CPTPChannel.comp_applyState, ← joinState_basisState,
          QProg.eval_tensor_joinState, QProg.eval_tensor_joinState, QProg.eval_id,
          CPTPChannel.id_applyState, QProg.eval_id, CPTPChannel.id_applyState,
          reindex_mul_one_basisState, hlv, ← foldTensorStates_basisState,
          eval_reindex_interleaveTriples_foldTensorStates, QProg.eval_foldTensor_foldTensorStates]
        congr 1; funext i
        exact eval_encSlotPairProg_basisState S_lab n (keys i).1.1 (keys i).2.1 (p1.2 i) (labBlk i)
      rw [QProg.eval_comp, CPTPChannel.comp_applyState, hwrap, QProg.eval_id,
        CPTPChannel.id_applyState]
      dsimp only [unwrapLabels, dkAct]
      erw [QProg.eval_fixParam_applyState, QProg.eval_comp, CPTPChannel.comp_applyState,
        QProg.eval_comp, CPTPChannel.comp_applyState, ← joinState_basisState,
        QProg.eval_tensor_joinState, QProg.eval_tensor_joinState, QProg.eval_id,
        CPTPChannel.id_applyState, QProg.eval_id, CPTPChannel.id_applyState,
        reindex_mul_one_basisState, ← foldTensorStates_basisState,
        eval_reindex_interleaveTriples_foldTensorStates, QProg.eval_foldTensor_foldTensorStates]
      rw [hlv]
      congr 1; funext i
      have hdec_i : (decSlotPairProg S_lab n).eval.applyState
          (joinState (joinState (basisState (if p1.2 i then (keys i).2.2 else (keys i).1.2))
            (basisState (fun _ : Fin 1 => p1.2 i)))
            (if p1.2 i then
              joinState (S_lab.encState n (keys i).1.1 (fun _ => false))
                (S_lab.encState n (keys i).2.1 (labBlk i))
            else
              joinState (S_lab.encState n (keys i).1.1 (labBlk i))
                (S_lab.encState n (keys i).2.1 (fun _ => false)))) =
          basisState (labBlk i) := by
        have hsupp_i := hkeyActive i
        cases hb : p1.2 i
        · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hsupp_i ⊢
          erw [eval_decSlotPairProg_joinState]
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hm1 := hSlab n (labBlk i) (keys i).1.1 (keys i).1.2 hsupp_i
          erw [QuantumEncScheme.decDist_eq] at hm1
          exact eval_dephase_eq_basisState_of_measureBasis_eq_one _ _ hm1
        · simp only [hb, ↓reduceIte] at hsupp_i ⊢
          erw [eval_decSlotPairProg_joinState]
          simp only [↓reduceIte]
          have hm1 := hSlab n (labBlk i) (keys i).2.1 (keys i).2.2 hsupp_i
          erw [QuantumEncScheme.decDist_eq] at hm1
          exact eval_dephase_eq_basisState_of_measureBasis_eq_one _ _ hm1
      exact hdec_i
    simpa only [QProg.eval_comp, QProg.eval_id, CPTPChannel.id_comp] using h1
  -- Shared factoring helper for `liftPrefixEquiv` followed by `(id prefW) ⊗ P` with fixed left key.
  have hlift_fix : ∀ {a b c d : ℕ} (y : Fin (a + b) → Bool) (P : QProg ((a + b) + c) d)
      (σ : QubitState (prefW + c)),
      ((QProg.reindex (liftPrefixEquiv a b prefW c)).comp
          ((QProg.id prefW).tensor P)).eval.applyState
          (joinState (basisState y) σ) =
        ((QProg.id prefW).tensor (P.fixParam y)).eval.applyState σ := by
    intro a b c d y P σ
    have hfix_any : ∀ {k r s : ℕ} (z : Fin k → Bool) (Q : QProg (k + r) s)
        (N : Matrix (Fin r → Bool) (Fin r → Bool) ℂ),
        (Q.fixParam z).eval.toLinearMap N =
          Q.eval.toLinearMap ((CPTPChannel.reindex (splitBitsEquiv k r).symm).toLinearMap
            ((basisState z).mat ⊗ₖ N)) := by
      intro k r s z Q N
      rw [QProg.fixParam_eq]
      simp only [QProg.eval_comp, QProg.eval_tensor, QProg.eval_reindex,
        QProg.eval_id, CPTPChannel.comp_toLinearMap, LinearMap.comp_apply]
      congr 1; ext i j
      have hprep : (QProg.prepareBitsFixed z).eval.toLinearMap
          (Matrix.of fun (_ _ : Fin 0 → Bool) => (1 : ℂ)) = (basisState z).mat := by
        have h0 : (Matrix.of fun (_ _ : Fin 0 → Bool) => (1 : ℂ)) = (zeroState 0).mat := by
          ext u' v'
          have hu' : u' = fun _ => false := Subsingleton.elim _ _
          have hv' : v' = fun _ => false := Subsingleton.elim _ _
          subst hu'; subst hv'; simp [zeroState_eq, basisState_mat_apply]
        rw [h0, ← CPTPChannel.applyState_mat, QProg.eval_prepareBitsFixed]
      simp only [CPTPChannel.reindex_toLinearMap_apply, CPTPChannel.tensor_id_right,
        CPTPChannel.onLeft_toLinearMap_apply, Equiv.symm_symm, kroneckerMap_apply]
      have hmat : (Matrix.of fun (t t' : Fin 0 → Bool) =>
          N ((bitEquiv (finCongr (Nat.zero_add r).symm)).symm
              ((splitBitsEquiv 0 r).symm (t, (splitBitsEquiv k r i).2)))
            ((bitEquiv (finCongr (Nat.zero_add r).symm)).symm
              ((splitBitsEquiv 0 r).symm (t', (splitBitsEquiv k r j).2)))) =
          N (splitBitsEquiv k r i).2 (splitBitsEquiv k r j).2 •
            (Matrix.of fun (_ _ : Fin 0 → Bool) => (1 : ℂ)) := by
        ext t t'
        have hright : ∀ (u0 : Fin 0 → Bool) (w : Fin r → Bool),
            (bitEquiv (finCongr (Nat.zero_add r).symm)).symm ((splitBitsEquiv 0 r).symm (u0, w)) =
              w := fun u0 w => by
          ext q; rw [bitEquiv_symm_apply, splitBitsEquiv_symm_apply, appendBits_apply]; simp
        simp [hright]
      rw [hmat, map_smul, hprep, Matrix.smul_apply, smul_eq_mul, mul_comm]
    have hch : (((QProg.reindex (liftPrefixEquiv a b prefW c)).comp
          ((QProg.id prefW).tensor P)).fixParam y).eval =
        ((QProg.id prefW).tensor (P.fixParam y)).eval := by
      apply CPTPChannel.ext; ext M u v
      rw [hfix_any]
      simp only [QProg.eval_comp, QProg.eval_tensor, QProg.eval_id, QProg.eval_reindex,
        CPTPChannel.tensor_id_left, CPTPChannel.comp_toLinearMap, LinearMap.comp_apply,
        CPTPChannel.reindex_toLinearMap_apply, CPTPChannel.onRight_toLinearMap_apply,
        Equiv.symm_symm, hfix_any]
      apply congrFun (congrFun (congrArg P.eval.toLinearMap ?_) _) _
      ext i i'
      simp only [Matrix.of_apply, CPTPChannel.reindex_toLinearMap_apply, Equiv.symm_symm,
        kroneckerMap_apply]
      have hsp : ∀ (p : Fin prefW → Bool) (q : Fin ((a + b) + c) → Bool),
          let w := (bitEquiv (liftPrefixEquiv a b prefW c)).symm
            ((splitBitsEquiv prefW ((a + b) + c)).symm (p, q))
          (splitBitsEquiv (a + b) (prefW + c) w).1 = (splitBitsEquiv (a + b) c q).1 ∧
          (splitBitsEquiv (a + b) (prefW + c) w).2 =
            (splitBitsEquiv prefW c).symm (p, (splitBitsEquiv (a + b) c q).2) := by
        intro p q; constructor <;> ext j
        · simp [bitEquiv_symm_apply, liftPrefixEquiv, splitBitsEquiv_symm_apply,
            finSumFinEquiv_symm_apply_castAdd,
            finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, appendBits_snd]
        · simp only [splitBitsEquiv_symm_apply, splitBitsEquiv_snd,
            bitEquiv_symm_apply, appendBits_apply]
          by_cases hj : j.val < prefW
          · simp only [hj, ↓reduceDIte]
            have h1 : finSumFinEquiv.symm j = Sum.inl ⟨j.val, hj⟩ := by
              have hcast : j = Fin.castAdd c ⟨j.val, hj⟩ := Fin.ext rfl
              conv_lhs => rw [hcast]
              exact finSumFinEquiv_symm_apply_castAdd ⟨j.val, hj⟩
            simp [liftPrefixEquiv, finSumFinEquiv_symm_apply_natAdd, h1, finSumFinEquiv_apply_left,
              hj]
          · simp only [hj, ↓reduceDIte]
            have h1 : finSumFinEquiv.symm j =
                Sum.inr ⟨j.val - prefW, by have := j.isLt; omega⟩ := by
              have hnat : j = Fin.natAdd prefW ⟨j.val - prefW, by have := j.isLt; omega⟩ :=
                Fin.ext (by simp; omega)
              conv_lhs => rw [hnat]
              exact finSumFinEquiv_symm_apply_natAdd
                ⟨j.val - prefW, by have := j.isLt; omega⟩
            simp [liftPrefixEquiv, finSumFinEquiv_symm_apply_natAdd, h1,
              finSumFinEquiv_apply_right]
      rcases hsp (splitBitsEquiv prefW d u).1 i with ⟨h1, h2⟩
      rcases hsp (splitBitsEquiv prefW d v).1 i' with ⟨h3, h4⟩
      rw [h1, h2, h3, h4]
    rw [← QProg.eval_fixParam_applyState, hch]
  have hwrap_eq : ∀ σ : QubitState (prefW + ℓ * cL),
      (encWrapLabelsProg S_lab n ℓ prefW).eval.applyState
        (joinState (basisState (appendBits ekPairs p1.2)) σ) =
      ((QProg.id prefW).tensor wrapLabels).eval.applyState σ := fun σ =>
    hlift_fix (appendBits ekPairs p1.2) _ σ
  have hunwrap_eq : ∀ τ : QubitState (prefW + ℓ * (S_lab.ℓ_ct n + S_lab.ℓ_ct n)),
      (decUnwrapLabelsProg S_lab n ℓ prefW).eval.applyState
        (joinState (basisState (appendBits dkAct p1.2)) τ) =
      ((QProg.id prefW).tensor unwrapLabels).eval.applyState τ := fun τ =>
    hlift_fix (appendBits dkAct p1.2) _ τ
  have hten_id_l : ∀ {a₂ b₂ c₂ d : ℕ} (Q₂ : QProg b₂ c₂) (Q₁ : QProg a₂ b₂),
      ((QProg.id d).tensor Q₂).eval.comp ((QProg.id d).tensor Q₁).eval =
        ((QProg.id d).tensor (Q₁.comp Q₂)).eval := by
    intro a₂ b₂ c₂ d Q₂ Q₁
    apply CPTPChannel.ext; ext M u v
    simp only [QProg.eval_tensor, QProg.eval_comp, QProg.eval_id, CPTPChannel.tensor_id_left,
      CPTPChannel.comp_toLinearMap, LinearMap.comp_apply, CPTPChannel.reindex_toLinearMap_apply,
      CPTPChannel.onRight_toLinearMap_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
    rfl
  dsimp only [expandedDecProg]
  erw [QProg.eval_comp, CPTPChannel.comp_applyState, hwrap_eq, hunwrap_eq,
    ← CPTPChannel.comp_applyState ((QProg.id prefW).tensor unwrapLabels).eval, hten_id_l]
  have hdeph_enc : ((QProg.id prefW).tensor (QProg.dephase (ℓ * cL))).eval.applyState
      ((D.encodeCoreProg n (constMsgTemplate S1 h1_m ℓ_m n)).eval.applyState
        (joinState (basisState (appendBits m p1.2)) (zeroState (S1.ℓ_ct n)))) =
      (D.encodeCoreProg n (constMsgTemplate S1 h1_m ℓ_m n)).eval.applyState
        (joinState (basisState (appendBits m p1.2)) (zeroState (S1.ℓ_ct n))) := by
    erw [← CPTPChannel.comp_applyState]
    exact congrArg (fun Φ : CPTPChannel _ _ => Φ.applyState _)
      (D.eval_encodeCoreProg_dephase_labels n (constMsgTemplate S1 h1_m ℓ_m n))
  have hcancel : ((QProg.id prefW).tensor (wrapLabels.comp unwrapLabels)).eval.applyState
      ((D.encodeCoreProg n (constMsgTemplate S1 h1_m ℓ_m n)).eval.applyState
        (joinState (basisState (appendBits m p1.2)) (zeroState (S1.ℓ_ct n)))) =
      (D.encodeCoreProg n (constMsgTemplate S1 h1_m ℓ_m n)).eval.applyState
        (joinState (basisState (appendBits m p1.2)) (zeroState (S1.ℓ_ct n))) := by
    conv_lhs => rw [← hdeph_enc]
    erw [← CPTPChannel.comp_applyState, hten_id_l]
    have heq : ((QProg.id prefW).tensor
          ((QProg.dephase (ℓ * cL)).comp (wrapLabels.comp unwrapLabels))).eval =
        ((QProg.id prefW).tensor (QProg.dephase (ℓ * cL))).eval := by
      rw [QProg.eval_tensor, QProg.eval_tensor, hroundtrip]
    rw [heq, hdeph_enc]
  rw [hcancel]
  -- Finish directly from `D.IsCorrect` with `E = 0`!
  have hDcorr := hD n (ℓ_m n) (S1.ℓ_ct n) ℓ (ℓ_m n) (constMsgTemplate S1 h1_m ℓ_m n) m p1.2 0
    (joinState (zeroState (S1.ℓ_ct n)) (zeroState 0))
  erw [DQRE.encodeWithRefProg_eq, QProg.eval_onLeft_joinState, QProg.eval_fixParam_applyState,
    QProg.eval_onLeft_joinState, evalWithClassicalAndRefProg_joinState,
    eval_constMsgTemplate_fixParam] at hDcorr
  have hdec_eq : (D.dec n (expSize S1 h1_m ℓ_m n) (S1.ℓ_ct n) ℓ (ℓ_m n)).eval.applyState
      ((D.encodeCoreProg n (constMsgTemplate S1 h1_m ℓ_m n)).eval.applyState
        (joinState (basisState (appendBits m p1.2)) (zeroState (S1.ℓ_ct n)))) =
      basisState m := by
    have htr := congrArg ((QProg.traceRight (ℓ_m n) 0).eval.applyState) hDcorr
    simp only [QProg.eval_traceRight_joinState] at htr
    exact htr
  exact (congrArg (fun ρ => measureBasis ρ m) hdec_eq).trans
    (by rw [measureBasis_basisState, PMF.pure_apply]; simp)

end

end Papers.arxiv_2605_27647
