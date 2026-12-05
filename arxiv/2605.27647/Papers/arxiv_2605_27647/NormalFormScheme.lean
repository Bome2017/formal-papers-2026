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

public import Papers.arxiv_2605_27647.ExpandedSchemeSecurity
import Mathlib.Data.Fintype.BigOperators

/-!
# Normal-Form Plaintext Expansion Scheme (Construction 2)

This file formalizes Construction 2 (`normalFormExpandedScheme`, `main.tex` L615–646) of Bartusek
and Goldin: the normal-form variant of Construction 1 where inactive label slots are filled with
maximally mixed states `I / 2^{ℓ_ct^lab}` instead of encryptions under fresh dummy keys, and proves
its exact key distribution, normal-form property, ciphertext factorization, and perfect
correctness.

## Main definitions

* `nfEncSlotPairProg`: single-slot normal-form label encryption gadget.
* `nfEncWrapLabelsProg`: multi-slot normal-form label encryption wrapper.
* `nfGenProg`, `nfEncProg`, `nfDecProg`, `normalFormExpandedScheme`: Construction 2
  (`Gen^nf, Enc^nf, Dec^nf`, `main.tex` L615–645).
* `nfKeyMap`: key-generation pushforward map for Construction 2.
* `nfAdvToExpanded`: width-preserving coercion from a Construction 2 cloning adversary to a
  Construction 1 cloning adversary.

## Main results

* `normalFormExpandedScheme_genDist_eq`: exact key-generation distribution of Construction 2.
* `normalFormExpandedScheme_isNormalForm`: Construction 2 is normal form (`ek = dk` with
  probability `1`).
* `normalFormExpandedScheme_encState_eq`: exact ciphertext factorization of Construction 2.
* `normalFormExpandedScheme_isCorrect`: Construction 2 is perfectly correct.

## References

* J. Bartusek and E. Goldin, *A Note on Boosting Uncloneable Encryption in Microcrypt*,
  arXiv:2605.27647, Section 3 (Construction 2, `main.tex` L615–646).
-/

namespace Papers.arxiv_2605_27647

open scoped Matrix ComplexOrder BigOperators NNReal ENNReal Kronecker
open Matrix Cslib Cslib.Quantum Cslib.Crypto Cslib.Probability QuantumEncScheme

public section

/-! ### Shared Polynomial Cost and Wire-Routing Helpers -/

/-- Polynomial cost bound for `D.encodeCoreProg n (constMsgTemplate S1 h1_m ℓ_m n)`. -/
theorem polyCost_encodeCoreProg_constMsg
    (S1 : QuantumEncScheme) (h1_m : S1.ℓ_m = fun _ => 1)
    (D : DQRE) (ℓ_m : ℕ → ℕ) (hℓm : PolynomiallyBounded ℓ_m) :
    PolynomiallyBounded fun n =>
      (D.encodeCoreProg n (constMsgTemplate S1 h1_m ℓ_m n)).cost := by
  have hS := polyExpSize S1 h1_m ℓ_m hℓm
  have hR := D.polyR _ _ _ _ hS S1.polyCt S1.polyDk hℓm
  have hH := D.polyHatC _ _ _ _ hS S1.polyCt S1.polyDk hℓm
  have hRes := D.polyResQ _ _ _ _ hS S1.polyCt S1.polyDk hℓm
  have hQL := D.polyQLabQ _ _ _ _ hS S1.polyCt S1.polyDk hℓm
  have hEC := D.polyEncCost _ _ _ _ hS S1.polyCt S1.polyDk hℓm
  have hLQC := D.polyLabQCost _ _ _ _ hS S1.polyCt S1.polyDk hℓm
  have hLCC := D.polyLabCCost _ _ _ _ hS S1.polyCt S1.polyDk hℓm
  have hCL := polyExpCLabLen S1 h1_m D ℓ_m hℓm
  have hPW := polyExpPrefixW S1 h1_m D ℓ_m hℓm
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
    dsimp only [rF, hF, resF, qLF, ecF, lqF, lcF]
    simp only [expSize_eq_fixParamCost, expPrefixW_eq, expCLabLen_eq]; omega)

/-- Wire bijection routing `((ekW, 1), cL) ↦ (1, (ekW, cL))`. -/
def nfSlotRouteEquiv (ekW cL : ℕ) : Fin ((ekW + 1) + cL) ≃ Fin (1 + (ekW + cL)) :=
  let e1 := finSumFinEquiv.symm.trans (Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _))
  let e2 : (Fin ekW ⊕ Fin 1) ⊕ Fin cL ≃ Fin 1 ⊕ (Fin ekW ⊕ Fin cL) :=
    { toFun
        | Sum.inl (Sum.inl e) => Sum.inr (Sum.inl e)
        | Sum.inl (Sum.inr b) => Sum.inl b
        | Sum.inr c => Sum.inr (Sum.inr c)
      invFun
        | Sum.inl b => Sum.inl (Sum.inr b)
        | Sum.inr (Sum.inl e) => Sum.inl (Sum.inl e)
        | Sum.inr (Sum.inr c) => Sum.inr c
      left_inv := fun z => by rcases z with (e | b) | c <;> rfl
      right_inv := fun z => by rcases z with b | (e | c) <;> rfl }
  let e3 := (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv
  (e1.trans e2).trans e3

/-- Action of `nfSlotRouteEquiv` on product states `((ρ_ek ⊗ ρ_b) ⊗ ρ_lab)`. -/
theorem eval_reindex_nfSlotRouteEquiv {ekW cL : ℕ}
    (ρ_ek : QubitState ekW) (ρ_b : QubitState 1) (ρ_lab : QubitState cL) :
    (QProg.reindex (nfSlotRouteEquiv ekW cL)).eval.applyState
        (joinState (joinState ρ_ek ρ_b) ρ_lab) =
      joinState ρ_b (joinState ρ_ek ρ_lab) := by
  apply DensityState.ext; ext u v
  simp only [QProg.eval_reindex, CPTPChannel.reindex_applyState, reindexState_mat, submatrix_apply,
    joinState_mat, kroneckerMap_apply]
  have hsp : ∀ z : Fin (1 + (ekW + cL)) → Bool,
      let w := (bitEquiv (nfSlotRouteEquiv ekW cL)).symm z
      (splitBitsEquiv ekW 1 (splitBitsEquiv (ekW + 1) cL w).1).1 =
        (splitBitsEquiv ekW cL (splitBitsEquiv 1 (ekW + cL) z).2).1 ∧
      (splitBitsEquiv ekW 1 (splitBitsEquiv (ekW + 1) cL w).1).2 =
        (splitBitsEquiv 1 (ekW + cL) z).1 ∧
      (splitBitsEquiv (ekW + 1) cL w).2 =
        (splitBitsEquiv ekW cL (splitBitsEquiv 1 (ekW + cL) z).2).2 := fun z => by
    refine ⟨?_, ?_, ?_⟩ <;> ext i <;>
      simp only [bitEquiv_symm_apply, nfSlotRouteEquiv, splitBitsEquiv_fst, splitBitsEquiv_snd,
        Equiv.trans_apply, Equiv.sumCongr_apply, Equiv.coe_fn_mk, Equiv.refl_apply,
        Sum.map_inl, Sum.map_inr,
        finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
        finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
  rcases hsp u with ⟨hu1, hu2, hu3⟩
  rcases hsp v with ⟨hv1, hv2, hv3⟩
  rw [hu1, hu2, hu3, hv1, hv2, hv3]
  ring

/-- Local transparent wire bijection routing `(((a, (b, b)), m), c) ↦ ((a, b), ((m, b), c))`. -/
private def nfEncSplitKeyMsgEquiv (a b m c : ℕ) :
    Fin (((a + (b + b)) + m) + c) ≃ Fin ((a + b) + ((m + b) + c)) :=
  let e1 := finSumFinEquiv.symm.trans
    (Equiv.sumCongr (finSumFinEquiv.symm.trans
      (Equiv.sumCongr (finSumFinEquiv.symm.trans
        (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv.symm)) (Equiv.refl _))) (Equiv.refl _))
  let e2 : (((Fin a ⊕ (Fin b ⊕ Fin b)) ⊕ Fin m) ⊕ Fin c) ≃
      (Fin a ⊕ Fin b) ⊕ ((Fin m ⊕ Fin b) ⊕ Fin c) :=
    { toFun
        | Sum.inl (Sum.inl (Sum.inl x)) => Sum.inl (Sum.inl x)
        | Sum.inl (Sum.inl (Sum.inr (Sum.inl y))) => Sum.inl (Sum.inr y)
        | Sum.inl (Sum.inl (Sum.inr (Sum.inr z))) => Sum.inr (Sum.inl (Sum.inr z))
        | Sum.inl (Sum.inr u) => Sum.inr (Sum.inl (Sum.inl u))
        | Sum.inr v => Sum.inr (Sum.inr v)
      invFun
        | Sum.inl (Sum.inl x) => Sum.inl (Sum.inl (Sum.inl x))
        | Sum.inl (Sum.inr y) => Sum.inl (Sum.inl (Sum.inr (Sum.inl y)))
        | Sum.inr (Sum.inl (Sum.inl u)) => Sum.inl (Sum.inr u)
        | Sum.inr (Sum.inl (Sum.inr z)) => Sum.inl (Sum.inl (Sum.inr (Sum.inr z)))
        | Sum.inr (Sum.inr v) => Sum.inr v
      left_inv := fun w => by rcases w with (((x | (y | z)) | u) | v) <;> rfl
      right_inv := fun w => by rcases w with ((x | y) | ((u | z) | v)) <;> rfl }
  let e3 := (Equiv.sumCongr finSumFinEquiv
    ((Equiv.sumCongr finSumFinEquiv (Equiv.refl _)).trans finSumFinEquiv)).trans finSumFinEquiv
  (e1.trans e2).trans e3

/-- Single-slot normal-form label encryption gadget (`(ekW + 1) + cL → ctW + ctW`):
given `(sk_i, dk¹_i, lab_i)`, outputs `(S_lab.enc(sk_i, lab_i), I/2^{ctW})` if `dk¹_i = false`
and `(I/2^{ctW}, S_lab.enc(sk_i, lab_i))` if `dk¹_i = true`. -/
@[expose]
noncomputable def nfEncSlotPairProg (S_lab : QuantumEncScheme) (n : ℕ) :
    QProg ((S_lab.ℓ_ek n + 1) + S_lab.ℓ_m n) (S_lab.ℓ_ct n + S_lab.ℓ_ct n) :=
  let ctW := S_lab.ℓ_ct n
  let step1 : QProg ((S_lab.ℓ_ek n + 1) + S_lab.ℓ_m n) (1 + ctW) :=
    (QProg.reindex (nfSlotRouteEquiv (S_lab.ℓ_ek n) (S_lab.ℓ_m n))).comp
      ((QProg.id 1).tensor (S_lab.enc n))
  let addMixed : QProg (1 + ctW) ((1 + ctW) + ctW) :=
    (QProg.reindex (finCongr (Nat.add_zero (1 + ctW)).symm)).comp
      ((QProg.id (1 + ctW)).tensor (QProg.prepareMaxMixed ctW))
  ((step1.comp addMixed).comp (QProg.assocLR 1 ctW ctW)).comp (QProg.cswapPair ctW)

/-- Polynomial cost bound for `nfEncSlotPairProg`. -/
theorem cost_nfEncSlotPairProg_le (S_lab : QuantumEncScheme) (n : ℕ) :
    (nfEncSlotPairProg S_lab n).cost ≤
      20 * (S_lab.ℓ_ek n + S_lab.ℓ_m n + S_lab.ℓ_ct n + (S_lab.enc n).cost + 1) := by
  dsimp only [nfEncSlotPairProg]
  simp only [QProg.cost_comp, QProg.cost_reindex, QProg.cost_tensor, QProg.cost_id,
    QProg.cost_prepareMaxMixed, QProg.cost_assocLR, QProg.cost_cswapPair]
  omega

/-- Exact action of `nfEncSlotPairProg` on basis inputs `(sk, b, lab)`. -/
theorem eval_nfEncSlotPairProg_basisState (S_lab : QuantumEncScheme) (n : ℕ)
    (sk : Fin (S_lab.ℓ_ek n) → Bool) (b : Bool) (lab : Fin (S_lab.ℓ_m n) → Bool) :
    (nfEncSlotPairProg S_lab n).eval.applyState
        (joinState (joinState (basisState sk) (basisState (fun _ : Fin 1 => b)))
          (basisState lab)) =
      if b then
        joinState (maxMixedQubits (S_lab.ℓ_ct n)) (S_lab.encState n sk lab)
      else
        joinState (S_lab.encState n sk lab) (maxMixedQubits (S_lab.ℓ_ct n)) := by
  dsimp only [nfEncSlotPairProg]
  have hadd : ∀ ρ : QubitState (1 + S_lab.ℓ_ct n),
      ((QProg.reindex (finCongr (Nat.add_zero (1 + S_lab.ℓ_ct n)).symm)).comp
        ((QProg.id (1 + S_lab.ℓ_ct n)).tensor
          (QProg.prepareMaxMixed (S_lab.ℓ_ct n)))).eval.applyState ρ =
        joinState ρ (maxMixedQubits (S_lab.ℓ_ct n)) := fun ρ => by
    have hre : (QProg.reindex (finCongr (Nat.add_zero (1 + S_lab.ℓ_ct n)).symm)).eval.applyState ρ =
        joinState ρ (zeroState 0) := by
      apply DensityState.ext; ext u v
      simp only [QProg.eval_reindex, CPTPChannel.reindex_applyState, reindexState_mat,
        submatrix_apply, joinState_mat, kroneckerMap_apply, zeroState_eq, basisState_mat_apply]
      have h1 : ∀ z : Fin ((1 + S_lab.ℓ_ct n) + 0) → Bool,
          (bitEquiv (finCongr (Nat.add_zero (1 + S_lab.ℓ_ct n)).symm)).symm z =
            (splitBitsEquiv (1 + S_lab.ℓ_ct n) 0 z).1 := fun z => funext fun i => by
        simp only [bitEquiv_symm_apply, splitBitsEquiv_fst]
        exact congrArg z (Fin.ext (by simp))
      have h2 : ∀ z : Fin ((1 + S_lab.ℓ_ct n) + 0) → Bool,
          (splitBitsEquiv (1 + S_lab.ℓ_ct n) 0 z).2 = fun _ => false := fun _ =>
        Subsingleton.elim _ _
      rw [h1 u, h1 v, h2 u, h2 v]; simp
    rw [QProg.eval_comp, CPTPChannel.comp_applyState, hre, QProg.eval_tensor_joinState,
      QProg.eval_id, CPTPChannel.id_applyState, QProg.eval_prepareMaxMixed]
  simp only [QProg.eval_comp, CPTPChannel.comp_applyState]
  rw [eval_reindex_nfSlotRouteEquiv, QProg.eval_tensor_joinState, QProg.eval_id,
    CPTPChannel.id_applyState, joinState_basisState, ← QuantumEncScheme.encState_eq]
  have hadd' :
      ((QProg.id (1 + S_lab.ℓ_ct n)).tensor (QProg.prepareMaxMixed (S_lab.ℓ_ct n))).eval.applyState
        ((QProg.reindex (finCongr (Nat.add_zero (1 + S_lab.ℓ_ct n)).symm)).eval.applyState
          (joinState (basisState (fun _ : Fin 1 => b)) (S_lab.encState n sk lab))) =
      joinState (joinState (basisState (fun _ : Fin 1 => b)) (S_lab.encState n sk lab))
        (maxMixedQubits (S_lab.ℓ_ct n)) := by
    simpa only [QProg.eval_comp, CPTPChannel.comp_applyState] using
      hadd (joinState (basisState (fun _ : Fin 1 => b)) (S_lab.encState n sk lab))
  rw [hadd', QProg.eval_assocLR_joinState, QProg.eval_cswapPair_joinState]

/-- Multi-slot normal-form label encryption wrapper for Construction 2. -/
@[expose]
noncomputable def nfEncWrapLabelsProg (S_lab : QuantumEncScheme) (n ℓ prefW : ℕ) :
    QProg ((ℓ * S_lab.ℓ_ek n + ℓ) + (prefW + ℓ * S_lab.ℓ_m n))
      (prefW + ℓ * (S_lab.ℓ_ct n + S_lab.ℓ_ct n)) :=
  let ekW := S_lab.ℓ_ek n
  let cL := S_lab.ℓ_m n
  let innerPrep : QProg ((ℓ * ekW + ℓ) + ℓ * cL) ((ℓ * ekW + ℓ * 1) + ℓ * cL) :=
    ((QProg.id (ℓ * ekW)).tensor (QProg.reindex (finCongr (Nat.mul_one ℓ).symm))).tensor
      (QProg.id (ℓ * cL))
  let inner : QProg ((ℓ * ekW + ℓ) + ℓ * cL) (ℓ * (S_lab.ℓ_ct n + S_lab.ℓ_ct n)) :=
    (innerPrep.comp (QProg.reindex (interleaveTriplesEquiv ℓ ekW 1 cL))).comp
      (QProg.foldTensor ℓ fun _ => nfEncSlotPairProg S_lab n)
  (QProg.reindex (liftPrefixEquiv (ℓ * ekW) ℓ prefW (ℓ * cL))).comp
    ((QProg.id prefW).tensor inner)

/-- Channel semantics of `(nfEncWrapLabelsProg ...).fixParam p`. -/
theorem eval_nfEncWrapLabelsProg_fixParam (S_lab : QuantumEncScheme) (n ℓ prefW : ℕ)
    (p : Fin (ℓ * S_lab.ℓ_ek n + ℓ) → Bool) :
    ((nfEncWrapLabelsProg S_lab n ℓ prefW).fixParam p).eval =
      (((QProg.reindex (liftPrefixEquiv (ℓ * S_lab.ℓ_ek n) ℓ prefW (ℓ * S_lab.ℓ_m n))).comp
        ((QProg.id prefW).tensor
          (((((QProg.id (ℓ * S_lab.ℓ_ek n)).tensor
                (QProg.reindex (finCongr (Nat.mul_one ℓ).symm))).tensor
              (QProg.id (ℓ * S_lab.ℓ_m n))).comp
            (QProg.reindex (interleaveTriplesEquiv ℓ (S_lab.ℓ_ek n) 1 (S_lab.ℓ_m n)))).comp
            (QProg.foldTensor ℓ fun _ => nfEncSlotPairProg S_lab n)))).fixParam p).eval := rfl

/-- Polynomial cost bound for `nfEncWrapLabelsProg`. -/
theorem cost_nfEncWrapLabelsProg_le (S_lab : QuantumEncScheme) (n ℓ prefW : ℕ) :
    (nfEncWrapLabelsProg S_lab n ℓ prefW).cost ≤
      50 * (ℓ + 1) * (ℓ + 1) *
        (S_lab.ℓ_ek n + S_lab.ℓ_m n + S_lab.ℓ_ct n + (S_lab.enc n).cost + prefW + 1) := by
  dsimp only [nfEncWrapLabelsProg]
  simp only [QProg.cost_comp, QProg.cost_reindex, QProg.cost_tensor, QProg.cost_id]
  have hfold := QProg.cost_foldTensor ℓ (fun _ : Fin ℓ => nfEncSlotPairProg S_lab n)
  have hslot := cost_nfEncSlotPairProg_le S_lab n
  set M := S_lab.ℓ_ek n + S_lab.ℓ_m n + S_lab.ℓ_ct n + (S_lab.enc n).cost + prefW + 1
  have hsum : (∑ _i : Fin ℓ, (nfEncSlotPairProg S_lab n).cost) ≤ ℓ * (20 * M) := by
    calc ∑ _i : Fin ℓ, (nfEncSlotPairProg S_lab n).cost
        ≤ ∑ _i : Fin ℓ, (20 * M) := Finset.sum_le_sum fun _ _ => le_trans hslot (by omega)
      _ = ℓ * (20 * M) := by simp
  let Q := (ℓ + 1) * (ℓ + 1) * M
  have hℓ_le : ℓ ≤ (ℓ + 1) * (ℓ + 1) :=
    le_trans (Nat.le_succ ℓ) (Nat.le_mul_of_pos_right _ (Nat.succ_pos ℓ))
  have hℓℓ_le : ℓ * ℓ ≤ (ℓ + 1) * (ℓ + 1) := Nat.mul_le_mul (Nat.le_succ ℓ) (Nat.le_succ ℓ)
  have hℓQ : ℓ * M ≤ Q := Nat.mul_le_mul_right M hℓ_le
  have hℓℓQ : ℓ * ℓ * M ≤ Q := Nat.mul_le_mul_right M hℓℓ_le
  have h1 : ℓ * (20 * M) ≤ 20 * Q :=
    calc ℓ * (20 * M) = 20 * (ℓ * M) := by ring
      _ ≤ 20 * Q := Nat.mul_le_mul_left 20 hℓQ
  have h2 : ℓ * (ℓ * ((S_lab.ℓ_ek n + 1) + S_lab.ℓ_m n) +
      ℓ * (S_lab.ℓ_ct n + S_lab.ℓ_ct n)) ≤ 4 * Q :=
    calc ℓ * (ℓ * ((S_lab.ℓ_ek n + 1) + S_lab.ℓ_m n) + ℓ * (S_lab.ℓ_ct n + S_lab.ℓ_ct n))
        ≤ ℓ * (ℓ * (2 * M) + ℓ * (2 * M)) := by
            refine Nat.mul_le_mul_left ℓ (Nat.add_le_add ?_ ?_)
            · exact Nat.mul_le_mul_left ℓ (by omega)
            · exact Nat.mul_le_mul_left ℓ (by omega)
      _ = 4 * (ℓ * ℓ * M) := by ring
      _ ≤ 4 * Q := Nat.mul_le_mul_left 4 hℓℓQ
  have h3 : ℓ * S_lab.ℓ_ek n ≤ Q :=
    le_trans (Nat.mul_le_mul_left ℓ (by omega : S_lab.ℓ_ek n ≤ M)) hℓQ
  have h4 : ℓ * S_lab.ℓ_m n ≤ Q :=
    le_trans (Nat.mul_le_mul_left ℓ (by omega : S_lab.ℓ_m n ≤ M)) hℓQ
  have h5 : ℓ ≤ Q := le_trans (Nat.le_mul_of_pos_right ℓ (by omega : 0 < M)) hℓQ
  have h6 : prefW ≤ Q :=
    le_trans (by omega : prefW ≤ M) (Nat.le_mul_of_pos_left M (Nat.mul_pos (Nat.succ_pos ℓ)
      (Nat.succ_pos ℓ)))
  have h50 : 50 * (ℓ + 1) * (ℓ + 1) * M = 50 * Q := by dsimp only [Q]; ring
  rw [h50]
  omega

/-! ### Construction 2 (`normalFormExpandedScheme`, `main.tex` L615–645) -/

/-- Key-generation program `Gen^nf` of Construction 2 (`main.tex` L618–623): samples `dk¹ ← S1.gen`
and `ℓ = S1.ℓ_dk n` independent keys `sk_i ← S_re.gen` (keeping the `dk` component), forms
`sk = (sk_1, …, sk_ℓ, dk¹)`, and outputs `(sk, sk)`. -/
noncomputable def nfGenProg (S1 S_re : QuantumEncScheme) (n : ℕ) :
    QProg 0 ((S1.ℓ_dk n * S_re.ℓ_dk n + S1.ℓ_dk n) + (S1.ℓ_dk n * S_re.ℓ_dk n + S1.ℓ_dk n)) :=
  let ℓ := S1.ℓ_dk n
  let dkW := S_re.ℓ_dk n
  let sampleDk1 : QProg 0 ℓ :=
    (S1.gen n).comp ((QProg.swap (S1.ℓ_ek n) ℓ).comp
      ((QProg.traceRight ℓ (S1.ℓ_ek n)).comp (QProg.dephase ℓ)))
  let sampleSkOne : QProg 0 dkW :=
    (S_re.gen n).comp ((QProg.swap (S_re.ℓ_ek n) dkW).comp
      ((QProg.traceRight dkW (S_re.ℓ_ek n)).comp (QProg.dephase dkW)))
  let sampleSks : QProg 0 (ℓ * dkW) :=
    (QProg.reindex (finCongr (Nat.mul_zero ℓ).symm)).comp (QProg.foldTensor ℓ fun _ => sampleSkOne)
  let sampleSk : QProg 0 (ℓ * dkW + ℓ) :=
    (QProg.reindex (finCongr (by simp : 0 = 0 + 0))).comp (sampleSks.tensor sampleDk1)
  sampleSk.comp (QProg.copyBits (ℓ * dkW + ℓ))

/-- Encryption program `Enc^nf` of Construction 2 (`main.tex` L624–635). -/
noncomputable def nfEncProg
    (S1 : QuantumEncScheme) (h1_m : S1.ℓ_m = fun _ => 1)
    (D : DQRE) (S_re : QuantumEncScheme) (h1_re : ∀ n, 1 ≤ S_re.ℓ_m n)
    (hre_ekdk : S_re.ℓ_ek = S_re.ℓ_dk)
    (ℓ_m : ℕ → ℕ) (hℓm : PolynomiallyBounded ℓ_m) (n : ℕ) :
    QProg ((S1.ℓ_dk n * S_re.ℓ_dk n + S1.ℓ_dk n) + ℓ_m n)
      (expPrefixW S1 h1_m D ℓ_m n +
        S1.ℓ_dk n * ((expLabScheme S1 h1_m D S_re h1_re ℓ_m hℓm).ℓ_ct n +
          (expLabScheme S1 h1_m D S_re h1_re ℓ_m hℓm).ℓ_ct n)) :=
  let S_lab := expLabScheme S1 h1_m D S_re h1_re ℓ_m hℓm
  let ℓ := S1.ℓ_dk n
  let prefW := expPrefixW S1 h1_m D ℓ_m n
  let castSks : QProg (ℓ * S_re.ℓ_dk n) (ℓ * S_re.ℓ_ek n) :=
    QProg.reindex (finCongr (congrArg (ℓ * ·) (congrFun hre_ekdk n).symm))
  let dupDk1 : QProg ((ℓ * S_re.ℓ_dk n + ℓ) + ℓ_m n)
      (((ℓ * S_re.ℓ_ek n + (ℓ + ℓ)) + ℓ_m n) + S1.ℓ_ct n) :=
    ((castSks.tensor (QProg.copyBits ℓ)).tensor (QProg.id (ℓ_m n))).comp
      (QProg.appendZero ((ℓ * S_re.ℓ_ek n + (ℓ + ℓ)) + ℓ_m n) (S1.ℓ_ct n))
  let route : QProg (((ℓ * S_re.ℓ_ek n + (ℓ + ℓ)) + ℓ_m n) + S1.ℓ_ct n)
      ((ℓ * S_re.ℓ_ek n + ℓ) + ((ℓ_m n + ℓ) + S1.ℓ_ct n)) :=
    QProg.reindex (nfEncSplitKeyMsgEquiv (ℓ * S_re.ℓ_ek n) ℓ (ℓ_m n) (S1.ℓ_ct n))
  let encCore := D.encodeCoreProg n (constMsgTemplate S1 h1_m ℓ_m n)
  let runCore : QProg ((ℓ * S_re.ℓ_ek n + ℓ) + ((ℓ_m n + ℓ) + S1.ℓ_ct n))
      ((ℓ * S_re.ℓ_ek n + ℓ) + (prefW + ℓ * S_lab.ℓ_m n)) :=
    (QProg.id (ℓ * S_re.ℓ_ek n + ℓ)).tensor encCore
  ((dupDk1.comp route).comp runCore).comp (nfEncWrapLabelsProg S_lab n ℓ prefW)

/-- Decryption program `Dec^nf` of Construction 2 (`main.tex` L636–643), identical to
Construction 1. -/
@[expose]
noncomputable def nfDecProg
    (S1 : QuantumEncScheme) (h1_m : S1.ℓ_m = fun _ => 1)
    (D : DQRE) (S_re : QuantumEncScheme) (h1_re : ∀ n, 1 ≤ S_re.ℓ_m n)
    (ℓ_m : ℕ → ℕ) (hℓm : PolynomiallyBounded ℓ_m) (n : ℕ) :
    QProg ((S1.ℓ_dk n * S_re.ℓ_dk n + S1.ℓ_dk n) +
        (expPrefixW S1 h1_m D ℓ_m n +
          S1.ℓ_dk n * ((expLabScheme S1 h1_m D S_re h1_re ℓ_m hℓm).ℓ_ct n +
            (expLabScheme S1 h1_m D S_re h1_re ℓ_m hℓm).ℓ_ct n)))
      (ℓ_m n) :=
  (decUnwrapLabelsProg (expLabScheme S1 h1_m D S_re h1_re ℓ_m hℓm) n (S1.ℓ_dk n)
      (expPrefixW S1 h1_m D ℓ_m n)).comp
    (D.dec n (expSize S1 h1_m ℓ_m n) (S1.ℓ_ct n) (S1.ℓ_dk n) (ℓ_m n))

/-- **Construction 2 (`main.tex` L615–645)**: normal-form reusable uncloneable encryption scheme
for `ℓ_m(λ)`-bit messages built from a one-time uncloneable bit `S1`, a DQRE `D`, and a normal-form
pseudorandom reusable IND-CPA SKE `S_re` (`S_re.ℓ_ek = S_re.ℓ_dk`). -/
@[expose]
noncomputable def normalFormExpandedScheme
    (S1 : QuantumEncScheme) (h1_m : S1.ℓ_m = fun _ => 1)
    (D : DQRE) (S_re : QuantumEncScheme) (h1_re : ∀ n, 1 ≤ S_re.ℓ_m n)
    (hre_ekdk : S_re.ℓ_ek = S_re.ℓ_dk)
    (ℓ_m : ℕ → ℕ) (hℓm : PolynomiallyBounded ℓ_m) : QuantumEncScheme where
  ℓ_ek n := S1.ℓ_dk n * S_re.ℓ_dk n + S1.ℓ_dk n
  ℓ_dk n := S1.ℓ_dk n * S_re.ℓ_dk n + S1.ℓ_dk n
  ℓ_m := ℓ_m
  ℓ_ct n :=
    expPrefixW S1 h1_m D ℓ_m n +
      S1.ℓ_dk n * ((expLabScheme S1 h1_m D S_re h1_re ℓ_m hℓm).ℓ_ct n +
        (expLabScheme S1 h1_m D S_re h1_re ℓ_m hℓm).ℓ_ct n)
  polyEk := (S1.polyDk.mul S_re.polyDk).add S1.polyDk
  polyDk := (S1.polyDk.mul S_re.polyDk).add S1.polyDk
  polyM := hℓm
  polyCt := (polyExpPrefixW S1 h1_m D ℓ_m hℓm).add
    (S1.polyDk.mul ((expLabScheme S1 h1_m D S_re h1_re ℓ_m hℓm).polyCt.add
      (expLabScheme S1 h1_m D S_re h1_re ℓ_m hℓm).polyCt))
  gen := nfGenProg S1 S_re
  enc := nfEncProg S1 h1_m D S_re h1_re hre_ekdk ℓ_m hℓm
  dec := nfDecProg S1 h1_m D S_re h1_re ℓ_m hℓm
  polyGen := by
    have hd1 := S1.polyDk.add (PolynomiallyBounded.const 1)
    have hM := (((((S1.polyGen.add S1.polyEk).add S1.polyDk).add S_re.polyGen).add
      S_re.polyEk).add S_re.polyDk).add (PolynomiallyBounded.const 1)
    have hbd := (((PolynomiallyBounded.const 20).mul hd1).mul hd1).mul hM
    refine hbd.mono_of_le fun n => ?_
    dsimp only [nfGenProg]
    simp only [QProg.cost_comp, QProg.cost_tensor, QProg.cost_swap, QProg.cost_traceRight,
      QProg.cost_dephase, QProg.cost_reindex, QProg.cost_copyBits]
    set d := S1.ℓ_dk n
    set M := (S1.gen n).cost + S1.ℓ_ek n + S1.ℓ_dk n + (S_re.gen n).cost +
      S_re.ℓ_ek n + S_re.ℓ_dk n + 1
    let sampleSkOne : QProg 0 (S_re.ℓ_dk n) :=
      (S_re.gen n).comp ((QProg.swap (S_re.ℓ_ek n) (S_re.ℓ_dk n)).comp
        ((QProg.traceRight (S_re.ℓ_dk n) (S_re.ℓ_ek n)).comp (QProg.dephase (S_re.ℓ_dk n))))
    have hfold := QProg.cost_foldTensor d (fun _ : Fin d => sampleSkOne)
    have hsum : (∑ _i : Fin d, sampleSkOne.cost) ≤ d * (3 * M) := by
      calc ∑ _i : Fin d, sampleSkOne.cost
          ≤ ∑ _i : Fin d, (3 * M) := Finset.sum_le_sum fun _ _ => by
              dsimp only [sampleSkOne]
              simp only [QProg.cost_comp, QProg.cost_swap, QProg.cost_traceRight,
                QProg.cost_dephase]
              omega
        _ = d * (3 * M) := by simp
    let Q := (d + 1) * (d + 1) * M
    have hd_le : d ≤ (d + 1) * (d + 1) :=
      le_trans (Nat.le_succ d) (Nat.le_mul_of_pos_right _ (Nat.succ_pos d))
    have hdd_le : d * d ≤ (d + 1) * (d + 1) := Nat.mul_le_mul (Nat.le_succ d) (Nat.le_succ d)
    have hdQ : d * M ≤ Q := Nat.mul_le_mul_right M hd_le
    have hddQ : d * d * M ≤ Q := Nat.mul_le_mul_right M hdd_le
    have h1 : d * (3 * M) ≤ 3 * Q :=
      calc d * (3 * M) = 3 * (d * M) := by ring
        _ ≤ 3 * Q := Nat.mul_le_mul_left 3 hdQ
    have h2 : d * (d * 0 + d * S_re.ℓ_dk n) ≤ Q :=
      calc d * (d * 0 + d * S_re.ℓ_dk n) = d * d * S_re.ℓ_dk n := by ring
        _ ≤ d * d * M := Nat.mul_le_mul_left _ (by omega)
        _ ≤ Q := hddQ
    have h3 : d * S_re.ℓ_dk n ≤ Q :=
      le_trans (Nat.mul_le_mul_left d (by omega : S_re.ℓ_dk n ≤ M)) hdQ
    have h4 : M ≤ Q :=
      Nat.le_mul_of_pos_left M (Nat.mul_pos (Nat.succ_pos d) (Nat.succ_pos d))
    have h20 : 20 * (d + 1) * (d + 1) * M = 20 * Q := by dsimp only [Q]; ring
    change 0 + (0 + (QProg.foldTensor d fun _ => sampleSkOne).cost +
      ((S1.gen n).cost + (S1.ℓ_ek n + d + (S1.ℓ_ek n + d)))) +
      2 * (d * S_re.ℓ_dk n + d) ≤ 20 * (d + 1) * (d + 1) * M
    rw [h20]
    omega
  polyEnc := by
    have hPW := polyExpPrefixW S1 h1_m D ℓ_m hℓm
    have hcore_poly := polyCost_encodeCoreProg_constMsg S1 h1_m D ℓ_m hℓm
    have hd1 := S1.polyDk.add (PolynomiallyBounded.const 1)
    have hM := (((((((S_re.polyEk.add S_re.polyDk).add
      (expLabScheme S1 h1_m D S_re h1_re ℓ_m hℓm).polyM).add
      (expLabScheme S1 h1_m D S_re h1_re ℓ_m hℓm).polyCt).add
      (expLabScheme S1 h1_m D S_re h1_re ℓ_m hℓm).polyEnc).add
      hℓm).add S1.polyCt).add hPW).add (PolynomiallyBounded.const 1)
    have hbd := hcore_poly.add ((((PolynomiallyBounded.const 100).mul hd1).mul hd1).mul hM)
    refine hbd.mono_of_le fun n => ?_
    set d := S1.ℓ_dk n
    have hwrap := cost_nfEncWrapLabelsProg_le (expLabScheme S1 h1_m D S_re h1_re ℓ_m hℓm) n
      d (expPrefixW S1 h1_m D ℓ_m n)
    have hcost_nf : (nfEncProg S1 h1_m D S_re h1_re hre_ekdk ℓ_m hℓm n).cost =
        (d * S_re.ℓ_dk n + 2 * d + 0 + S1.ℓ_ct n) +
        ((d * S_re.ℓ_ek n + (d + d)) + ℓ_m n + S1.ℓ_ct n) +
        (D.encodeCoreProg n (constMsgTemplate S1 h1_m ℓ_m n)).cost +
        (nfEncWrapLabelsProg (expLabScheme S1 h1_m D S_re h1_re ℓ_m hℓm) n d
          (expPrefixW S1 h1_m D ℓ_m n)).cost := by
      dsimp only [nfEncProg]
      erw [QProg.cost_comp, QProg.cost_comp, QProg.cost_comp, QProg.cost_comp,
        QProg.cost_tensor, QProg.cost_tensor, QProg.cost_tensor, QProg.cost_reindex,
        QProg.cost_copyBits, QProg.cost_id, QProg.cost_id, QProg.cost_appendZero,
        QProg.cost_reindex, Nat.zero_add]
      rfl
    set M := S_re.ℓ_ek n + S_re.ℓ_dk n +
      (expLabScheme S1 h1_m D S_re h1_re ℓ_m hℓm).ℓ_m n +
      (expLabScheme S1 h1_m D S_re h1_re ℓ_m hℓm).ℓ_ct n +
      ((expLabScheme S1 h1_m D S_re h1_re ℓ_m hℓm).enc n).cost +
      ℓ_m n + S1.ℓ_ct n + expPrefixW S1 h1_m D ℓ_m n + 1
    let Q := (d + 1) * (d + 1) * M
    have hd_le : d ≤ (d + 1) * (d + 1) :=
      le_trans (Nat.le_succ d) (Nat.le_mul_of_pos_right _ (Nat.succ_pos d))
    have hdQ : d * M ≤ Q := Nat.mul_le_mul_right M hd_le
    have h1 : d * S_re.ℓ_dk n ≤ Q :=
      le_trans (Nat.mul_le_mul_left d (by omega : S_re.ℓ_dk n ≤ M)) hdQ
    have h2 : d * S_re.ℓ_ek n ≤ Q :=
      le_trans (Nat.mul_le_mul_left d (by omega : S_re.ℓ_ek n ≤ M)) hdQ
    have h3 : d ≤ Q := le_trans (Nat.le_mul_of_pos_right d (by omega : 0 < M)) hdQ
    have h4 : M ≤ Q := Nat.le_mul_of_pos_left M (Nat.mul_pos (Nat.succ_pos d) (Nat.succ_pos d))
    have h5 : (nfEncWrapLabelsProg (expLabScheme S1 h1_m D S_re h1_re ℓ_m hℓm) n d
        (expPrefixW S1 h1_m D ℓ_m n)).cost ≤ 50 * Q := by
      have hek : (expLabScheme S1 h1_m D S_re h1_re ℓ_m hℓm).ℓ_ek n = S_re.ℓ_ek n := rfl
      have ha : 50 * (d + 1) * (d + 1) *
          ((expLabScheme S1 h1_m D S_re h1_re ℓ_m hℓm).ℓ_ek n +
            (expLabScheme S1 h1_m D S_re h1_re ℓ_m hℓm).ℓ_m n +
            (expLabScheme S1 h1_m D S_re h1_re ℓ_m hℓm).ℓ_ct n +
            ((expLabScheme S1 h1_m D S_re h1_re ℓ_m hℓm).enc n).cost +
            expPrefixW S1 h1_m D ℓ_m n + 1) ≤ 50 * (d + 1) * (d + 1) * M :=
        Nat.mul_le_mul_left _ (by omega)
      have hb : 50 * (d + 1) * (d + 1) * M = 50 * Q := by dsimp only [Q]; ring
      omega
    have h100 : 100 * (d + 1) * (d + 1) * M = 100 * Q := by dsimp only [Q]; ring
    change (nfEncProg S1 h1_m D S_re h1_re hre_ekdk ℓ_m hℓm n).cost ≤
      (D.encodeCoreProg n (constMsgTemplate S1 h1_m ℓ_m n)).cost +
      100 * (d + 1) * (d + 1) * M
    rw [hcost_nf, h100]
    omega
  polyDec := by
    let S_lab := expLabScheme S1 h1_m D S_re h1_re ℓ_m hℓm
    have hS := polyExpSize S1 h1_m ℓ_m hℓm
    have hDC := D.polyDecCost _ _ _ _ hS S1.polyCt S1.polyDk hℓm
    have hPW := polyExpPrefixW S1 h1_m D ℓ_m hℓm
    have hd1 := S1.polyDk.add (PolynomiallyBounded.const 1)
    have hbig := ((((S_re.polyDk.add S_lab.polyM).add S_lab.polyCt).add S_lab.polyDec).add
      hPW).add (PolynomiallyBounded.const 1)
    have hbd := hDC.add ((((PolynomiallyBounded.const 50).mul hd1).mul hd1).mul hbig)
    refine hbd.mono_of_le fun n => ?_
    have hunwrap := cost_decUnwrapLabelsProg_le S_lab n (S1.ℓ_dk n) (expPrefixW S1 h1_m D ℓ_m n)
    change (decUnwrapLabelsProg S_lab n (S1.ℓ_dk n) (expPrefixW S1 h1_m D ℓ_m n)).cost ≤
      50 * (S1.ℓ_dk n + 1) * (S1.ℓ_dk n + 1) *
        (S_re.ℓ_dk n + S_lab.ℓ_m n + S_lab.ℓ_ct n + (S_lab.dec n).cost +
          expPrefixW S1 h1_m D ℓ_m n + 1) at hunwrap
    have hdecD := D.dec_cost_le n (expSize S1 h1_m ℓ_m n) (S1.ℓ_ct n) (S1.ℓ_dk n) (ℓ_m n)
    dsimp only [nfDecProg]
    erw [QProg.cost_comp]
    exact (Nat.add_le_add hunwrap hdecD).trans (le_of_eq (Nat.add_comm _ _))

/-- Coerce a `CloneAdversary` against Construction 2 to a `CloneAdversary` against Construction 1
(identical `ℓ_m`, `ℓ_ct`, `ℓ_dk` widths). -/
@[expose]
def nfAdvToExpanded
    {S1 : QuantumEncScheme} {h1_m : S1.ℓ_m = fun _ => 1}
    {D : DQRE} {S_re : QuantumEncScheme} {h1_re : ∀ n, 1 ≤ S_re.ℓ_m n}
    {hre_ekdk : S_re.ℓ_ek = S_re.ℓ_dk}
    {ℓ_m t t' : ℕ → ℕ} {hℓm : PolynomiallyBounded ℓ_m}
    (adv : CloneAdversary (normalFormExpandedScheme S1 h1_m D S_re h1_re hre_ekdk ℓ_m hℓm) t t') :
    CloneAdversary (expandedScheme S1 h1_m D S_re h1_re ℓ_m hℓm) t t' where
  regQ := adv.regQ
  polyReg := adv.polyReg
  C := adv.C
  pirateAdviceQ := adv.pirateAdviceQ
  polyPirateAdvice := adv.polyPirateAdvice
  pirateAdvice := adv.pirateAdvice
  pirateProg := adv.pirateProg
  polyPirateCost := adv.polyPirateCost

/-! ### Key Distribution, Normal Form, Encryption Factorization, and Correctness -/

/-- Exact key-generation map for Construction 2: outputs `(sk, sk)` with
`sk = (dk_0, …, dk_{ℓ - 1}, dk¹)`. -/
@[expose]
def nfKeyMap (S1 S_re : QuantumEncScheme) (n : ℕ)
    (p1 : (Fin (S1.ℓ_ek n) → Bool) × (Fin (S1.ℓ_dk n) → Bool))
    (sks : Fin (S1.ℓ_dk n) → (Fin (S_re.ℓ_ek n) → Bool) × (Fin (S_re.ℓ_dk n) → Bool)) :
    (Fin (S1.ℓ_dk n * S_re.ℓ_dk n + S1.ℓ_dk n) → Bool) ×
    (Fin (S1.ℓ_dk n * S_re.ℓ_dk n + S1.ℓ_dk n) → Bool) :=
  let sk := appendBits (packBlocksEquiv (S1.ℓ_dk n) (S_re.ℓ_dk n) fun i => (sks i).2) p1.2
  (sk, sk)

/-- Decryption-key projection of `nfKeyMap`. -/
theorem nfKeyMap_snd (S1 S_re : QuantumEncScheme) (n : ℕ)
    (p1 : (Fin (S1.ℓ_ek n) → Bool) × (Fin (S1.ℓ_dk n) → Bool))
    (sks : Fin (S1.ℓ_dk n) → (Fin (S_re.ℓ_ek n) → Bool) × (Fin (S_re.ℓ_dk n) → Bool)) :
    (nfKeyMap S1 S_re n p1 sks).2 =
      appendBits (packBlocksEquiv (S1.ℓ_dk n) (S_re.ℓ_dk n) fun i => (sks i).2) p1.2 := rfl

/-- Helper: sampling `S.gen n`, discarding `ek`, and dephasing `dk` yields
`mixState (S.genDist n) (fun p => basisState p.2)`. -/
private theorem eval_sampleDk_zero (S : QuantumEncScheme) (n : ℕ) :
    ((S.gen n).comp ((QProg.swap (S.ℓ_ek n) (S.ℓ_dk n)).comp
      ((QProg.traceRight (S.ℓ_dk n) (S.ℓ_ek n)).comp
        (QProg.dephase (S.ℓ_dk n))))).eval.applyState (zeroState 0) =
    mixState (S.genDist n) (fun p => basisState p.2) := by
  have htr_deph : ((QProg.swap (S.ℓ_ek n) (S.ℓ_dk n)).comp
        ((QProg.traceRight (S.ℓ_dk n) (S.ℓ_ek n)).comp (QProg.dephase (S.ℓ_dk n)))).eval =
      ((QProg.dephase (S.ℓ_ek n + S.ℓ_dk n)).comp
        ((QProg.swap (S.ℓ_ek n) (S.ℓ_dk n)).comp
          (QProg.traceRight (S.ℓ_dk n) (S.ℓ_ek n)))).eval := by
    apply CPTPChannel.ext; ext M a b
    simp only [QProg.eval_comp, QProg.eval_swap, QProg.eval_traceRight,
      CPTPChannel.comp_toLinearMap, LinearMap.comp_apply,
      CPTPChannel.partialTraceRight_toLinearMap, CPTPChannel.reindex_toLinearMap_apply,
      partialTraceRight_apply, QProg.eval_dephase_toLinearMap_apply, splitBitsEquiv_symm_apply]
    by_cases hab : a = b
    · subst hab; simp only [↓reduceIte]
    · simp only [hab, ↓reduceIte]; symm
      refine Finset.sum_eq_zero fun k _ => ?_
      have hne : (bitEquiv ((finSumFinEquiv.symm.trans
          (Equiv.sumComm (Fin (S.ℓ_ek n)) (Fin (S.ℓ_dk n)))).trans finSumFinEquiv)).symm
            (appendBits a k) ≠
          (bitEquiv ((finSumFinEquiv.symm.trans
            (Equiv.sumComm (Fin (S.ℓ_ek n)) (Fin (S.ℓ_dk n)))).trans finSumFinEquiv)).symm
            (appendBits b k) := fun h => by
        have h1 := (bitEquiv _).symm.injective h
        have h2 := congrArg (fun z => (splitBitsEquiv (S.ℓ_dk n) (S.ℓ_ek n) z).1) h1
        rw [splitBitsEquiv_appendBits, splitBitsEquiv_appendBits] at h2
        exact hab h2
      simp [hne]
  have hcomp : ((S.gen n).comp ((QProg.swap (S.ℓ_ek n) (S.ℓ_dk n)).comp
        ((QProg.traceRight (S.ℓ_dk n) (S.ℓ_ek n)).comp (QProg.dephase (S.ℓ_dk n))))).eval =
      (((S.gen n).comp (QProg.dephase (S.ℓ_ek n + S.ℓ_dk n))).comp
        ((QProg.swap (S.ℓ_ek n) (S.ℓ_dk n)).comp
          (QProg.traceRight (S.ℓ_dk n) (S.ℓ_ek n)))).eval := by
    simp only [QProg.eval_comp, ← CPTPChannel.comp_assoc] at htr_deph ⊢
    rw [htr_deph]
  rw [hcomp, QProg.eval_comp, CPTPChannel.comp_applyState, eval_gen_dephase_eq_mixState,
    CPTPChannel.applyState_mixState]
  congr 1; funext p
  rw [QProg.eval_comp, CPTPChannel.comp_applyState, QProg.eval_swap_basisState,
    ← joinState_basisState, QProg.eval_traceRight_joinState]

/-- Exact key-generation distribution of Construction 2. -/
theorem normalFormExpandedScheme_genDist_eq
    (S1 : QuantumEncScheme) (h1_m : S1.ℓ_m = fun _ => 1)
    (D : DQRE) (S_re : QuantumEncScheme) (h1_re : ∀ n, 1 ≤ S_re.ℓ_m n)
    (hre_ekdk : S_re.ℓ_ek = S_re.ℓ_dk)
    (ℓ_m : ℕ → ℕ) (hℓm : PolynomiallyBounded ℓ_m) (n : ℕ) :
    (normalFormExpandedScheme S1 h1_m D S_re h1_re hre_ekdk ℓ_m hℓm).genDist n =
      (pairPMF (S1.genDist n) (prodPMF (ι := Fin (S1.ℓ_dk n)) (S_re.genDist n))).map
        (fun ω => nfKeyMap S1 S_re n ω.1 ω.2) := by
  set ℓ := S1.ℓ_dk n
  set dkW := S_re.ℓ_dk n
  rw [QuantumEncScheme.genDist_eq]
  change measureMap (splitBitsEquiv (ℓ * dkW + ℓ) (ℓ * dkW + ℓ))
      ((nfGenProg S1 S_re n).eval.applyState (zeroState 0)) = _
  rw [← measureMap_splitBits_mixState]
  congr 1
  have h0_0 : (QProg.reindex (finCongr (by simp : 0 = 0 + 0))).eval.applyState (zeroState 0) =
      joinState (zeroState 0) (zeroState 0) := by
    apply DensityState.ext; ext a b
    simp [QProg.eval_reindex, CPTPChannel.reindex_applyState, reindexState_mat, zeroState_eq,
      basisState_mat_apply, Subsingleton.elim _ (fun _ : Fin 0 => false)]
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
    simp only [and_self, ite_eq_left_iff]
    intro hne
    exact absurd (Subsingleton.elim _ _) hne
  have hsks : ((QProg.reindex (finCongr (Nat.mul_zero ℓ).symm)).comp
        (QProg.foldTensor ℓ fun _ =>
          (S_re.gen n).comp ((QProg.swap (S_re.ℓ_ek n) dkW).comp
            ((QProg.traceRight dkW (S_re.ℓ_ek n)).comp (QProg.dephase dkW))))).eval.applyState
        (zeroState 0) =
      mixState (prodPMF (ι := Fin ℓ) (S_re.genDist n))
        (fun f => basisState (packBlocksEquiv ℓ dkW fun i => (f i).2)) := by
    rw [QProg.eval_comp, CPTPChannel.comp_applyState, h0_l, QProg.eval_foldTensor_foldTensorStates]
    have h1 : ((S_re.gen n).comp ((QProg.swap (S_re.ℓ_ek n) dkW).comp
          ((QProg.traceRight dkW (S_re.ℓ_ek n)).comp (QProg.dephase dkW)))).eval.applyState
          (zeroState 0) = mixState (S_re.genDist n) (fun p => basisState p.2) :=
      eval_sampleDk_zero S_re n
    rw [h1]
    exact foldTensorStates_mixState ℓ (S_re.genDist n) (fun p => p.2)
  dsimp only [nfGenProg]
  rw [QProg.eval_comp, CPTPChannel.comp_applyState, QProg.eval_comp, CPTPChannel.comp_applyState,
    h0_0, QProg.eval_tensor_joinState, hsks, eval_sampleDk_zero, joinState_mixState,
    CPTPChannel.applyState_mixState]
  apply DensityState.ext; ext u v
  simp only [mixState_mat, Matrix.sum_apply, Matrix.smul_apply]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p1 _ => Finset.sum_congr rfl fun sks _ => ?_
  rw [pairPMF_toReal, pairPMF_toReal, mul_comm ((S1.genDist n p1).toReal)]
  congr 1
  rw [joinState_basisState, QProg.eval_copyBits_basisState]
  rfl

/-- **Normal-form property of Construction 2 (`main.tex` L646)**: `ek = dk` with probability `1`. -/
theorem normalFormExpandedScheme_isNormalForm
    (S1 : QuantumEncScheme) (h1_m : S1.ℓ_m = fun _ => 1)
    (D : DQRE) (S_re : QuantumEncScheme) (h1_re : ∀ n, 1 ≤ S_re.ℓ_m n)
    (hre_ekdk : S_re.ℓ_ek = S_re.ℓ_dk)
    (ℓ_m : ℕ → ℕ) (hℓm : PolynomiallyBounded ℓ_m) :
    (normalFormExpandedScheme S1 h1_m D S_re h1_re hre_ekdk ℓ_m hℓm).IsNormalForm := by
  rw [QuantumEncScheme.isNormalForm_iff_support]
  refine ⟨rfl, fun n ek dk hsupp => ?_⟩
  rw [normalFormExpandedScheme_genDist_eq] at hsupp
  erw [PMF.mem_support_map_iff] at hsupp
  rcases hsupp with ⟨⟨p1, sks⟩, _, hKeq⟩
  have h1 : ek = (nfKeyMap S1 S_re n p1 sks).1 := (congrArg Prod.fst hKeq).symm
  have h2 : dk = (nfKeyMap S1 S_re n p1 sks).2 := (congrArg Prod.snd hKeq).symm
  rw [h1, h2]
  erw [bitEquiv_finCongr_refl]
  rfl

/-- Exact ciphertext factorization of Construction 2 through `D.encodeCoreProg` and
`nfEncWrapLabelsProg`. -/
theorem normalFormExpandedScheme_encState_eq
    (S1 : QuantumEncScheme) (h1_m : S1.ℓ_m = fun _ => 1)
    (D : DQRE) (S_re : QuantumEncScheme) (h1_re : ∀ n, 1 ≤ S_re.ℓ_m n)
    (hre_ekdk : S_re.ℓ_ek = S_re.ℓ_dk)
    (ℓ_m : ℕ → ℕ) (hℓm : PolynomiallyBounded ℓ_m) (n : ℕ)
    (skBlocks : Fin (S1.ℓ_dk n * S_re.ℓ_dk n) → Bool)
    (dk1 : Fin (S1.ℓ_dk n) → Bool) (m : Fin (ℓ_m n) → Bool) :
    (normalFormExpandedScheme S1 h1_m D S_re h1_re hre_ekdk ℓ_m hℓm).encState n
        (appendBits skBlocks dk1) m =
      (nfEncWrapLabelsProg (expLabScheme S1 h1_m D S_re h1_re ℓ_m hℓm) n (S1.ℓ_dk n)
          (expPrefixW S1 h1_m D ℓ_m n)).eval.applyState
        (joinState
          (basisState (appendBits
            (bitEquiv (finCongr (congrArg (S1.ℓ_dk n * ·) (congrFun hre_ekdk n).symm)) skBlocks)
            dk1))
          ((D.encodeCoreProg n (constMsgTemplate S1 h1_m ℓ_m n)).eval.applyState
            (joinState (basisState (appendBits m dk1)) (zeroState (S1.ℓ_ct n))))) := by
  erw [QuantumEncScheme.encState_eq]
  let ℓ := S1.ℓ_dk n
  let ekW := S_re.ℓ_ek n
  let skCast : Fin (ℓ * ekW) → Bool :=
    bitEquiv (finCongr (congrArg (ℓ * ·) (congrFun hre_ekdk n).symm)) skBlocks
  change (nfEncProg S1 h1_m D S_re h1_re hre_ekdk ℓ_m hℓm n).eval.applyState
      (basisState (appendBits (appendBits skBlocks dk1) m)) = _
  have hdup : ((((QProg.reindex (finCongr (congrArg (ℓ * ·) (congrFun hre_ekdk n).symm))).tensor
        (QProg.copyBits ℓ)).tensor (QProg.id (ℓ_m n))).comp
        (QProg.appendZero ((ℓ * ekW + (ℓ + ℓ)) + ℓ_m n) (S1.ℓ_ct n))).eval.applyState
        (basisState (appendBits (appendBits skBlocks dk1) m)) =
      joinState (basisState (appendBits (appendBits skCast (appendBits dk1 dk1)) m))
        (zeroState (S1.ℓ_ct n)) := by
    rw [QProg.eval_comp, CPTPChannel.comp_applyState, QProg.eval_appendZero_applyState]
    congr 1
    rw [← joinState_basisState (appendBits skBlocks dk1) m, ← joinState_basisState skBlocks dk1,
      QProg.eval_tensor_joinState, QProg.eval_tensor_joinState, QProg.eval_reindex_basisState,
      QProg.eval_id, CPTPChannel.id_applyState, QProg.eval_copyBits_basisState,
      joinState_basisState, joinState_basisState]
  have hsp : (QProg.reindex (nfEncSplitKeyMsgEquiv (ℓ * ekW) ℓ (ℓ_m n)
        (S1.ℓ_ct n))).eval.applyState
      (joinState (basisState (appendBits (appendBits skCast (appendBits dk1 dk1)) m))
        (zeroState (S1.ℓ_ct n))) =
      joinState (basisState (appendBits skCast dk1))
        (joinState (basisState (appendBits m dk1)) (zeroState (S1.ℓ_ct n))) := by
    simp only [zeroState_eq, joinState_basisState, QProg.eval_reindex_basisState]
    congr 1; ext i; rw [bitEquiv_apply]
    revert i
    refine Fin.addCases (fun j => ?_) (fun j => ?_)
    · rw [appendBits_fst]
      revert j
      refine Fin.addCases (fun u => ?_) (fun u => ?_)
      · simp only [nfEncSplitKeyMsgEquiv, Equiv.symm_trans_apply, Equiv.symm_symm,
          Equiv.sumCongr_symm, Equiv.sumCongr_apply, Equiv.refl_symm, Equiv.refl_apply,
          Sum.map_inl, Equiv.coe_fn_symm_mk, finSumFinEquiv_symm_apply_castAdd,
          finSumFinEquiv_apply_left, appendBits_fst]
        exact (appendBits_fst (m := ℓ * ekW) skCast dk1 u).symm
      · simp only [nfEncSplitKeyMsgEquiv, Equiv.symm_trans_apply, Equiv.symm_symm,
          Equiv.sumCongr_symm, Equiv.sumCongr_apply, Equiv.refl_symm,
          Sum.map_inl, Sum.map_inr, Equiv.coe_fn_symm_mk, finSumFinEquiv_symm_apply_castAdd,
          finSumFinEquiv_symm_apply_natAdd, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
          appendBits_fst, appendBits_snd]
    · rw [appendBits_snd]
      revert j
      refine Fin.addCases (fun u => ?_) (fun u => ?_)
      · rw [appendBits_fst]
        revert u
        refine Fin.addCases (fun v => ?_) (fun v => ?_)
        · simp only [nfEncSplitKeyMsgEquiv, Equiv.symm_trans_apply, Equiv.symm_symm,
            Equiv.sumCongr_symm, Equiv.sumCongr_apply, Equiv.refl_symm, Equiv.refl_apply,
            Sum.map_inl, Sum.map_inr, Equiv.coe_fn_symm_mk, finSumFinEquiv_symm_apply_castAdd,
            finSumFinEquiv_symm_apply_natAdd, finSumFinEquiv_apply_left,
            finSumFinEquiv_apply_right, appendBits_fst, appendBits_snd]
          exact (appendBits_fst (m := ℓ_m n) m dk1 v).symm
        · simp only [nfEncSplitKeyMsgEquiv, Equiv.symm_trans_apply, Equiv.symm_symm,
            Equiv.sumCongr_symm, Equiv.sumCongr_apply, Equiv.refl_symm,
            Sum.map_inl, Sum.map_inr, Equiv.coe_fn_symm_mk, finSumFinEquiv_symm_apply_castAdd,
            finSumFinEquiv_symm_apply_natAdd, finSumFinEquiv_apply_left,
            finSumFinEquiv_apply_right, appendBits_fst, appendBits_snd]
      · simp only [nfEncSplitKeyMsgEquiv, Equiv.symm_trans_apply, Equiv.symm_symm,
          Equiv.sumCongr_symm, Equiv.sumCongr_apply, Equiv.refl_symm, Equiv.refl_apply,
          Sum.map_inr, Equiv.coe_fn_symm_mk, finSumFinEquiv_symm_apply_natAdd,
          finSumFinEquiv_apply_right, appendBits_snd]
        exact (appendBits_snd (m := ℓ_m n + ℓ) (appendBits m dk1) (fun _ => false) u).symm
  dsimp only [nfEncProg]
  erw [QProg.eval_comp, CPTPChannel.comp_applyState]
  congr 1
  rw [QProg.eval_comp, CPTPChannel.comp_applyState, QProg.eval_comp, CPTPChannel.comp_applyState,
    hdup, hsp]
  erw [QProg.eval_tensor_joinState, QProg.eval_id, CPTPChannel.id_applyState]
  rfl

/-- Casting a packed block of `dk` keys to `ek` keys matches packing the individually cast `ek`
keys under normal-form support equality. -/
theorem packBlocks_cast_eq_of_normalForm
    {S_re : QuantumEncScheme} (hre_ekdk : S_re.ℓ_ek = S_re.ℓ_dk)
    (ℓ n : ℕ) (sks : Fin ℓ → (Fin (S_re.ℓ_ek n) → Bool) × (Fin (S_re.ℓ_dk n) → Bool))
    (hcast : ∀ i : Fin ℓ, bitEquiv (finCongr (congrFun hre_ekdk n).symm) (sks i).2 = (sks i).1) :
    bitEquiv (finCongr (congrArg (ℓ * ·) (congrFun hre_ekdk n).symm))
        (packBlocksEquiv ℓ (S_re.ℓ_dk n) fun i => (sks i).2) =
      packBlocksEquiv ℓ (S_re.ℓ_ek n) fun i => (sks i).1 := by
  have heq : S_re.ℓ_ek n = S_re.ℓ_dk n := congrFun hre_ekdk n
  ext idx
  rw [bitEquiv_apply]
  have hekPos : 0 < S_re.ℓ_ek n := by by_contra h; have := idx.isLt; nlinarith
  have hdkPos : 0 < S_re.ℓ_dk n := by omega
  have hq : idx.val / S_re.ℓ_ek n < ℓ := Nat.div_lt_of_lt_mul (by have := idx.isLt; nlinarith)
  have hr : idx.val % S_re.ℓ_ek n < S_re.ℓ_ek n := Nat.mod_lt idx.val hekPos
  have hr' : idx.val % S_re.ℓ_ek n < S_re.ℓ_dk n := by omega
  have hidx_eq : (finCongr (congrArg (ℓ * ·) (congrFun hre_ekdk n).symm)).symm idx =
      ⟨(idx.val / S_re.ℓ_ek n) * S_re.ℓ_dk n + (idx.val % S_re.ℓ_ek n), by nlinarith⟩ := by
    apply Fin.ext
    simp only [finCongr_symm, finCongr_apply, Fin.val_cast]
    have hdiv : S_re.ℓ_ek n * (idx.val / S_re.ℓ_ek n) + idx.val % S_re.ℓ_ek n = idx.val :=
      Nat.div_add_mod idx.val (S_re.ℓ_ek n)
    have hmul : (idx.val / S_re.ℓ_ek n) * S_re.ℓ_dk n = S_re.ℓ_ek n * (idx.val / S_re.ℓ_ek n) := by
      rw [← heq, Nat.mul_comm]
    omega
  rw [hidx_eq]
  have hL := packBlocksEquiv_apply_block (fun i : Fin ℓ => (sks i).2)
    ⟨idx.val / S_re.ℓ_ek n, hq⟩ ⟨idx.val % S_re.ℓ_ek n, hr'⟩
  have hR := packBlocksEquiv_apply_block (fun i : Fin ℓ => (sks i).1)
    ⟨idx.val / S_re.ℓ_ek n, hq⟩ ⟨idx.val % S_re.ℓ_ek n, hr⟩
  have hblock : idx =
      ⟨(idx.val / S_re.ℓ_ek n) * S_re.ℓ_ek n + (idx.val % S_re.ℓ_ek n), by nlinarith⟩ := by
    apply Fin.ext
    have h := Nat.div_add_mod idx.val (S_re.ℓ_ek n)
    rw [Nat.mul_comm] at h
    exact h.symm
  rw [hL]; conv_rhs => rw [hblock]
  rw [hR]
  have hci := congrFun (hcast ⟨idx.val / S_re.ℓ_ek n, hq⟩) ⟨idx.val % S_re.ℓ_ek n, hr⟩
  rw [← hci, bitEquiv_apply]
  exact congrArg (sks _).2 (Fin.ext rfl)

/-- **Perfect correctness of Construction 2 (`main.tex` L646)**: if `D` is a correct DQRE and
`S_re` is a correct normal-form SKE, then `normalFormExpandedScheme` is perfectly correct. -/
theorem normalFormExpandedScheme_isCorrect
    (S1 : QuantumEncScheme) (h1_m : S1.ℓ_m = fun _ => 1)
    (D : DQRE) (hD : D.IsCorrect)
    (S_re : QuantumEncScheme) (h1_re : ∀ n, 1 ≤ S_re.ℓ_m n)
    (hre_ekdk : S_re.ℓ_ek = S_re.ℓ_dk)
    (hre_nf : ∀ (n : ℕ) (ek : Fin (S_re.ℓ_ek n) → Bool) (dk : Fin (S_re.ℓ_dk n) → Bool),
      (ek, dk) ∈ (S_re.genDist n).support →
        ek = bitEquiv (finCongr (congrFun hre_ekdk n).symm) dk)
    (hSre : S_re.IsCorrect)
    (ℓ_m : ℕ → ℕ) (hℓm : PolynomiallyBounded ℓ_m) :
    (normalFormExpandedScheme S1 h1_m D S_re h1_re hre_ekdk ℓ_m hℓm).IsCorrect := by
  let S_lab := expLabScheme S1 h1_m D S_re h1_re ℓ_m hℓm
  have hSlab : S_lab.IsCorrect := S_re.repeatBits_isCorrect h1_re _ _ hSre
  rw [QuantumEncScheme.isCorrect_iff_support] at hSlab ⊢
  intro n m ek dk hsupp
  change Fin (ℓ_m n) → Bool at m
  rw [normalFormExpandedScheme_genDist_eq] at hsupp
  erw [PMF.mem_support_map_iff] at hsupp
  rcases hsupp with ⟨⟨p1, sks⟩, hωsupp, hKeq⟩
  rw [mem_support_pairPMF, mem_support_prodPMF] at hωsupp
  rcases hωsupp with ⟨_, hsksSupp⟩
  have hkeyActive : ∀ i : Fin (S1.ℓ_dk n), (sks i) ∈ (S_lab.genDist n).support := fun i => by
    dsimp only [S_lab]; rw [expLabScheme_genDist]; exact hsksSupp i
  let ℓ := S1.ℓ_dk n
  let ekW := S_re.ℓ_ek n
  let dkW := S_re.ℓ_dk n
  let cL := expCLabLen S1 h1_m D ℓ_m n
  let prefW := expPrefixW S1 h1_m D ℓ_m n
  let dkAct := packBlocksEquiv ℓ dkW (fun i => (sks i).2)
  let ekAct := packBlocksEquiv ℓ ekW (fun i => (sks i).1)
  have hek : ek = appendBits dkAct p1.2 := (congrArg Prod.fst hKeq).symm
  have hdk : dk = appendBits dkAct p1.2 := (congrArg Prod.snd hKeq).symm
  have hskCast_eq :
      bitEquiv (finCongr (congrArg (ℓ * ·) (congrFun hre_ekdk n).symm)) dkAct = ekAct :=
    packBlocks_cast_eq_of_normalForm hre_ekdk ℓ n sks fun i =>
      (hre_nf n (sks i).1 (sks i).2 (hsksSupp i)).symm
  rw [hek, hdk]
  erw [normalFormExpandedScheme_encState_eq, QuantumEncScheme.decDist_eq]
  rw [hskCast_eq]
  change measureBasis ((nfDecProg S1 h1_m D S_re h1_re ℓ_m hℓm n).eval.applyState
      (joinState (basisState (appendBits dkAct p1.2))
        ((nfEncWrapLabelsProg S_lab n ℓ prefW).eval.applyState
          (joinState (basisState (appendBits ekAct p1.2))
            ((D.encodeCoreProg n (constMsgTemplate S1 h1_m ℓ_m n)).eval.applyState
              (joinState (basisState (appendBits m p1.2)) (zeroState (S1.ℓ_ct n)))))))) m = 1
  let wrapLabels : QProg (ℓ * S_lab.ℓ_m n) (ℓ * (S_lab.ℓ_ct n + S_lab.ℓ_ct n)) :=
    ((QProg.id (ℓ * S_lab.ℓ_ek n)).tensor (QProg.reindex (finCongr (Nat.mul_one ℓ).symm))).tensor
      (QProg.id (ℓ * S_lab.ℓ_m n)) |> fun prep =>
    ((prep.comp (QProg.reindex (interleaveTriplesEquiv ℓ (S_lab.ℓ_ek n) 1 (S_lab.ℓ_m n)))).comp
      (QProg.foldTensor ℓ fun _ => nfEncSlotPairProg S_lab n)).fixParam (appendBits ekAct p1.2)
  let unwrapLabels : QProg (ℓ * (S_lab.ℓ_ct n + S_lab.ℓ_ct n)) (ℓ * S_lab.ℓ_m n) :=
    ((QProg.id (ℓ * S_lab.ℓ_dk n)).tensor (QProg.reindex (finCongr (Nat.mul_one ℓ).symm))).tensor
      (QProg.id (ℓ * (S_lab.ℓ_ct n + S_lab.ℓ_ct n))) |> fun prep =>
    ((prep.comp (QProg.reindex
        (interleaveTriplesEquiv ℓ (S_lab.ℓ_dk n) 1 (S_lab.ℓ_ct n + S_lab.ℓ_ct n)))).comp
      (QProg.foldTensor ℓ fun _ => decSlotPairProg S_lab n)).fixParam (appendBits dkAct p1.2)
  have hroundtrip : ((QProg.dephase (ℓ * S_lab.ℓ_m n)).comp (wrapLabels.comp unwrapLabels)).eval =
      (QProg.dephase (ℓ * S_lab.ℓ_m n)).eval := by
    have h1 : ((QProg.dephase (ℓ * S_lab.ℓ_m n)).comp (wrapLabels.comp unwrapLabels)).eval =
        ((QProg.dephase (ℓ * S_lab.ℓ_m n)).comp (QProg.id (ℓ * S_lab.ℓ_m n))).eval := by
      refine QProg.eval_dephase_comp_eq_of_basisState _ _ fun labVec => ?_
      set labBlk : Fin ℓ → Fin (S_lab.ℓ_m n) → Bool :=
        (packBlocksEquiv ℓ (S_lab.ℓ_m n)).symm labVec
      have hlv : basisState labVec = foldTensorStates ℓ (fun i => basisState (labBlk i)) := by
        rw [foldTensorStates_basisState]; simp [labBlk]
      have hwrap : wrapLabels.eval.applyState (basisState labVec) =
          foldTensorStates ℓ (fun i =>
            if p1.2 i then
              joinState (maxMixedQubits (S_lab.ℓ_ct n)) (S_lab.encState n (sks i).1 (labBlk i))
            else
              joinState (S_lab.encState n (sks i).1 (labBlk i))
                (maxMixedQubits (S_lab.ℓ_ct n))) := by
        dsimp only [wrapLabels, ekAct]
        erw [QProg.eval_fixParam_applyState, QProg.eval_comp, CPTPChannel.comp_applyState,
          QProg.eval_comp, CPTPChannel.comp_applyState, ← joinState_basisState,
          QProg.eval_tensor_joinState, QProg.eval_tensor_joinState, QProg.eval_id,
          CPTPChannel.id_applyState, QProg.eval_id, CPTPChannel.id_applyState,
          reindex_mul_one_basisState, hlv, ← foldTensorStates_basisState,
          eval_reindex_interleaveTriples_foldTensorStates, QProg.eval_foldTensor_foldTensorStates]
        congr 1; funext i
        exact eval_nfEncSlotPairProg_basisState S_lab n (sks i).1 (p1.2 i) (labBlk i)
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
      cases hb : p1.2 i
      · simp only [Bool.false_eq_true, ↓reduceIte]
        erw [eval_decSlotPairProg_joinState]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hm1 := hSlab n (labBlk i) (sks i).1 (sks i).2 (hkeyActive i)
        erw [QuantumEncScheme.decDist_eq] at hm1
        exact eval_dephase_eq_basisState_of_measureBasis_eq_one _ _ hm1
      · simp only [↓reduceIte]
        erw [eval_decSlotPairProg_joinState]
        simp only [↓reduceIte]
        have hm1 := hSlab n (labBlk i) (sks i).1 (sks i).2 (hkeyActive i)
        erw [QuantumEncScheme.decDist_eq] at hm1
        exact eval_dephase_eq_basisState_of_measureBasis_eq_one _ _ hm1
    simpa only [QProg.eval_comp, QProg.eval_id, CPTPChannel.id_comp] using h1
  have hwrap_eq : ∀ σ : QubitState (prefW + ℓ * S_lab.ℓ_m n),
      (nfEncWrapLabelsProg S_lab n ℓ prefW).eval.applyState
        (joinState (basisState (appendBits ekAct p1.2)) σ) =
      (wireOnRight prefW wrapLabels.eval).applyState σ := fun σ => by
    dsimp only [nfEncWrapLabelsProg, wrapLabels]
    rw [← QProg.eval_fixParam_applyState, eval_liftPrefix_comp_tensor_fixParam]
  have hunwrap_eq : ∀ τ : QubitState (prefW + ℓ * (S_lab.ℓ_ct n + S_lab.ℓ_ct n)),
      (decUnwrapLabelsProg S_lab n ℓ prefW).eval.applyState
        (joinState (basisState (appendBits dkAct p1.2)) τ) =
      (wireOnRight prefW unwrapLabels.eval).applyState τ := fun τ => by
    rw [← QProg.eval_fixParam_applyState, eval_decUnwrapLabelsProg_fixParam,
      eval_liftPrefix_comp_tensor_fixParam]
  dsimp only [nfDecProg]
  erw [QProg.eval_comp, CPTPChannel.comp_applyState, hwrap_eq, hunwrap_eq,
    ← CPTPChannel.comp_applyState (wireOnRight prefW unwrapLabels.eval), wireOnRight_comp]
  have hdeph_enc : (wireOnRight prefW (QProg.dephase (ℓ * S_lab.ℓ_m n)).eval).applyState
      ((D.encodeCoreProg n (constMsgTemplate S1 h1_m ℓ_m n)).eval.applyState
        (joinState (basisState (appendBits m p1.2)) (zeroState (S1.ℓ_ct n)))) =
      (D.encodeCoreProg n (constMsgTemplate S1 h1_m ℓ_m n)).eval.applyState
        (joinState (basisState (appendBits m p1.2)) (zeroState (S1.ℓ_ct n))) := by
    rw [← eval_id_tensor_eq_wireOnRight]
    erw [← CPTPChannel.comp_applyState]
    exact congrArg (fun Φ : CPTPChannel _ _ => Φ.applyState _)
      (D.eval_encodeCoreProg_dephase_labels n (constMsgTemplate S1 h1_m ℓ_m n))
  have hcancel : (wireOnRight prefW (unwrapLabels.eval.comp wrapLabels.eval)).applyState
      ((D.encodeCoreProg n (constMsgTemplate S1 h1_m ℓ_m n)).eval.applyState
        (joinState (basisState (appendBits m p1.2)) (zeroState (S1.ℓ_ct n)))) =
      (D.encodeCoreProg n (constMsgTemplate S1 h1_m ℓ_m n)).eval.applyState
        (joinState (basisState (appendBits m p1.2)) (zeroState (S1.ℓ_ct n))) := by
    let σCore : QubitState (prefW + ℓ * S_lab.ℓ_m n) :=
      (D.encodeCoreProg n (constMsgTemplate S1 h1_m ℓ_m n)).eval.applyState
        (joinState (basisState (appendBits m p1.2)) (zeroState (S1.ℓ_ct n)))
    change (wireOnRight prefW (unwrapLabels.eval.comp wrapLabels.eval)).applyState σCore = σCore
    have hd' : (wireOnRight prefW (QProg.dephase (ℓ * S_lab.ℓ_m n)).eval).applyState σCore =
        σCore := hdeph_enc
    conv_lhs => rw [← hd']
    rw [← CPTPChannel.comp_applyState, wireOnRight_comp]
    have hrt : (unwrapLabels.eval.comp wrapLabels.eval).comp
        (QProg.dephase (ℓ * S_lab.ℓ_m n)).eval = (QProg.dephase (ℓ * S_lab.ℓ_m n)).eval := by
      simpa only [QProg.eval_comp] using hroundtrip
    rw [hrt, hd']
  rw [hcancel]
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
