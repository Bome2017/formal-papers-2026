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

public import Papers.arxiv_2605_27647.PiratesCompiler
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# DQRE Hybrid Step (Step A) for Plaintext Expansion (`thm:expansion`)

Defines the intermediate hybrid `hybWinProb` (`Hyb` in `main.tex` L593–601) and proves Step A of
Theorem 3.7 (`abs_cloneProb_sub_hybWinProb_le_negl`): replacing the `t(λ)` challenge ciphertexts
in Construction 1 from `C[m_b](0, dk¹)` to `D[m_0, m_1](Enc^1(ek^1, b), dk¹)` changes the
adversary's winning probability by at most a negligible amount, via `dqre_indistinguishability`
(`thm:simpdqre`) with quantum side information holding the remaining `t(λ) - 1` challenge
ciphertexts, residual adversary state, and pirate advice.

## Main definitions

* `hybChalCt`, `hybChalOracle`, `hybWinProb`: intermediate hybrid `Hyb` (`main.tex` L593–599).

## Main results

* `abs_cloneProb_sub_hybWinProb_le_negl`: Step A of Theorem 3.7 (`main.tex` L598–600).
-/

namespace Papers.arxiv_2605_27647

open scoped Matrix ComplexOrder BigOperators NNReal ENNReal Kronecker
open Matrix Cslib Cslib.Quantum Cslib.Crypto Cslib.Probability QuantumEncScheme

public section

/-! ### Intermediate Hybrid `Hyb` (`main.tex` L593–599) -/

/-- Single challenge ciphertext in intermediate hybrid `Hyb` (`main.tex` L593–599): encrypts the
active labels of `DQRE.encodeCoreProg` on `decSelectTemplate[m0, m1](S1.enc(ek¹, b), dk¹)` while
encrypting `0^{cL}` in every inactive slot `!dk¹_i`. -/
@[expose]
noncomputable def hybChalCt (S1 : QuantumEncScheme) (h1_m : S1.ℓ_m = fun _ => 1)
    (D : DQRE) (S_re : QuantumEncScheme) (h1_re : ∀ n, 1 ≤ S_re.ℓ_m n)
    (ℓ_m : ℕ → ℕ) (hℓm : PolynomiallyBounded ℓ_m) (n : ℕ)
    (p1 : (Fin (S1.ℓ_ek n) → Bool) × (Fin (S1.ℓ_dk n) → Bool))
    (ekPairs : Fin (S1.ℓ_dk n * (S_re.ℓ_ek n + S_re.ℓ_ek n)) → Bool)
    (m0 m1 : Fin (ℓ_m n) → Bool) (b : Bool) :
    QubitState ((expandedScheme S1 h1_m D S_re h1_re ℓ_m hℓm).ℓ_ct n) :=
  let S_lab := expLabScheme S1 h1_m D S_re h1_re ℓ_m hℓm
  let prefW := expPrefixW S1 h1_m D ℓ_m n
  let hsz : D.encOutLen n (decSelectTemplate S1 h1_m ℓ_m n).fixParamCost
        (S1.ℓ_ct n) (S1.ℓ_dk n) (ℓ_m n) =
      prefW + S1.ℓ_dk n * S_lab.ℓ_m n := by
    rw [← fixParamCost_constMsg_eq_decSelect S1 h1_m ℓ_m n]; rfl
  let ct1 : QubitState (S1.ℓ_ct n) :=
    S1.encState n p1.1 (bitEquiv (finCongr (congrFun h1_m n).symm) (fun _ : Fin 1 => b))
  let dqreOut : QubitState (prefW + S1.ℓ_dk n * S_lab.ℓ_m n) :=
    reindexState (bitEquiv (finCongr hsz))
      ((D.encodeCoreProg n (decSelectTemplate S1 h1_m ℓ_m n)).eval.applyState
        (joinState (basisState (appendBits (appendBits m0 m1) p1.2)) ct1))
  (encWrapLabelsProg S_lab n (S1.ℓ_dk n) prefW).eval.applyState
    (joinState (basisState (appendBits ekPairs p1.2)) dqreOut)

/-- Pointwise evaluation of `hybChalCt`. -/
theorem hybChalCt_apply (S1 : QuantumEncScheme) (h1_m : S1.ℓ_m = fun _ => 1)
    (D : DQRE) (S_re : QuantumEncScheme) (h1_re : ∀ n, 1 ≤ S_re.ℓ_m n)
    (ℓ_m : ℕ → ℕ) (hℓm : PolynomiallyBounded ℓ_m) (n : ℕ)
    (p1 : (Fin (S1.ℓ_ek n) → Bool) × (Fin (S1.ℓ_dk n) → Bool))
    (ekPairs : Fin (S1.ℓ_dk n * (S_re.ℓ_ek n + S_re.ℓ_ek n)) → Bool)
    (m0 m1 : Fin (ℓ_m n) → Bool) (b : Bool) :
    hybChalCt S1 h1_m D S_re h1_re ℓ_m hℓm n p1 ekPairs m0 m1 b =
      (encWrapLabelsProg (expLabScheme S1 h1_m D S_re h1_re ℓ_m hℓm) n (S1.ℓ_dk n)
          (expPrefixW S1 h1_m D ℓ_m n)).eval.applyState
        (joinState (basisState (appendBits ekPairs p1.2))
          (reindexState (bitEquiv (finCongr
              (by rw [← fixParamCost_constMsg_eq_decSelect S1 h1_m ℓ_m n]; rfl)))
            ((D.encodeCoreProg n (decSelectTemplate S1 h1_m ℓ_m n)).eval.applyState
              (joinState (basisState (appendBits (appendBits m0 m1) p1.2))
                (S1.encState n p1.1
                  (bitEquiv (finCongr (congrFun h1_m n).symm) (fun _ : Fin 1 => b))))))) := rfl

/-- `t(λ)`-ciphertext challenge oracle in intermediate hybrid `Hyb` (`main.tex` L593–599). -/
@[expose]
noncomputable def hybChalOracle (S1 : QuantumEncScheme) (h1_m : S1.ℓ_m = fun _ => 1)
    (D : DQRE) (S_re : QuantumEncScheme) (h1_re : ∀ n, 1 ≤ S_re.ℓ_m n)
    (ℓ_m t : ℕ → ℕ) (hℓm : PolynomiallyBounded ℓ_m) (n : ℕ)
    (p1 : (Fin (S1.ℓ_ek n) → Bool) × (Fin (S1.ℓ_dk n) → Bool))
    (ekPairs : Fin (S1.ℓ_dk n * (S_re.ℓ_ek n + S_re.ℓ_ek n)) → Bool) (b : Bool) :
    (Fin (ℓ_m n + ℓ_m n) → Bool) →
      QubitState (t n * (expandedScheme S1 h1_m D S_re h1_re ℓ_m hℓm).ℓ_ct n) :=
  fun mm =>
    let pair := splitBitsEquiv (ℓ_m n) (ℓ_m n) mm
    tensorPowQubits (t n) (hybChalCt S1 h1_m D S_re h1_re ℓ_m hℓm n p1 ekPairs pair.1 pair.2 b)

/-- Pointwise evaluation of `hybChalOracle`. -/
theorem hybChalOracle_apply (S1 : QuantumEncScheme) (h1_m : S1.ℓ_m = fun _ => 1)
    (D : DQRE) (S_re : QuantumEncScheme) (h1_re : ∀ n, 1 ≤ S_re.ℓ_m n)
    (ℓ_m t : ℕ → ℕ) (hℓm : PolynomiallyBounded ℓ_m) (n : ℕ)
    (p1 : (Fin (S1.ℓ_ek n) → Bool) × (Fin (S1.ℓ_dk n) → Bool))
    (ekPairs : Fin (S1.ℓ_dk n * (S_re.ℓ_ek n + S_re.ℓ_ek n)) → Bool) (b : Bool)
    (mm : Fin (ℓ_m n + ℓ_m n) → Bool) :
    hybChalOracle S1 h1_m D S_re h1_re ℓ_m t hℓm n p1 ekPairs b mm =
      tensorPowQubits (t n)
        (hybChalCt S1 h1_m D S_re h1_re ℓ_m hℓm n p1 ekPairs
          (splitBitsEquiv (ℓ_m n) (ℓ_m n) mm).1 (splitBitsEquiv (ℓ_m n) (ℓ_m n) mm).2 b) := rfl

/-- Winning probability `Pr[Hyb → 1]` of the intermediate hybrid `Hyb` (`main.tex` L593–599). -/
@[expose]
noncomputable def hybWinProb (S1 : QuantumEncScheme) (h1_m : S1.ℓ_m = fun _ => 1)
    (D : DQRE) (S_re : QuantumEncScheme) (h1_re : ∀ n, 1 ≤ S_re.ℓ_m n)
    (ℓ_m : ℕ → ℕ) (hℓm : PolynomiallyBounded ℓ_m) {t t' : ℕ → ℕ}
    (adv : CloneAdversary (expandedScheme S1 h1_m D S_re h1_re ℓ_m hℓm) t t') (n : ℕ) : ℝ :=
  let S_exp := expandedScheme S1 h1_m D S_re h1_re ℓ_m hℓm
  let keyDist := pairPMF (S1.genDist n)
    (prodPMF (ι := Fin (S1.ℓ_dk n)) (pairPMF (S_re.genDist n) (S_re.genDist n)))
  ∑ ω, (keyDist ω).toReal *
    let ekPairs := packBlocksEquiv (S1.ℓ_dk n) (S_re.ℓ_ek n + S_re.ℓ_ek n)
      (fun i => appendBits (ω.2 i).1.1 (ω.2 i).2.1)
    let K := expandedKeyMap S1 S_re n ω.1 ω.2
    ((1 / 2 : ℝ) * piratesWinProb adv n K.2 false
        (adv.C.runTwoPhase n (S_exp.encState n K.1)
          (hybChalOracle S1 h1_m D S_re h1_re ℓ_m t hℓm n ω.1 ekPairs false)) +
     (1 / 2 : ℝ) * piratesWinProb adv n K.2 true
        (adv.C.runTwoPhase n (S_exp.encState n K.1)
          (hybChalOracle S1 h1_m D S_re h1_re ℓ_m t hℓm n ω.1 ekPairs true)))

/-- Explicit key-sum expansion of `hybWinProb`. -/
theorem hybWinProb_sum (S1 : QuantumEncScheme) (h1_m : S1.ℓ_m = fun _ => 1)
    (D : DQRE) (S_re : QuantumEncScheme) (h1_re : ∀ n, 1 ≤ S_re.ℓ_m n)
    (ℓ_m : ℕ → ℕ) (hℓm : PolynomiallyBounded ℓ_m) {t t' : ℕ → ℕ}
    (adv : CloneAdversary (expandedScheme S1 h1_m D S_re h1_re ℓ_m hℓm) t t') (n : ℕ) :
    hybWinProb S1 h1_m D S_re h1_re ℓ_m hℓm adv n =
      ∑ ω,
        (pairPMF (S1.genDist n)
          (prodPMF (ι := Fin (S1.ℓ_dk n)) (pairPMF (S_re.genDist n) (S_re.genDist n))) ω).toReal *
        let ekPairs := packBlocksEquiv (S1.ℓ_dk n) (S_re.ℓ_ek n + S_re.ℓ_ek n)
          (fun i => appendBits (ω.2 i).1.1 (ω.2 i).2.1)
        let K := expandedKeyMap S1 S_re n ω.1 ω.2
        ((1 / 2 : ℝ) * piratesWinProb adv n K.2 false
            (adv.C.runTwoPhase n ((expandedScheme S1 h1_m D S_re h1_re ℓ_m hℓm).encState n K.1)
              (hybChalOracle S1 h1_m D S_re h1_re ℓ_m t hℓm n ω.1 ekPairs false)) +
         (1 / 2 : ℝ) * piratesWinProb adv n K.2 true
            (adv.C.runTwoPhase n ((expandedScheme S1 h1_m D S_re h1_re ℓ_m hℓm).encState n K.1)
              (hybChalOracle S1 h1_m D S_re h1_re ℓ_m t hℓm n ω.1 ekPairs true))) := rfl

/-! ### Step A of Theorem 3.7 (`main.tex` L598–600) -/

/-- **Step A of Theorem 3.7 (`main.tex` L598–600)**: Replacing all `t(λ)` challenge ciphertexts
in Construction 1 from `C[m_b](0, dk¹)` to `D[m_0, m_1](Enc^1(ek¹, b), dk¹)` changes the
adversary's winning probability by a negligible function, via a `t(λ)`-step hybrid and DQRE
indistinguishability (`dqre_indistinguishability`) with quantum side information. -/
theorem abs_cloneProb_sub_hybWinProb_le_negl
    (S1 : QuantumEncScheme) (h1_m : S1.ℓ_m = fun _ => 1) (hS1 : S1.IsCorrect)
    (D : DQRE) (hDsec : D.IsSecure)
    (S_re : QuantumEncScheme) (h1_re : ∀ n, 1 ≤ S_re.ℓ_m n)
    (ℓ_m t t' : ℕ → ℕ) (hℓm : PolynomiallyBounded ℓ_m)
    (ht : PolynomiallyBounded t) (ht' : PolynomiallyBounded t')
    (adv : CloneAdversary (expandedScheme S1 h1_m D S_re h1_re ℓ_m hℓm) t t') :
    ∃ ε : ℕ → ℝ≥0, Negligible ε ∧ ∀ n,
      |(expandedScheme S1 h1_m D S_re h1_re ℓ_m hℓm).cloneProb adv n -
        hybWinProb S1 h1_m D S_re h1_re ℓ_m hℓm adv n| ≤ (ε n : ℝ) := by
  let S_exp := expandedScheme S1 h1_m D S_re h1_re ℓ_m hℓm
  let S_lab := expLabScheme S1 h1_m D S_re h1_re ℓ_m hℓm
  let KeyTy (n : ℕ) :=
    ((Fin (S1.ℓ_ek n) → Bool) × (Fin (S1.ℓ_dk n) → Bool)) ×
    (Fin (S1.ℓ_dk n) →
      ((Fin (S_re.ℓ_ek n) → Bool) × (Fin (S_re.ℓ_dk n) → Bool)) ×
      ((Fin (S_re.ℓ_ek n) → Bool) × (Fin (S_re.ℓ_dk n) → Bool)))
  let keyDist (n : ℕ) : PMF (KeyTy n) :=
    pairPMF (S1.genDist n)
      (prodPMF (ι := Fin (S1.ℓ_dk n)) (pairPMF (S_re.genDist n) (S_re.genDist n)))
  let ekPairsOf (n : ℕ) (ω : KeyTy n) : Fin (S1.ℓ_dk n * (S_re.ℓ_ek n + S_re.ℓ_ek n)) → Bool :=
    packBlocksEquiv (S1.ℓ_dk n) (S_re.ℓ_ek n + S_re.ℓ_ek n)
      (fun i => appendBits (ω.2 i).1.1 (ω.2 i).2.1)
  -- Pre-challenge state and conditional `(p_mm, ρ_st)` for every key sample `ω`.
  let preState (n : ℕ) (ω : KeyTy n) : QubitState ((ℓ_m n + ℓ_m n) + adv.C.stateQ n) :=
    let K := expandedKeyMap S1 S_re n ω.1 ω.2
    (adv.C.preFinish n).eval.applyState
      (TwoPhaseOracleAdversary.runRounds (adv.C.q₁ n) (adv.C.preStep n) (adv.C.preMerge n)
        (fun _ => S_exp.encState n K.1) (adv.C.initState n))
  have hcond : ∀ n (ω : KeyTy n),
      ∃ (p : PMF (Fin (ℓ_m n + ℓ_m n) → Bool))
        (ρ_st : (Fin (ℓ_m n + ℓ_m n) → Bool) → QubitState (adv.C.stateQ n)),
        ∀ O : (Fin (ℓ_m n + ℓ_m n) → Bool) → QubitState (t n * S_exp.ℓ_ct n),
          (classicalOracleStep (stateQ := adv.C.stateQ n) O).applyState (preState n ω) =
            mixState p (fun mm => joinState (O mm) (ρ_st mm)) := fun n ω =>
    let ⟨p, ρ_st, h⟩ := classicalOracleStep_eq_mixState (preState n ω)
    ⟨p, ρ_st, fun O => h O⟩
  choose pMM ρST hcondEq using hcond
  -- Post-challenge program mapping `(allCts, (ρ_st, pirateAdvice))` to the 1-qubit win indicator.
  let postAllProg (n : ℕ) (ω : KeyTy n) (b : Bool) :
      QProg ((t n * S_exp.ℓ_ct n + adv.C.stateQ n) + t' n * adv.pirateAdviceQ n) 1 :=
    let K := expandedKeyMap S1 S_re n ω.1 ω.2
    let postPhase : QProg (t n * S_exp.ℓ_ct n + adv.C.stateQ n) (t' n * adv.regQ n) :=
      ((adv.C.postInit n).comp
        (TwoPhaseOracleAdversary.compileRounds (adv.C.q₂ n) (adv.C.postStep n) (adv.C.postMerge n)
          (fun _ => (S_exp.enc n).fixParam K.1))).comp (adv.C.postFinish n)
    (postPhase.onLeft (t' n * adv.pirateAdviceQ n)).comp (piratesEvalProg adv n K.2 b)
  have hpostAll_eval : ∀ (n : ℕ) (ω : KeyTy n) (b : Bool)
      (O : (Fin (ℓ_m n + ℓ_m n) → Bool) → QubitState (t n * S_exp.ℓ_ct n)),
      piratesWinProb adv n (expandedKeyMap S1 S_re n ω.1 ω.2).2 b
        (adv.C.runTwoPhase n (S_exp.encState n (expandedKeyMap S1 S_re n ω.1 ω.2).1) O) =
      ∑ mm : Fin (ℓ_m n + ℓ_m n) → Bool, (pMM n ω mm).toReal *
        (measureFirstBit (by omega)
          ((postAllProg n ω b).eval.applyState
            (joinState (joinState (O mm) (ρST n ω mm))
              (foldTensorStates (t' n) (adv.pirateAdvice n)))) true).toReal := by
    intro n ω b O
    let K := expandedKeyMap S1 S_re n ω.1 ω.2
    erw [TwoPhaseOracleAdversary.runTwoPhase_eq, TwoPhaseOracleAdversary.runTwoPhaseSeq_eq]
    change piratesWinProb adv n K.2 b
        ((adv.C.postFinish n).eval.applyState
          (TwoPhaseOracleAdversary.runRounds (adv.C.q₂ n) (adv.C.postStep n) (adv.C.postMerge n)
            (fun _ => S_exp.encState n K.1)
            ((adv.C.postInit n).eval.applyState
              ((classicalOracleStep (stateQ := adv.C.stateQ n) O).applyState
                (preState n ω))))) = _
    rw [hcondEq n ω O]
    have hcomp : ∀ τ : QubitState (t n * S_exp.ℓ_ct n + adv.C.stateQ n),
        (adv.C.postFinish n).eval.applyState
          (TwoPhaseOracleAdversary.runRounds (adv.C.q₂ n) (adv.C.postStep n) (adv.C.postMerge n)
            (fun _ => S_exp.encState n K.1) ((adv.C.postInit n).eval.applyState τ)) =
        (((adv.C.postInit n).comp
          (TwoPhaseOracleAdversary.compileRounds (adv.C.q₂ n) (adv.C.postStep n)
            (adv.C.postMerge n) (fun _ => (S_exp.enc n).fixParam K.1))).comp
          (adv.C.postFinish n)).eval.applyState τ := by
      intro τ
      simp only [QProg.eval_comp, CPTPChannel.comp_applyState]
      congr 1
      rw [TwoPhaseOracleAdversary.eval_compileRounds_applyState _ _ _ _
        (fun _ => S_exp.encState n K.1) (fun _ m => by
          erw [QProg.eval_fixParam_applyState, joinState_basisState, QuantumEncScheme.encState_eq])]
    rw [hcomp, ← eval_piratesEvalProg_measureFirstBit adv n K.2 b]
    have hpull : (piratesEvalProg adv n K.2 b).eval.applyState
        (joinState
          ((((adv.C.postInit n).comp
            (TwoPhaseOracleAdversary.compileRounds (adv.C.q₂ n) (adv.C.postStep n)
              (adv.C.postMerge n) (fun _ => (S_exp.enc n).fixParam K.1))).comp
            (adv.C.postFinish n)).eval.applyState
              (mixState (pMM n ω) fun mm => joinState (O mm) (ρST n ω mm)))
          (foldTensorStates (t' n) (adv.pirateAdvice n))) =
        mixState (pMM n ω) fun mm =>
          (postAllProg n ω b).eval.applyState
            (joinState (joinState (O mm) (ρST n ω mm))
              (foldTensorStates (t' n) (adv.pirateAdvice n))) := by
      rw [← QProg.eval_onLeft_joinState, ← CPTPChannel.comp_applyState, ← QProg.eval_comp]
      change (postAllProg n ω b).eval.applyState
          (joinState (mixState (pMM n ω) fun mm => joinState (O mm) (ρST n ω mm))
            (foldTensorStates (t' n) (adv.pirateAdvice n))) = _
      have hjoin_l : joinState (mixState (pMM n ω) fun mm => joinState (O mm) (ρST n ω mm))
            (foldTensorStates (t' n) (adv.pirateAdvice n)) =
          mixState (pMM n ω) (fun mm => joinState (joinState (O mm) (ρST n ω mm))
            (foldTensorStates (t' n) (adv.pirateAdvice n))) := by
        apply DensityState.ext; ext a b'
        rw [joinState_mat, submatrix_apply, kroneckerMap_apply, mixState_mat, mixState_mat,
          Matrix.sum_apply, Matrix.sum_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun mm _ => by
          simp only [Matrix.smul_apply, Complex.real_smul, joinState_mat, submatrix_apply,
            kroneckerMap_apply]; ring
      rw [hjoin_l, CPTPChannel.applyState_mixState]
    rw [hpull, measureFirstBit_eq, measureMap_mixState, PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum (fun mm _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
        (PMF.apply_ne_top _ _))]
    refine Finset.sum_congr rfl fun mm _ => by
      rw [ENNReal.toReal_mul, measureFirstBit_eq]
  -- Define per-instance hybrid value `F n ω b mm k` (slots `< k` real, slots `≥ k` hybrid).
  let realCt (n : ℕ) (ω : KeyTy n) (b : Bool) (mm : Fin (ℓ_m n + ℓ_m n) → Bool) :
      QubitState (S_exp.ℓ_ct n) :=
    let pair := splitBitsEquiv (ℓ_m n) (ℓ_m n) mm
    S_exp.encState n (expandedKeyMap S1 S_re n ω.1 ω.2).1 (if b then pair.2 else pair.1)
  let hybCt (n : ℕ) (ω : KeyTy n) (b : Bool) (mm : Fin (ℓ_m n + ℓ_m n) → Bool) :
      QubitState (S_exp.ℓ_ct n) :=
    let pair := splitBitsEquiv (ℓ_m n) (ℓ_m n) mm
    hybChalCt S1 h1_m D S_re h1_re ℓ_m hℓm n ω.1 (ekPairsOf n ω) pair.1 pair.2 b
  let F (n : ℕ) (ω : KeyTy n) (b : Bool) (mm : Fin (ℓ_m n + ℓ_m n) → Bool) (k : ℕ) : ℝ :=
    (measureFirstBit (by omega)
      ((postAllProg n ω b).eval.applyState
        (joinState
          (joinState
            (foldTensorStates (t n) fun i : Fin (t n) =>
              if i.val < k then realCt n ω b mm else hybCt n ω b mm)
            (ρST n ω mm))
          (foldTensorStates (t' n) (adv.pirateAdvice n)))) true).toReal
  -- Express `|cloneProb - hybWinProb|` as an average over `(ω, b, mm)` of `|F(t) - F(0)|`.
  have havg : ∀ n : ℕ,
      ∃ (ω : KeyTy n) (b : Bool) (mm : Fin (ℓ_m n + ℓ_m n) → Bool) (j : ℕ),
        ω ∈ (keyDist n).support ∧ (0 < t n → j < t n) ∧
        |S_exp.cloneProb adv n - hybWinProb S1 h1_m D S_re h1_re ℓ_m hℓm adv n| ≤
          (t n : ℝ) * |F n ω b mm (j + 1) - F n ω b mm j| := by
    intro n
    have hdiff_eq : S_exp.cloneProb adv n - hybWinProb S1 h1_m D S_re h1_re ℓ_m hℓm adv n =
        ∑ ω : KeyTy n, (keyDist n ω).toReal *
          ((1 / 2 : ℝ) * (∑ mm, (pMM n ω mm).toReal *
              (F n ω false mm (t n) - F n ω false mm 0)) +
           (1 / 2 : ℝ) * (∑ mm, (pMM n ω mm).toReal *
              (F n ω true mm (t n) - F n ω true mm 0))) := by
      rw [QuantumEncScheme.cloneProb_eq, expandedScheme_genDist_eq]
      erw [sum_pmf_map_toReal (keyDist n) (fun ω => expandedKeyMap S1 S_re n ω.1 ω.2)]
      dsimp only [hybWinProb]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ω _ => ?_
      have hrealF : ∀ b : Bool,
          piratesWinProb adv n (expandedKeyMap S1 S_re n ω.1 ω.2).2 b
            (adv.C.runTwoPhase n (S_exp.encState n (expandedKeyMap S1 S_re n ω.1 ω.2).1)
              (fun mm => tensorPowQubits (t n) (realCt n ω b mm))) =
          ∑ mm, (pMM n ω mm).toReal * F n ω b mm (t n) := fun b => by
        erw [hpostAll_eval]
        refine Finset.sum_congr rfl fun mm _ => ?_
        dsimp only [F]
        refine congrArg (fun x => (pMM n ω mm).toReal *
          (measureFirstBit (by omega) ((postAllProg n ω b).eval.applyState
            (joinState (joinState x (ρST n ω mm))
              (foldTensorStates (t' n) (adv.pirateAdvice n)))) true).toReal) ?_
        rw [tensorPowQubits_eq_foldTensorStates]
        congr 1; funext i; simp [i.isLt]
      have hhybF : ∀ b : Bool,
          piratesWinProb adv n (expandedKeyMap S1 S_re n ω.1 ω.2).2 b
            (adv.C.runTwoPhase n (S_exp.encState n (expandedKeyMap S1 S_re n ω.1 ω.2).1)
              (hybChalOracle S1 h1_m D S_re h1_re ℓ_m t hℓm n ω.1 (ekPairsOf n ω) b)) =
          ∑ mm, (pMM n ω mm).toReal * F n ω b mm 0 := fun b => by
        erw [hpostAll_eval]
        refine Finset.sum_congr rfl fun mm _ => ?_
        dsimp only [F]
        refine congrArg (fun x => (pMM n ω mm).toReal *
          (measureFirstBit (by omega) ((postAllProg n ω b).eval.applyState
            (joinState (joinState x (ρST n ω mm))
              (foldTensorStates (t' n) (adv.pirateAdvice n)))) true).toReal) ?_
        rw [hybChalOracle, tensorPowQubits_eq_foldTensorStates]
        congr 1
      have hF0 := hrealF false; have hF1 := hrealF true
      have hH0 := hhybF false; have hH1 := hhybF true
      simp only [realCt, Bool.false_eq_true, ↓reduceIte] at hF0
      simp only [realCt, ↓reduceIte] at hF1
      erw [hF0, hF1, hH0, hH1]
      have hsub : ∀ b : Bool,
          (∑ mm, (pMM n ω mm).toReal * F n ω b mm (t n)) -
          (∑ mm, (pMM n ω mm).toReal * F n ω b mm 0) =
          ∑ mm, (pMM n ω mm).toReal * (F n ω b mm (t n) - F n ω b mm 0) := fun b => by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun mm _ => by ring
      rw [← hsub false, ← hsub true]; ring
    obtain ⟨ω0, hω0⟩ := (keyDist n).support_nonempty
    classical
    by_cases htpos : 0 < t n
    · -- Maximize `|F n ω b mm (j + 1) - F n ω b mm j|` over `ω ∈ support`, `b`, `mm`, `j`.
      let S_supp : Finset (KeyTy n) := Finset.univ.filter (fun ω => ω ∈ (keyDist n).support)
      have hSne : S_supp.Nonempty := ⟨ω0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hω0⟩⟩
      let S_all := S_supp ×ˢ ((Finset.univ : Finset Bool) ×ˢ
        ((Finset.univ : Finset (Fin (ℓ_m n + ℓ_m n) → Bool)) ×ˢ
          (Finset.univ : Finset (Fin (t n)))))
      have hAllNe : S_all.Nonempty :=
        hSne.product ((Finset.univ_nonempty).product
          ((Finset.univ_nonempty).product ⟨⟨0, htpos⟩, Finset.mem_univ _⟩))
      obtain ⟨⟨ωs, bs, mms, js⟩, hmem, hmax⟩ := Finset.exists_max_image S_all
        (fun q => |F n q.1 q.2.1 q.2.2.1 (q.2.2.2.val + 1) - F n q.1 q.2.1 q.2.2.1 q.2.2.2.val|)
        hAllNe
      have hωs_supp : ωs ∈ (keyDist n).support :=
        (Finset.mem_filter.mp (Finset.mem_product.mp hmem).1).2
      refine ⟨ωs, bs, mms, js.val, hωs_supp, fun _ => js.isLt, ?_⟩
      set M : ℝ := |F n ωs bs mms (js.val + 1) - F n ωs bs mms js.val|
      have htel : ∀ ω ∈ (keyDist n).support, ∀ b mm,
          |F n ω b mm (t n) - F n ω b mm 0| ≤ (t n : ℝ) * M := by
        intro ω hω b mm
        have hgo : ∀ m : ℕ, F n ω b mm m - F n ω b mm 0 =
            ∑ i : Fin m, (F n ω b mm (i.val + 1) - F n ω b mm i.val) := by
          intro m; induction m with
          | zero => simp
          | succ m ih =>
            rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; linarith
        rw [hgo (t n)]
        calc |∑ i : Fin (t n), (F n ω b mm (i.val + 1) - F n ω b mm i.val)|
            ≤ ∑ i : Fin (t n), |F n ω b mm (i.val + 1) - F n ω b mm i.val| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : Fin (t n), M := Finset.sum_le_sum fun i _ =>
              hmax (ω, b, mm, i) (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, hω⟩, Finset.mem_product.mpr ⟨Finset.mem_univ _,
                  Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩⟩)
          _ = (t n : ℝ) * M := by simp
      rw [hdiff_eq]
      calc |∑ ω : KeyTy n, (keyDist n ω).toReal * _|
          ≤ ∑ ω : KeyTy n, |(keyDist n ω).toReal *
              ((1 / 2 : ℝ) * (∑ mm, (pMM n ω mm).toReal *
                  (F n ω false mm (t n) - F n ω false mm 0)) +
               (1 / 2 : ℝ) * (∑ mm, (pMM n ω mm).toReal *
                  (F n ω true mm (t n) - F n ω true mm 0)))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ ω : KeyTy n, (keyDist n ω).toReal * ((t n : ℝ) * M) := by
            refine Finset.sum_le_sum fun ω _ => ?_
            by_cases hω : ω ∈ (keyDist n).support
            · rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
              refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
              have hb_bd : ∀ b : Bool,
                  |∑ mm, (pMM n ω mm).toReal * (F n ω b mm (t n) - F n ω b mm 0)| ≤
                    (t n : ℝ) * M := fun b => by
                calc |∑ mm, (pMM n ω mm).toReal * (F n ω b mm (t n) - F n ω b mm 0)|
                    ≤ ∑ mm, |(pMM n ω mm).toReal * (F n ω b mm (t n) - F n ω b mm 0)| :=
                      Finset.abs_sum_le_sum_abs _ _
                  _ ≤ ∑ mm, (pMM n ω mm).toReal * ((t n : ℝ) * M) :=
                      Finset.sum_le_sum fun mm _ => by
                        rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
                        exact mul_le_mul_of_nonneg_left (htel ω hω b mm) ENNReal.toReal_nonneg
                  _ = (∑ mm, (pMM n ω mm).toReal) * ((t n : ℝ) * M) := (Finset.sum_mul _ _ _).symm
                  _ = (t n : ℝ) * M := by rw [sum_pmf_toReal, one_mul]
              calc |(1 / 2 : ℝ) * _ + (1 / 2 : ℝ) * _|
                  ≤ |(1 / 2 : ℝ) * (∑ mm, (pMM n ω mm).toReal *
                        (F n ω false mm (t n) - F n ω false mm 0))| +
                    |(1 / 2 : ℝ) * (∑ mm, (pMM n ω mm).toReal *
                        (F n ω true mm (t n) - F n ω true mm 0))| := abs_add_le _ _
                _ = (1 / 2 : ℝ) * |∑ mm, _| + (1 / 2 : ℝ) * |∑ mm, _| := by
                    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
                _ ≤ (1 / 2 : ℝ) * ((t n : ℝ) * M) + (1 / 2 : ℝ) * ((t n : ℝ) * M) := by
                    linarith [hb_bd false, hb_bd true]
                _ = (t n : ℝ) * M := by ring
            · have h0 : keyDist n ω = 0 := by
                by_contra hne; exact hω ((PMF.mem_support_iff _ _).mpr hne)
              simp [h0]
        _ = (∑ ω : KeyTy n, (keyDist n ω).toReal) * ((t n : ℝ) * M) := (Finset.sum_mul _ _ _).symm
        _ = (t n : ℝ) * M := by rw [sum_pmf_toReal, one_mul]
    · have ht0 : t n = 0 := by omega
      refine ⟨ω0, false, fun _ => false, 0, hω0, fun h => absurd h htpos, ?_⟩
      rw [hdiff_eq]
      simp [ht0]
  choose ωStar bStar mmStar jStar hωSupp hjLt hAvgBd using havg
  -- Construct the single-instance DQRE distinguisher `A` and reference states `ρC, ρD`.
  let E (n : ℕ) : ℕ :=
    ((t n - 1) * S_exp.ℓ_ct n + adv.C.stateQ n) + t' n * adv.pirateAdviceQ n
  have hE : PolynomiallyBounded E :=
    (((ht.mono_of_le (fun n => Nat.sub_le (t n) 1)).mul S_exp.polyCt).add adv.C.polyState).add
      (ht'.mul adv.polyPirateAdvice)
  let otherCts (n : ℕ) (j : Fin (t n)) : QubitState ((t n - 1) * S_exp.ℓ_ct n) :=
    foldTensorStates (t n - 1) fun i : Fin (t n - 1) =>
      if i.val < j.val then realCt n (ωStar n) (bStar n) (mmStar n)
      else hybCt n (ωStar n) (bStar n) (mmStar n)
  let refState (n : ℕ) : QubitState (E n) :=
    if h : 0 < t n then
      joinState (joinState (otherCts n ⟨jStar n, hjLt n h⟩) (ρST n (ωStar n) (mmStar n)))
        (foldTensorStates (t' n) (adv.pirateAdvice n))
    else zeroState (E n)
  let m0Star (n : ℕ) : Fin (ℓ_m n) → Bool := (splitBitsEquiv (ℓ_m n) (ℓ_m n) (mmStar n)).1
  let m1Star (n : ℕ) : Fin (ℓ_m n) → Bool := (splitBitsEquiv (ℓ_m n) (ℓ_m n) (mmStar n)).2
  let mbStar (n : ℕ) : Fin (ℓ_m n) → Bool := if bStar n then m1Star n else m0Star n
  let ρC (n : ℕ) : QubitState (S1.ℓ_ct n + E n) := joinState (zeroState (S1.ℓ_ct n)) (refState n)
  let ρD (n : ℕ) : QubitState (S1.ℓ_ct n + E n) :=
    joinState (S1.encState n (ωStar n).1.1
      (bitEquiv (finCongr (congrFun h1_m n).symm) (fun _ : Fin 1 => bStar n))) (refState n)
  -- Wire bijection grouping `(ct_j, ((otherCts, ρ_st), adv)) ↦ (((ct_j, otherCts), ρ_st), adv)`.
  let groupSlotsEquiv (n : ℕ) :
      Fin (S_exp.ℓ_ct n + (((t n - 1) * S_exp.ℓ_ct n + adv.C.stateQ n) +
        t' n * adv.pirateAdviceQ n)) ≃
      Fin (((S_exp.ℓ_ct n + (t n - 1) * S_exp.ℓ_ct n) + adv.C.stateQ n) +
        t' n * adv.pirateAdviceQ n) :=
    finCongr (by omega)
  let distProg (n : ℕ) :
      QProg (D.encOutLen n (constMsgTemplate S1 h1_m ℓ_m n).fixParamCost
          (S1.ℓ_ct n) (S1.ℓ_dk n) (ℓ_m n) + E n) 1 :=
    if h : 0 < t n then
      let wrapFix : QProg (D.encOutLen n (constMsgTemplate S1 h1_m ℓ_m n).fixParamCost
            (S1.ℓ_ct n) (S1.ℓ_dk n) (ℓ_m n)) (S_exp.ℓ_ct n) :=
        (encWrapLabelsProg S_lab n (S1.ℓ_dk n) (expPrefixW S1 h1_m D ℓ_m n)).fixParam
          (expandedKeyMap S1 S_re n (ωStar n).1 (ωStar n).2).1
      let insAll : QProg (S_exp.ℓ_ct n + E n)
          ((t n * S_exp.ℓ_ct n + adv.C.stateQ n) + t' n * adv.pirateAdviceQ n) :=
        (QProg.reindex (groupSlotsEquiv n)).comp
          (((QProg.reindex (insertSlotEquiv (t n) ⟨jStar n, hjLt n h⟩ (S_exp.ℓ_ct n))).onLeft
              (adv.C.stateQ n)).onLeft (t' n * adv.pirateAdviceQ n))
      ((wrapFix.onLeft (E n)).comp insAll).comp (postAllProg n (ωStar n) (bStar n))
    else
      (QProg.discard _).comp (QProg.appendZero 0 1)
  let A : QPTChannelFamily
      (fun n => D.encOutLen n (constMsgTemplate S1 h1_m ℓ_m n).fixParamCost
        (S1.ℓ_ct n) (S1.ℓ_dk n) (ℓ_m n) + E n) (fun _ => 1) :=
    { adviceQ := fun _ => 0
      advice := fun _ => zeroState 0
      prog := fun n =>
        (QProg.reindex (finCongr (Nat.add_zero _))).comp (distProg n)
      polyAdvice := PolynomiallyBounded.const 0
      polyCost := by
        have hS := polyExpSize S1 h1_m ℓ_m hℓm
        have hOut : PolynomiallyBounded fun n =>
            D.encOutLen n (constMsgTemplate S1 h1_m ℓ_m n).fixParamCost
              (S1.ℓ_ct n) (S1.ℓ_dk n) (ℓ_m n) :=
          D.polyEncOutLen _ _ _ _ hS S1.polyCt S1.polyDk hℓm
        have hPW := polyExpPrefixW S1 h1_m D ℓ_m hℓm
        have hWrapPoly : PolynomiallyBounded fun n =>
            ((encWrapLabelsProg S_lab n (S1.ℓ_dk n) (expPrefixW S1 h1_m D ℓ_m n)).fixParam
              (expandedKeyMap S1 S_re n (ωStar n).1 (ωStar n).2).1).cost := by
          have hbd : PolynomiallyBounded fun n =>
              200 * (S1.ℓ_dk n + 1) * (S1.ℓ_dk n + 1) *
                (S_re.ℓ_ek n + S_lab.ℓ_m n + S_lab.ℓ_ct n + (S_lab.enc n).cost +
                  expPrefixW S1 h1_m D ℓ_m n + 1) := by
            have hd1 := S1.polyDk.add (PolynomiallyBounded.const 1)
            have hbig := ((((S_re.polyEk.add S_lab.polyM).add S_lab.polyCt).add S_lab.polyEnc).add
              hPW).add (PolynomiallyBounded.const 1)
            exact ((((PolynomiallyBounded.const 200).mul hd1).mul hd1).mul hbig)
          refine hbd.mono_of_le fun n => ?_
          erw [QProg.cost_fixParam, QProg.fixParamCost_eq]
          have hwrap := cost_encWrapLabelsProg_le S_lab n (S1.ℓ_dk n) (expPrefixW S1 h1_m D ℓ_m n)
          change (encWrapLabelsProg S_lab n (S1.ℓ_dk n) (expPrefixW S1 h1_m D ℓ_m n)).cost ≤
            50 * (S1.ℓ_dk n + 1) * (S1.ℓ_dk n + 1) *
              (S_re.ℓ_ek n + S_lab.ℓ_m n + S_lab.ℓ_ct n + (S_lab.enc n).cost +
                expPrefixW S1 h1_m D ℓ_m n + 1) at hwrap
          change expPrefixW S1 h1_m D ℓ_m n + S1.ℓ_dk n * S_lab.ℓ_m n +
              5 * (S1.ℓ_dk n * (S_re.ℓ_ek n + S_re.ℓ_ek n) + S1.ℓ_dk n) +
              (encWrapLabelsProg S_lab n (S1.ℓ_dk n) (expPrefixW S1 h1_m D ℓ_m n)).cost ≤ _
          set d := S1.ℓ_dk n
          set M := S_re.ℓ_ek n + S_lab.ℓ_m n + S_lab.ℓ_ct n + (S_lab.enc n).cost +
            expPrefixW S1 h1_m D ℓ_m n + 1
          have hM_ek : S_re.ℓ_ek n ≤ M := by omega
          have hM_m : S_lab.ℓ_m n ≤ M := by omega
          have hM_pw : expPrefixW S1 h1_m D ℓ_m n ≤ M := by omega
          have hM_1 : 1 ≤ M := by omega
          have hd_sq : d ≤ (d + 1) * (d + 1) := by nlinarith
          have h1 : d * (S_re.ℓ_ek n + S_re.ℓ_ek n) ≤ 2 * (d + 1) * (d + 1) * M := by
            have h1a : d * (S_re.ℓ_ek n + S_re.ℓ_ek n) ≤ 2 * d * M := by nlinarith [hM_ek]
            have h1b := Nat.mul_le_mul_right M hd_sq
            nlinarith
          have h2 : d * S_lab.ℓ_m n ≤ (d + 1) * (d + 1) * M := by
            have h2a : d * S_lab.ℓ_m n ≤ d * M := by nlinarith [hM_m]
            have h2b := Nat.mul_le_mul_right M hd_sq
            nlinarith
          have h3 : expPrefixW S1 h1_m D ℓ_m n ≤ (d + 1) * (d + 1) * M := by
            have h3a : 1 ≤ (d + 1) * (d + 1) := by nlinarith
            have h3b := Nat.mul_le_mul_right M h3a
            nlinarith [hM_pw]
          have h4 : d ≤ (d + 1) * (d + 1) * M := by
            have h4a := Nat.mul_le_mul_left ((d + 1) * (d + 1)) hM_1
            nlinarith
          have h50 : 50 * (d + 1) * (d + 1) * M = 50 * ((d + 1) * (d + 1) * M) := by ring
          have h200 : 200 * (d + 1) * (d + 1) * M = 200 * ((d + 1) * (d + 1) * M) := by ring
          have h2eq : 2 * (d + 1) * (d + 1) * M = 2 * ((d + 1) * (d + 1) * M) := by ring
          rw [h50] at hwrap; rw [h2eq] at h1
          change _ ≤ 200 * (d + 1) * (d + 1) * M
          rw [h200]
          omega
        have hPostPoly : PolynomiallyBounded fun n => (postAllProg n (ωStar n) (bStar n)).cost := by
          have hP1 : PolynomiallyBounded fun n =>
              adv.C.q₂ n * (2 * ℓ_m n + 6 * S_exp.ℓ_ek n + (S_exp.enc n).cost + 2) :=
            adv.C.polyQ₂.mul (((((PolynomiallyBounded.const 2).mul hℓm).add
              ((PolynomiallyBounded.const 6).mul S_exp.polyEk)).add
              S_exp.polyEnc).add (PolynomiallyBounded.const 2))
          have hP2 : PolynomiallyBounded fun n =>
              (∑ i : Fin (t' n), (adv.pirateProg n i).cost) +
              t' n * (6 * S_exp.ℓ_dk n + 2 * adv.regQ n + 2 * adv.pirateAdviceQ n) +
              t' n * (t' n * (adv.regQ n + adv.pirateAdviceQ n) + t' n) +
              (t' n * adv.regQ n + t' n * adv.pirateAdviceQ n) +
              3 * (t' n + 1) ^ 2 + 25 * t' n + 25 := by
            have hsq : PolynomiallyBounded fun n => (t' n + 1) ^ 2 := by
              have h1 := ht'.add (PolynomiallyBounded.const 1)
              simpa [pow_two] using h1.mul h1
            exact (((((adv.polyPirateCost.add
              (ht'.mul ((((PolynomiallyBounded.const 6).mul S_exp.polyDk).add
                ((PolynomiallyBounded.const 2).mul adv.polyReg)).add
                ((PolynomiallyBounded.const 2).mul adv.polyPirateAdvice)))).add
              (ht'.mul ((ht'.mul (adv.polyReg.add adv.polyPirateAdvice)).add ht'))).add
              ((ht'.mul adv.polyReg).add (ht'.mul adv.polyPirateAdvice))).add
              ((PolynomiallyBounded.const 3).mul hsq)).add
              ((PolynomiallyBounded.const 25).mul ht')).add (PolynomiallyBounded.const 25)
          refine ((adv.C.polyCost.add hP1).add hP2).mono_of_le fun n => ?_
          dsimp only [postAllProg]
          simp only [QProg.cost_comp, QProg.cost_onLeft, TwoPhaseOracleAdversary.cost_compileRounds]
          have hpir := cost_piratesEvalProg_le adv n
            (expandedKeyMap S1 S_re n (ωStar n).1 (ωStar n).2).2 (bStar n)
          have hfix : ((S_exp.enc n).fixParam
              (expandedKeyMap S1 S_re n (ωStar n).1 (ωStar n).2).1).cost ≤
              6 * S_exp.ℓ_ek n + ℓ_m n + (S_exp.enc n).cost := by
            erw [QProg.cost_fixParam, QProg.fixParamCost_eq]
            change ℓ_m n + 5 * S_exp.ℓ_ek n + (S_exp.enc n).cost ≤ _
            omega
          have hq2 : (∑ i : Fin (adv.C.q₂ n),
              ((adv.C.postStep n i).cost + S_exp.ℓ_m n +
                ((S_exp.enc n).fixParam
                  (expandedKeyMap S1 S_re n (ωStar n).1 (ωStar n).2).1).cost +
                (adv.C.postMerge n i).cost)) ≤
              (∑ i : Fin (adv.C.q₂ n), ((adv.C.postStep n i).cost + (adv.C.postMerge n i).cost)) +
                adv.C.q₂ n * (2 * ℓ_m n + 6 * S_exp.ℓ_ek n + (S_exp.enc n).cost + 2) := by
            calc ∑ i : Fin (adv.C.q₂ n), _
                ≤ ∑ i : Fin (adv.C.q₂ n),
                    (((adv.C.postStep n i).cost + (adv.C.postMerge n i).cost) +
                      (2 * ℓ_m n + 6 * S_exp.ℓ_ek n + (S_exp.enc n).cost + 2)) :=
                  Finset.sum_le_sum fun i _ => by
                    change (adv.C.postStep n i).cost + ℓ_m n + _ + (adv.C.postMerge n i).cost ≤ _
                    omega
              _ = _ := by
                  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
                    Fintype.card_fin, smul_eq_mul]
          change _ ≤ _
          dsimp only [S_exp] at hq2 ⊢
          omega
        have hTot : PolynomiallyBounded fun n =>
            (3 * (D.encOutLen n (constMsgTemplate S1 h1_m ℓ_m n).fixParamCost
              (S1.ℓ_ct n) (S1.ℓ_dk n) (ℓ_m n) + E n) + 2) +
            ((encWrapLabelsProg S_lab n (S1.ℓ_dk n) (expPrefixW S1 h1_m D ℓ_m n)).fixParam
              (expandedKeyMap S1 S_re n (ωStar n).1 (ωStar n).2).1).cost +
            (2 * S_exp.ℓ_ct n + t n * S_exp.ℓ_ct n + E n) +
            (postAllProg n (ωStar n) (bStar n)).cost :=
          (((((PolynomiallyBounded.const 3).mul (hOut.add hE)).add
            (PolynomiallyBounded.const 2)).add hWrapPoly).add
            ((((PolynomiallyBounded.const 2).mul S_exp.polyCt).add
              (ht.mul S_exp.polyCt)).add hE)).add hPostPoly
        refine hTot.mono_of_le fun n => ?_
        simp only [QProg.cost_comp, QProg.cost_reindex]
        dsimp only [distProg]
        split_ifs with h
        · simp only [QProg.cost_comp, QProg.cost_onLeft, QProg.cost_reindex]
          erw [QProg.cost_onLeft]
          have hle : (t n - 1) * S_exp.ℓ_ct n ≤ t n * S_exp.ℓ_ct n :=
            Nat.mul_le_mul_right _ (Nat.sub_le _ _)
          change D.encOutLen n (constMsgTemplate S1 h1_m ℓ_m n).fixParamCost (S1.ℓ_ct n)
              (S1.ℓ_dk n) (ℓ_m n) + E n + 0 +
              (((encWrapLabelsProg S_lab n (S1.ℓ_dk n) (expPrefixW S1 h1_m D ℓ_m n)).fixParam
                  (expandedKeyMap S1 S_re n (ωStar n).1 (ωStar n).2).1).cost +
                (S_exp.ℓ_ct n + E n + (S_exp.ℓ_ct n + (t n - 1) * S_exp.ℓ_ct n)) +
                (postAllProg n (ωStar n) (bStar n)).cost) ≤ _
          omega
        · simp only [QProg.cost_comp, QProg.cost_discard, QProg.cost_appendZero]
          omega }
  -- Apply `dqre_indistinguishability` (`thm:simpdqre`) on `constMsg` vs `decSelect`.
  have hdecStar : ∀ n,
      measureBasis ((S1.dec n).eval.applyState (joinState (basisState (ωStar n).1.2)
        (S1.encState n (ωStar n).1.1
          (bitEquiv (finCongr (congrFun h1_m n).symm) (fun _ : Fin 1 => bStar n)))))
        (bitEquiv (finCongr (congrFun h1_m n).symm) (fun _ : Fin 1 => bStar n)) = 1 := fun n => by
    have h := (QuantumEncScheme.isCorrect_iff_support S1).mp hS1 n
      (bitEquiv (finCongr (congrFun h1_m n).symm) (fun _ : Fin 1 => bStar n))
      (ωStar n).1.1 (ωStar n).1.2 ((mem_support_pairPMF _ _ _).mp (hωSupp n)).1
    rwa [QuantumEncScheme.decDist_eq] at h
  obtain ⟨ε0, hε0, hb0⟩ := dqre_indistinguishability D hDsec
    ℓ_m (fun n => ℓ_m n + ℓ_m n) S1.ℓ_ct S1.ℓ_dk ℓ_m E
    hℓm (hℓm.add hℓm) S1.polyCt S1.polyDk hℓm hE
    (constMsgTemplate S1 h1_m ℓ_m) (decSelectTemplate S1 h1_m ℓ_m)
    (polyCost_constMsgTemplate S1 h1_m ℓ_m hℓm) (polyCost_decSelectTemplate S1 h1_m ℓ_m hℓm)
    (fixParamCost_constMsg_eq_decSelect S1 h1_m ℓ_m)
    mbStar mmStar (fun n => (ωStar n).1.2) (fun n => (ωStar n).1.2) ρC ρD
    (fun n => by
      dsimp only [ρC, ρD, mbStar]
      have hmm : appendBits (m0Star n) (m1Star n) = mmStar n := by
        rw [← splitBitsEquiv_symm_apply]
        exact (splitBitsEquiv (ℓ_m n) (ℓ_m n)).symm_apply_apply (mmStar n)
      rw [← hmm]
      exact (eval_decSelect_eq_constMsg S1 h1_m ℓ_m n (m0Star n) (m1Star n)
        (ωStar n).1.2 _ (bStar n) (hdecStar n) (E n) (refState n)).symm)
    A
  refine ⟨fun n => (t n : ℝ≥0) * ε0 n, hε0.polynomiallyBounded_mul ht, fun n => ?_⟩
  by_cases htpos : 0 < t n
  · -- Verify `A.run n` evaluates to `F n (ωStar n) (bStar n) (mmStar n) (jStar n + 1)` on real
    -- and `F n (ωStar n) (bStar n) (mmStar n) (jStar n)` on hybrid!
    have hA_run : ∀ σ : QubitState (D.encOutLen n (constMsgTemplate S1 h1_m ℓ_m n).fixParamCost
          (S1.ℓ_ct n) (S1.ℓ_dk n) (ℓ_m n)),
        (A.run n).applyState (joinState σ (refState n)) =
        (postAllProg n (ωStar n) (bStar n)).eval.applyState
          (joinState
            (joinState
              (foldTensorStates (t n) fun i : Fin (t n) =>
                if i.val = jStar n then
                  (encWrapLabelsProg S_lab n (S1.ℓ_dk n)
                    (expPrefixW S1 h1_m D ℓ_m n)).eval.applyState
                    (joinState (basisState (expandedKeyMap S1 S_re n (ωStar n).1 (ωStar n).2).1) σ)
                else if i.val < jStar n then realCt n (ωStar n) (bStar n) (mmStar n)
                else hybCt n (ωStar n) (bStar n) (mmStar n))
              (ρST n (ωStar n) (mmStar n)))
            (foldTensorStates (t' n) (adv.pirateAdvice n))) := by
      intro σ
      rw [QPTChannelFamily.run_applyState]
      dsimp only [A, distProg]
      have hdrop0 : ∀ {w : ℕ} (τ : QubitState w),
          (QProg.reindex (finCongr (Nat.add_zero w))).eval.applyState (joinState τ (zeroState 0)) =
            τ := fun {w} τ => by
        apply DensityState.ext; ext a b
        simp only [QProg.eval_reindex, CPTPChannel.reindex_applyState, reindexState_mat,
          submatrix_apply, joinState_mat, kroneckerMap_apply, zeroState_eq, basisState_mat_apply]
        have h1 : ∀ z : Fin w → Bool, (splitBitsEquiv w 0
            ((bitEquiv (finCongr (Nat.add_zero w))).symm z)).1 = z := fun z => by
          ext i
          simp only [splitBitsEquiv_fst, bitEquiv_symm_apply]
          exact congrArg z (Fin.ext (by simp))
        have h2 : ∀ z : Fin w → Bool, (splitBitsEquiv w 0
            ((bitEquiv (finCongr (Nat.add_zero w))).symm z)).2 = fun _ => false := fun z =>
          Subsingleton.elim _ _
        rw [h1 a, h1 b, h2 a, h2 b]
        simp
      rw [QProg.eval_comp, CPTPChannel.comp_applyState, hdrop0]
      simp only [htpos, ↓reduceDIte, QProg.eval_comp, CPTPChannel.comp_applyState]
      erw [QProg.eval_onLeft_joinState, QProg.eval_fixParam_applyState]
      congr 1
      have hgrp : ∀ (ct : QubitState (S_exp.ℓ_ct n)),
          (QProg.reindex (groupSlotsEquiv n)).eval.applyState (joinState ct (refState n)) =
            joinState (joinState (joinState ct (otherCts n ⟨jStar n, hjLt n htpos⟩))
              (ρST n (ωStar n) (mmStar n))) (foldTensorStates (t' n) (adv.pirateAdvice n)) := by
        intro ct
        simp only [refState, htpos, ↓reduceDIte]
        apply DensityState.ext; ext a b
        simp only [QProg.eval_reindex, CPTPChannel.reindex_applyState, reindexState_mat,
          submatrix_apply, joinState_mat, kroneckerMap_apply]
        have hsp : ∀ z : Fin (((S_exp.ℓ_ct n + (t n - 1) * S_exp.ℓ_ct n) + adv.C.stateQ n) +
              t' n * adv.pirateAdviceQ n) → Bool,
            let w := (bitEquiv (groupSlotsEquiv n)).symm z
            (splitBitsEquiv (S_exp.ℓ_ct n) (E n) w).1 =
              (splitBitsEquiv (S_exp.ℓ_ct n) ((t n - 1) * S_exp.ℓ_ct n)
                (splitBitsEquiv (S_exp.ℓ_ct n + (t n - 1) * S_exp.ℓ_ct n) (adv.C.stateQ n)
                  (splitBitsEquiv ((S_exp.ℓ_ct n + (t n - 1) * S_exp.ℓ_ct n) + adv.C.stateQ n)
                    (t' n * adv.pirateAdviceQ n) z).1).1).1 ∧
            (splitBitsEquiv ((t n - 1) * S_exp.ℓ_ct n) (adv.C.stateQ n)
              (splitBitsEquiv ((t n - 1) * S_exp.ℓ_ct n + adv.C.stateQ n)
                (t' n * adv.pirateAdviceQ n) (splitBitsEquiv (S_exp.ℓ_ct n) (E n) w).2).1).1 =
              (splitBitsEquiv (S_exp.ℓ_ct n) ((t n - 1) * S_exp.ℓ_ct n)
                (splitBitsEquiv (S_exp.ℓ_ct n + (t n - 1) * S_exp.ℓ_ct n) (adv.C.stateQ n)
                  (splitBitsEquiv ((S_exp.ℓ_ct n + (t n - 1) * S_exp.ℓ_ct n) + adv.C.stateQ n)
                    (t' n * adv.pirateAdviceQ n) z).1).1).2 ∧
            (splitBitsEquiv ((t n - 1) * S_exp.ℓ_ct n) (adv.C.stateQ n)
              (splitBitsEquiv ((t n - 1) * S_exp.ℓ_ct n + adv.C.stateQ n)
                (t' n * adv.pirateAdviceQ n) (splitBitsEquiv (S_exp.ℓ_ct n) (E n) w).2).1).2 =
              (splitBitsEquiv (S_exp.ℓ_ct n + (t n - 1) * S_exp.ℓ_ct n) (adv.C.stateQ n)
                (splitBitsEquiv ((S_exp.ℓ_ct n + (t n - 1) * S_exp.ℓ_ct n) + adv.C.stateQ n)
                  (t' n * adv.pirateAdviceQ n) z).1).2 ∧
            (splitBitsEquiv ((t n - 1) * S_exp.ℓ_ct n + adv.C.stateQ n)
                (t' n * adv.pirateAdviceQ n) (splitBitsEquiv (S_exp.ℓ_ct n) (E n) w).2).2 =
              (splitBitsEquiv ((S_exp.ℓ_ct n + (t n - 1) * S_exp.ℓ_ct n) + adv.C.stateQ n)
                (t' n * adv.pirateAdviceQ n) z).2 := by
          intro z; refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i <;>
            simp only [bitEquiv_symm_apply, groupSlotsEquiv, splitBitsEquiv_fst,
              splitBitsEquiv_snd] <;>
            exact congrArg z (Fin.ext (by simp [Nat.add_assoc]))
        rcases hsp a with ⟨ha1, ha2, ha3, ha4⟩
        rcases hsp b with ⟨hb1, hb2, hb3, hb4⟩
        rw [ha1, ha2, ha3, ha4, hb1, hb2, hb3, hb4]; ring
      erw [hgrp, QProg.eval_onLeft_joinState, QProg.eval_onLeft_joinState]
      congr 2
      let τ : Fin (t n) → QubitState (S_exp.ℓ_ct n) := fun i =>
        if i.val = jStar n then
          (encWrapLabelsProg S_lab n (S1.ℓ_dk n) (expPrefixW S1 h1_m D ℓ_m n)).eval.applyState
            (joinState (basisState (expandedKeyMap S1 S_re n (ωStar n).1 (ωStar n).2).1) σ)
        else if i.val < jStar n then realCt n (ωStar n) (bStar n) (mmStar n)
        else hybCt n (ωStar n) (bStar n) (mmStar n)
      have hτj : τ ⟨jStar n, hjLt n htpos⟩ =
          (encWrapLabelsProg S_lab n (S1.ℓ_dk n) (expPrefixW S1 h1_m D ℓ_m n)).eval.applyState
            (joinState (basisState (expandedKeyMap S1 S_re n (ωStar n).1 (ωStar n).2).1) σ) := by
        simp only [τ, ↓reduceIte]; rfl
      have hoth : otherCts n ⟨jStar n, hjLt n htpos⟩ =
          foldTensorStates (t n - 1) fun i : Fin (t n - 1) =>
            if h : i.val < jStar n then τ ⟨i.val, lt_trans h (hjLt n htpos)⟩
            else τ ⟨i.val + 1, by have := i.isLt; omega⟩ := by
        dsimp only [otherCts]
        congr 1; funext i
        by_cases hi : i.val < jStar n
        · have hne : i.val ≠ jStar n := by omega
          simp only [τ, hi, hne, ↓reduceDIte, ↓reduceIte]
        · have hne : i.val + 1 ≠ jStar n := by omega
          have hnlt : ¬(i.val + 1 < jStar n) := by omega
          simp only [τ, hi, hne, hnlt, ↓reduceDIte, ↓reduceIte]
      have hgoal := eval_reindex_insertSlotEquiv (t n) ⟨jStar n, hjLt n htpos⟩ τ
      rw [hτj, ← hoth] at hgoal
      exact hgoal
    have hC_val : (measureFirstBit (by omega) ((A.run n).applyState
          ((D.encodeWithRefProg n (constMsgTemplate S1 h1_m ℓ_m n) (mbStar n) (ωStar n).1.2
            (E n)).eval.applyState (ρC n))) true).toReal =
        F n (ωStar n) (bStar n) (mmStar n) (jStar n + 1) := by
      dsimp only [ρC]
      rw [DQRE.encodeWithRefProg_eq, QProg.eval_onLeft_joinState, QProg.eval_fixParam_applyState,
        hA_run]
      dsimp only [F]
      congr 6; congr 1; funext i
      have hwrapReal : (encWrapLabelsProg S_lab n (S1.ℓ_dk n)
            (expPrefixW S1 h1_m D ℓ_m n)).eval.applyState
          (joinState (basisState (expandedKeyMap S1 S_re n (ωStar n).1 (ωStar n).2).1)
            ((D.encodeCoreProg n (constMsgTemplate S1 h1_m ℓ_m n)).eval.applyState
              (joinState (basisState (appendBits (mbStar n) (ωStar n).1.2))
                (zeroState (S1.ℓ_ct n))))) =
          realCt n (ωStar n) (bStar n) (mmStar n) := by
        dsimp only [realCt, S_exp, S_lab]
        rw [expandedKeyMap_fst]
        exact (expandedScheme_encState_eq S1 h1_m D S_re h1_re ℓ_m hℓm n
          (ekPairsOf n (ωStar n)) (ωStar n).1.2 (mbStar n)).symm
      by_cases heq : i.val = jStar n
      · simp only [heq, Nat.lt_succ_self, ↓reduceIte]
        exact hwrapReal
      · have hiff : i.val < jStar n ↔ i.val < jStar n + 1 := by omega
        simp [heq, hiff]
    have hD_val : (measureFirstBit (by omega) ((A.run n).applyState
          (reindexState (bitEquiv (finCongr (by
              rw [fixParamCost_constMsg_eq_decSelect S1 h1_m ℓ_m n] :
              D.encOutLen n (decSelectTemplate S1 h1_m ℓ_m n).fixParamCost
                (S1.ℓ_ct n) (S1.ℓ_dk n) (ℓ_m n) + E n =
              D.encOutLen n (constMsgTemplate S1 h1_m ℓ_m n).fixParamCost
                (S1.ℓ_ct n) (S1.ℓ_dk n) (ℓ_m n) + E n)))
            ((D.encodeWithRefProg n (decSelectTemplate S1 h1_m ℓ_m n) (mmStar n) (ωStar n).1.2
              (E n)).eval.applyState (ρD n)))) true).toReal =
        F n (ωStar n) (bStar n) (mmStar n) (jStar n) := by
      dsimp only [ρD]
      rw [DQRE.encodeWithRefProg_eq, QProg.eval_onLeft_joinState, QProg.eval_fixParam_applyState]
      have hsz : D.encOutLen n (decSelectTemplate S1 h1_m ℓ_m n).fixParamCost
            (S1.ℓ_ct n) (S1.ℓ_dk n) (ℓ_m n) =
          D.encOutLen n (constMsgTemplate S1 h1_m ℓ_m n).fixParamCost
            (S1.ℓ_ct n) (S1.ℓ_dk n) (ℓ_m n) := by
        rw [fixParamCost_constMsg_eq_decSelect S1 h1_m ℓ_m n]
      have hre_join : reindexState (bitEquiv (finCongr (congrArg (· + E n) hsz)))
          (joinState ((D.encodeCoreProg n (decSelectTemplate S1 h1_m ℓ_m n)).eval.applyState
            (joinState (basisState (appendBits (mmStar n) (ωStar n).1.2))
              (S1.encState n (ωStar n).1.1
                (bitEquiv (finCongr (congrFun h1_m n).symm) (fun _ : Fin 1 => bStar n)))))
            (refState n)) =
          joinState (reindexState (bitEquiv (finCongr hsz))
            ((D.encodeCoreProg n (decSelectTemplate S1 h1_m ℓ_m n)).eval.applyState
              (joinState (basisState (appendBits (mmStar n) (ωStar n).1.2))
                (S1.encState n (ωStar n).1.1
                  (bitEquiv (finCongr (congrFun h1_m n).symm) (fun _ : Fin 1 => bStar n))))))
            (refState n) := by
        apply DensityState.ext; ext a b
        simp only [reindexState_mat, submatrix_apply, joinState_mat, kroneckerMap_apply]
        have hsp : ∀ z : Fin (D.encOutLen n (constMsgTemplate S1 h1_m ℓ_m n).fixParamCost
              (S1.ℓ_ct n) (S1.ℓ_dk n) (ℓ_m n) + E n) → Bool,
            let w := (bitEquiv (finCongr (congrArg (· + E n) hsz))).symm z
            (splitBitsEquiv _ (E n) w).1 =
              (bitEquiv (finCongr hsz)).symm (splitBitsEquiv _ (E n) z).1 ∧
            (splitBitsEquiv _ (E n) w).2 = (splitBitsEquiv _ (E n) z).2 := by
          intro z; constructor <;> ext i <;>
            simp only [bitEquiv_symm_apply, splitBitsEquiv_fst,
              splitBitsEquiv_snd]
          · exact congrArg z (Fin.ext rfl)
          · exact congrArg z (Fin.ext (by simp))
        rcases hsp a with ⟨ha1, ha2⟩
        rcases hsp b with ⟨hb1, hb2⟩
        rw [ha1, ha2, hb1, hb2]
      rw [hre_join, hA_run]
      dsimp only [F]
      congr 6; congr 1; funext i
      have hwrapHyb : (encWrapLabelsProg S_lab n (S1.ℓ_dk n)
            (expPrefixW S1 h1_m D ℓ_m n)).eval.applyState
          (joinState (basisState (expandedKeyMap S1 S_re n (ωStar n).1 (ωStar n).2).1)
            (reindexState (bitEquiv (finCongr hsz))
              ((D.encodeCoreProg n (decSelectTemplate S1 h1_m ℓ_m n)).eval.applyState
                (joinState (basisState (appendBits (mmStar n) (ωStar n).1.2))
                  (S1.encState n (ωStar n).1.1
                    (bitEquiv (finCongr (congrFun h1_m n).symm) (fun _ : Fin 1 => bStar n))))))) =
          hybCt n (ωStar n) (bStar n) (mmStar n) := by
        have hmm : appendBits (m0Star n) (m1Star n) = mmStar n := by
          rw [← splitBitsEquiv_symm_apply]
          exact (splitBitsEquiv (ℓ_m n) (ℓ_m n)).symm_apply_apply (mmStar n)
        dsimp only [hybCt, hybChalCt, S_lab]
        rw [expandedKeyMap_fst]
        congr 3; congr 2; congr 2
        exact hmm.symm
      by_cases heq : i.val = jStar n
      · simp only [heq, lt_self_iff_false, ↓reduceIte]
        exact hwrapHyb
      · simp [heq]
    have hstep := hb0 n
    rw [hC_val, hD_val] at hstep
    calc |S_exp.cloneProb adv n - hybWinProb S1 h1_m D S_re h1_re ℓ_m hℓm adv n|
        ≤ (t n : ℝ) * |F n (ωStar n) (bStar n) (mmStar n) (jStar n + 1) -
            F n (ωStar n) (bStar n) (mmStar n) (jStar n)| := hAvgBd n
      _ ≤ (t n : ℝ) * (ε0 n : ℝ) := mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg _)
      _ = (((t n : ℝ≥0) * ε0 n : ℝ≥0) : ℝ) := by push_cast; rfl
  · have ht0 : t n = 0 := by omega
    have hle := hAvgBd n
    simp only [ht0, Nat.cast_zero, zero_mul] at hle ⊢
    exact hle

end

end Papers.arxiv_2605_27647
