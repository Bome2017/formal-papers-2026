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

public import Papers.arxiv_2605_27647.IdenticalCopyPRUHybrids
public import Papers.arxiv_2605_27647.NormalFormExpansion
public import Papers.arxiv_2605_27647.PRUSchemeSecurity
import CslibFrontier.Crypto.Negligible.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Identical-Copy Security (Corollaries 4.3 and 4.4)

Completes Section 4 of Bartusek and Goldin (`main.tex` L679–746):

* **Challenge PRU hybrid (`abs_mid_sub_uniCloneProb_le_negl`,
  `abs_idCloneProb_sub_uniCloneProb_le_negl`, `main.tex` L729–736)**:
  replaces the shared PRU `U_k` across all `t` identical challenge copies with a shared
  Haar-random unitary `V ~ Haar` via `t`-query PRU adversary `A_chal`, completing the PRU hybrid
  chain from Game 0 (`identicalCopyScheme.idCloneProb`) to Game 2 (`uniCloneProb`).
* **Random purification reduction (`abs_uniCloneProb_sub_cloneProb_le`, `main.tex` L720–727)**:
  reduces the Haar-purified identical-copy game (`uniCloneProb`) to the reusable `t → t'`
  uncloneable security of the underlying scheme `S` via the random purification channel `Sim_t`
  (Theorem 4.1) at trace-distance error `2^{-λ}`.
* **Corollary 4.3 (`identicalCopy_of_randomPurificationChannel`, `main.tex` L679–740)**:
  assuming `RandomPurificationChannelExists` (Theorem 4.1) and `PRUsExist` (Definition 4.2),
  any reusable `t → t'` uncloneable encryption scheme yields a pure, reusable `t → t'`
  identical-copy secure encryption scheme with the same message length, preserving normal form.
* **Corollary 4.4 (`identicalCopy_of_uncloneableBit_and_pru`, `main.tex` L744–746)**:
  composing `normalForm_pseudorandom_ske_of_pru`, Corollary 3.8 (`cor_pseudorandom`), and
  Corollary 4.3 upgrades any `t → t'` uncloneable bit plus PRUs (and the cited DCRE, DQRE, and
  random purification theorems) into a pure, normal-form, reusable `t → t'` identical-copy secure
  encryption scheme for arbitrary polynomial message length `ℓ_m(λ)`.

## Main results

* `abs_idCloneProb_sub_uniCloneProb_le_negl`
* `abs_uniCloneProb_sub_cloneProb_le`
* `identicalCopyScheme_isReusableIdenticalCopySecure`
* `identicalCopy_of_randomPurificationChannel` (Corollary 4.3)
* `identicalCopy_of_uncloneableBit_and_pru` (Corollary 4.4)

## References

* J. Bartusek and E. Goldin, *A Note on Boosting Uncloneable Encryption in Microcrypt*,
  arXiv:2605.27647, Section 4 (Corollaries 4.3 and 4.4).
-/

namespace Papers.arxiv_2605_27647

open scoped Matrix ComplexOrder BigOperators NNReal ENNReal Kronecker
open Matrix Cslib Cslib.Quantum Cslib.Crypto Cslib.Probability QuantumEncScheme

public section

/-! ### Game 1 ↔ Game 2: Replacing the `t`-Copy Challenge PRU via `A_chal` -/

/-- Hybrid 1 ↔ 2: replacing the shared PRU `U_k` across all `t` identical challenge copies with a
shared Haar-random unitary `V ~ Haar` changes the winning probability by at most a negligible
amount under PRU security. -/
private theorem abs_mid_sub_uniCloneProb_le_negl (S : QuantumEncScheme)
    (U : PseudorandomUnitary) (hU : ∀ n, U.ℓ n = envW S n) (hUSec : U.IsSecure)
    {t t' : ℕ → ℕ} (ht : PolynomiallyBounded t) (ht' : PolynomiallyBounded t')
    (adv : CloneAdversary (identicalCopyScheme S U hU) t t') :
    ∃ ε : ℕ → ℝ≥0, Negligible ε ∧ ∀ n,
      |midCloneProb S U hU adv n - uniCloneProb S U hU adv n| ≤ (ε n : ℝ) := by
  let w : ℕ → ℕ := fun n => S.ℓ_ct n + envW S n
  let advQ : ℕ → ℕ := fun n => t' n * adv.pirateAdviceQ n
  let H : ∀ n, ((Fin (S.ℓ_ek n) → Bool) × (Fin (S.ℓ_dk n) → Bool)) → Bool → ℕ → ℝ :=
    fun n p b r =>
      piratesWinProb adv n p.2 b
        (adv.C.runTwoPhaseSeq n (fun _ => uniEncState S n p.1)
          (if r = 0 then idChalState S U hU t n p.1 b else uniChalState S t n p.1 b)
          (fun _ => uniEncState S n p.1))
  have hchoose : ∀ n,
      ∃ x : ((Fin (S.ℓ_ek n) → Bool) × (Fin (S.ℓ_dk n) → Bool)) × Bool,
        |(∑ q, (S.genDist n q).toReal *
            ((1 / 2 : ℝ) * H n q false 1 + (1 / 2 : ℝ) * H n q true 1)) -
         (∑ q, (S.genDist n q).toReal *
            ((1 / 2 : ℝ) * H n q false 0 + (1 / 2 : ℝ) * H n q true 0))| ≤
          |H n x.1 x.2 1 - H n x.1 x.2 0| := fun n => by
    obtain ⟨p, b, r, hbd⟩ := exists_max_hybrid_step S n 1 (by omega) (H n)
    have hr0 : r.val = 0 := by omega
    rw [hr0, Nat.cast_one, one_mul] at hbd
    exact ⟨(p, b), hbd⟩
  let ekStar : ∀ n, Fin (S.ℓ_ek n) → Bool := fun n => (Classical.choose (hchoose n)).1.1
  let dkStar : ∀ n, Fin (S.ℓ_dk n) → Bool := fun n => (Classical.choose (hchoose n)).1.2
  let bStar : ∀ n, Bool := fun n => (Classical.choose (hchoose n)).2
  let chalFinishProg : ∀ n, QProg (t n * w n + (adv.C.stateQ n + advQ n)) 1 := fun n =>
    ((QProg.assocRL (t n * w n) (adv.C.stateQ n) (advQ n)).comp
      ((((((appendZerosToCopies (t n) (w n) n).onLeft (adv.C.stateQ n)).comp
          (adv.C.postInit n)).comp
        (TwoPhaseOracleAdversary.compileRounds (adv.C.q₂ n)
          (adv.C.postStep n) (adv.C.postMerge n) (fun _ => uniEncProg S n (ekStar n)))).comp
        (adv.C.postFinish n)).onLeft (advQ n))).comp
      (piratesEvalProg adv n (dkStar n) (bStar n))
  let A_chal : UnitaryOracleAdversary U.ℓ := {
    q := t
    polyQ := ht
    stateQ := fun n => t n * w n + (adv.C.stateQ n + advQ n)
    polyState := (ht.mul (S.polyCt.add (polyEnvW S))).add
      (adv.C.polyState.add (ht'.mul adv.polyPirateAdvice))
    initState := fun n =>
      let ek := ekStar n
      let b := bStar n
      let st₁ := TwoPhaseOracleAdversary.runRounds (adv.C.q₁ n)
        (adv.C.preStep n) (adv.C.preMerge n) (fun _ => uniEncState S n ek) (adv.C.initState n)
      let σ_c := (QProg.assocLR (S.ℓ_m n + S.ℓ_m n) (adv.C.stateQ n) (advQ n)).eval.applyState
        (joinState ((adv.C.preFinish n).eval.applyState st₁)
          (foldTensorStates (t' n) (adv.pirateAdvice n)))
      (classicalOracleStep (stateQ := adv.C.stateQ n + advQ n)
        (fun mm => tensorPowQubits (t n) (purePhi S n ek (pickMsg S n b mm)))).applyState σ_c
    step := fun n i =>
      copyBStep (t n) (S.ℓ_ct n) (envW S n) (U.ℓ n) (adv.C.stateQ n + advQ n) (hU n) i
    merge := fun n i =>
      copyBMerge (t n) (S.ℓ_ct n) (envW S n) (U.ℓ n) (adv.C.stateQ n + advQ n) (hU n) i
    finish := chalFinishProg
    polyCost := by
      have hB_st : PolynomiallyBounded fun n => adv.C.stateQ n + advQ n :=
        adv.C.polyState.add (ht'.mul adv.polyPirateAdvice)
      have hB_w : PolynomiallyBounded w := S.polyCt.add (polyEnvW S)
      have hB_uni : PolynomiallyBounded fun n =>
          (S.enc n).cost + 5 * S.ℓ_ek n + 2 * S.ℓ_m n + S.ℓ_ct n + 3 * envW S n + n :=
        ((((S.polyEnc.add ((PolynomiallyBounded.const 5).mul S.polyEk)).add
          ((PolynomiallyBounded.const 2).mul S.polyM)).add S.polyCt).add
          ((PolynomiallyBounded.const 3).mul (polyEnvW S))).add PolynomiallyBounded.id
      have hB_pir := poly_piratesEvalCost_bound ht' adv
      have hB_step : PolynomiallyBounded fun n =>
          t n * (2 * (t n * w n) + 2 * (adv.C.stateQ n + advQ n) + 4 * envW S n) :=
        ht.mul ((((PolynomiallyBounded.const 2).mul (ht.mul hB_w)).add
          ((PolynomiallyBounded.const 2).mul hB_st)).add
          ((PolynomiallyBounded.const 4).mul (polyEnvW S)))
      have hB_app : PolynomiallyBounded fun n => t n * (t n * (w n + (w n + n)) + n) :=
        ht.mul ((ht.mul (hB_w.add (hB_w.add PolynomiallyBounded.id))).add PolynomiallyBounded.id)
      have hB_tot :=
        ((hB_step.add ((ht.mul hB_w).add hB_st)).add hB_app).add
        ((adv.C.polyCost.add (adv.C.polyQ₂.mul (S.polyM.add hB_uni))).add hB_pir)
      refine hB_tot.mono_of_le fun n => ?_
      have hcb : ∀ i : Fin (t n),
          (copyBStep (t n) (S.ℓ_ct n) (envW S n) (U.ℓ n) (adv.C.stateQ n + advQ n) (hU n) i).cost +
          (copyBMerge (t n) (S.ℓ_ct n) (envW S n) (U.ℓ n) (adv.C.stateQ n + advQ n) (hU n) i).cost =
          2 * (t n * w n) + 2 * (adv.C.stateQ n + advQ n) + 4 * envW S n := fun i => by
        rw [cost_copyBStep, cost_copyBMerge, hU n]; dsimp only [w]; omega
      dsimp only
      simp_rw [hcb]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      have hfin_cost : (chalFinishProg n).cost =
          (t n * w n + (adv.C.stateQ n + advQ n)) +
          ((((appendZerosToCopies (t n) (w n) n).cost + (adv.C.postInit n).cost) +
            ∑ i : Fin (adv.C.q₂ n),
              ((adv.C.postStep n i).cost + S.ℓ_m n + (uniEncProg S n (ekStar n)).cost +
                (adv.C.postMerge n i).cost)) +
            (adv.C.postFinish n).cost) +
          (piratesEvalProg adv n (dkStar n) (bStar n)).cost := by
        dsimp only [chalFinishProg]
        erw [QProg.cost_comp, QProg.cost_comp, QProg.cost_assocRL, QProg.cost_onLeft,
          QProg.cost_comp, QProg.cost_comp, QProg.cost_comp, QProg.cost_onLeft,
          TwoPhaseOracleAdversary.cost_compileRounds]
        rfl
      rw [hfin_cost]
      have happ := cost_appendZerosToCopies_le (t n) (w n) n
      have huni := cost_uniEncProg_le S n (ekStar n)
      have hpi := cost_piratesEvalProg_le adv n (dkStar n) (bStar n)
      have hpost_sum : ∑ i : Fin (adv.C.q₂ n),
            ((adv.C.postStep n i).cost + S.ℓ_m n + (uniEncProg S n (ekStar n)).cost +
              (adv.C.postMerge n i).cost) ≤
          (∑ i : Fin (adv.C.q₂ n), ((adv.C.postStep n i).cost + (adv.C.postMerge n i).cost)) +
          adv.C.q₂ n * (S.ℓ_m n +
            ((S.enc n).cost + 5 * S.ℓ_ek n + 2 * S.ℓ_m n + S.ℓ_ct n + 3 * envW S n + n)) := by
        calc ∑ i : Fin (adv.C.q₂ n),
              ((adv.C.postStep n i).cost + S.ℓ_m n + (uniEncProg S n (ekStar n)).cost +
                (adv.C.postMerge n i).cost)
            ≤ ∑ i : Fin (adv.C.q₂ n),
                (((adv.C.postStep n i).cost + (adv.C.postMerge n i).cost) +
                 (S.ℓ_m n + ((S.enc n).cost + 5 * S.ℓ_ek n + 2 * S.ℓ_m n + S.ℓ_ct n +
                   3 * envW S n + n))) :=
              Finset.sum_le_sum fun i _ => by omega
          _ = (∑ i : Fin (adv.C.q₂ n),
                ((adv.C.postStep n i).cost + (adv.C.postMerge n i).cost)) +
              adv.C.q₂ n * (S.ℓ_m n + ((S.enc n).cost + 5 * S.ℓ_ek n + 2 * S.ℓ_m n + S.ℓ_ct n +
                3 * envW S n + n)) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              smul_eq_mul]
      dsimp only [w] at *
      omega
  }
  have hA_eval : ∀ (n : ℕ) (V : unitaryGroup (Fin (U.ℓ n) → Bool) ℂ),
      A_chal.succProb n V =
        piratesWinProb adv n (dkStar n) (bStar n)
          (adv.C.runTwoPhaseSeq n
            (fun _ => uniEncState S n (ekStar n))
            (fun mm => tensorPowQubits (t n)
              (joinState
                ((applyOnRightUnitary (S.ℓ_ct n) (envW S n)
                    (reindexUnitary (hU n) V)).applyState
                  (purePhi S n (ekStar n) (pickMsg S n (bStar n) mm)))
                (zeroState n)))
            (fun _ => uniEncState S n (ekStar n))) := by
    intro n V
    let ek := ekStar n
    let dk := dkStar n
    let b := bStar n
    let st₁ := TwoPhaseOracleAdversary.runRounds (adv.C.q₁ n)
      (adv.C.preStep n) (adv.C.preMerge n) (fun _ => uniEncState S n ek) (adv.C.initState n)
    let σ_c := (QProg.assocLR (S.ℓ_m n + S.ℓ_m n) (adv.C.stateQ n) (advQ n)).eval.applyState
      (joinState ((adv.C.preFinish n).eval.applyState st₁)
        (foldTensorStates (t' n) (adv.pirateAdvice n)))
    have hrounds : UnitaryOracleAdversary.runUnitaryRounds (t n) (A_chal.step n) (A_chal.merge n) V
          (A_chal.initState n) =
        (classicalOracleStep (stateQ := adv.C.stateQ n + advQ n)
          (fun mm => tensorPowQubits (t n)
            ((applyOnRightUnitary (S.ℓ_ct n) (envW S n)
              (reindexUnitary (hU n) V)).applyState
                (purePhi S n ek (pickMsg S n b mm))))).applyState σ_c :=
      eval_copyB_all_rounds_classicalOracleStep (hU n) V
        (fun mm => purePhi S n ek (pickMsg S n b mm)) σ_c
    rw [UnitaryOracleAdversary.succProb_eq, UnitaryOracleAdversary.runUnitaryOracle_eq, hrounds]
    dsimp only [A_chal, chalFinishProg, σ_c]
    erw [QProg.eval_comp, CPTPChannel.comp_applyState, QProg.eval_comp, CPTPChannel.comp_applyState,
      classicalOracleStep_assocLR_joinState, QProg.eval_onLeft_joinState,
      QProg.eval_comp, CPTPChannel.comp_applyState,
      QProg.eval_comp, CPTPChannel.comp_applyState,
      QProg.eval_comp, CPTPChannel.comp_applyState,
      ← CPTPChannel.comp_applyState
        ((appendZerosToCopies (t n) (w n) n).onLeft (adv.C.stateQ n)).eval,
      eval_onLeft_comp_classicalOracleStep]
    simp_rw [eval_appendZerosToCopies_tensorPow]
    erw [TwoPhaseOracleAdversary.eval_compileRounds_applyState _ _ _ _ _
        (fun _ m => eval_uniEncProg_basisState S n ek m),
      eval_piratesEvalProg_measureFirstBit]
    erw [← TwoPhaseOracleAdversary.runTwoPhaseSeq_eq]
    rfl
  obtain ⟨ε₀, hε₀, hb₀⟩ := hUSec A_chal
  refine ⟨ε₀, hε₀, fun n => ?_⟩
  rw [midCloneProb_sum, uniCloneProb_sum]
  have hH0 : ∀ q c, H n q c 0 =
      piratesWinProb adv n q.2 c
        (adv.C.runTwoPhaseSeq n (fun _ => uniEncState S n q.1)
          (idChalState S U hU t n q.1 c) (fun _ => uniEncState S n q.1)) := fun q c => by
    dsimp only [H]; simp only [↓reduceIte]
  have hH1 : ∀ q c, H n q c 1 =
      piratesWinProb adv n q.2 c
        (adv.C.runTwoPhaseSeq n (fun _ => uniEncState S n q.1)
          (uniChalState S t n q.1 c) (fun _ => uniEncState S n q.1)) := fun q c => by
    dsimp only [H]; simp only [one_ne_zero, ↓reduceIte]
  have hsum0 : (∑ p : (Fin (S.ℓ_ek n) → Bool) × (Fin (S.ℓ_dk n) → Bool), (S.genDist n p).toReal *
      ((1 / 2 : ℝ) * piratesWinProb adv n p.2 false
          (adv.C.runTwoPhaseSeq n (fun _ => uniEncState S n p.1)
            (idChalState S U hU t n p.1 false) (fun _ => uniEncState S n p.1)) +
       (1 / 2 : ℝ) * piratesWinProb adv n p.2 true
          (adv.C.runTwoPhaseSeq n (fun _ => uniEncState S n p.1)
            (idChalState S U hU t n p.1 true) (fun _ => uniEncState S n p.1)))) =
      ∑ q, (S.genDist n q).toReal * ((1 / 2 : ℝ) * H n q false 0 + (1 / 2 : ℝ) * H n q true 0) :=
    Finset.sum_congr rfl fun q _ => by rw [hH0 q false, hH0 q true]
  have hsum1 : (∑ p : (Fin (S.ℓ_ek n) → Bool) × (Fin (S.ℓ_dk n) → Bool), (S.genDist n p).toReal *
      ((1 / 2 : ℝ) * piratesWinProb adv n p.2 false
          (adv.C.runTwoPhaseSeq n (fun _ => uniEncState S n p.1)
            (uniChalState S t n p.1 false) (fun _ => uniEncState S n p.1)) +
       (1 / 2 : ℝ) * piratesWinProb adv n p.2 true
          (adv.C.runTwoPhaseSeq n (fun _ => uniEncState S n p.1)
            (uniChalState S t n p.1 true) (fun _ => uniEncState S n p.1)))) =
      ∑ q, (S.genDist n q).toReal * ((1 / 2 : ℝ) * H n q false 1 + (1 / 2 : ℝ) * H n q true 1) :=
    Finset.sum_congr rfl fun q _ => by rw [hH1 q false, hH1 q true]
  rw [hsum0, hsum1]
  have hHaar_eq : haarIntegral (A_chal.succProb n) = H n (ekStar n, dkStar n) (bStar n) 1 := by
    dsimp only [H]
    simp only [one_ne_zero, ↓reduceIte]
    have hch : uniChalState S t n (ekStar n) (bStar n) = fun mm =>
        haarAvgState
          (fun V : unitaryGroup (Fin (U.ℓ n) → Bool) ℂ =>
            tensorPowQubits (t n)
              (joinState
                ((applyOnRightUnitary (S.ℓ_ct n) (envW S n)
                    (reindexUnitary (hU n) V)).applyState
                  (purePhi S n (ekStar n) (pickMsg S n (bStar n) mm)))
                (zeroState n)))
          (fun a c => by
            have h := continuous_applyState_mat
              (appendZerosToCopies (t n) (S.ℓ_ct n + envW S n) n).eval
              (fun V : unitaryGroup (Fin (U.ℓ n) → Bool) ℂ =>
                tensorPowQubits (t n)
                  ((applyOnRightUnitary (S.ℓ_ct n) (envW S n)
                      (reindexUnitary (hU n) V)).applyState
                    (purePhi S n (ekStar n) (pickMsg S n (bStar n) mm))))
              (continuous_tensorPow_applyOnRightUnitary_reindex (hU n)
                (purePhi S n (ekStar n) (pickMsg S n (bStar n) mm))) a c
            simpa only [eval_appendZerosToCopies_tensorPow] using h) :=
      funext fun mm => uniChalState_eq_haarAvg S U hU t n (ekStar n) (bStar n) mm
    erw [hch, runTwoPhaseSeq_haarAvgState_chal, piratesWinProb_haarAvgState]
    congr 1; funext V
    exact hA_eval n V
  have hPRU_eq : (∑ k : Fin n → Bool, A_chal.succProb n (U.unitary n k)) / (2 : ℝ) ^ n =
      H n (ekStar n, dkStar n) (bStar n) 0 := by
    dsimp only [H]
    simp only [↓reduceIte]
    have hch : idChalState S U hU t n (ekStar n) (bStar n) = fun mm =>
        uniformMixState fun k : Fin n → Bool =>
          tensorPowQubits (t n)
            (joinState
              ((applyOnRightUnitary (S.ℓ_ct n) (envW S n)
                  (reindexUnitary (hU n) (U.unitary n k))).applyState
                (purePhi S n (ekStar n) (pickMsg S n (bStar n) mm)))
              (zeroState n)) := rfl
    erw [hch, runTwoPhaseSeq_uniformMixState_chal, piratesWinProb_uniformMixState]
    have hcard : (Fintype.card (Fin n → Bool) : ℝ) = (2 : ℝ) ^ n := by simp
    rw [hcard]
    congr 1; refine Finset.sum_congr rfl fun k _ => ?_
    exact hA_eval n (U.unitary n k)
  rw [abs_sub_comm]
  calc |(∑ q, (S.genDist n q).toReal *
          ((1 / 2 : ℝ) * H n q false 1 + (1 / 2 : ℝ) * H n q true 1)) -
        (∑ q, (S.genDist n q).toReal *
          ((1 / 2 : ℝ) * H n q false 0 + (1 / 2 : ℝ) * H n q true 0))|
      ≤ |H n (ekStar n, dkStar n) (bStar n) 1 - H n (ekStar n, dkStar n) (bStar n) 0| :=
        Classical.choose_spec (hchoose n)
    _ = |haarIntegral (A_chal.succProb n) -
          (∑ k : Fin n → Bool, A_chal.succProb n (U.unitary n k)) / (2 : ℝ) ^ n| := by
        rw [hHaar_eq, hPRU_eq]
    _ ≤ (ε₀ n : ℝ) := hb₀ n

/-- **Combined PRU hybrid (`main.tex` L729–736)**: replacing all PRU invocations in Construction 3
(pre-challenge, post-challenge, and `t`-copy challenge) with independent Haar-random unitaries
changes any cloning adversary's winning probability by at most a negligible amount. -/
theorem abs_idCloneProb_sub_uniCloneProb_le_negl (S : QuantumEncScheme)
    (U : PseudorandomUnitary) (hU : ∀ n, U.ℓ n = envW S n) (hUSec : U.IsSecure)
    {t t' : ℕ → ℕ} (ht : PolynomiallyBounded t) (ht' : PolynomiallyBounded t')
    (adv : CloneAdversary (identicalCopyScheme S U hU) t t') :
    ∃ ε : ℕ → ℝ≥0, Negligible ε ∧ ∀ n,
      |(identicalCopyScheme S U hU).idCloneProb (identicalCopyPurification S U hU) adv n -
        uniCloneProb S U hU adv n| ≤ (ε n : ℝ) := by
  obtain ⟨ε₁, hε₁, hb₁⟩ := abs_idCloneProb_sub_preMid_le_negl S U hU hUSec ht ht' adv
  obtain ⟨ε₂, hε₂, hb₂⟩ := abs_preMid_sub_mid_le_negl S U hU hUSec ht' adv
  obtain ⟨ε₃, hε₃, hb₃⟩ := abs_mid_sub_uniCloneProb_le_negl S U hU hUSec ht ht' adv
  refine ⟨fun n => ε₁ n + ε₂ n + ε₃ n, (hε₁.add hε₂).add hε₃, fun n => ?_⟩
  have h1 := hb₁ n
  have h2 := hb₂ n
  have h3 := hb₃ n
  have htri1 := abs_sub_le
    ((identicalCopyScheme S U hU).idCloneProb (identicalCopyPurification S U hU) adv n)
    (preMidCloneProb S U hU adv n) (uniCloneProb S U hU adv n)
  have htri2 := abs_sub_le
    (preMidCloneProb S U hU adv n) (midCloneProb S U hU adv n) (uniCloneProb S U hU adv n)
  push_cast
  linarith

/-! ### Game 2 ↔ Game 3: Reduction to Reusable Uncloneability of `S` via Theorem 4.1 -/

/-- **Random purification reduction (`main.tex` L720–727)**: given a random purification channel
family `Sim_t` (Theorem 4.1), any cloning adversary `adv` against Construction 3 compiles into a
cloning adversary `adv_re` against `S` whose winning probability is within `2^{-λ}` of
`uniCloneProb`. -/
theorem abs_uniCloneProb_sub_cloneProb_le
    (hPure : RandomPurificationChannelExists)
    (S : QuantumEncScheme) (U : PseudorandomUnitary) (hU : ∀ n, U.ℓ n = envW S n)
    {t t' : ℕ → ℕ} (ht : PolynomiallyBounded t)
    (adv : CloneAdversary (identicalCopyScheme S U hU) t t') :
    ∃ adv_re : CloneAdversary S t t', ∀ n,
      |S.cloneProb adv_re n - uniCloneProb S U hU adv n| ≤ (1 / 2 : ℝ) ^ n := by
  rcases hPure with ⟨C, d, hSim⟩
  let Sim : ∀ n, QProg (t n * S.ℓ_ct n) (t n * (S.ℓ_ct n + envW S n)) :=
    fun n => Classical.choose (hSim (t n) (S.ℓ_ct n) (envW S n) n)
  have hSim_cost : ∀ n, (Sim n).cost ≤ C * (t n + S.ℓ_ct n + envW S n + n + 1) ^ d :=
    fun n => (Classical.choose_spec (hSim (t n) (S.ℓ_ct n) (envW S n) n)).1
  have hSim_dist : ∀ n (ψ : EuclideanSpace ℂ (Fin (S.ℓ_ct n + envW S n) → Bool)) (hψ : ‖ψ‖ = 1),
      ((Sim n).eval.applyState
          (tensorPowQubits (t n) (reducedLeft (S.ℓ_ct n) (envW S n) (pureDensity ψ hψ)))).dist
        (haarPurifiedTensor (t n) (S.ℓ_ct n) (envW S n) (pureDensity ψ hψ)) ≤ (1 / 2 : ℝ) ^ n :=
    fun n => (Classical.choose_spec (hSim (t n) (S.ℓ_ct n) (envW S n) n)).2
  let adv_re : CloneAdversary S t t' := {
    regQ := adv.regQ
    polyReg := adv.polyReg
    C := {
      q₁ := adv.C.q₁
      q₂ := adv.C.q₂
      polyQ₁ := adv.C.polyQ₁
      polyQ₂ := adv.C.polyQ₂
      stateQ := adv.C.stateQ
      polyState := adv.C.polyState
      initState := adv.C.initState
      preStep := adv.C.preStep
      preMerge := fun n i =>
        ((addEnvZeroProg S n).onLeft (adv.C.stateQ n)).comp (adv.C.preMerge n i)
      preFinish := adv.C.preFinish
      postInit := fun n =>
        (((Sim n).comp (appendZerosToCopies (t n) (S.ℓ_ct n + envW S n) n)).onLeft
          (adv.C.stateQ n)).comp (adv.C.postInit n)
      postStep := adv.C.postStep
      postMerge := fun n i =>
        ((addEnvZeroProg S n).onLeft (adv.C.stateQ n)).comp (adv.C.postMerge n i)
      postFinish := adv.C.postFinish
      polyCost := by
        have hB_w : PolynomiallyBounded fun n => S.ℓ_ct n + envW S n :=
          S.polyCt.add (polyEnvW S)
        have hB_add : PolynomiallyBounded fun n => S.ℓ_ct n + 3 * envW S n + n :=
          (S.polyCt.add ((PolynomiallyBounded.const 3).mul (polyEnvW S))).add PolynomiallyBounded.id
        have hB_sim : PolynomiallyBounded fun n => C * (t n + S.ℓ_ct n + envW S n + n + 1) ^ d :=
          (PolynomiallyBounded.const C).mul (polynomiallyBounded_pow
            ((((ht.add S.polyCt).add (polyEnvW S)).add PolynomiallyBounded.id).add
              (PolynomiallyBounded.const 1)) d)
        have hB_app : PolynomiallyBounded fun n =>
            t n * (t n * ((S.ℓ_ct n + envW S n) + ((S.ℓ_ct n + envW S n) + n)) + n) :=
          ht.mul ((ht.mul (hB_w.add (hB_w.add PolynomiallyBounded.id))).add PolynomiallyBounded.id)
        have hB_tot :=
          (adv.C.polyCost.add ((adv.C.polyQ₁.add adv.C.polyQ₂).mul hB_add)).add
            (hB_sim.add hB_app)
        refine hB_tot.mono_of_le fun n => ?_
        dsimp only
        have hpm1 : ∀ i : Fin (adv.C.q₁ n),
            (((addEnvZeroProg S n).onLeft (adv.C.stateQ n)).comp (adv.C.preMerge n i)).cost =
              S.ℓ_ct n + 3 * envW S n + n + (adv.C.preMerge n i).cost := fun i => by
          erw [QProg.cost_comp, QProg.cost_onLeft, cost_addEnvZeroProg]; rfl
        have hpm2 : ∀ i : Fin (adv.C.q₂ n),
            (((addEnvZeroProg S n).onLeft (adv.C.stateQ n)).comp (adv.C.postMerge n i)).cost =
              S.ℓ_ct n + 3 * envW S n + n + (adv.C.postMerge n i).cost := fun i => by
          erw [QProg.cost_comp, QProg.cost_onLeft, cost_addEnvZeroProg]; rfl
        have hpi_c :
            ((((Sim n).comp (appendZerosToCopies (t n) (S.ℓ_ct n + envW S n) n)).onLeft
              (adv.C.stateQ n)).comp (adv.C.postInit n)).cost =
              (Sim n).cost + (appendZerosToCopies (t n) (S.ℓ_ct n + envW S n) n).cost +
                (adv.C.postInit n).cost := by
          erw [QProg.cost_comp, QProg.cost_onLeft, QProg.cost_comp]; rfl
        simp_rw [hpm1, hpm2]
        rw [hpi_c]
        have hs := hSim_cost n
        have ha := cost_appendZerosToCopies_le (t n) (S.ℓ_ct n + envW S n) n
        have hsum1 : ∑ i : Fin (adv.C.q₁ n),
              ((adv.C.preStep n i).cost +
                (S.ℓ_ct n + 3 * envW S n + n + (adv.C.preMerge n i).cost)) =
            (∑ i : Fin (adv.C.q₁ n), ((adv.C.preStep n i).cost + (adv.C.preMerge n i).cost)) +
              adv.C.q₁ n * (S.ℓ_ct n + 3 * envW S n + n) := by
          have hrew : ∑ i : Fin (adv.C.q₁ n),
                ((adv.C.preStep n i).cost +
                  (S.ℓ_ct n + 3 * envW S n + n + (adv.C.preMerge n i).cost)) =
              ∑ i : Fin (adv.C.q₁ n),
                (((adv.C.preStep n i).cost + (adv.C.preMerge n i).cost) +
                  (S.ℓ_ct n + 3 * envW S n + n)) :=
            Finset.sum_congr rfl fun i _ => by omega
          rw [hrew, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul]
        have hsum2 : ∑ i : Fin (adv.C.q₂ n),
              ((adv.C.postStep n i).cost +
                (S.ℓ_ct n + 3 * envW S n + n + (adv.C.postMerge n i).cost)) =
            (∑ i : Fin (adv.C.q₂ n), ((adv.C.postStep n i).cost + (adv.C.postMerge n i).cost)) +
              adv.C.q₂ n * (S.ℓ_ct n + 3 * envW S n + n) := by
          have hrew : ∑ i : Fin (adv.C.q₂ n),
                ((adv.C.postStep n i).cost +
                  (S.ℓ_ct n + 3 * envW S n + n + (adv.C.postMerge n i).cost)) =
              ∑ i : Fin (adv.C.q₂ n),
                (((adv.C.postStep n i).cost + (adv.C.postMerge n i).cost) +
                  (S.ℓ_ct n + 3 * envW S n + n)) :=
            Finset.sum_congr rfl fun i _ => by omega
          rw [hrew, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul]
        have hdist : (adv.C.q₁ n + adv.C.q₂ n) * (S.ℓ_ct n + 3 * envW S n + n) =
            adv.C.q₁ n * (S.ℓ_ct n + 3 * envW S n + n) +
            adv.C.q₂ n * (S.ℓ_ct n + 3 * envW S n + n) := by ring
        have hpf : @QProg.cost (adv.C.stateQ n) ((S.ℓ_m n + S.ℓ_m n) + adv.C.stateQ n)
            (adv.C.preFinish n) = (adv.C.preFinish n).cost := rfl
        erw [hsum1, hsum2]
        rw [hpf]
        omega
    }
    pirateAdviceQ := adv.pirateAdviceQ
    polyPirateAdvice := adv.polyPirateAdvice
    pirateAdvice := adv.pirateAdvice
    pirateProg := adv.pirateProg
    polyPirateCost := adv.polyPirateCost
  }
  refine ⟨adv_re, fun n => ?_⟩
  have hrun_eq : ∀ (ek : Fin (S.ℓ_ek n) → Bool) (b : Bool),
      adv_re.C.runTwoPhase n (S.encState n ek)
        (fun mm => tensorPowQubits (t n) (S.encState n ek (pickMsg S n b mm))) =
      adv.C.runTwoPhaseSeq n
        (fun _ => uniEncState S n ek)
        (fun mm =>
          ((Sim n).comp (appendZerosToCopies (t n) (S.ℓ_ct n + envW S n) n)).eval.applyState
            (tensorPowQubits (t n) (S.encState n ek (pickMsg S n b mm))))
        (fun _ => uniEncState S n ek) := fun ek b => by
    erw [TwoPhaseOracleAdversary.runTwoPhase_eq, TwoPhaseOracleAdversary.runTwoPhaseSeq_eq,
      TwoPhaseOracleAdversary.runTwoPhaseSeq_eq]
    dsimp only [adv_re]
    erw [runRounds_postProcess, runRounds_postProcess]
    have hO : (fun (_ : Fin (adv.C.q₁ n)) (m : Fin (S.ℓ_m n) → Bool) =>
          (addEnvZeroProg S n).eval.applyState (S.encState n ek m)) =
        fun _ => uniEncState S n ek := funext fun _ => funext fun m => eval_addEnvZeroProg S n _
    have hO2 : (fun (_ : Fin (adv.C.q₂ n)) (m : Fin (S.ℓ_m n) → Bool) =>
          (addEnvZeroProg S n).eval.applyState (S.encState n ek m)) =
        fun _ => uniEncState S n ek := funext fun _ => funext fun m => eval_addEnvZeroProg S n _
    erw [hO, hO2, QProg.eval_comp, CPTPChannel.comp_applyState,
      ← CPTPChannel.comp_applyState
        (((Sim n).comp (appendZerosToCopies (t n) (S.ℓ_ct n + envW S n) n)).onLeft
          (adv.C.stateQ n)).eval,
      eval_onLeft_comp_classicalOracleStep]
    rfl
  have hchal_dist : ∀ (ek : Fin (S.ℓ_ek n) → Bool) (b : Bool) (mm : Fin (S.ℓ_m n + S.ℓ_m n) → Bool),
      (((Sim n).comp (appendZerosToCopies (t n) (S.ℓ_ct n + envW S n) n)).eval.applyState
          (tensorPowQubits (t n) (S.encState n ek (pickMsg S n b mm)))).dist
        (uniChalState S t n ek b mm) ≤ (1 / 2 : ℝ) ^ n := fun ek b mm => by
    obtain ⟨ψ, hψ, hphi⟩ := purePhi_eq_pureDensity S n ek (pickMsg S n b mm)
    have hred : S.encState n ek (pickMsg S n b mm) =
        reducedLeft (S.ℓ_ct n) (envW S n) (pureDensity ψ hψ) := by
      rw [← hphi, reducedLeft_purePhi]
    rw [QProg.eval_comp, CPTPChannel.comp_applyState, uniChalState_apply, hphi, hred]
    exact (CPTPChannel.traceDistance_le
        (appendZerosToCopies (t n) (S.ℓ_ct n + envW S n) n).eval _ _).trans
      (hSim_dist n ψ hψ)
  have hpir_dist : ∀ (p : (Fin (S.ℓ_ek n) → Bool) × (Fin (S.ℓ_dk n) → Bool)) (b : Bool),
      |piratesWinProb adv_re n p.2 b
          (adv_re.C.runTwoPhase n (S.encState n p.1)
            (fun mm => tensorPowQubits (t n) (S.encState n p.1 (pickMsg S n b mm)))) -
       piratesWinProb adv n p.2 b
          (adv.C.runTwoPhaseSeq n (fun _ => uniEncState S n p.1)
            (uniChalState S t n p.1 b) (fun _ => uniEncState S n p.1))| ≤ (1 / 2 : ℝ) ^ n := by
    intro p b
    have hpir_eq : ∀ σ, piratesWinProb adv_re n p.2 b σ = piratesWinProb adv n p.2 b σ := by
      intro σ
      erw [piratesWinProb_eq, piratesWinProb_eq, piratesChannel_eq, piratesChannel_eq]
      congr 2
      have hch : foldTensorChannel (t' n) (pirateChannel adv_re n p.2) =
          foldTensorChannel (t' n) (pirateChannel adv n p.2) := by
        congr 1; funext i
        apply CPTPChannel.ext_of_applyState; intro ρ
        erw [pirateChannel_applyState, pirateChannel_applyState]; rfl
      rw [hch]
    rw [hpir_eq, hrun_eq p.1 b]
    have hd := adv.C.dist_runTwoPhaseSeq_le n
      (fun _ => uniEncState S n p.1) (fun _ => uniEncState S n p.1)
      (fun mm =>
        ((Sim n).comp (appendZerosToCopies (t n) (S.ℓ_ct n + envW S n) n)).eval.applyState
          (tensorPowQubits (t n) (S.encState n p.1 (pickMsg S n b mm))))
      (uniChalState S t n p.1 b)
      (fun _ => uniEncState S n p.1) (fun _ => uniEncState S n p.1)
      (fun _ => 0) ((1 / 2 : ℝ) ^ n) (fun _ => 0)
      (fun _ _ => le_of_eq (DensityState.dist_self _))
      (fun mm => hchal_dist p.1 b mm)
      (fun _ _ => le_of_eq (DensityState.dist_self _))
    simp only [Finset.sum_const_zero, zero_add, add_zero] at hd
    exact (abs_piratesWinProb_sub_le adv n p.2 b _ _).trans hd
  rw [QuantumEncScheme.cloneProb_eq, uniCloneProb_sum]
  have hdiff :
      (∑ p, (S.genDist n p).toReal *
        ((1 / 2 : ℝ) * piratesWinProb adv_re n p.2 false
            (adv_re.C.runTwoPhase n (S.encState n p.1)
              (fun mm => tensorPowQubits (t n)
                (S.encState n p.1 (splitBitsEquiv (S.ℓ_m n) (S.ℓ_m n) mm).1))) +
         (1 / 2 : ℝ) * piratesWinProb adv_re n p.2 true
            (adv_re.C.runTwoPhase n (S.encState n p.1)
              (fun mm => tensorPowQubits (t n)
                (S.encState n p.1 (splitBitsEquiv (S.ℓ_m n) (S.ℓ_m n) mm).2))))) -
      (∑ p, (S.genDist n p).toReal *
        ((1 / 2 : ℝ) * piratesWinProb adv n p.2 false
            (adv.C.runTwoPhaseSeq n (fun _ => uniEncState S n p.1)
              (uniChalState S t n p.1 false) (fun _ => uniEncState S n p.1)) +
         (1 / 2 : ℝ) * piratesWinProb adv n p.2 true
            (adv.C.runTwoPhaseSeq n (fun _ => uniEncState S n p.1)
              (uniChalState S t n p.1 true) (fun _ => uniEncState S n p.1)))) =
      ∑ p, (S.genDist n p).toReal *
        ((1 / 2 : ℝ) *
          (piratesWinProb adv_re n p.2 false
              (adv_re.C.runTwoPhase n (S.encState n p.1)
                (fun mm => tensorPowQubits (t n) (S.encState n p.1 (pickMsg S n false mm)))) -
           piratesWinProb adv n p.2 false
              (adv.C.runTwoPhaseSeq n (fun _ => uniEncState S n p.1)
                (uniChalState S t n p.1 false) (fun _ => uniEncState S n p.1))) +
         (1 / 2 : ℝ) *
          (piratesWinProb adv_re n p.2 true
              (adv_re.C.runTwoPhase n (S.encState n p.1)
                (fun mm => tensorPowQubits (t n) (S.encState n p.1 (pickMsg S n true mm)))) -
           piratesWinProb adv n p.2 true
              (adv.C.runTwoPhaseSeq n (fun _ => uniEncState S n p.1)
                (uniChalState S t n p.1 true) (fun _ => uniEncState S n p.1)))) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    have h0 : (fun mm => tensorPowQubits (t n) (S.encState n p.1 (pickMsg S n false mm))) =
        fun mm => tensorPowQubits (t n)
          (S.encState n p.1 (splitBitsEquiv (S.ℓ_m n) (S.ℓ_m n) mm).1) :=
      funext fun mm => by rw [pickMsg_false]
    have h1 : (fun mm => tensorPowQubits (t n) (S.encState n p.1 (pickMsg S n true mm))) =
        fun mm => tensorPowQubits (t n)
          (S.encState n p.1 (splitBitsEquiv (S.ℓ_m n) (S.ℓ_m n) mm).2) :=
      funext fun mm => by rw [pickMsg_true]
    rw [h0, h1]; ring
  rw [hdiff]
  calc |∑ p, (S.genDist n p).toReal * _|
      ≤ ∑ p, |(S.genDist n p).toReal * _| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p, (S.genDist n p).toReal * ((1 / 2 : ℝ) ^ n) := by
        refine Finset.sum_le_sum fun p _ => ?_
        rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        have h0 := hpir_dist p false
        have h1 := hpir_dist p true
        have htri := abs_add_le
          ((1 / 2 : ℝ) *
            (piratesWinProb adv_re n p.2 false
                (adv_re.C.runTwoPhase n (S.encState n p.1)
                  (fun mm => tensorPowQubits (t n) (S.encState n p.1 (pickMsg S n false mm)))) -
             piratesWinProb adv n p.2 false
                (adv.C.runTwoPhaseSeq n (fun _ => uniEncState S n p.1)
                  (uniChalState S t n p.1 false) (fun _ => uniEncState S n p.1))))
          ((1 / 2 : ℝ) *
            (piratesWinProb adv_re n p.2 true
                (adv_re.C.runTwoPhase n (S.encState n p.1)
                  (fun mm => tensorPowQubits (t n) (S.encState n p.1 (pickMsg S n true mm)))) -
             piratesWinProb adv n p.2 true
                (adv.C.runTwoPhaseSeq n (fun _ => uniEncState S n p.1)
                  (uniChalState S t n p.1 true) (fun _ => uniEncState S n p.1))))
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at htri
        linarith
    _ = (∑ p, (S.genDist n p).toReal) * ((1 / 2 : ℝ) ^ n) := by rw [Finset.sum_mul]
    _ = (1 / 2 : ℝ) ^ n := by rw [genDist_sum_toReal_eq_one, one_mul]

/-! ### Main Theorems: Construction 3 Security, Corollary 4.3, and Corollary 4.4 -/

/-- **Reusable `t → t'` identical-copy security of Construction 3 (`main.tex` L711–740)**:
if `S` is reusable `t → t'` uncloneable secure, `U` is a secure PRU of width `envW S`, and
random purification channels exist (Theorem 4.1), then `identicalCopyScheme S U hU` is reusable
`t → t'` identical-copy secure with respect to `identicalCopyPurification S U hU`. -/
theorem identicalCopyScheme_isReusableIdenticalCopySecure
    (hPure : RandomPurificationChannelExists)
    (S : QuantumEncScheme) (U : PseudorandomUnitary) (hU : ∀ n, U.ℓ n = envW S n)
    (hUSec : U.IsSecure)
    {t t' : ℕ → ℕ} (ht : PolynomiallyBounded t) (ht' : PolynomiallyBounded t')
    (hS : S.IsReusableUncloneable t t') :
    (identicalCopyScheme S U hU).IsReusableIdenticalCopySecure
      (identicalCopyPurification S U hU) t t' := by
  refine ⟨identicalCopyScheme_isCorrect S U hU hS.1, fun adv => ?_⟩
  obtain ⟨ε₁, hε₁, hb₁⟩ := abs_idCloneProb_sub_uniCloneProb_le_negl S U hU hUSec ht ht' adv
  obtain ⟨adv_re, hdist⟩ := abs_uniCloneProb_sub_cloneProb_le hPure S U hU ht adv
  obtain ⟨ε₂, hε₂, hb₂⟩ := hS.2 adv_re
  let ε₃ : ℕ → ℝ≥0 := fun n => (1 / 2 : ℝ≥0) ^ n
  have hε₃ : Negligible ε₃ := negligible_geometric (ratio := (1 / 2 : ℝ≥0)) (by norm_num)
  refine ⟨fun n => ε₁ n + ε₂ n + ε₃ n, (hε₁.add hε₂).add hε₃, fun n => ?_⟩
  have h1 : (identicalCopyScheme S U hU).idCloneProb (identicalCopyPurification S U hU) adv n -
      uniCloneProb S U hU adv n ≤ (ε₁ n : ℝ) := le_trans (le_abs_self _) (hb₁ n)
  have h2 : uniCloneProb S U hU adv n - S.cloneProb adv_re n ≤ (1 / 2 : ℝ) ^ n := by
    have hd := hdist n
    rw [abs_sub_comm] at hd
    exact le_trans (le_abs_self _) hd
  have h3 := hb₂ n
  have hcast : ((ε₁ n + ε₂ n + ε₃ n : ℝ≥0) : ℝ) = (ε₁ n : ℝ) + (ε₂ n : ℝ) + (1 / 2 : ℝ) ^ n := by
    dsimp only [ε₃]
    push_cast
    ring
  linarith

/-- **Corollary 4.3 (`cor:identical-copy`, `main.tex` L679–740)**:
Let `t(λ), t'(λ)` be polynomials. Assuming the random purification channel theorem (Theorem 4.1)
and pseudorandom unitaries (Definition 4.2), if there exists a symmetric encryption scheme `S`
with reusable `t → t'` uncloneable security, then there exists a pure symmetric encryption scheme
`S_id` (with explicit `PureEncPurification` witness `P`) with the same message length `S.ℓ_m` and
reusable `t → t'` identical-copy security; moreover, if `S` is in normal form, so is `S_id`. -/
theorem identicalCopy_of_randomPurificationChannel
    (hPure : RandomPurificationChannelExists)
    (hPRU : PRUsExist)
    (t t' : ℕ → ℕ)
    (ht : PolynomiallyBounded t) (ht' : PolynomiallyBounded t')
    (S : QuantumEncScheme) (hS : S.IsReusableUncloneable t t') :
    ∃ (S_id : QuantumEncScheme) (P : PureEncPurification S_id),
      S_id.ℓ_m = S.ℓ_m ∧
      S_id.IsPure ∧
      S_id.IsReusableIdenticalCopySecure P t t' ∧
      (S.IsNormalForm → S_id.IsNormalForm) := by
  obtain ⟨U, hℓ, hUSec⟩ := hPRU (envW S) (polyEnvW S)
  have hU : ∀ n, U.ℓ n = envW S n := fun n => congrFun hℓ n
  exact ⟨identicalCopyScheme S U hU, identicalCopyPurification S U hU, rfl,
    identicalCopyScheme_isPure S U hU,
    identicalCopyScheme_isReusableIdenticalCopySecure hPure S U hU hUSec ht ht' hS,
    identicalCopyScheme_isNormalForm S U hU⟩

/-- **Corollary 4.4 (`cor:final`, `main.tex` L744–746)**:
Let `t(λ), t'(λ), ℓ_m(λ)` be polynomials. Assuming the cited DCRE, DQRE, and random purification
channel theorems (`thm:dcre`, `thm:dqre`, `thm:purechannel`), if there exist pseudorandom
unitaries and a `t → t'` uncloneable bit, then there exists a pure, normal-form symmetric
encryption scheme for `ℓ_m(λ)`-bit messages with reusable `t → t'` identical-copy security. -/
theorem identicalCopy_of_uncloneableBit_and_pru
    (hthm_dcre : (∃ S : QuantumEncScheme, S.IsReusableINDCPA) → DCREExists)
    (hthm_dqre : DCREExists → DQREExists)
    (hPure : RandomPurificationChannelExists)
    (hPRU : PRUsExist)
    (t t' ℓ_m : ℕ → ℕ)
    (ht : PolynomiallyBounded t) (ht' : PolynomiallyBounded t') (hℓm : PolynomiallyBounded ℓ_m)
    (h1 : ∃ S1 : QuantumEncScheme, S1.IsUncloneableBit t t') :
    ∃ (S_id : QuantumEncScheme) (P : PureEncPurification S_id),
      S_id.ℓ_m = ℓ_m ∧
      S_id.IsPure ∧
      S_id.IsNormalForm ∧
      S_id.IsReusableIdenticalCopySecure P t t' := by
  obtain ⟨S_re, hre_m, hre_nf, hre_pr, _⟩ :=
    normalForm_pseudorandom_ske_of_pru hPRU (fun _ => 1) (PolynomiallyBounded.const 1)
  have h1_re : ∀ n, 1 ≤ S_re.ℓ_m n := fun n => by rw [congrFun hre_m n]
  obtain ⟨S_nf, hnf_m, hnf_nf, hnf_sec⟩ :=
    cor_pseudorandom hthm_dcre hthm_dqre t t' ℓ_m ht ht' hℓm h1 ⟨S_re, h1_re, hre_nf, hre_pr⟩
  obtain ⟨S_id, P, hid_m, hid_pure, hid_sec, hid_nf⟩ :=
    identicalCopy_of_randomPurificationChannel hPure hPRU t t' ht ht' S_nf hnf_sec
  exact ⟨S_id, P, hid_m.trans hnf_m, hid_pure, hid_nf hnf_nf, hid_sec⟩

/-- Reusable `t → t'` uncloneable security implies one-time `t → t'` uncloneable security. -/
theorem QuantumEncScheme.IsReusableUncloneable.isOneTimeUncloneable {S : QuantumEncScheme}
    {t t' : ℕ → ℕ} (h : S.IsReusableUncloneable t t') : S.IsOneTimeUncloneable t t' :=
  ⟨h.1, fun adv _ _ => h.2 adv⟩

/-- **Corollary 1.3 (`main.tex` L251–253)**: Assuming the cited DCRE and DQRE existence theorems
(`thm:dcre`, `thm:dqre`), a `1 → 2` uncloneable bit and a reusable IND-CPA secure symmetric
encryption scheme (with `∀ n, 1 ≤ S_re.ℓ_m n`) imply a one-time `1 → 2` uncloneable symmetric
encryption scheme for any polynomial message length `ℓ_m(λ)`. -/
theorem cor_oneToTwo_oneTime
    (hthm_dcre : (∃ S : QuantumEncScheme, S.IsReusableINDCPA) → DCREExists)
    (hthm_dqre : DCREExists → DQREExists)
    (ℓ_m : ℕ → ℕ) (hℓm : PolynomiallyBounded ℓ_m)
    (h1 : ∃ S1 : QuantumEncScheme, S1.IsUncloneableBit (fun _ => 1) (fun _ => 2))
    (hSKE : ∃ S_re : QuantumEncScheme, (∀ n, 1 ≤ S_re.ℓ_m n) ∧ S_re.IsReusableINDCPA) :
    ∃ S : QuantumEncScheme,
      S.ℓ_m = ℓ_m ∧ S.IsOneTimeUncloneable (fun _ => 1) (fun _ => 2) := by
  obtain ⟨S, hm, hsec⟩ := thm_expansion hthm_dcre hthm_dqre (fun _ => 1) (fun _ => 2) ℓ_m
    (PolynomiallyBounded.const 1) (PolynomiallyBounded.const 2) hℓm h1 hSKE
  exact ⟨S, hm, hsec.isOneTimeUncloneable⟩

end

end Papers.arxiv_2605_27647
