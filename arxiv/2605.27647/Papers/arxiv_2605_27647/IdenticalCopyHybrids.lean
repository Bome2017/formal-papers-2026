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

public import Papers.arxiv_2605_27647.Purification
public import Papers.arxiv_2605_27647.PiratesCompiler
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4 Identical-Copy Hybrid Gadgets and Linearity Helpers

Provides the reusable quantum-program gadgets and Haar/uniform-mixture linearity identities used in
the proof of Corollary 4.3 (`IdenticalCopySecurity.lean`, `main.tex` L679–740):

## Main definitions

* `copyBStep`, `copyBMerge`: unitary-oracle step/merge routing register `B` of copy `i : Fin k`
  through `UnitaryOracleAdversary.unitaryQueryChannel`.
* `addEnvZeroProg`, `uniEncProg`, `appendZerosToCopies`, `fanOutBits`, `scrambleAllBlocksProg`,
  `idChalProg`: concrete polynomial-cost quantum programs simulating `O_uni`, `appendZeros`, and
  `chal_id`.

## Main results

* `CPTPChannel.applyState_haarAvgState`, `classicalOracleStep_haarAvgState`,
  `classicalOracleStep_uniformMixState`, `piratesWinProb_haarAvgState`,
  `piratesWinProb_uniformMixState`.
* `eval_onLeft_comp_classicalOracleStep`, `runTwoPhase_postProcess`.
* `eval_copyB_all_rounds_classicalOracleStep`, `eval_singleB_round_classicalOracleStep`.
* `eval_idChalProg_basisState`, `cost_idChalProg_le`.
-/

namespace Papers.arxiv_2605_27647

open scoped Matrix ComplexOrder BigOperators NNReal ENNReal Kronecker
open Matrix Cslib Cslib.Quantum Cslib.Crypto Cslib.Probability QuantumEncScheme

public section

/-! ### Haar-Average and Uniform-Mixture Linearity Lemmas -/

/-- Continuity of matrix entries under a fixed CPTP channel. -/
theorem continuous_applyState_mat {ι α β : Type} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (Φ : CPTPChannel α β) (ρ : unitaryGroup ι ℂ → DensityState α)
    (hρ : ∀ x y, Continuous (fun V => (ρ V).mat x y)) (a b : β) :
    Continuous (fun V => (Φ.applyState (ρ V)).mat a b) := by
  have hlin : Continuous (Φ.toLinearMap : Matrix α α ℂ → Matrix β β ℂ) :=
    LinearMap.continuous_of_finiteDimensional Φ.toLinearMap
  have hM : Continuous (fun V : unitaryGroup ι ℂ => (ρ V).mat) := continuous_matrix hρ
  have hcomp : Continuous (fun V : unitaryGroup ι ℂ => (Φ.applyState (ρ V)).mat) := by
    convert hlin.comp hM using 1
    funext V
    exact CPTPChannel.applyState_mat Φ (ρ V)
  exact (continuous_apply b).comp ((continuous_apply a).comp hcomp)

/-- Every CPTP channel commutes with `haarAvgState`. -/
theorem CPTPChannel.applyState_haarAvgState {ι α β : Type} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (Φ : CPTPChannel α β) (ρ : unitaryGroup ι ℂ → DensityState α)
    (hρ : ∀ x y, Continuous (fun V => (ρ V).mat x y)) :
    Φ.applyState (haarAvgState ρ hρ) =
      haarAvgState (fun V => Φ.applyState (ρ V)) (continuous_applyState_mat Φ ρ hρ) := by
  rcases Φ.hasKraus with ⟨k, K, _, hK⟩
  apply DensityState.ext; ext a b
  rw [CPTPChannel.applyState_mat, haarAvgState_mat, haarAvgState_mat, hK, Matrix.sum_apply,
    haarMatrixIntegral_apply]
  have hterm : ∀ j : Fin k,
      (K j * haarMatrixIntegral (fun V => (ρ V).mat) * (K j)ᴴ) a b =
        haarIntegral (fun V => (K j * (ρ V).mat * (K j)ᴴ) a b) := fun j => by
    have hmul : ∀ c d, Continuous (fun V => (K j * (ρ V).mat) c d) := fun c d => by
      have h1 : Continuous (fun V : unitaryGroup ι ℂ => K j * (ρ V).mat) :=
        continuous_const.matrix_mul (continuous_matrix hρ)
      exact (continuous_apply d).comp ((continuous_apply c).comp h1)
    rw [← haarMatrixIntegral_mul_left (K j) hρ, ← haarMatrixIntegral_mul_right (K j)ᴴ hmul,
      haarMatrixIntegral_apply]
  simp_rw [hterm]
  have hcont : ∀ j : Fin k, Continuous (fun V => (K j * (ρ V).mat * (K j)ᴴ) a b) := fun j => by
    have h1 : Continuous (fun V : unitaryGroup ι ℂ => K j * (ρ V).mat * (K j)ᴴ) :=
      (continuous_const.matrix_mul (continuous_matrix hρ)).matrix_mul continuous_const
    exact (continuous_apply b).comp ((continuous_apply a).comp h1)
  rw [← haarIntegral_finset_sum Finset.univ _ (fun j _ => hcont j)]
  congr 1; funext V
  rw [CPTPChannel.applyState_mat, hK, Matrix.sum_apply]

/-- Continuity of matrix entries of `(classicalOracleStep (O V)).applyState σ`. -/
theorem continuous_classicalOracleStep_mat {ι : Type} [Fintype ι] [DecidableEq ι]
    {qIn qOut st : ℕ} (O : unitaryGroup ι ℂ → (Fin qIn → Bool) → QubitState qOut)
    (hO : ∀ m x y, Continuous (fun V => (O V m).mat x y))
    (σ : QubitState (qIn + st)) (p q : Fin (qOut + st) → Bool) :
    Continuous (fun V => ((classicalOracleStep (stateQ := st) (O V)).applyState σ).mat p q) := by
  have hrew : (fun V => ((classicalOracleStep (stateQ := st) (O V)).applyState σ).mat p q) =
      fun V => ∑ m : Fin qIn → Bool,
        (O V m).mat (splitBitsEquiv qOut st p).1 (splitBitsEquiv qOut st q).1 *
          σ.mat (appendBits m (splitBitsEquiv qOut st p).2)
            (appendBits m (splitBitsEquiv qOut st q).2) := by
    funext V
    rw [CPTPChannel.applyState_mat, classicalOracleStep_toLinearMap_apply]
  rw [hrew]
  refine Finset.induction_on (Finset.univ : Finset (Fin qIn → Bool)) ?_ ?_
  · simpa using continuous_const
  · intro m s hms ih
    have h1 : (fun V => ∑ x ∈ insert m s,
        (O V x).mat (splitBitsEquiv qOut st p).1 (splitBitsEquiv qOut st q).1 *
          σ.mat (appendBits x (splitBitsEquiv qOut st p).2)
            (appendBits x (splitBitsEquiv qOut st q).2)) =
      fun V =>
        (O V m).mat (splitBitsEquiv qOut st p).1 (splitBitsEquiv qOut st q).1 *
          σ.mat (appendBits m (splitBitsEquiv qOut st p).2)
            (appendBits m (splitBitsEquiv qOut st q).2) +
        ∑ x ∈ s,
          (O V x).mat (splitBitsEquiv qOut st p).1 (splitBitsEquiv qOut st q).1 *
            σ.mat (appendBits x (splitBitsEquiv qOut st p).2)
              (appendBits x (splitBitsEquiv qOut st q).2) := by
      funext V; exact Finset.sum_insert hms
    rw [h1]
    exact ((hO m _ _).mul continuous_const).add ih

/-- `classicalOracleStep` commutes with `haarAvgState` in its oracle output. -/
theorem classicalOracleStep_haarAvgState {ι : Type} [Fintype ι] [DecidableEq ι]
    {qIn qOut st : ℕ} (O : unitaryGroup ι ℂ → (Fin qIn → Bool) → QubitState qOut)
    (hO : ∀ m x y, Continuous (fun V => (O V m).mat x y))
    (σ : QubitState (qIn + st)) :
    (classicalOracleStep (stateQ := st)
        (fun m => haarAvgState (fun V => O V m) (hO m))).applyState σ =
      haarAvgState (fun V => (classicalOracleStep (stateQ := st) (O V)).applyState σ)
        (continuous_classicalOracleStep_mat O hO σ) := by
  apply DensityState.ext; ext p q
  rw [CPTPChannel.applyState_mat, classicalOracleStep_toLinearMap_apply, haarAvgState_mat,
    haarMatrixIntegral_apply]
  have hstep : ∀ m : Fin qIn → Bool,
      (haarAvgState (fun V => O V m) (hO m)).mat (splitBitsEquiv qOut st p).1
          (splitBitsEquiv qOut st q).1 *
        σ.mat (appendBits m (splitBitsEquiv qOut st p).2)
          (appendBits m (splitBitsEquiv qOut st q).2) =
      haarIntegral (fun V =>
        (O V m).mat (splitBitsEquiv qOut st p).1 (splitBitsEquiv qOut st q).1 *
          σ.mat (appendBits m (splitBitsEquiv qOut st p).2)
            (appendBits m (splitBitsEquiv qOut st q).2)) := fun m => by
    rw [haarAvgState_mat, haarMatrixIntegral_apply, mul_comm,
      ← haarIntegral_smul (σ.mat _ _) (fun V => (O V m).mat _ _)]
    congr 1; funext V; simp [mul_comm]
  simp_rw [hstep]
  rw [← haarIntegral_finset_sum Finset.univ
    (fun m V => (O V m).mat (splitBitsEquiv qOut st p).1 (splitBitsEquiv qOut st q).1 *
      σ.mat (appendBits m (splitBitsEquiv qOut st p).2)
        (appendBits m (splitBitsEquiv qOut st q).2))
    (fun m _ => (hO m _ _).mul continuous_const)]
  congr 1; funext V
  rw [CPTPChannel.applyState_mat, classicalOracleStep_toLinearMap_apply]

/-- `classicalOracleStep` commutes with `uniformMixState` in its oracle output. -/
theorem classicalOracleStep_uniformMixState {α : Type} [Fintype α] [Nonempty α]
    {qIn qOut st : ℕ} (O : α → (Fin qIn → Bool) → QubitState qOut)
    (σ : QubitState (qIn + st)) :
    (classicalOracleStep (stateQ := st) (fun m => uniformMixState (fun k => O k m))).applyState σ =
      uniformMixState (fun k => (classicalOracleStep (stateQ := st) (O k)).applyState σ) := by
  apply DensityState.ext; ext p q
  rw [CPTPChannel.applyState_mat, classicalOracleStep_toLinearMap_apply, uniformMixState_mat,
    Matrix.sum_apply]
  simp_rw [Matrix.smul_apply, CPTPChannel.applyState_mat, classicalOracleStep_toLinearMap_apply,
    uniformMixState_mat, Matrix.sum_apply, Matrix.smul_apply, Finset.sum_mul, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => ?_
  rw [smul_mul_assoc]

/-- `TwoPhaseOracleAdversary.runRounds` commutes with `haarAvgState` in its input state. -/
theorem runRounds_haarAvgState {ι : Type} [Fintype ι] [DecidableEq ι]
    {qIn qOut st : ℕ} (k : ℕ)
    (step : Fin k → QProg st (qIn + st))
    (merge : Fin k → QProg (qOut + st) st)
    (O : Fin k → (Fin qIn → Bool) → QubitState qOut)
    (ρ : unitaryGroup ι ℂ → QubitState st)
    (hρ : ∀ x y, Continuous (fun V => (ρ V).mat x y)) :
    TwoPhaseOracleAdversary.runRounds k step merge O (haarAvgState ρ hρ) =
      haarAvgState (fun V => TwoPhaseOracleAdversary.runRounds k step merge O (ρ V))
        (by
          induction k with
          | zero =>
            intro a b
            simp_rw [TwoPhaseOracleAdversary.runRounds_zero]
            exact hρ a b
          | succ k ih =>
            intro a b
            simp_rw [TwoPhaseOracleAdversary.runRounds_succ]
            have h1 := ih (fun i => step i.castSucc) (fun i => merge i.castSucc)
              (fun i => O i.castSucc)
            have h2 := continuous_applyState_mat (step (Fin.last k)).eval _ h1
            have h3 := continuous_applyState_mat
              (classicalOracleStep (stateQ := st) (O (Fin.last k))) _ h2
            exact continuous_applyState_mat (merge (Fin.last k)).eval _ h3 a b) := by
  induction k with
  | zero =>
    rw [TwoPhaseOracleAdversary.runRounds_zero]
    apply DensityState.ext; ext a b
    simp only [haarAvgState_mat, haarMatrixIntegral_apply, TwoPhaseOracleAdversary.runRounds_zero]
  | succ k ih =>
    rw [TwoPhaseOracleAdversary.runRounds_succ,
      ih (fun i => step i.castSucc) (fun i => merge i.castSucc) (fun i => O i.castSucc)]
    rw [CPTPChannel.applyState_haarAvgState, CPTPChannel.applyState_haarAvgState,
      CPTPChannel.applyState_haarAvgState]
    apply DensityState.ext; ext a b
    simp only [haarAvgState_mat, haarMatrixIntegral_apply, TwoPhaseOracleAdversary.runRounds_succ]

/-- `TwoPhaseOracleAdversary.runRounds` commutes with `uniformMixState` in its input state. -/
theorem runRounds_uniformMixState {α : Type} [Fintype α] [Nonempty α]
    {qIn qOut st : ℕ} (k : ℕ)
    (step : Fin k → QProg st (qIn + st))
    (merge : Fin k → QProg (qOut + st) st)
    (O : Fin k → (Fin qIn → Bool) → QubitState qOut)
    (ρ : α → QubitState st) :
    TwoPhaseOracleAdversary.runRounds k step merge O (uniformMixState ρ) =
      uniformMixState (fun a => TwoPhaseOracleAdversary.runRounds k step merge O (ρ a)) := by
  induction k with
  | zero => simp only [TwoPhaseOracleAdversary.runRounds_zero]
  | succ k ih =>
    rw [TwoPhaseOracleAdversary.runRounds_succ,
      ih (fun i => step i.castSucc) (fun i => merge i.castSucc) (fun i => O i.castSucc)]
    rw [CPTPChannel.applyState_uniformMixState, CPTPChannel.applyState_uniformMixState,
      CPTPChannel.applyState_uniformMixState]
    simp only [TwoPhaseOracleAdversary.runRounds_succ]

/-- `piratesWinProb` commutes with `haarAvgState`. -/
theorem piratesWinProb_haarAvgState {ι : Type} [Fintype ι] [DecidableEq ι]
    {S : QuantumEncScheme} {t t' : ℕ → ℕ}
    (adv : CloneAdversary S t t') (n : ℕ) (dk : Fin (S.ℓ_dk n) → Bool) (b : Bool)
    (ρ : unitaryGroup ι ℂ → QubitState (t' n * adv.regQ n))
    (hρ : ∀ x y, Continuous (fun V => (ρ V).mat x y)) :
    piratesWinProb adv n dk b (haarAvgState ρ hρ) =
      haarIntegral (fun V => piratesWinProb adv n dk b (ρ V)) := by
  rw [piratesWinProb_eq, CPTPChannel.applyState_haarAvgState]
  have hdiag : ∀ (τ : QubitState (t' n)),
      (measureBasis τ (fun _ : Fin (t' n) => b)).toReal =
        (τ.mat (fun _ => b) (fun _ => b)).re := fun τ => by
    rw [measureBasis_apply, ENNReal.toReal_ofReal]
    simpa [POVM.densityProb_basis] using
      POVM.basis.densityProb_nonneg τ.posSemidef (fun _ => b)
  rw [hdiag]
  have hcont := continuous_applyState_mat (piratesChannel adv n dk) ρ hρ
    (fun _ => b) (fun _ => b)
  rw [haarAvgState_mat, haarMatrixIntegral_apply, haarIntegral_re hcont]
  congr 1; funext V
  rw [piratesWinProb_eq, hdiag]

/-- `piratesWinProb` commutes with `uniformMixState`. -/
theorem piratesWinProb_uniformMixState {α : Type} [Fintype α] [Nonempty α]
    {S : QuantumEncScheme} {t t' : ℕ → ℕ}
    (adv : CloneAdversary S t t') (n : ℕ) (dk : Fin (S.ℓ_dk n) → Bool) (b : Bool)
    (ρ : α → QubitState (t' n * adv.regQ n)) :
    piratesWinProb adv n dk b (uniformMixState ρ) =
      (∑ a : α, piratesWinProb adv n dk b (ρ a)) / (Fintype.card α : ℝ) := by
  rw [piratesWinProb_eq, CPTPChannel.applyState_uniformMixState]
  have hdiag : ∀ (τ : QubitState (t' n)),
      (measureBasis τ (fun _ : Fin (t' n) => b)).toReal =
        (τ.mat (fun _ => b) (fun _ => b)).re := fun τ => by
    rw [measureBasis_apply, ENNReal.toReal_ofReal]
    simpa [POVM.densityProb_basis] using
      POVM.basis.densityProb_nonneg τ.posSemidef (fun _ => b)
  rw [hdiag, uniformMixState_mat, Matrix.sum_apply, Complex.re_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.smul_apply, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, piratesWinProb_eq, hdiag, inv_mul_eq_div]

/-- `TwoPhaseOracleAdversary.runTwoPhaseSeq` is linear in `haarAvgState` of its challenge oracle. -/
theorem runTwoPhaseSeq_haarAvgState_chal {ι : Type} [Fintype ι] [DecidableEq ι]
    {qIn qOut preOut chalIn finalOut : ℕ → ℕ}
    (A : TwoPhaseOracleAdversary qIn qOut preOut chalIn finalOut) (n : ℕ)
    (Opre : Fin (A.q₁ n) → (Fin (qIn n) → Bool) → QubitState (qOut n))
    (chal : unitaryGroup ι ℂ → (Fin (preOut n) → Bool) → QubitState (chalIn n))
    (hchal : ∀ m x y, Continuous (fun V => (chal V m).mat x y))
    (Opost : Fin (A.q₂ n) → (Fin (qIn n) → Bool) → QubitState (qOut n)) :
    A.runTwoPhaseSeq n Opre (fun m => haarAvgState (fun V => chal V m) (hchal m)) Opost =
      haarAvgState (fun V => A.runTwoPhaseSeq n Opre (chal V) Opost)
        (by
          set st₁ := TwoPhaseOracleAdversary.runRounds (A.q₁ n) (A.preStep n) (A.preMerge n)
            Opre (A.initState n)
          have h1 := continuous_classicalOracleStep_mat (st := A.stateQ n) chal hchal
            ((A.preFinish n).eval.applyState st₁)
          have h2 := continuous_applyState_mat (A.postInit n).eval _ h1
          have h3 : ∀ x y, Continuous (fun V =>
              (TwoPhaseOracleAdversary.runRounds (A.q₂ n) (A.postStep n) (A.postMerge n) Opost
                ((A.postInit n).eval.applyState
                  ((classicalOracleStep (stateQ := A.stateQ n) (chal V)).applyState
                    ((A.preFinish n).eval.applyState st₁)))).mat x y) := by
            have hbase : ∀ (k : ℕ) (stP : Fin k → QProg (A.stateQ n) (qIn n + A.stateQ n))
                (mgP : Fin k → QProg (qOut n + A.stateQ n) (A.stateQ n))
                (Op : Fin k → (Fin (qIn n) → Bool) → QubitState (qOut n))
                (ρ : unitaryGroup ι ℂ → QubitState (A.stateQ n)),
                (∀ x y, Continuous (fun V => (ρ V).mat x y)) →
                ∀ x y, Continuous (fun V =>
                  (TwoPhaseOracleAdversary.runRounds k stP mgP Op (ρ V)).mat x y) := by
              intro k stP mgP Op ρ hρ
              induction k with
              | zero =>
                intro x y
                simp_rw [TwoPhaseOracleAdversary.runRounds_zero]
                exact hρ x y
              | succ k ih =>
                intro x y
                simp_rw [TwoPhaseOracleAdversary.runRounds_succ]
                have ha := ih (fun i => stP i.castSucc) (fun i => mgP i.castSucc)
                  (fun i => Op i.castSucc)
                have hb := continuous_applyState_mat (stP (Fin.last k)).eval _ ha
                have hc := continuous_applyState_mat
                  (classicalOracleStep (stateQ := A.stateQ n) (Op (Fin.last k))) _ hb
                exact continuous_applyState_mat (mgP (Fin.last k)).eval _ hc x y
            exact hbase (A.q₂ n) (A.postStep n) (A.postMerge n) Opost _ h2
          intro a b
          simp_rw [TwoPhaseOracleAdversary.runTwoPhaseSeq_eq]
          exact continuous_applyState_mat (A.postFinish n).eval _ h3 a b) := by
  rw [TwoPhaseOracleAdversary.runTwoPhaseSeq_eq, classicalOracleStep_haarAvgState,
    CPTPChannel.applyState_haarAvgState, runRounds_haarAvgState,
    CPTPChannel.applyState_haarAvgState]
  apply DensityState.ext; ext a b
  simp only [haarAvgState_mat, haarMatrixIntegral_apply, TwoPhaseOracleAdversary.runTwoPhaseSeq_eq]

/-- `TwoPhaseOracleAdversary.runTwoPhaseSeq` is linear in `uniformMixState` of its challenge. -/
theorem runTwoPhaseSeq_uniformMixState_chal {α : Type} [Fintype α] [Nonempty α]
    {qIn qOut preOut chalIn finalOut : ℕ → ℕ}
    (A : TwoPhaseOracleAdversary qIn qOut preOut chalIn finalOut) (n : ℕ)
    (Opre : Fin (A.q₁ n) → (Fin (qIn n) → Bool) → QubitState (qOut n))
    (chal : α → (Fin (preOut n) → Bool) → QubitState (chalIn n))
    (Opost : Fin (A.q₂ n) → (Fin (qIn n) → Bool) → QubitState (qOut n)) :
    A.runTwoPhaseSeq n Opre (fun m => uniformMixState (fun k => chal k m)) Opost =
      uniformMixState (fun k => A.runTwoPhaseSeq n Opre (chal k) Opost) := by
  rw [TwoPhaseOracleAdversary.runTwoPhaseSeq_eq, classicalOracleStep_uniformMixState,
    CPTPChannel.applyState_uniformMixState, runRounds_uniformMixState,
    CPTPChannel.applyState_uniformMixState]
  simp only [TwoPhaseOracleAdversary.runTwoPhaseSeq_eq]

/-! ### Post-Processing `classicalOracleStep` and `TwoPhaseOracleAdversary` -/

/-- Post-processing the left output register of `classicalOracleStep O` with `P.onLeft st`
implements `classicalOracleStep (fun x => P.eval.applyState (O x))`. -/
theorem eval_onLeft_comp_classicalOracleStep {qIn qOut qOut' st : ℕ}
    (P : QProg qOut qOut') (O : (Fin qIn → Bool) → QubitState qOut) :
    (P.onLeft st).eval.comp (classicalOracleStep (stateQ := st) O) =
      classicalOracleStep (stateQ := st) (fun x => P.eval.applyState (O x)) := by
  apply CPTPChannel.ext; ext M a b
  simp only [QProg.eval_onLeft, CPTPChannel.comp_toLinearMap, LinearMap.comp_apply,
    CPTPChannel.reindex_toLinearMap_apply, CPTPChannel.onLeft_toLinearMap_apply,
    classicalOracleStep_toLinearMap_apply, Equiv.symm_symm, splitBitsEquiv_symm_apply]
  have hmat : (Matrix.of fun i i' =>
      ∑ m : Fin qIn → Bool,
        (O m).mat (splitBitsEquiv qOut st (appendBits i (splitBitsEquiv qOut' st a).2)).1
          (splitBitsEquiv qOut st (appendBits i' (splitBitsEquiv qOut' st b).2)).1 *
        M (appendBits m (splitBitsEquiv qOut st (appendBits i (splitBitsEquiv qOut' st a).2)).2)
          (appendBits m (splitBitsEquiv qOut st (appendBits i' (splitBitsEquiv qOut' st b).2)).2)) =
      ∑ m : Fin qIn → Bool,
        M (appendBits m (splitBitsEquiv qOut' st a).2)
          (appendBits m (splitBitsEquiv qOut' st b).2) • (O m).mat := by
    ext i i'
    simp only [Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      splitBitsEquiv_appendBits]
    refine Finset.sum_congr rfl fun m _ => mul_comm _ _
  rw [hmat, map_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_smul, Matrix.smul_apply, smul_eq_mul, mul_comm, ← CPTPChannel.applyState_mat]

/-- Wrapping every `merge i` of `runRounds` with `(P.onLeft st).comp _` post-processes every oracle
response through `P.eval`. -/
theorem runRounds_postProcess {qIn qOut qOut' st : ℕ} (k : ℕ)
    (step : Fin k → QProg st (qIn + st))
    (merge : Fin k → QProg (qOut' + st) st)
    (P : QProg qOut qOut')
    (O : Fin k → (Fin qIn → Bool) → QubitState qOut) (ρ : QubitState st) :
    TwoPhaseOracleAdversary.runRounds k step (fun i => (P.onLeft st).comp (merge i)) O ρ =
      TwoPhaseOracleAdversary.runRounds k step merge (fun i x => P.eval.applyState (O i x)) ρ := by
  induction k with
  | zero => simp only [TwoPhaseOracleAdversary.runRounds_zero]
  | succ k ih =>
    rw [TwoPhaseOracleAdversary.runRounds_succ, TwoPhaseOracleAdversary.runRounds_succ,
      ih (fun i => step i.castSucc) (fun i => merge i.castSucc) (fun i => O i.castSucc),
      QProg.eval_comp, CPTPChannel.comp_applyState,
      ← CPTPChannel.comp_applyState (P.onLeft st).eval, eval_onLeft_comp_classicalOracleStep]

/-! ### Unitary Oracle Routing on Copy `i`'s Environment Register `B` -/

/-- Extract the `b`-bit `B`-register of copy `i : Fin k` from
`z : Fin (k * (a + b) + st) → Bool`. -/
def sliceB (k a b st : ℕ) (i : Fin k) (z : Fin (k * (a + b) + st) → Bool) : Fin b → Bool :=
  fun r => z ⟨i.val * (a + b) + a + r.val, by have := i.isLt; have := r.isLt; nlinarith⟩

/-- Replace the `b`-bit `B`-register of copy `i : Fin k` in `z : Fin (k * (a + b) + st) → Bool`
with `v : Fin b → Bool`. -/
def putB (k a b st : ℕ) (i : Fin k) (z : Fin (k * (a + b) + st) → Bool) (v : Fin b → Bool) :
    Fin (k * (a + b) + st) → Bool :=
  fun j =>
    if hj : i.val * (a + b) + a ≤ j.val ∧ j.val < (i.val + 1) * (a + b) then
      v ⟨j.val - (i.val * (a + b) + a), by
        have h1 : (i.val + 1) * (a + b) = i.val * (a + b) + a + b := by ring
        omega⟩
    else z j

/-- Wire bijection routing copy `i`'s `b`-bit `B`-register into the leading `u` unitary-oracle
wires while moving the trailing `b` dummy ancilla wires into the vacated slot. -/
def copyBSwapEquiv (k a b u st : ℕ) (h : u = b) (i : Fin k) :
    Fin ((k * (a + b) + st) + b) ≃ Fin (u + (k * (a + b) + st)) where
  toFun x :=
    if hx1 : i.val * (a + b) + a ≤ x.val ∧ x.val < (i.val + 1) * (a + b) then
      ⟨x.val - (i.val * (a + b) + a), by
        have h1 : (i.val + 1) * (a + b) = i.val * (a + b) + a + b := by ring
        omega⟩
    else if hx2 : x.val < k * (a + b) + st then
      ⟨u + x.val, by omega⟩
    else
      ⟨u + (i.val * (a + b) + a) + (x.val - (k * (a + b) + st)), by
        have hhi : (i.val + 1) * (a + b) ≤ k * (a + b) :=
          Nat.mul_le_mul_right (a + b) (Nat.succ_le_of_lt i.isLt)
        have h1 : (i.val + 1) * (a + b) = i.val * (a + b) + a + b := by ring
        have := x.isLt
        omega⟩
  invFun y :=
    if hy1 : y.val < u then
      ⟨i.val * (a + b) + a + y.val, by
        have hhi : (i.val + 1) * (a + b) ≤ k * (a + b) :=
          Nat.mul_le_mul_right (a + b) (Nat.succ_le_of_lt i.isLt)
        have h1 : (i.val + 1) * (a + b) = i.val * (a + b) + a + b := by ring
        omega⟩
    else if hy2 : u + (i.val * (a + b) + a) ≤ y.val ∧ y.val < u + (i.val + 1) * (a + b) then
      ⟨k * (a + b) + st + (y.val - (u + (i.val * (a + b) + a))), by
        have h1 : (i.val + 1) * (a + b) = i.val * (a + b) + a + b := by ring
        omega⟩
    else
      ⟨y.val - u, by have := y.isLt; omega⟩
  left_inv x := by
    have hhi : (i.val + 1) * (a + b) ≤ k * (a + b) :=
      Nat.mul_le_mul_right (a + b) (Nat.succ_le_of_lt i.isLt)
    have h1 : (i.val + 1) * (a + b) = i.val * (a + b) + a + b := by ring
    have hxlt := x.isLt
    apply Fin.ext
    dsimp only
    by_cases hx1 : i.val * (a + b) + a ≤ x.val ∧ x.val < (i.val + 1) * (a + b)
    · simp only [hx1, and_self, ↓reduceDIte]
      have hy1 : x.val - (i.val * (a + b) + a) < u := by omega
      simp only [hy1, ↓reduceDIte]
      omega
    · by_cases hx2 : x.val < k * (a + b) + st
      · simp only [hx1, hx2, ↓reduceDIte]
        have hy1 : ¬u + x.val < u := by omega
        have hy2 : ¬(u + (i.val * (a + b) + a) ≤ u + x.val ∧
            u + x.val < u + (i.val + 1) * (a + b)) := by omega
        simp only [hy1, hy2, ↓reduceDIte]
        omega
      · simp only [hx1, hx2, ↓reduceDIte]
        have hy1 : ¬u + (i.val * (a + b) + a) + (x.val - (k * (a + b) + st)) < u := by omega
        have hy2 : u + (i.val * (a + b) + a) ≤
              u + (i.val * (a + b) + a) + (x.val - (k * (a + b) + st)) ∧
            u + (i.val * (a + b) + a) + (x.val - (k * (a + b) + st)) <
              u + (i.val + 1) * (a + b) := by omega
        simp only [hy1, hy2, and_self, ↓reduceDIte]
        omega
  right_inv y := by
    have hhi : (i.val + 1) * (a + b) ≤ k * (a + b) :=
      Nat.mul_le_mul_right (a + b) (Nat.succ_le_of_lt i.isLt)
    have h1 : (i.val + 1) * (a + b) = i.val * (a + b) + a + b := by ring
    have hylt := y.isLt
    apply Fin.ext
    dsimp only
    by_cases hy1 : y.val < u
    · simp only [hy1, ↓reduceDIte]
      have hx1 : i.val * (a + b) + a ≤ i.val * (a + b) + a + y.val ∧
          i.val * (a + b) + a + y.val < (i.val + 1) * (a + b) := by omega
      simp only [hx1, and_self, ↓reduceDIte]
      omega
    · by_cases hy2 : u + (i.val * (a + b) + a) ≤ y.val ∧ y.val < u + (i.val + 1) * (a + b)
      · simp only [hy1, hy2, and_self, ↓reduceDIte]
        have hx1 : ¬(i.val * (a + b) + a ≤
              k * (a + b) + st + (y.val - (u + (i.val * (a + b) + a))) ∧
            k * (a + b) + st + (y.val - (u + (i.val * (a + b) + a))) <
              (i.val + 1) * (a + b)) := by omega
        have hx2 : ¬k * (a + b) + st + (y.val - (u + (i.val * (a + b) + a))) <
            k * (a + b) + st := by omega
        simp only [hx1, hx2, ↓reduceDIte]
        omega
      · simp only [hy1, hy2, ↓reduceDIte]
        have hx1 : ¬(i.val * (a + b) + a ≤ y.val - u ∧ y.val - u < (i.val + 1) * (a + b)) := by
          omega
        have hx2 : y.val - u < k * (a + b) + st := by omega
        simp only [hx1, hx2, ↓reduceDIte]
        omega

/-- Pre-oracle step extracting copy `i`'s `B`-register into the `u`-qubit unitary oracle input. -/
def copyBStep (k a b u st : ℕ) (h : u = b) (i : Fin k) :
    QProg (k * (a + b) + st) (u + (k * (a + b) + st)) :=
  (QProg.appendZero (k * (a + b) + st) b).comp (QProg.reindex (copyBSwapEquiv k a b u st h i))

/-- Post-oracle merge reinserting copy `i`'s `B`-register and tracing out the dummy `|0^b⟩` pad. -/
def copyBMerge (k a b u st : ℕ) (h : u = b) (i : Fin k) :
    QProg (u + (k * (a + b) + st)) (k * (a + b) + st) :=
  (QProg.reindex (copyBSwapEquiv k a b u st h i).symm).comp
    (QProg.traceRight (k * (a + b) + st) b)

/-- Gate cost of `copyBStep`. -/
theorem cost_copyBStep (k a b u st : ℕ) (h : u = b) (i : Fin k) :
    (copyBStep k a b u st h i).cost = k * (a + b) + st + 2 * b := by
  simp only [copyBStep, QProg.cost_comp, QProg.cost_appendZero, QProg.cost_reindex]
  omega

/-- Gate cost of `copyBMerge`. -/
theorem cost_copyBMerge (k a b u st : ℕ) (h : u = b) (i : Fin k) :
    (copyBMerge k a b u st h i).cost = k * (a + b) + st + u + b := by
  simp only [copyBMerge, QProg.cost_comp, QProg.cost_reindex, QProg.cost_traceRight]
  omega

/-- Exact entrywise matrix action of one `(copyBStep, unitaryQueryChannel V, copyBMerge)` round
on an arbitrary (possibly entangled) state `ρ : QubitState (k * (a + b) + st)`. -/
theorem eval_copyB_round_mat {k a b u st : ℕ} (h : u = b) (i : Fin k)
    (V : unitaryGroup (Fin u → Bool) ℂ) (ρ : QubitState (k * (a + b) + st))
    (p q : Fin (k * (a + b) + st) → Bool) :
    ((copyBMerge k a b u st h i).eval.applyState
      ((UnitaryOracleAdversary.unitaryQueryChannel (stateQ := k * (a + b) + st) V).applyState
        ((copyBStep k a b u st h i).eval.applyState ρ))).mat p q =
      ∑ x : Fin b → Bool, ∑ y : Fin b → Bool,
        (reindexUnitary h V : Matrix _ _ ℂ) (sliceB k a b st i p) x *
          ρ.mat (putB k a b st i p x) (putB k a b st i q y) *
          star ((reindexUnitary h V : Matrix _ _ ℂ) (sliceB k a b st i q) y) := by
  have hhi : (i.val + 1) * (a + b) ≤ k * (a + b) :=
    Nat.mul_le_mul_right (a + b) (Nat.succ_le_of_lt i.isLt)
  have h1 : (i.val + 1) * (a + b) = i.val * (a + b) + a + b := by ring
  have hsplit_fwd : ∀ (z : Fin (k * (a + b) + st) → Bool) (t : Fin b → Bool),
      (splitBitsEquiv u (k * (a + b) + st)
          (bitEquiv (copyBSwapEquiv k a b u st h i) (appendBits z t))).1 =
        (bitEquiv (finCongr h)).symm (sliceB k a b st i z) ∧
      (splitBitsEquiv u (k * (a + b) + st)
          (bitEquiv (copyBSwapEquiv k a b u st h i) (appendBits z t))).2 =
        putB k a b st i z t := by
    intro z t
    refine ⟨funext fun r => ?_, funext fun j => ?_⟩
    · simp only [splitBitsEquiv_fst, bitEquiv_apply,
        bitEquiv_symm_apply, sliceB, appendBits_apply, copyBSwapEquiv, Equiv.coe_fn_symm_mk]
      have hr : (Fin.castAdd (k * (a + b) + st) r).val < u := r.isLt
      simp only [hr, ↓reduceDIte]
      have hlt : i.val * (a + b) + a + (Fin.castAdd (k * (a + b) + st) r).val <
          k * (a + b) + st := by simp; omega
      simp only [hlt, ↓reduceDIte]
      exact congrArg z (Fin.ext (by simp))
    · simp only [splitBitsEquiv_snd, bitEquiv_apply, putB,
        appendBits_apply, copyBSwapEquiv, Equiv.coe_fn_symm_mk]
      have hnot1 : ¬(Fin.natAdd u j).val < u := by simp
      simp only [hnot1, ↓reduceDIte]
      by_cases hj : i.val * (a + b) + a ≤ j.val ∧ j.val < (i.val + 1) * (a + b)
      · have hj' : u + (i.val * (a + b) + a) ≤ (Fin.natAdd u j).val ∧
            (Fin.natAdd u j).val < u + (i.val + 1) * (a + b) := by simp; omega
        have hnotN : ¬k * (a + b) + st +
            ((Fin.natAdd u j).val - (u + (i.val * (a + b) + a))) < k * (a + b) + st := by omega
        simp only [hj, hj', hnotN, and_self, ↓reduceDIte]
        exact congrArg t (Fin.ext (by simp; omega))
      · have hj' : ¬(u + (i.val * (a + b) + a) ≤ (Fin.natAdd u j).val ∧
            (Fin.natAdd u j).val < u + (i.val + 1) * (a + b)) := by simp; omega
        have hltN : (Fin.natAdd u j).val - u < k * (a + b) + st := by simp
        simp only [hj, hj', hltN, ↓reduceDIte]
        exact congrArg z (Fin.ext (by simp))
  have hsplit_inv : ∀ (w : Fin u → Bool) (z : Fin (k * (a + b) + st) → Bool) (t : Fin b → Bool),
      (splitBitsEquiv (k * (a + b) + st) b
          ((bitEquiv (copyBSwapEquiv k a b u st h i)).symm
            (appendBits w (putB k a b st i z t)))).1 =
        putB k a b st i z (bitEquiv (finCongr h) w) ∧
      (splitBitsEquiv (k * (a + b) + st) b
          ((bitEquiv (copyBSwapEquiv k a b u st h i)).symm
            (appendBits w (putB k a b st i z t)))).2 = t := by
    intro w z t
    refine ⟨funext fun j => ?_, funext fun r => ?_⟩
    · simp only [splitBitsEquiv_fst, bitEquiv_symm_apply, putB,
        appendBits_apply, copyBSwapEquiv, Equiv.coe_fn_mk, bitEquiv_apply]
      by_cases hj : i.val * (a + b) + a ≤ j.val ∧ j.val < (i.val + 1) * (a + b)
      · have hj' : i.val * (a + b) + a ≤ (Fin.castAdd b j).val ∧
            (Fin.castAdd b j).val < (i.val + 1) * (a + b) := hj
        have hltu : (Fin.castAdd b j).val - (i.val * (a + b) + a) < u := by simp; omega
        simp only [hj, hj', hltu, and_self, ↓reduceDIte]
        exact congrArg w (Fin.ext (by simp))
      · have hj' : ¬(i.val * (a + b) + a ≤ (Fin.castAdd b j).val ∧
            (Fin.castAdd b j).val < (i.val + 1) * (a + b)) := hj
        have hltN : (Fin.castAdd b j).val < k * (a + b) + st := j.isLt
        have hnotu : ¬u + (Fin.castAdd b j).val < u := by omega
        have hj'' : ¬(i.val * (a + b) + a ≤ u + (Fin.castAdd b j).val - u ∧
            u + (Fin.castAdd b j).val - u < (i.val + 1) * (a + b)) := by simp; omega
        simp only [hj, hj', hltN, hnotu, hj'', ↓reduceDIte]
        exact congrArg z (Fin.ext (by simp))
    · simp only [splitBitsEquiv_snd, bitEquiv_symm_apply, putB,
        appendBits_apply, copyBSwapEquiv, Equiv.coe_fn_mk]
      have hnot1 : ¬(i.val * (a + b) + a ≤ (Fin.natAdd (k * (a + b) + st) r).val ∧
          (Fin.natAdd (k * (a + b) + st) r).val < (i.val + 1) * (a + b)) := by simp; omega
      have hnotN : ¬(Fin.natAdd (k * (a + b) + st) r).val < k * (a + b) + st := by simp
      have hnotu : ¬u + (i.val * (a + b) + a) +
          ((Fin.natAdd (k * (a + b) + st) r).val - (k * (a + b) + st)) < u := by omega
      have hj : i.val * (a + b) + a ≤
            (u + (i.val * (a + b) + a) +
              ((Fin.natAdd (k * (a + b) + st) r).val - (k * (a + b) + st))) - u ∧
          (u + (i.val * (a + b) + a) +
              ((Fin.natAdd (k * (a + b) + st) r).val - (k * (a + b) + st))) - u <
            (i.val + 1) * (a + b) := by simp; omega
      simp only [hnot1, hnotN, hnotu, hj, and_self, ↓reduceDIte]
      exact congrArg t (Fin.ext (by simp; omega))
  have hbit_sym : ∀ w : Fin ((k * (a + b) + st) + b) → Bool,
      (bitEquiv (copyBSwapEquiv k a b u st h i).symm).symm w =
        bitEquiv (copyBSwapEquiv k a b u st h i) w := fun w => by
    ext j; simp [bitEquiv_symm_apply, bitEquiv_apply]
  have hreV : ∀ (x y : Fin b → Bool),
      (reindexUnitary h V : Matrix _ _ ℂ) x y =
        V.val ((bitEquiv (finCongr h)).symm x) ((bitEquiv (finCongr h)).symm y) := fun x y => by
    subst h
    have h1 : reindexUnitary rfl V = V := reindexUnitary_refl V
    rw [h1, bitEquiv_finCongr_refl]; rfl
  simp only [copyBMerge, copyBStep, QProg.eval_comp, CPTPChannel.comp_applyState,
    QProg.eval_appendZero_applyState, QProg.eval_traceRight, QProg.eval_reindex,
    UnitaryOracleAdversary.unitaryQueryChannel_eq, CPTPChannel.applyState_mat,
    CPTPChannel.partialTraceRight_toLinearMap,
    CPTPChannel.reindex_toLinearMap_apply, CPTPChannel.onLeft_toLinearMap_apply,
    CPTPChannel.ofUnitary_toLinearMap, partialTraceRight_apply, Equiv.symm_symm,
    splitBitsEquiv_symm_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply,
    joinState_mat, submatrix_apply, kroneckerMap_apply, hbit_sym]
  rw [Finset.sum_eq_single (fun _ : Fin b => false)]
  · rcases hsplit_fwd p (fun _ => false) with ⟨hp1, hp2⟩
    rcases hsplit_fwd q (fun _ => false) with ⟨hq1, hq2⟩
    rw [hp1, hp2, hq1, hq2]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Fintype.sum_equiv (bitEquiv (finCongr h)) _ _ fun x => ?_
    refine Fintype.sum_equiv (bitEquiv (finCongr h)) _ _ fun y => ?_
    rcases hsplit_inv x p (fun _ => false) with ⟨hix1, hix2⟩
    rcases hsplit_inv y q (fun _ => false) with ⟨hiy1, hiy2⟩
    rw [hix1, hix2, hiy1, hiy2, zeroState_eq, basisState_mat_apply]
    simp only [and_self, ↓reduceIte, mul_one, hreV, Equiv.symm_apply_apply]
  · intro t _ ht
    rcases hsplit_fwd p t with ⟨hp1, hp2⟩
    rcases hsplit_fwd q t with ⟨hq1, hq2⟩
    rw [hp1, hp2, hq1, hq2]
    refine Finset.sum_eq_zero fun y _ => ?_
    refine mul_eq_zero_of_left (Finset.sum_eq_zero fun x _ => ?_) _
    rcases hsplit_inv x p t with ⟨_, hix2⟩
    rcases hsplit_inv y q t with ⟨_, hiy2⟩
    rw [hix2, hiy2, zeroState_eq, basisState_mat_apply]
    simp [ht]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- One `(copyBStep, unitaryQueryChannel V, copyBMerge)` round on
`(classicalOracleStep (fun mm => foldTensorStates k (f mm))).applyState σ` updates copy `i` of
`f mm` by `applyOnRightUnitary a b (reindexUnitary h V)` while leaving all other copies and `σ`
untouched. -/
theorem eval_copyB_round_classicalOracleStep {k a b u qIn st : ℕ} (h : u = b) (i : Fin k)
    (V : unitaryGroup (Fin u → Bool) ℂ)
    (f : (Fin qIn → Bool) → Fin k → QubitState (a + b)) (σ : QubitState (qIn + st)) :
    (copyBMerge k a b u st h i).eval.applyState
      ((UnitaryOracleAdversary.unitaryQueryChannel (stateQ := k * (a + b) + st) V).applyState
        ((copyBStep k a b u st h i).eval.applyState
          ((classicalOracleStep (stateQ := st) (fun mm => foldTensorStates k (f mm))).applyState
            σ))) =
      (classicalOracleStep (stateQ := st) (fun mm => foldTensorStates k
        (Function.update (f mm) i
          ((applyOnRightUnitary a b (reindexUnitary h V)).applyState (f mm i))))).applyState σ := by
  have hhi : (i.val + 1) * (a + b) ≤ k * (a + b) :=
    Nat.mul_le_mul_right (a + b) (Nat.succ_le_of_lt i.isLt)
  have h1 : (i.val + 1) * (a + b) = i.val * (a + b) + a + b := by ring
  let W := reindexUnitary h V
  let blk : Fin k → (Fin (k * (a + b)) → Bool) → (Fin (a + b) → Bool) := fun j z r =>
    z ⟨j.val * (a + b) + r.val, by have := j.isLt; have := r.isLt; nlinarith⟩
  have hput_snd : ∀ (z : Fin (k * (a + b) + st) → Bool) (x : Fin b → Bool),
      (splitBitsEquiv (k * (a + b)) st (putB k a b st i z x)).2 =
        (splitBitsEquiv (k * (a + b)) st z).2 := fun z x => funext fun s => by
    simp only [splitBitsEquiv_snd, putB]
    have hnot : ¬(i.val * (a + b) + a ≤ (Fin.natAdd (k * (a + b)) s).val ∧
        (Fin.natAdd (k * (a + b)) s).val < (i.val + 1) * (a + b)) := by simp; omega
    simp only [hnot, ↓reduceDIte]
  have hput_ne : ∀ (z : Fin (k * (a + b) + st) → Bool) (x : Fin b → Bool) (j : Fin k),
      j ≠ i → blk j (splitBitsEquiv (k * (a + b)) st (putB k a b st i z x)).1 =
        blk j (splitBitsEquiv (k * (a + b)) st z).1 := fun z x j hji => funext fun r => by
    simp only [blk, splitBitsEquiv_fst, putB]
    have hne : j.val ≠ i.val := fun he => hji (Fin.ext he)
    have hnot : ¬(i.val * (a + b) + a ≤
          (Fin.castAdd st (⟨j.val * (a + b) + r.val, by
            have := j.isLt; have := r.isLt; nlinarith⟩ : Fin (k * (a + b)))).val ∧
        (Fin.castAdd st (⟨j.val * (a + b) + r.val, by
            have := j.isLt; have := r.isLt; nlinarith⟩ : Fin (k * (a + b)))).val <
          (i.val + 1) * (a + b)) := by
      simp only [Fin.val_castAdd]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (j.val + 1) * (a + b) ≤ i.val * (a + b) :=
          Nat.mul_le_mul_right (a + b) (Nat.succ_le_of_lt hlt)
        have := r.isLt
        have : j.val * (a + b) + r.val < (j.val + 1) * (a + b) := by nlinarith
        omega
      · have : (i.val + 1) * (a + b) ≤ j.val * (a + b) :=
          Nat.mul_le_mul_right (a + b) (Nat.succ_le_of_lt hgt)
        omega
    simp only [hnot, ↓reduceDIte]
  have hput_eq : ∀ (z : Fin (k * (a + b) + st) → Bool) (x : Fin b → Bool),
      blk i (splitBitsEquiv (k * (a + b)) st (putB k a b st i z x)).1 =
        (splitBitsEquiv a b).symm
          ((splitBitsEquiv a b (blk i (splitBitsEquiv (k * (a + b)) st z).1)).1, x) := by
    intro z x; ext r
    rw [splitBitsEquiv_symm_apply, appendBits_apply]
    simp only [blk, splitBitsEquiv_fst, putB]
    by_cases hr : r.val < a
    · have hnot : ¬(i.val * (a + b) + a ≤
          (Fin.castAdd st (⟨i.val * (a + b) + r.val, by
            have := i.isLt; have := r.isLt; nlinarith⟩ : Fin (k * (a + b)))).val ∧
        (Fin.castAdd st (⟨i.val * (a + b) + r.val, by
            have := i.isLt; have := r.isLt; nlinarith⟩ : Fin (k * (a + b)))).val <
          (i.val + 1) * (a + b)) := by
        simp; omega
      simp only [hr, hnot, ↓reduceDIte]
      exact congrArg z (Fin.ext (by simp))
    · have hin : i.val * (a + b) + a ≤
          (Fin.castAdd st (⟨i.val * (a + b) + r.val, by
            have := i.isLt; have := r.isLt; nlinarith⟩ : Fin (k * (a + b)))).val ∧
        (Fin.castAdd st (⟨i.val * (a + b) + r.val, by
            have := i.isLt; have := r.isLt; nlinarith⟩ : Fin (k * (a + b)))).val <
          (i.val + 1) * (a + b) := by
        have := r.isLt; simp; omega
      simp only [hr, hin, ↓reduceDIte]
      exact congrArg x (Fin.ext (by simp; omega))
  have hslice_eq : ∀ (z : Fin (k * (a + b) + st) → Bool),
      sliceB k a b st i z =
        (splitBitsEquiv a b (blk i (splitBitsEquiv (k * (a + b)) st z).1)).2 := fun z =>
    funext fun r => by
      simp only [sliceB, blk, splitBitsEquiv_fst,
        splitBitsEquiv_snd]
      exact congrArg z (Fin.ext (by simp; omega))
  apply DensityState.ext; ext p q
  rw [eval_copyB_round_mat]
  simp only [CPTPChannel.applyState_mat, classicalOracleStep_toLinearMap_apply,
    foldTensorStates_mat, hput_snd]
  have hrew_lhs :
      (∑ x : Fin b → Bool, ∑ y : Fin b → Bool,
        W.val (sliceB k a b st i p) x *
          (∑ mm : Fin qIn → Bool,
            (∏ j : Fin k, (f mm j).mat
              (blk j (splitBitsEquiv (k * (a + b)) st (putB k a b st i p x)).1)
              (blk j (splitBitsEquiv (k * (a + b)) st (putB k a b st i q y)).1)) *
            σ.mat (appendBits mm (splitBitsEquiv (k * (a + b)) st p).2)
              (appendBits mm (splitBitsEquiv (k * (a + b)) st q).2)) *
          star (W.val (sliceB k a b st i q) y)) =
      ∑ mm : Fin qIn → Bool,
        (∑ x : Fin b → Bool, ∑ y : Fin b → Bool,
          W.val (sliceB k a b st i p) x *
            (∏ j : Fin k, (f mm j).mat
              (blk j (splitBitsEquiv (k * (a + b)) st (putB k a b st i p x)).1)
              (blk j (splitBitsEquiv (k * (a + b)) st (putB k a b st i q y)).1)) *
            star (W.val (sliceB k a b st i q) y)) *
        σ.mat (appendBits mm (splitBitsEquiv (k * (a + b)) st p).2)
          (appendBits mm (splitBitsEquiv (k * (a + b)) st q).2) := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    conv_lhs =>
      arg 2; ext x
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun mm _ => ?_
    refine Finset.sum_congr rfl fun x _ => ?_
    refine Finset.sum_congr rfl fun y _ => by ring
  change (∑ x : Fin b → Bool, ∑ y : Fin b → Bool,
        W.val (sliceB k a b st i p) x *
          (∑ mm : Fin qIn → Bool,
            (∏ j : Fin k, (f mm j).mat
              (blk j (splitBitsEquiv (k * (a + b)) st (putB k a b st i p x)).1)
              (blk j (splitBitsEquiv (k * (a + b)) st (putB k a b st i q y)).1)) *
            σ.mat (appendBits mm (splitBitsEquiv (k * (a + b)) st p).2)
              (appendBits mm (splitBitsEquiv (k * (a + b)) st q).2)) *
          star (W.val (sliceB k a b st i q) y)) = _
  rw [hrew_lhs]
  refine Finset.sum_congr rfl fun mm _ => ?_
  congr 1
  have hprod : ∀ x y : Fin b → Bool,
      (∏ j : Fin k, (f mm j).mat
        (blk j (splitBitsEquiv (k * (a + b)) st (putB k a b st i p x)).1)
        (blk j (splitBitsEquiv (k * (a + b)) st (putB k a b st i q y)).1)) =
      (f mm i).mat
        ((splitBitsEquiv a b).symm
          ((splitBitsEquiv a b (blk i (splitBitsEquiv (k * (a + b)) st p).1)).1, x))
        ((splitBitsEquiv a b).symm
          ((splitBitsEquiv a b (blk i (splitBitsEquiv (k * (a + b)) st q).1)).1, y)) *
      ∏ j ∈ Finset.univ.erase i,
        (f mm j).mat (blk j (splitBitsEquiv (k * (a + b)) st p).1)
          (blk j (splitBitsEquiv (k * (a + b)) st q).1) := fun x y => by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), hput_eq p x, hput_eq q y]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    rw [hput_ne p x j hji, hput_ne q y j hji]
  simp_rw [hprod]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have herase : ∏ j ∈ Finset.univ.erase i,
        (Function.update (f mm) i ((applyOnRightUnitary a b W).applyState (f mm i)) j).mat
          (blk j (splitBitsEquiv (k * (a + b)) st p).1)
          (blk j (splitBitsEquiv (k * (a + b)) st q).1) =
      ∏ j ∈ Finset.univ.erase i,
        (f mm j).mat (blk j (splitBitsEquiv (k * (a + b)) st p).1)
          (blk j (splitBitsEquiv (k * (a + b)) st q).1) :=
    Finset.prod_congr rfl fun j hj => by
      rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [herase, Function.update_self]
  have happly : ((applyOnRightUnitary a b W).applyState (f mm i)).mat
        (blk i (splitBitsEquiv (k * (a + b)) st p).1)
        (blk i (splitBitsEquiv (k * (a + b)) st q).1) =
      ∑ x : Fin b → Bool, ∑ y : Fin b → Bool,
        W.val (sliceB k a b st i p) x *
          (f mm i).mat
            ((splitBitsEquiv a b).symm
              ((splitBitsEquiv a b (blk i (splitBitsEquiv (k * (a + b)) st p).1)).1, x))
            ((splitBitsEquiv a b).symm
              ((splitBitsEquiv a b (blk i (splitBitsEquiv (k * (a + b)) st q).1)).1, y)) *
          star (W.val (sliceB k a b st i q) y) := by
    rw [applyOnRightUnitary_eq_ofUnitary, ← tensor_ofUnitary, ofUnitary_one,
      CPTPChannel.tensor_id_left]
    simp only [CPTPChannel.applyState_mat, CPTPChannel.comp_toLinearMap, LinearMap.comp_apply,
      CPTPChannel.reindex_toLinearMap_apply, CPTPChannel.onRight_toLinearMap_apply,
      CPTPChannel.ofUnitary_toLinearMap, Equiv.symm_symm, Matrix.mul_apply, conjTranspose_apply,
      Matrix.of_apply, hslice_eq, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [happly, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => by ring

/-- Running `k` unitary oracle rounds `(copyBStep, copyBMerge)` for `i = 0, ..., k - 1` on
`(classicalOracleStep (fun mm => tensorPowQubits k (O mm))).applyState σ` transforms every one of
the `k` copies by `applyOnRightUnitary a b (reindexUnitary h V)`. -/
theorem eval_copyB_all_rounds_classicalOracleStep {k a b u qIn st : ℕ} (h : u = b)
    (V : unitaryGroup (Fin u → Bool) ℂ)
    (O : (Fin qIn → Bool) → QubitState (a + b)) (σ : QubitState (qIn + st)) :
    UnitaryOracleAdversary.runUnitaryRounds k
        (fun i => copyBStep k a b u st h i) (fun i => copyBMerge k a b u st h i) V
        ((classicalOracleStep (stateQ := st) (fun mm => tensorPowQubits k (O mm))).applyState σ) =
      (classicalOracleStep (stateQ := st) (fun mm =>
        tensorPowQubits k
          ((applyOnRightUnitary a b (reindexUnitary h V)).applyState (O mm)))).applyState σ := by
  let Φ := applyOnRightUnitary a b (reindexUnitary h V)
  have hprefix : ∀ (r : ℕ) (hr : r ≤ k),
      UnitaryOracleAdversary.runUnitaryRounds r
          (fun j : Fin r => copyBStep k a b u st h ⟨j.val, lt_of_lt_of_le j.isLt hr⟩)
          (fun j : Fin r => copyBMerge k a b u st h ⟨j.val, lt_of_lt_of_le j.isLt hr⟩) V
          ((classicalOracleStep (stateQ := st)
            (fun mm => foldTensorStates k (fun _ => O mm))).applyState σ) =
        (classicalOracleStep (stateQ := st) (fun mm => foldTensorStates k fun j =>
          if j.val < r then Φ.applyState (O mm) else O mm)).applyState σ := by
    intro r
    induction r with
    | zero =>
      intro _
      rw [UnitaryOracleAdversary.runUnitaryRounds_zero]
      simp
    | succ r ih =>
      intro hr
      rw [UnitaryOracleAdversary.runUnitaryRounds_succ]
      have hprev := ih (Nat.le_of_succ_le hr)
      change (copyBMerge k a b u st h ⟨r, hr⟩).eval.applyState
        ((UnitaryOracleAdversary.unitaryQueryChannel (stateQ := k * (a + b) + st) V).applyState
          ((copyBStep k a b u st h ⟨r, hr⟩).eval.applyState _)) = _
      simp only [Fin.val_castSucc]
      rw [hprev, eval_copyB_round_classicalOracleStep h ⟨r, hr⟩ V]
      congr 1; congr 1; funext mm; congr 1; funext j
      by_cases hji : j = ⟨r, hr⟩
      · subst hji; simp [Φ]
      · have hne : j.val ≠ r := fun he => hji (Fin.ext he)
        rw [Function.update_of_ne hji]
        have hiff : (j.val < r) ↔ (j.val < r + 1) := by omega
        simp only [hiff]
  have hfull := hprefix k le_rfl
  have hcast : ∀ (f : Fin k → QProg (k * (a + b) + st) (u + (k * (a + b) + st)))
      (g : Fin k → QProg (u + (k * (a + b) + st)) (k * (a + b) + st)),
      (fun j : Fin k => f ⟨j.val, lt_of_lt_of_le j.isLt le_rfl⟩) = f ∧
      (fun j : Fin k => g ⟨j.val, lt_of_lt_of_le j.isLt le_rfl⟩) = g :=
    fun _ _ => ⟨rfl, rfl⟩
  simp_rw [tensorPowQubits_eq_foldTensorStates]
  rw [hfull]
  congr 1; congr 1; funext mm; congr 1; funext j
  simp [j.isLt, Φ]

/-- Single-copy unitary-oracle step/merge (`k = 1`, direct width `(a + b) + st`). -/
def singleBStep (a b u st : ℕ) (h : u = b) :
    QProg ((a + b) + st) (u + ((a + b) + st)) :=
  let e : Fin ((a + b) + st) ≃ Fin (1 * (a + b) + st) :=
    finCongr (by rw [Nat.one_mul])
  ((QProg.reindex e).comp (copyBStep 1 a b u st h 0)).comp
    ((QProg.id u).tensor (QProg.reindex e.symm))

/-- Single-copy unitary-oracle merge (`k = 1`, direct width `(a + b) + st`). -/
def singleBMerge (a b u st : ℕ) (h : u = b) :
    QProg (u + ((a + b) + st)) ((a + b) + st) :=
  let e : Fin ((a + b) + st) ≃ Fin (1 * (a + b) + st) :=
    finCongr (by rw [Nat.one_mul])
  (((QProg.id u).tensor (QProg.reindex e)).comp (copyBMerge 1 a b u st h 0)).comp
    (QProg.reindex e.symm)

/-- Cost bound on `singleBStep`. -/
theorem cost_singleBStep (a b u st : ℕ) (h : u = b) :
    (singleBStep a b u st h).cost ≤ 3 * a + 5 * b + 3 * st := by
  simp only [singleBStep, QProg.cost_comp, QProg.cost_reindex, cost_copyBStep, QProg.cost_tensor,
    QProg.cost_id]
  omega

/-- Cost bound on `singleBMerge`. -/
theorem cost_singleBMerge (a b u st : ℕ) (h : u = b) :
    (singleBMerge a b u st h).cost ≤ 3 * a + 5 * b + 3 * st := by
  simp only [singleBMerge, QProg.cost_comp, QProg.cost_reindex, cost_copyBMerge, QProg.cost_tensor,
    QProg.cost_id]
  omega

/-- Single-copy round transforms `O mm` inside `classicalOracleStep` by
`applyOnRightUnitary a b (reindexUnitary h V)`. -/
theorem eval_singleB_round_classicalOracleStep {a b u qIn st : ℕ} (h : u = b)
    (V : unitaryGroup (Fin u → Bool) ℂ)
    (O : (Fin qIn → Bool) → QubitState (a + b)) (σ : QubitState (qIn + st)) :
    (singleBMerge a b u st h).eval.applyState
      ((UnitaryOracleAdversary.unitaryQueryChannel (stateQ := (a + b) + st) V).applyState
        ((singleBStep a b u st h).eval.applyState
          ((classicalOracleStep (stateQ := st) O).applyState σ))) =
      (classicalOracleStep (stateQ := st) (fun mm =>
        (applyOnRightUnitary a b (reindexUnitary h V)).applyState (O mm))).applyState σ := by
  let e : Fin ((a + b) + st) ≃ Fin (1 * (a + b) + st) := finCongr (by rw [Nat.one_mul])
  have he_comm : ((QProg.id u).tensor (QProg.reindex e)).eval.comp
        ((UnitaryOracleAdversary.unitaryQueryChannel (stateQ := (a + b) + st) V).comp
          ((QProg.id u).tensor (QProg.reindex e.symm)).eval) =
      UnitaryOracleAdversary.unitaryQueryChannel (stateQ := 1 * (a + b) + st) V := by
    apply CPTPChannel.ext; ext M p q
    simp only [QProg.eval_tensor, QProg.eval_id, QProg.eval_reindex,
      UnitaryOracleAdversary.unitaryQueryChannel_eq, CPTPChannel.comp_toLinearMap,
      LinearMap.comp_apply, CPTPChannel.reindex_toLinearMap_apply, CPTPChannel.tensor_eq,
      CPTPChannel.onLeft_toLinearMap_apply, CPTPChannel.onRight_toLinearMap_apply,
      CPTPChannel.id_toLinearMap, LinearMap.id_apply, Equiv.symm_symm, Matrix.of_apply,
      Equiv.apply_symm_apply]
    have hbit : ∀ z : Fin (1 * (a + b) + st) → Bool,
        (bitEquiv e.symm).symm ((bitEquiv e).symm z) = z := fun z => by
      ext j; simp [bitEquiv_symm_apply]
    simp_rw [hbit]
  have h1_eq : ∀ (ρ : QubitState (a + b)),
      (QProg.reindex (finCongr (Nat.one_mul (a + b)).symm)).eval.applyState ρ =
        foldTensorStates 1 (fun _ => ρ) := fun ρ => by
    rw [← tensorPowQubits_eq_foldTensorStates 1 ρ, QProg.eval_reindex,
      CPTPChannel.reindex_applyState]
    apply DensityState.ext; ext p q
    simp only [tensorPowQubits_succ, tensorPowQubits_zero, reindexState_mat, submatrix_apply,
      joinState_mat, kroneckerMap_apply, zeroState_eq, basisState_mat_apply]
    have ha : ∀ z : Fin (1 * (a + b)) → Bool,
        (bitEquiv (finCongr (Nat.zero_mul (a + b)).symm)).symm
          (splitBitsEquiv (0 * (a + b)) (a + b)
            ((bitEquiv (finCongr (Nat.succ_mul 0 (a + b)).symm)).symm z)).1 = fun _ => false :=
      fun _ => Subsingleton.elim _ _
    have hb : ∀ z : Fin (1 * (a + b)) → Bool,
        (splitBitsEquiv (0 * (a + b)) (a + b)
          ((bitEquiv (finCongr (Nat.succ_mul 0 (a + b)).symm)).symm z)).2 =
          (bitEquiv (finCongr (Nat.one_mul (a + b)).symm)).symm z := fun z => funext fun j => by
      simp only [splitBitsEquiv_snd, bitEquiv_symm_apply]
      exact congrArg z (Fin.ext (by simp))
    rw [ha p, ha q, hb p, hb q]; simp
  have hre_onLeft : (QProg.reindex e).eval =
      ((QProg.reindex (finCongr (Nat.one_mul (a + b)).symm)).onLeft st).eval := by
    apply CPTPChannel.ext; ext M p q
    simp only [QProg.eval_onLeft, QProg.eval_reindex, CPTPChannel.comp_toLinearMap,
      LinearMap.comp_apply, CPTPChannel.reindex_toLinearMap_apply,
      CPTPChannel.onLeft_toLinearMap_apply, Equiv.symm_symm, Matrix.of_apply]
    have hsp : ∀ z : Fin (1 * (a + b) + st) → Bool,
        (splitBitsEquiv (a + b) st).symm
          ((bitEquiv (finCongr (Nat.one_mul (a + b)).symm)).symm
              (splitBitsEquiv (1 * (a + b)) st z).1,
           (splitBitsEquiv (1 * (a + b)) st z).2) = (bitEquiv e).symm z := fun z => by
      ext j
      rw [splitBitsEquiv_symm_apply, appendBits_apply, bitEquiv_symm_apply]
      by_cases hj : j.val < a + b
      · simp only [hj, ↓reduceDIte, bitEquiv_symm_apply, splitBitsEquiv_fst]
        exact congrArg z (Fin.ext (by simp [e]))
      · simp only [hj, ↓reduceDIte, splitBitsEquiv_snd]
        exact congrArg z (Fin.ext (by simp [e]; omega))
    rw [hsp p, hsp q]
  have hre_sym_onLeft : (QProg.reindex e.symm).eval =
      ((QProg.reindex (finCongr (Nat.one_mul (a + b)))).onLeft st).eval := by
    apply CPTPChannel.ext; ext M p q
    simp only [QProg.eval_onLeft, QProg.eval_reindex, CPTPChannel.comp_toLinearMap,
      LinearMap.comp_apply, CPTPChannel.reindex_toLinearMap_apply,
      CPTPChannel.onLeft_toLinearMap_apply, Equiv.symm_symm, Matrix.of_apply]
    have hsp : ∀ z : Fin ((a + b) + st) → Bool,
        (splitBitsEquiv (1 * (a + b)) st).symm
          ((bitEquiv (finCongr (Nat.one_mul (a + b)))).symm
              (splitBitsEquiv (a + b) st z).1,
           (splitBitsEquiv (a + b) st z).2) = (bitEquiv e.symm).symm z := fun z => by
      ext j
      rw [splitBitsEquiv_symm_apply, appendBits_apply, bitEquiv_symm_apply]
      by_cases hj : j.val < 1 * (a + b)
      · simp only [hj, ↓reduceDIte, bitEquiv_symm_apply, splitBitsEquiv_fst]
        exact congrArg z (Fin.ext (by simp [e]))
      · simp only [hj, ↓reduceDIte, splitBitsEquiv_snd]
        exact congrArg z (Fin.ext (by simp [e]; omega))
    rw [hsp p, hsp q]
  dsimp only [singleBStep, singleBMerge]
  simp only [QProg.eval_comp, CPTPChannel.comp_applyState]
  have hmid : ((QProg.id u).tensor (QProg.reindex e)).eval.applyState
      ((UnitaryOracleAdversary.unitaryQueryChannel (stateQ := (a + b) + st) V).applyState
        (((QProg.id u).tensor (QProg.reindex e.symm)).eval.applyState
          ((copyBStep 1 a b u st h 0).eval.applyState
            ((QProg.reindex e).eval.applyState
              ((classicalOracleStep (stateQ := st) O).applyState σ))))) =
      (UnitaryOracleAdversary.unitaryQueryChannel (stateQ := 1 * (a + b) + st) V).applyState
        ((copyBStep 1 a b u st h 0).eval.applyState
          ((QProg.reindex e).eval.applyState
            ((classicalOracleStep (stateQ := st) O).applyState σ))) := by
    rw [← CPTPChannel.comp_applyState
      (UnitaryOracleAdversary.unitaryQueryChannel (stateQ := (a + b) + st) V),
      ← CPTPChannel.comp_applyState ((QProg.id u).tensor (QProg.reindex e)).eval, he_comm]
  rw [hmid, hre_onLeft,
    ← CPTPChannel.comp_applyState
      ((QProg.reindex (finCongr (Nat.one_mul (a + b)).symm)).onLeft st).eval,
    eval_onLeft_comp_classicalOracleStep]
  simp_rw [h1_eq]
  rw [eval_copyB_round_classicalOracleStep h 0 V, hre_sym_onLeft,
    ← CPTPChannel.comp_applyState ((QProg.reindex (finCongr (Nat.one_mul (a + b)))).onLeft st).eval,
    eval_onLeft_comp_classicalOracleStep]
  congr 1; congr 1; funext mm
  have hupd : Function.update (fun _ : Fin 1 => O mm) 0
      ((applyOnRightUnitary a b (reindexUnitary h V)).applyState (O mm)) =
      fun _ => (applyOnRightUnitary a b (reindexUnitary h V)).applyState (O mm) := by
    funext j; rw [Subsingleton.elim j 0]; simp
  rw [hupd, ← h1_eq]
  apply DensityState.ext; ext x y
  simp only [QProg.eval_reindex, CPTPChannel.reindex_applyState, reindexState_mat, submatrix_apply]
  have hc : ∀ z : Fin (a + b) → Bool,
      (bitEquiv (finCongr (Nat.one_mul (a + b)).symm)).symm
        ((bitEquiv (finCongr (Nat.one_mul (a + b)))).symm z) = z := fun z => by
    ext j; simp [bitEquiv_symm_apply]
  rw [hc x, hc y]

/-! ### Concrete Programs for `O_uni`, `appendZerosToCopies`, and `chal_id` -/

/-- Append `maxMixedQubits (envW S n)` and catalytic `zeroState n` to an `S.ℓ_ct n`-qubit state. -/
noncomputable def addEnvZeroProg (S : QuantumEncScheme) (n : ℕ) :
    QProg (S.ℓ_ct n) ((S.ℓ_ct n + envW S n) + n) :=
  ((QProg.reindex (finCongr (Nat.add_zero (S.ℓ_ct n)).symm)).comp
    ((QProg.id (S.ℓ_ct n)).tensor (QProg.prepareMaxMixed (envW S n)))).comp
    (QProg.appendZero (S.ℓ_ct n + envW S n) n)

/-- Cost bound on `addEnvZeroProg`. -/
theorem cost_addEnvZeroProg (S : QuantumEncScheme) (n : ℕ) :
    (addEnvZeroProg S n).cost = S.ℓ_ct n + 3 * envW S n + n := by
  simp only [addEnvZeroProg, QProg.cost_comp, QProg.cost_reindex, QProg.cost_tensor, QProg.cost_id,
    QProg.cost_prepareMaxMixed, QProg.cost_appendZero]
  omega

/-- Action of `addEnvZeroProg` on any `S.ℓ_ct n`-qubit state `ρ`. -/
theorem eval_addEnvZeroProg (S : QuantumEncScheme) (n : ℕ) (ρ : QubitState (S.ℓ_ct n)) :
    (addEnvZeroProg S n).eval.applyState ρ =
      joinState (joinState ρ (maxMixedQubits (envW S n))) (zeroState n) := by
  have hre0 : (QProg.reindex (finCongr (Nat.add_zero (S.ℓ_ct n)).symm)).eval.applyState ρ =
      joinState ρ (zeroState 0) := by
    apply DensityState.ext; ext u v
    simp only [QProg.eval_reindex, CPTPChannel.reindex_applyState, reindexState_mat,
      submatrix_apply, joinState_mat, kroneckerMap_apply, zeroState_eq, basisState_mat_apply]
    have h1 : ∀ z : Fin (S.ℓ_ct n + 0) → Bool,
        (bitEquiv (finCongr (Nat.add_zero (S.ℓ_ct n)).symm)).symm z =
          (splitBitsEquiv (S.ℓ_ct n) 0 z).1 := fun z => funext fun i => by
      simp only [bitEquiv_symm_apply, splitBitsEquiv_fst]
      exact congrArg z (Fin.ext (by simp))
    have h2 : ∀ z : Fin (S.ℓ_ct n + 0) → Bool,
        (splitBitsEquiv (S.ℓ_ct n) 0 z).2 = fun _ => false := fun _ => Subsingleton.elim _ _
    rw [h1 u, h1 v, h2 u, h2 v]; simp
  simp only [addEnvZeroProg, QProg.eval_comp, CPTPChannel.comp_applyState, hre0,
    QProg.eval_tensor_joinState, QProg.eval_id, CPTPChannel.id_applyState,
    QProg.eval_prepareMaxMixed, QProg.eval_appendZero_applyState]

/-- Concrete program implementing `O_uni S n ek : m ↦ S.enc(ek, m) ⊗ I/2^{envW} ⊗ |0^n⟩`. -/
noncomputable def uniEncProg (S : QuantumEncScheme) (n : ℕ) (ek : Fin (S.ℓ_ek n) → Bool) :
    QProg (S.ℓ_m n) ((S.ℓ_ct n + envW S n) + n) :=
  ((S.enc n).fixParam ek).comp (addEnvZeroProg S n)

/-- Cost bound on `uniEncProg`. -/
theorem cost_uniEncProg_le (S : QuantumEncScheme) (n : ℕ) (ek : Fin (S.ℓ_ek n) → Bool) :
    (uniEncProg S n ek).cost ≤
      (S.enc n).cost + 5 * S.ℓ_ek n + 2 * S.ℓ_m n + S.ℓ_ct n + 3 * envW S n + n := by
  simp only [uniEncProg, QProg.cost_comp, QProg.cost_fixParam, QProg.fixParamCost_eq,
    cost_addEnvZeroProg]
  omega

/-- Exact action of `uniEncProg` on a computational basis message `|m⟩`. -/
theorem eval_uniEncProg_basisState (S : QuantumEncScheme) (n : ℕ)
    (ek : Fin (S.ℓ_ek n) → Bool) (m : Fin (S.ℓ_m n) → Bool) :
    (uniEncProg S n ek).eval.applyState (basisState m) =
      joinState (joinState (S.encState n ek m) (maxMixedQubits (envW S n))) (zeroState n) := by
  simp only [uniEncProg, QProg.eval_comp, CPTPChannel.comp_applyState,
    QProg.eval_fixParam_applyState, joinState_basisState, ← QuantumEncScheme.encState_eq,
    eval_addEnvZeroProg]

/-- Append a catalytic `|0^n⟩` register to each of `k` blocks of width `w`. -/
def appendZerosToCopies (k w n : ℕ) : QProg (k * w) (k * (w + n)) :=
  QProg.foldTensor k (fun _ => QProg.appendZero w n)

/-- Cost bound on `appendZerosToCopies`. -/
theorem cost_appendZerosToCopies_le (k w n : ℕ) :
    (appendZerosToCopies k w n).cost ≤ k * (k * (w + (w + n)) + n) := by
  have h := QProg.cost_foldTensor k (fun _ => QProg.appendZero w n)
  simp only [QProg.cost_appendZero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at h
  dsimp only [appendZerosToCopies]
  calc (QProg.foldTensor k fun _ => QProg.appendZero w n).cost
      ≤ k * n + k * (k * w + k * (w + n)) := h
    _ = k * (k * (w + (w + n)) + n) := by ring

/-- Action of `appendZerosToCopies k w n` on `tensorPowQubits k ρ`. -/
theorem eval_appendZerosToCopies_tensorPow (k w n : ℕ) (ρ : QubitState w) :
    (appendZerosToCopies k w n).eval.applyState (tensorPowQubits k ρ) =
      tensorPowQubits k (joinState ρ (zeroState n)) := by
  rw [appendZerosToCopies, eval_foldTensor_eq, foldTensorChannel_tensorPowQubits,
    QProg.eval_appendZero_applyState]

/-- Classical fan-out `|x⟩ ↦ |x⟩^{⊗ k}` on `m` qubits. -/
noncomputable def fanOutBits (m : ℕ) : (k : ℕ) → QProg m (k * m)
  | 0 => (QProg.discard m).comp (QProg.reindex (finCongr (Nat.zero_mul m).symm))
  | k + 1 =>
      ((QProg.copyBits m).comp ((fanOutBits m k).tensor (QProg.id m))).comp
        (QProg.reindex (finCongr (Nat.succ_mul k m).symm))

/-- Cost bound on `fanOutBits`. -/
theorem cost_fanOutBits_le (m k : ℕ) :
    (fanOutBits m k).cost ≤ (k + 1) * (k + 1) * (6 * m + 4) := by
  induction k with
  | zero =>
    simp only [fanOutBits, QProg.cost_comp, QProg.cost_discard, QProg.cost_reindex]
    nlinarith
  | succ k ih =>
    simp only [fanOutBits, QProg.cost_comp, QProg.cost_copyBits, QProg.cost_tensor, QProg.cost_id,
      QProg.cost_reindex]
    nlinarith

/-- Exact action of `fanOutBits m k` on `basisState x`: produces
`tensorPowQubits k (basisState x)`. -/
theorem eval_fanOutBits_basisState (m k : ℕ) (x : Fin m → Bool) :
    (fanOutBits m k).eval.applyState (basisState x) = tensorPowQubits k (basisState x) := by
  induction k with
  | zero =>
    simp only [fanOutBits, QProg.eval_comp, CPTPChannel.comp_applyState,
      QProg.eval_discard_applyState, QProg.eval_reindex, CPTPChannel.reindex_applyState,
      tensorPowQubits_zero]
  | succ k ih =>
    simp only [fanOutBits, QProg.eval_comp, CPTPChannel.comp_applyState,
      QProg.eval_copyBits_basisState, ← joinState_basisState, QProg.eval_tensor_joinState, ih,
      QProg.eval_id, CPTPChannel.id_applyState, QProg.eval_reindex, CPTPChannel.reindex_applyState,
      tensorPowQubits_succ]

/-- Apply `scrambleOnBProg` sequentially to all `r` copies of `(a + b)` qubits sharing a single
PRU key register `K` of width `n`. -/
noncomputable def scrambleAllBlocksProg (a b n : ℕ) (U : PseudorandomUnitary) (hU : U.ℓ n = b) :
    (r : ℕ) → QProg (r * (a + b) + n) (r * (a + b) + n)
  | 0 => QProg.id (0 * (a + b) + n)
  | r + 1 =>
      let w := a + b
      let toLast : QProg ((r + 1) * w + n) (r * w + (w + n)) :=
        ((QProg.reindex (finCongr (Nat.succ_mul r w))).onLeft n).comp (QProg.assocLR (r * w) w n)
      let scrLast : QProg (r * w + (w + n)) (r * w + (w + n)) :=
        (QProg.id (r * w)).tensor (scrambleOnBProg a b n U hU)
      let moveK : QProg (r * w + (w + n)) ((r * w + n) + w) :=
        ((QProg.id (r * w)).tensor (QProg.swap w n)).comp (QProg.assocRL (r * w) n w)
      let scrHead : QProg ((r * w + n) + w) ((r * w + n) + w) :=
        (scrambleAllBlocksProg a b n U hU r).tensor (QProg.id w)
      let putBack : QProg ((r * w + n) + w) ((r + 1) * w + n) :=
        ((QProg.assocLR (r * w) n w).comp ((QProg.id (r * w)).tensor (QProg.swap n w))).comp
          ((QProg.assocRL (r * w) w n).comp
            ((QProg.reindex (finCongr (Nat.succ_mul r w).symm)).onLeft n))
      (((toLast.comp scrLast).comp moveK).comp scrHead).comp putBack

/-- Cost bound on `scrambleAllBlocksProg`. -/
theorem cost_scrambleAllBlocksProg_le (a b n : ℕ) (U : PseudorandomUnitary) (hU : U.ℓ n = b)
    (r : ℕ) :
    (scrambleAllBlocksProg a b n U hU r).cost ≤
      r * ((U.applyProg n).cost + 8 * (r + 1) * (a + b) + 12 * n) := by
  induction r with
  | zero => simp [scrambleAllBlocksProg]
  | succ r ih =>
    have hsc := cost_scrambleOnBProg_le a b n U hU
    dsimp only [scrambleAllBlocksProg]
    simp only [QProg.cost_comp, QProg.cost_onLeft, QProg.cost_reindex, QProg.cost_assocLR,
      QProg.cost_assocRL, QProg.cost_tensor, QProg.cost_id, QProg.cost_swap]
    nlinarith

/-- Action of `scrambleAllBlocksProg` on `tensorPowQubits r ρ ⊗ |k⟩⟨k|`: scrambles every copy by
the SAME PRU unitary `I_a ⊗ U_k` while preserving `|k⟩⟨k|`. -/
theorem eval_scrambleAllBlocksProg_tensorPow (a b n : ℕ) (U : PseudorandomUnitary)
    (hU : U.ℓ n = b) (r : ℕ) (ρ : QubitState (a + b)) (k : Fin n → Bool) :
    (scrambleAllBlocksProg a b n U hU r).eval.applyState
        (joinState (tensorPowQubits r ρ) (basisState k)) =
      joinState
        (tensorPowQubits r
          ((applyOnRightUnitary a b (reindexUnitary hU (U.unitary n k))).applyState ρ))
        (basisState k) := by
  let w := a + b
  let Φk := applyOnRightUnitary a b (reindexUnitary hU (U.unitary n k))
  induction r with
  | zero =>
    rw [scrambleAllBlocksProg, QProg.eval_id, CPTPChannel.id_applyState, tensorPowQubits_zero,
      tensorPowQubits_zero]
  | succ r ih =>
    have hcancel : ∀ σ : QubitState (r * w + w),
        (QProg.reindex (finCongr (Nat.succ_mul r w))).eval.applyState
          (reindexState (bitEquiv (finCongr (Nat.succ_mul r w).symm)) σ) = σ := fun σ => by
      apply DensityState.ext; ext u v
      simp only [QProg.eval_reindex, CPTPChannel.reindex_applyState, reindexState_mat,
        submatrix_apply]
      have hc : ∀ z : Fin (r * w + w) → Bool,
          (bitEquiv (finCongr (Nat.succ_mul r w).symm)).symm
            ((bitEquiv (finCongr (Nat.succ_mul r w))).symm z) = z := fun z => by
        ext j; simp [bitEquiv_symm_apply]
      rw [hc u, hc v]
    dsimp only [scrambleAllBlocksProg]
    simp only [QProg.eval_comp, CPTPChannel.comp_applyState]
    rw [tensorPowQubits_succ, QProg.eval_onLeft_joinState, hcancel, QProg.eval_assocLR_joinState,
      QProg.eval_tensor_joinState, QProg.eval_id, CPTPChannel.id_applyState,
      eval_scrambleOnBProg_joinState_basisState, QProg.eval_tensor_joinState, QProg.eval_id,
      CPTPChannel.id_applyState, QProg.eval_swap_joinState, QProg.eval_assocRL_joinState,
      QProg.eval_tensor_joinState, ih, QProg.eval_id, CPTPChannel.id_applyState,
      QProg.eval_assocLR_joinState, QProg.eval_tensor_joinState, QProg.eval_id,
      CPTPChannel.id_applyState, QProg.eval_swap_joinState, QProg.eval_assocRL_joinState,
      QProg.eval_onLeft_joinState, QProg.eval_reindex, CPTPChannel.reindex_applyState,
      ← tensorPowQubits_succ]

/-- Concrete program preparing `purePhi S n ek m` from `|m⟩`. -/
noncomputable def prepPhiFixedProg (S : QuantumEncScheme) (n : ℕ) (ek : Fin (S.ℓ_ek n) → Bool) :
    QProg (S.ℓ_m n) (S.ℓ_ct n + envW S n) :=
  ((QProg.appendZero (S.ℓ_ek n + S.ℓ_m n) (encPurif S n).anc).comp (encPurif S n).prog).fixParam ek

/-- Cost bound on `prepPhiFixedProg`. -/
theorem cost_prepPhiFixedProg_le (S : QuantumEncScheme) (n : ℕ) (ek : Fin (S.ℓ_ek n) → Bool) :
    (prepPhiFixedProg S n ek).cost ≤
      (encPurif S n).anc + (encPurif S n).prog.cost + 5 * S.ℓ_ek n + 2 * S.ℓ_m n := by
  simp only [prepPhiFixedProg, QProg.cost_fixParam, QProg.fixParamCost_eq, QProg.cost_comp,
    QProg.cost_appendZero]
  omega

/-- Action of `prepPhiFixedProg` on `basisState m`: produces `purePhi S n ek m`. -/
theorem eval_prepPhiFixedProg_basisState (S : QuantumEncScheme) (n : ℕ)
    (ek : Fin (S.ℓ_ek n) → Bool) (m : Fin (S.ℓ_m n) → Bool) :
    (prepPhiFixedProg S n ek).eval.applyState (basisState m) = purePhi S n ek m := by
  simp only [prepPhiFixedProg, QProg.eval_fixParam_applyState, ← joinState_basisState,
    QProg.eval_comp, CPTPChannel.comp_applyState, QProg.eval_appendZero_applyState, purePhi_eq]

/-- Concrete program implementing the `t`-copy identical-copy challenge `chal_id` on input
`(m_0, m_1)`: selects `m_b`, prepares `t` copies of `purePhi S n ek m_b`, samples a shared PRU
key `k ← {0,1}^n`, applies `I_A ⊗ U_k` to all `t` copies, traces out `k`, and appends `|0^n⟩`
to each copy. -/
noncomputable def idChalProg (S : QuantumEncScheme) (U : PseudorandomUnitary)
    (hU : ∀ n, U.ℓ n = envW S n) (t : ℕ → ℕ) (n : ℕ)
    (ek : Fin (S.ℓ_ek n) → Bool) (b : Bool) :
    QProg (S.ℓ_m n + S.ℓ_m n) (t n * ((S.ℓ_ct n + envW S n) + n)) :=
  let w := S.ℓ_ct n + envW S n
  let sel : QProg (S.ℓ_m n + S.ℓ_m n) (S.ℓ_m n) :=
    if b then (QProg.swap (S.ℓ_m n) (S.ℓ_m n)).comp (QProg.traceRight (S.ℓ_m n) (S.ℓ_m n))
    else QProg.traceRight (S.ℓ_m n) (S.ℓ_m n)
  let mkCopies : QProg (S.ℓ_m n) (t n * w) :=
    (fanOutBits (S.ℓ_m n) (t n)).comp (QProg.foldTensor (t n) (fun _ => prepPhiFixedProg S n ek))
  let addK : QProg (t n * w) (t n * w + n) :=
    (QProg.reindex (finCongr (Nat.add_zero (t n * w)).symm)).comp
      ((QProg.id (t n * w)).tensor (QProg.prepareMaxMixed n))
  ((((sel.comp mkCopies).comp addK).comp
      (scrambleAllBlocksProg (S.ℓ_ct n) (envW S n) n U (hU n) (t n))).comp
    (QProg.traceRight (t n * w) n)).comp
    (appendZerosToCopies (t n) w n)

/-- Uniform polynomial cost bound on `idChalProg`, independent of `(ek, b)`. -/
theorem cost_idChalProg_le (S : QuantumEncScheme) (U : PseudorandomUnitary)
    (hU : ∀ n, U.ℓ n = envW S n) (t : ℕ → ℕ) (n : ℕ)
    (ek : Fin (S.ℓ_ek n) → Bool) (b : Bool) :
    (idChalProg S U hU t n ek b).cost ≤
      3 * S.ℓ_m n + (t n + 1) * (t n + 1) * (6 * S.ℓ_m n + 4) +
      t n * ((encPurif S n).anc + (encPurif S n).prog.cost + 5 * S.ℓ_ek n + 2 * S.ℓ_m n) +
      t n * (t n * S.ℓ_m n + t n * (S.ℓ_ct n + envW S n)) +
      t n * (S.ℓ_ct n + envW S n) + 4 * n +
      t n * ((U.applyProg n).cost + 8 * (t n + 1) * (S.ℓ_ct n + envW S n) + 12 * n) +
      t n * (t n * ((S.ℓ_ct n + envW S n) + ((S.ℓ_ct n + envW S n) + n)) + n) := by
  have hfan := cost_fanOutBits_le (S.ℓ_m n) (t n)
  have hfold := QProg.cost_foldTensor (t n) (fun _ => prepPhiFixedProg S n ek)
  have hpf := cost_prepPhiFixedProg_le S n ek
  have hsum : (∑ _ : Fin (t n), (prepPhiFixedProg S n ek).cost) ≤
      t n * ((encPurif S n).anc + (encPurif S n).prog.cost + 5 * S.ℓ_ek n + 2 * S.ℓ_m n) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    exact Nat.mul_le_mul_left (t n) hpf
  have hscr := cost_scrambleAllBlocksProg_le (S.ℓ_ct n) (envW S n) n U (hU n) (t n)
  have happ := cost_appendZerosToCopies_le (t n) (S.ℓ_ct n + envW S n) n
  have hsel : (if b then (QProg.swap (S.ℓ_m n) (S.ℓ_m n)).comp
        (QProg.traceRight (S.ℓ_m n) (S.ℓ_m n))
      else QProg.traceRight (S.ℓ_m n) (S.ℓ_m n)).cost ≤ 3 * S.ℓ_m n := by
    cases b <;> simp <;> omega
  dsimp only [idChalProg]
  simp only [QProg.cost_comp, QProg.cost_reindex, QProg.cost_tensor, QProg.cost_id,
    QProg.cost_prepareMaxMixed, QProg.cost_traceRight]
  omega

/-- Exact action of `idChalProg` on a computational basis message pair `|(m_0, m_1)⟩`: produces
the uniform-over-`k` `t`-copy identical-copy challenge state. -/
theorem eval_idChalProg_basisState (S : QuantumEncScheme) (U : PseudorandomUnitary)
    (hU : ∀ n, U.ℓ n = envW S n) (t : ℕ → ℕ) (n : ℕ)
    (ek : Fin (S.ℓ_ek n) → Bool) (b : Bool) (mm : Fin (S.ℓ_m n + S.ℓ_m n) → Bool) :
    (idChalProg S U hU t n ek b).eval.applyState (basisState mm) =
      uniformMixState fun k : Fin n → Bool =>
        tensorPowQubits (t n)
          (joinState
            ((applyOnRightUnitary (S.ℓ_ct n) (envW S n)
                (reindexUnitary (hU n) (U.unitary n k))).applyState
              (purePhi S n ek (if b then (splitBitsEquiv (S.ℓ_m n) (S.ℓ_m n) mm).2
                else (splitBitsEquiv (S.ℓ_m n) (S.ℓ_m n) mm).1)))
            (zeroState n)) := by
  let w := S.ℓ_ct n + envW S n
  let m0 := (splitBitsEquiv (S.ℓ_m n) (S.ℓ_m n) mm).1
  let m1 := (splitBitsEquiv (S.ℓ_m n) (S.ℓ_m n) mm).2
  have hmm : basisState mm = joinState (basisState m0) (basisState m1) := by
    rw [joinState_basisState]
    congr 1
    rw [← splitBitsEquiv_symm_apply]
    exact (Equiv.symm_apply_apply (splitBitsEquiv (S.ℓ_m n) (S.ℓ_m n)) mm).symm
  have hsel : (if b then (QProg.swap (S.ℓ_m n) (S.ℓ_m n)).comp
        (QProg.traceRight (S.ℓ_m n) (S.ℓ_m n))
      else QProg.traceRight (S.ℓ_m n) (S.ℓ_m n)).eval.applyState (basisState mm) =
      basisState (if b then m1 else m0) := by
    rw [hmm]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [QProg.eval_traceRight_joinState]
    · simp only [↓reduceIte]
      rw [QProg.eval_comp, CPTPChannel.comp_applyState, QProg.eval_swap_joinState,
        QProg.eval_traceRight_joinState]
  have hre0 : ∀ σ : QubitState (t n * w),
      (QProg.reindex (finCongr (Nat.add_zero (t n * w)).symm)).eval.applyState σ =
        joinState σ (zeroState 0) := fun σ => by
    apply DensityState.ext; ext u v
    simp only [QProg.eval_reindex, CPTPChannel.reindex_applyState, reindexState_mat,
      submatrix_apply, joinState_mat, kroneckerMap_apply, zeroState_eq, basisState_mat_apply]
    have h1 : ∀ z : Fin (t n * w + 0) → Bool,
        (bitEquiv (finCongr (Nat.add_zero (t n * w)).symm)).symm z =
          (splitBitsEquiv (t n * w) 0 z).1 := fun z => funext fun i => by
      simp only [bitEquiv_symm_apply, splitBitsEquiv_fst]
      exact congrArg z (Fin.ext (by simp))
    have h2 : ∀ z : Fin (t n * w + 0) → Bool,
        (splitBitsEquiv (t n * w) 0 z).2 = fun _ => false := fun _ => Subsingleton.elim _ _
    rw [h1 u, h1 v, h2 u, h2 v]; simp
  have hmax : maxMixedQubits n = uniformMixState (fun k : Fin n → Bool => basisState k) := by
    apply DensityState.ext; ext u v
    rw [maxMixedQubits_mat, uniformMixState_mat]
    simp only [Matrix.smul_apply, Matrix.one_apply, Matrix.sum_apply, basisState_mat_apply,
      smul_eq_mul, Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    rw [Finset.sum_eq_single u]
    · by_cases huv : u = v
      · subst huv; simp
      · simp [huv, Ne.symm huv]
    · intro k _ hku; simp [Ne.symm hku]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hjoin_mix : ∀ (σ : QubitState (t n * w)) (f : (Fin n → Bool) → QubitState n),
      joinState σ (uniformMixState f) = uniformMixState fun k => joinState σ (f k) := by
    intro σ f; apply DensityState.ext; ext u v
    simp only [joinState_mat, submatrix_apply, kroneckerMap_apply, uniformMixState_mat,
      Matrix.smul_apply, Matrix.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => mul_smul_comm _ _ _
  dsimp only [idChalProg]
  simp only [QProg.eval_comp, CPTPChannel.comp_applyState]
  rw [hsel, eval_fanOutBits_basisState, eval_foldTensor_eq, foldTensorChannel_tensorPowQubits,
    eval_prepPhiFixedProg_basisState, hre0, QProg.eval_tensor_joinState, QProg.eval_id,
    CPTPChannel.id_applyState, QProg.eval_prepareMaxMixed, hmax, hjoin_mix,
    CPTPChannel.applyState_uniformMixState, CPTPChannel.applyState_uniformMixState,
    CPTPChannel.applyState_uniformMixState]
  congr 1; funext k
  rw [eval_scrambleAllBlocksProg_tensorPow, QProg.eval_traceRight_joinState,
    eval_appendZerosToCopies_tensorPow]

end

end Papers.arxiv_2605_27647
