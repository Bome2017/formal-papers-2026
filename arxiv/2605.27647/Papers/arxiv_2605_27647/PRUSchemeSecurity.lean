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

public import Papers.arxiv_2605_27647.PRUScheme
import CslibFrontier.Crypto.Negligible.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Unconditional Pseudorandomness of `pruEncScheme`

Combines `PseudorandomUnitary.IsSecure` with the information-theoretic Haar bound
`haar_oneTimePad_indist` to prove unconditionally (under standard Lean axioms) that pseudorandom
unitaries imply normal-form, pseudorandom, reusable IND-CPA symmetric encryption (`C:AnaQiaYue22`,
invoked in `main.tex` L307 & L742).

## Main results

* `pruEncScheme_isPseudorandom`.
* `normalForm_pseudorandom_ske_of_pru`.
-/

namespace Papers.arxiv_2605_27647

open scoped Matrix ComplexOrder BigOperators NNReal ENNReal
open Matrix Cslib Cslib.Quantum Cslib.Crypto Cslib.Probability

public section

/-! ### Unconditional Pseudorandomness of `pruEncScheme` -/

/-- Exact unitary-query step wrapping `V ∈ U(2^{U.ℓ n})` to simulate the encryption oracle
`m ↦ V (|m⟩⟨m| ⊗ I/2^n) V†`. -/
private noncomputable def pruOraclePrepProg (m n u : ℕ) (h : u = m + n) : QProg m u :=
  ((QProg.dephase m).comp
    ((QProg.reindex (finCongr (Nat.add_zero m).symm)).comp
      ((QProg.id m).tensor (QProg.prepareMaxMixed n)))).comp
    (QProg.reindex (finCongr h.symm))

private theorem cost_pruOraclePrepProg (m n u : ℕ) (h : u = m + n) :
    (pruOraclePrepProg m n u h).cost ≤ 3 * m + 5 * n + 4 := by
  simp only [pruOraclePrepProg, QProg.cost_comp, QProg.cost_dephase, QProg.cost_reindex,
    QProg.cost_tensor, QProg.cost_id]
  have := QProg.cost_prepareMaxMixed n
  omega

private theorem pruUnitaryStep_eq_classicalOracleStep {m n u st : ℕ} (h : u = m + n)
    (V : unitaryGroup (Fin u → Bool) ℂ) (ρ : QubitState (m + st)) :
    ((QProg.reindex (finCongr h)).onLeft st).eval.applyState
      ((UnitaryOracleAdversary.unitaryQueryChannel (stateQ := st) V).applyState
        (((pruOraclePrepProg m n u h).onLeft st).eval.applyState ρ)) =
      (classicalOracleStep (stateQ := st) (fun x : Fin m → Bool =>
        (CPTPChannel.ofUnitary (reindexUnitary h V)).applyState
          (joinState (basisState x) (maxMixedQubits n)))).applyState ρ := by
  have hprep_basis : ∀ x : Fin m → Bool,
      ((QProg.reindex (finCongr (Nat.add_zero m).symm)).comp
        ((QProg.id m).tensor (QProg.prepareMaxMixed n))).eval.applyState (basisState x) =
      joinState (basisState x) (maxMixedQubits n) := by
    intro x
    have h0 : (QProg.reindex (finCongr (Nat.add_zero m).symm)).eval.applyState (basisState x) =
        joinState (basisState x) (zeroState 0) := by
      rw [QProg.eval_reindex_basisState, zeroState_eq, joinState_basisState]
      congr 1; ext i; rw [bitEquiv_apply, appendBits_apply]
      have hi : i.val < m := by have := i.isLt; omega
      simp only [hi, ↓reduceDIte]; rfl
    simp only [QProg.eval_comp, CPTPChannel.comp_applyState, h0, QProg.eval_tensor_joinState,
      QProg.eval_id, CPTPChannel.id_applyState, QProg.eval_prepareMaxMixed]
  have honLeft_comm : ((QProg.reindex (finCongr h)).onLeft st).eval.comp
        ((UnitaryOracleAdversary.unitaryQueryChannel (stateQ := st) V).comp
          ((QProg.reindex (finCongr h.symm)).onLeft st).eval) =
      (CPTPChannel.reindex (splitBitsEquiv (m + n) st).symm).comp
        (((CPTPChannel.ofUnitary (reindexUnitary h V)).onLeft (Fin st → Bool)).comp
          (CPTPChannel.reindex (splitBitsEquiv (m + n) st))) := by
    subst h
    have hV : reindexUnitary rfl V = V := reindexUnitary_refl V
    have honLeft_id : ((QProg.reindex (finCongr (rfl : m + n = m + n))).onLeft st).eval =
        CPTPChannel.id := by
      apply CPTPChannel.ext; ext M a b
      simp only [QProg.eval_onLeft, CPTPChannel.comp_toLinearMap, LinearMap.comp_apply,
        CPTPChannel.reindex_toLinearMap_apply, CPTPChannel.onLeft_toLinearMap_apply,
        CPTPChannel.id_toLinearMap, LinearMap.id_apply, QProg.eval_reindex, Equiv.symm_symm,
        bitEquiv_finCongr_refl, Equiv.refl_symm, Equiv.refl_apply, Matrix.of_apply,
        Prod.mk.eta, Equiv.symm_apply_apply]
    rw [honLeft_id, hV, CPTPChannel.id_comp, CPTPChannel.comp_id,
      UnitaryOracleAdversary.unitaryQueryChannel_eq]
  -- Reduce LHS using `QProg.eval_dephase_comp_onLeft_eq_classicalOracleStep`!
  have hstep1 : (((QProg.dephase m).comp
        ((QProg.reindex (finCongr (Nat.add_zero m).symm)).comp
          ((QProg.id m).tensor (QProg.prepareMaxMixed n)))).onLeft st).eval.applyState ρ =
      (classicalOracleStep (stateQ := st) (fun x : Fin m → Bool =>
        joinState (basisState x) (maxMixedQubits n))).applyState ρ := by
    rw [QProg.eval_dephase_comp_onLeft_eq_classicalOracleStep (stateQ := st) _ _ hprep_basis]
  have hsplit_prep : ((pruOraclePrepProg m n u h).onLeft st).eval.applyState ρ =
      ((QProg.reindex (finCongr h.symm)).onLeft st).eval.applyState
        ((((QProg.dephase m).comp
          ((QProg.reindex (finCongr (Nat.add_zero m).symm)).comp
            ((QProg.id m).tensor (QProg.prepareMaxMixed n)))).onLeft st).eval.applyState ρ) := by
    have hch : ((pruOraclePrepProg m n u h).onLeft st).eval =
        ((QProg.reindex (finCongr h.symm)).onLeft st).eval.comp
          (((QProg.dephase m).comp
            ((QProg.reindex (finCongr (Nat.add_zero m).symm)).comp
              ((QProg.id m).tensor (QProg.prepareMaxMixed n)))).onLeft st).eval := by
      apply CPTPChannel.ext; ext M a b
      simp only [pruOraclePrepProg, QProg.eval_onLeft, QProg.eval_comp,
        CPTPChannel.comp_toLinearMap, LinearMap.comp_apply,
        CPTPChannel.reindex_toLinearMap_apply, CPTPChannel.onLeft_toLinearMap_apply,
        Equiv.symm_symm, Equiv.apply_symm_apply]
      rfl
    rw [hch, CPTPChannel.comp_applyState]
  rw [hsplit_prep, hstep1, ← CPTPChannel.comp_applyState, ← CPTPChannel.comp_applyState,
    CPTPChannel.comp_assoc, honLeft_comm]
  apply DensityState.ext; ext a b
  simp only [CPTPChannel.applyState_mat, CPTPChannel.comp_toLinearMap, LinearMap.comp_apply,
    CPTPChannel.reindex_toLinearMap_apply, CPTPChannel.onLeft_toLinearMap_apply,
    classicalOracleStep_toLinearMap_apply, Equiv.symm_symm, splitBitsEquiv_symm_apply]
  have hmat : (Matrix.of fun i i' =>
      ∑ m' : Fin m → Bool,
        (joinState (basisState m') (maxMixedQubits n)).mat
          (splitBitsEquiv (m + n) st (appendBits i (splitBitsEquiv (m + n) st a).2)).1
          (splitBitsEquiv (m + n) st (appendBits i' (splitBitsEquiv (m + n) st b).2)).1 *
        ρ.mat
          (appendBits m'
            (splitBitsEquiv (m + n) st (appendBits i (splitBitsEquiv (m + n) st a).2)).2)
          (appendBits m'
            (splitBitsEquiv (m + n) st (appendBits i' (splitBitsEquiv (m + n) st b).2)).2)) =
      ∑ m' : Fin m → Bool,
        ρ.mat (appendBits m' (splitBitsEquiv (m + n) st a).2)
          (appendBits m' (splitBitsEquiv (m + n) st b).2) •
          (joinState (basisState m') (maxMixedQubits n)).mat := by
    ext i i'
    simp only [Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      splitBitsEquiv_appendBits]
    refine Finset.sum_congr rfl fun m' _ => mul_comm _ _
  rw [hmat, map_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun m' _ => ?_
  rw [map_smul, Matrix.smul_apply, smul_eq_mul, mul_comm, ← CPTPChannel.applyState_mat]

private theorem runUnitaryRounds_add {uQ W : ℕ} (a b : ℕ)
    (st₁ : Fin a → QProg W (uQ + W)) (st₂ : Fin b → QProg W (uQ + W))
    (mg₁ : Fin a → QProg (uQ + W) W) (mg₂ : Fin b → QProg (uQ + W) W)
    (V : unitaryGroup (Fin uQ → Bool) ℂ) (ρ : QubitState W) :
    UnitaryOracleAdversary.runUnitaryRounds (a + b) (Fin.addCases st₁ st₂)
        (Fin.addCases mg₁ mg₂) V ρ =
      UnitaryOracleAdversary.runUnitaryRounds b st₂ mg₂ V
        (UnitaryOracleAdversary.runUnitaryRounds a st₁ mg₁ V ρ) := by
  induction b with
  | zero =>
    change UnitaryOracleAdversary.runUnitaryRounds a _ _ V ρ = _
    have hst : (Fin.addCases (m := a) (n := 0) (motive := fun _ => QProg W (uQ + W)) st₁ st₂) =
        st₁ := by
      funext i
      have hi : i = Fin.castAdd 0 i := Fin.ext rfl
      conv_lhs => rw [hi]
      exact Fin.addCases_left i
    have hmg : (Fin.addCases (m := a) (n := 0) (motive := fun _ => QProg (uQ + W) W) mg₁ mg₂) =
        mg₁ := by
      funext i
      have hi : i = Fin.castAdd 0 i := Fin.ext rfl
      conv_lhs => rw [hi]
      exact Fin.addCases_left i
    rw [hst, hmg, UnitaryOracleAdversary.runUnitaryRounds_zero]
  | succ b ih =>
    change UnitaryOracleAdversary.runUnitaryRounds ((a + b) + 1) _ _ V ρ =
      UnitaryOracleAdversary.runUnitaryRounds (b + 1) st₂ mg₂ V _
    rw [UnitaryOracleAdversary.runUnitaryRounds_succ, UnitaryOracleAdversary.runUnitaryRounds_succ]
    have hlast : (Fin.last (a + b) : Fin (a + (b + 1))) = Fin.natAdd a (Fin.last b) :=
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
    have hst_cs : (fun i : Fin (a + b) =>
          Fin.addCases (m := a) (n := b + 1) st₁ st₂ i.castSucc) =
        Fin.addCases st₁ (fun j => st₂ j.castSucc) := funext fun i => hcs st₁ st₂ i
    have hmg_cs : (fun i : Fin (a + b) =>
          Fin.addCases (m := a) (n := b + 1) mg₁ mg₂ i.castSucc) =
        Fin.addCases mg₁ (fun j => mg₂ j.castSucc) := funext fun i => hcs mg₁ mg₂ i
    rw [hlast, Fin.addCases_right, Fin.addCases_right, hst_cs, hmg_cs,
      ih (fun j => st₂ j.castSucc) (fun j => mg₂ j.castSucc)]

private theorem runUnitaryRounds_sim {m n u W : ℕ} (h : u = m + n) (k : ℕ)
    (stP : Fin k → QProg W (m + W)) (mgP : Fin k → QProg ((m + n) + W) W)
    (V : unitaryGroup (Fin u → Bool) ℂ) (ρ : QubitState W) :
    UnitaryOracleAdversary.runUnitaryRounds k
        (fun i => (stP i).comp ((pruOraclePrepProg m n u h).onLeft W))
        (fun i => ((QProg.reindex (finCongr h)).onLeft W).comp (mgP i)) V ρ =
      TwoPhaseOracleAdversary.runRounds k stP mgP
        (fun _ x => (CPTPChannel.ofUnitary (reindexUnitary h V)).applyState
          (joinState (basisState x) (maxMixedQubits n))) ρ := by
  induction k with
  | zero =>
    rw [UnitaryOracleAdversary.runUnitaryRounds_zero, TwoPhaseOracleAdversary.runRounds_zero]
  | succ k ih =>
    rw [UnitaryOracleAdversary.runUnitaryRounds_succ, TwoPhaseOracleAdversary.runRounds_succ]
    simp only [QProg.eval_comp, CPTPChannel.comp_applyState]
    rw [ih (fun i => stP i.castSucc) (fun i => mgP i.castSucc),
      pruUnitaryStep_eq_classicalOracleStep h V]

/-- **Unconditional pseudorandomness of `pruEncScheme` (`C:AnaQiaYue22`)**: if `U` is a secure
pseudorandom unitary on `ℓ_m(λ) + λ` qubits, then `pruEncScheme ℓ_m hℓm U hℓ` is pseudorandom. -/
theorem pruEncScheme_isPseudorandom (ℓ_m : ℕ → ℕ) (hℓm : PolynomiallyBounded ℓ_m)
    (U : PseudorandomUnitary) (hℓ : ∀ n, U.ℓ n = ℓ_m n + n) (hU : U.IsSecure) :
    (pruEncScheme ℓ_m hℓm U hℓ).IsPseudorandom := by
  refine ⟨pruEncScheme_isCorrect ℓ_m hℓm U hℓ, fun C => ?_⟩
  change TwoPhaseOracleAdversary ℓ_m (fun n => ℓ_m n + n) ℓ_m (fun n => ℓ_m n + n) (fun _ => 1) at C
  let randChalProg (n : ℕ) : QProg (C.stateQ n) (C.stateQ n) :=
    ((C.preFinish n).comp
      (((QProg.discard (ℓ_m n)).comp
        (QProg.prepareMaxMixed (ℓ_m n + n))).onLeft (C.stateQ n))).comp
      (C.postInit n)
  have hrandChal_eval : ∀ (n : ℕ) (ρ : QubitState (C.stateQ n)),
      (randChalProg n).eval.applyState ρ =
        (C.postInit n).eval.applyState
          ((classicalOracleStep (stateQ := C.stateQ n)
            (fun _ => maxMixedQubits (ℓ_m n + n))).applyState
            ((C.preFinish n).eval.applyState ρ)) := by
    intro n ρ
    have hch : (((QProg.discard (ℓ_m n)).comp (QProg.prepareMaxMixed (ℓ_m n + n))).onLeft
          (C.stateQ n)).eval =
        classicalOracleStep (stateQ := C.stateQ n) (fun _ => maxMixedQubits (ℓ_m n + n)) := by
      have hdeph : (((QProg.dephase (ℓ_m n)).comp
            ((QProg.discard (ℓ_m n)).comp (QProg.prepareMaxMixed (ℓ_m n + n)))).onLeft
            (C.stateQ n)).eval =
          classicalOracleStep (stateQ := C.stateQ n) (fun _ => maxMixedQubits (ℓ_m n + n)) :=
        QProg.eval_dephase_comp_onLeft_eq_classicalOracleStep _ _ fun x => by
          rw [QProg.eval_comp, CPTPChannel.comp_applyState, QProg.eval_discard_applyState,
            QProg.eval_prepareMaxMixed]
      rw [← hdeph]
      have hd : (QProg.discard (ℓ_m n)).eval.comp (QProg.dephase (ℓ_m n)).eval =
          (QProg.discard (ℓ_m n)).eval := by
        apply CPTPChannel.ext; ext K u v
        have hu : u = (fun _ : Fin 0 => false) := Subsingleton.elim _ _
        have hv : v = (fun _ : Fin 0 => false) := Subsingleton.elim _ _
        subst hu; subst hv
        have h0_tr : ∀ A : Matrix (Fin 0 → Bool) (Fin 0 → Bool) ℂ,
            A (fun _ => false) (fun _ => false) = A.trace := fun A => by
          simp only [Matrix.trace, Matrix.diag_apply]
          exact (Finset.sum_eq_single (a := (fun _ : Fin 0 => false)) (f := fun x => A x x)
            (fun z _ hz => absurd (Subsingleton.elim z _) hz)
            (fun hm => absurd (Finset.mem_univ _) hm)).symm
        have htr : ∀ Φ : CPTPChannel (Fin (ℓ_m n) → Bool) (Fin 0 → Bool),
            (Φ.toLinearMap K).trace = K.trace := fun Φ => by
          rcases Φ.hasKraus with ⟨k, L, hsum, hL⟩
          rw [hL, Matrix.trace_sum]
          have ht : ∀ a : Fin k, (L a * K * (L a)ᴴ).trace = ((L a)ᴴ * L a * K).trace := fun a => by
            rw [Matrix.trace_mul_comm (L a * K), ← Matrix.mul_assoc]
          simp_rw [ht]
          rw [← Matrix.trace_sum, ← Finset.sum_mul, hsum, Matrix.one_mul]
        exact (h0_tr _).trans (((htr _).trans (htr _).symm).trans (h0_tr _).symm)
      have hdisc : ((QProg.dephase (ℓ_m n)).comp
            ((QProg.discard (ℓ_m n)).comp (QProg.prepareMaxMixed (ℓ_m n + n)))).eval =
          ((QProg.discard (ℓ_m n)).comp (QProg.prepareMaxMixed (ℓ_m n + n))).eval := by
        simp only [QProg.eval_comp, CPTPChannel.comp_assoc, hd]
      simp only [QProg.eval_onLeft, hdisc]
    simp only [randChalProg, QProg.eval_comp, CPTPChannel.comp_applyState, hch]
  -- Forward-query PRU adversary simulating the real challenge game (`q₁ + 1 + q₂` queries).
  let Areal : UnitaryOracleAdversary U.ℓ :=
    { q := fun n => (C.q₁ n + 1) + C.q₂ n
      polyQ := (C.polyQ₁.add (PolynomiallyBounded.const 1)).add C.polyQ₂
      stateQ := C.stateQ
      polyState := C.polyState
      initState := C.initState
      step := fun n =>
        Fin.addCases
          (Fin.addCases
            (fun i => (C.preStep n i).comp
              ((pruOraclePrepProg (ℓ_m n) n (U.ℓ n) (hℓ n)).onLeft (C.stateQ n)))
            (fun _ => (C.preFinish n).comp
              ((pruOraclePrepProg (ℓ_m n) n (U.ℓ n) (hℓ n)).onLeft (C.stateQ n))))
          (fun j => (C.postStep n j).comp
            ((pruOraclePrepProg (ℓ_m n) n (U.ℓ n) (hℓ n)).onLeft (C.stateQ n)))
      merge := fun n =>
        Fin.addCases
          (Fin.addCases
            (fun i => ((QProg.reindex (finCongr (hℓ n))).onLeft (C.stateQ n)).comp (C.preMerge n i))
            (fun _ => ((QProg.reindex (finCongr (hℓ n))).onLeft (C.stateQ n)).comp (C.postInit n)))
          (fun j => ((QProg.reindex (finCongr (hℓ n))).onLeft (C.stateQ n)).comp (C.postMerge n j))
      finish := C.postFinish
      polyCost := by
        have hstep_cost : PolynomiallyBounded fun n =>
            ((∑ i : Fin (C.q₁ n), ((C.preStep n i).cost + (C.preMerge n i).cost)) +
              (C.preFinish n).cost + (C.postInit n).cost +
              (∑ j : Fin (C.q₂ n), ((C.postStep n j).cost + (C.postMerge n j).cost)) +
              (C.postFinish n).cost) +
            ((C.q₁ n + 1) + C.q₂ n) * (4 * ℓ_m n + 6 * n + 4) :=
          C.polyCost.add (((C.polyQ₁.add (PolynomiallyBounded.const 1)).add C.polyQ₂).mul
            ((((PolynomiallyBounded.const 4).mul hℓm).add
              ((PolynomiallyBounded.const 6).mul PolynomiallyBounded.id)).add
              (PolynomiallyBounded.const 4)))
        refine hstep_cost.mono_of_le fun n => ?_
        have hprep := cost_pruOraclePrepProg (ℓ_m n) n (U.ℓ n) (hℓ n)
        have hre := hℓ n
        simp only [Fin.sum_univ_add, Fin.sum_univ_one, Fin.addCases_left, Fin.addCases_right,
          QProg.cost_comp, QProg.cost_onLeft, QProg.cost_reindex]
        have h1 : (∑ i : Fin (C.q₁ n),
              ((C.preStep n i).cost + (pruOraclePrepProg (ℓ_m n) n (U.ℓ n) (hℓ n)).cost +
                (U.ℓ n + (C.preMerge n i).cost))) ≤
            (∑ i : Fin (C.q₁ n), ((C.preStep n i).cost + (C.preMerge n i).cost)) +
              C.q₁ n * (4 * ℓ_m n + 6 * n + 4) := by
          calc ∑ i : Fin (C.q₁ n), _
              ≤ ∑ i : Fin (C.q₁ n), (((C.preStep n i).cost + (C.preMerge n i).cost) +
                  (4 * ℓ_m n + 6 * n + 4)) := Finset.sum_le_sum fun i _ => by omega
            _ = _ := by
                rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                  smul_eq_mul]
        have h2 : (∑ j : Fin (C.q₂ n),
              ((C.postStep n j).cost + (pruOraclePrepProg (ℓ_m n) n (U.ℓ n) (hℓ n)).cost +
                (U.ℓ n + (C.postMerge n j).cost))) ≤
            (∑ j : Fin (C.q₂ n), ((C.postStep n j).cost + (C.postMerge n j).cost)) +
              C.q₂ n * (4 * ℓ_m n + 6 * n + 4) := by
          calc ∑ j : Fin (C.q₂ n), _
              ≤ ∑ j : Fin (C.q₂ n), (((C.postStep n j).cost + (C.postMerge n j).cost) +
                  (4 * ℓ_m n + 6 * n + 4)) := Finset.sum_le_sum fun j _ => by omega
            _ = _ := by
                rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                  smul_eq_mul]
        have hmul : ((C.q₁ n + 1) + C.q₂ n) * (4 * ℓ_m n + 6 * n + 4) =
            C.q₁ n * (4 * ℓ_m n + 6 * n + 4) + (4 * ℓ_m n + 6 * n + 4) +
              C.q₂ n * (4 * ℓ_m n + 6 * n + 4) := by ring
        omega }
  -- Forward-query PRU adversary simulating the random challenge game (`q₁ + q₂` queries).
  let Arand : UnitaryOracleAdversary U.ℓ :=
    { q := fun n => C.q₁ n + C.q₂ n
      polyQ := C.polyQ₁.add C.polyQ₂
      stateQ := C.stateQ
      polyState := C.polyState
      initState := fun n =>
        if C.q₁ n = 0 then (randChalProg n).eval.applyState (C.initState n) else C.initState n
      step := fun n =>
        Fin.addCases
          (fun i => (C.preStep n i).comp
            ((pruOraclePrepProg (ℓ_m n) n (U.ℓ n) (hℓ n)).onLeft (C.stateQ n)))
          (fun j => (C.postStep n j).comp
            ((pruOraclePrepProg (ℓ_m n) n (U.ℓ n) (hℓ n)).onLeft (C.stateQ n)))
      merge := fun n =>
        Fin.addCases
          (fun i =>
            if i.val + 1 = C.q₁ n then
              (((QProg.reindex (finCongr (hℓ n))).onLeft (C.stateQ n)).comp (C.preMerge n i)).comp
                (randChalProg n)
            else ((QProg.reindex (finCongr (hℓ n))).onLeft (C.stateQ n)).comp (C.preMerge n i))
          (fun j => ((QProg.reindex (finCongr (hℓ n))).onLeft (C.stateQ n)).comp (C.postMerge n j))
      finish := C.postFinish
      polyCost := by
        have hstep_cost : PolynomiallyBounded fun n =>
            ((∑ i : Fin (C.q₁ n), ((C.preStep n i).cost + (C.preMerge n i).cost)) +
              (C.preFinish n).cost + (C.postInit n).cost +
              (∑ j : Fin (C.q₂ n), ((C.postStep n j).cost + (C.postMerge n j).cost)) +
              (C.postFinish n).cost) +
            (C.q₁ n + C.q₂ n) * (4 * ℓ_m n + 6 * n + 4) + (6 * ℓ_m n + 4 * n + 4) :=
          (C.polyCost.add ((C.polyQ₁.add C.polyQ₂).mul
            ((((PolynomiallyBounded.const 4).mul hℓm).add
              ((PolynomiallyBounded.const 6).mul PolynomiallyBounded.id)).add
              (PolynomiallyBounded.const 4)))).add
            ((((PolynomiallyBounded.const 6).mul hℓm).add
              ((PolynomiallyBounded.const 4).mul PolynomiallyBounded.id)).add
              (PolynomiallyBounded.const 4))
        refine hstep_cost.mono_of_le fun n => ?_
        have hprep := cost_pruOraclePrepProg (ℓ_m n) n (U.ℓ n) (hℓ n)
        have hre := hℓ n
        have hrc : (randChalProg n).cost ≤
            (C.preFinish n).cost + (C.postInit n).cost + (6 * ℓ_m n + 4 * n + 4) := by
          simp only [randChalProg, QProg.cost_comp, QProg.cost_onLeft, QProg.cost_discard]
          have := QProg.cost_prepareMaxMixed (ℓ_m n + n)
          omega
        simp only [Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right, apply_ite QProg.cost,
          QProg.cost_comp, QProg.cost_onLeft, QProg.cost_reindex]
        have h1 : (∑ i : Fin (C.q₁ n),
              ((C.preStep n i).cost + (pruOraclePrepProg (ℓ_m n) n (U.ℓ n) (hℓ n)).cost +
                (if i.val + 1 = C.q₁ n then
                  U.ℓ n + (C.preMerge n i).cost + (randChalProg n).cost
                else U.ℓ n + (C.preMerge n i).cost))) ≤
            (∑ i : Fin (C.q₁ n), ((C.preStep n i).cost + (C.preMerge n i).cost)) +
              C.q₁ n * (4 * ℓ_m n + 6 * n + 4) + (randChalProg n).cost := by
          calc ∑ i : Fin (C.q₁ n), _
              ≤ ∑ i : Fin (C.q₁ n), (((C.preStep n i).cost + (C.preMerge n i).cost) +
                  (4 * ℓ_m n + 6 * n + 4) +
                  if i.val + 1 = C.q₁ n then (randChalProg n).cost else 0) :=
                Finset.sum_le_sum fun i _ => by split_ifs <;> omega
            _ = (∑ i : Fin (C.q₁ n), ((C.preStep n i).cost + (C.preMerge n i).cost)) +
                  C.q₁ n * (4 * ℓ_m n + 6 * n + 4) +
                  ∑ i : Fin (C.q₁ n),
                    (if i.val + 1 = C.q₁ n then (randChalProg n).cost else 0) := by
                rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
                  Finset.card_univ, Fintype.card_fin, smul_eq_mul]
            _ ≤ _ := by
                refine Nat.add_le_add_left ?_ _
                by_cases hq : C.q₁ n = 0
                · simp [hq]
                · rw [Finset.sum_eq_single ⟨C.q₁ n - 1, by omega⟩]
                  · have : C.q₁ n - 1 + 1 = C.q₁ n := by omega
                    simp [this]
                  · intro i _ hi
                    have hne : i.val + 1 ≠ C.q₁ n := fun hv =>
                      hi (Fin.ext (show i.val = C.q₁ n - 1 by omega))
                    simp [hne]
                  · intro hm; exact absurd (Finset.mem_univ _) hm
        have h2 : (∑ j : Fin (C.q₂ n),
              ((C.postStep n j).cost + (pruOraclePrepProg (ℓ_m n) n (U.ℓ n) (hℓ n)).cost +
                (U.ℓ n + (C.postMerge n j).cost))) ≤
            (∑ j : Fin (C.q₂ n), ((C.postStep n j).cost + (C.postMerge n j).cost)) +
              C.q₂ n * (4 * ℓ_m n + 6 * n + 4) := by
          calc ∑ j : Fin (C.q₂ n), _
              ≤ ∑ j : Fin (C.q₂ n), (((C.postStep n j).cost + (C.postMerge n j).cost) +
                  (4 * ℓ_m n + 6 * n + 4)) := Finset.sum_le_sum fun j _ => by omega
            _ = _ := by
                rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                  smul_eq_mul]
        have hmul : (C.q₁ n + C.q₂ n) * (4 * ℓ_m n + 6 * n + 4) =
            C.q₁ n * (4 * ℓ_m n + 6 * n + 4) + C.q₂ n * (4 * ℓ_m n + 6 * n + 4) := by ring
        omega }
  have hAreal_eq : ∀ (n : ℕ) (V : unitaryGroup (Fin (U.ℓ n) → Bool) ℂ),
      Areal.runUnitaryOracle n V =
        C.runTwoPhase n
          (fun x => (CPTPChannel.ofUnitary (reindexUnitary (hℓ n) V)).applyState
            (joinState (basisState x) (maxMixedQubits n)))
          (fun x => (CPTPChannel.ofUnitary (reindexUnitary (hℓ n) V)).applyState
            (joinState (basisState x) (maxMixedQubits n))) := by
    intro n V
    rw [UnitaryOracleAdversary.runUnitaryOracle_eq, TwoPhaseOracleAdversary.runTwoPhase_eq,
      TwoPhaseOracleAdversary.runTwoPhaseSeq_eq]
    dsimp only [Areal]
    rw [runUnitaryRounds_add, runUnitaryRounds_add, runUnitaryRounds_sim (hℓ n),
      runUnitaryRounds_sim (hℓ n), runUnitaryRounds_sim (hℓ n)]
    simp only [TwoPhaseOracleAdversary.runRounds_succ, TwoPhaseOracleAdversary.runRounds_zero]
  have hArand_eq : ∀ (n : ℕ) (V : unitaryGroup (Fin (U.ℓ n) → Bool) ℂ),
      Arand.runUnitaryOracle n V =
        C.runTwoPhase n
          (fun x => (CPTPChannel.ofUnitary (reindexUnitary (hℓ n) V)).applyState
            (joinState (basisState x) (maxMixedQubits n)))
          (fun _ => maxMixedQubits (ℓ_m n + n)) := by
    intro n V
    rw [UnitaryOracleAdversary.runUnitaryOracle_eq, TwoPhaseOracleAdversary.runTwoPhase_eq,
      TwoPhaseOracleAdversary.runTwoPhaseSeq_eq]
    dsimp only [Arand]
    rw [runUnitaryRounds_add, runUnitaryRounds_sim (hℓ n)]
    congr 2
    by_cases hq : C.q₁ n = 0
    · simp only [hq, ↓reduceIte]
      have hL : ∀ (m : ℕ) (hm : m = 0)
          (st1 : Fin m → QProg (C.stateQ n) (U.ℓ n + C.stateQ n))
          (mg1 : Fin m → QProg (U.ℓ n + C.stateQ n) (C.stateQ n))
          (ρ : QubitState (C.stateQ n)),
          UnitaryOracleAdversary.runUnitaryRounds m st1 mg1 V ρ = ρ := by
        intro m hm _ _ _; subst hm; exact UnitaryOracleAdversary.runUnitaryRounds_zero _ _ _ _
      have hR : ∀ (m : ℕ) (hm : m = 0)
          (st1 : Fin m → QProg (C.stateQ n) (ℓ_m n + C.stateQ n))
          (mg1 : Fin m → QProg ((ℓ_m n + n) + C.stateQ n) (C.stateQ n))
          (O : (Fin (ℓ_m n) → Bool) → QubitState (ℓ_m n + n))
          (ρ : QubitState (C.stateQ n)),
          TwoPhaseOracleAdversary.runRounds m st1 mg1 (fun _ => O) ρ = ρ := by
        intro m hm _ _ _ _; subst hm; rw [TwoPhaseOracleAdversary.runRounds_zero]
      rw [hL (C.q₁ n) hq, hR (C.q₁ n) hq]
      exact hrandChal_eval n (C.initState n)
    · simp only [hq, ↓reduceIte]
      have hk : ∃ k, C.q₁ n = k + 1 := Nat.exists_eq_succ_of_ne_zero hq
      rcases hk with ⟨k, hk⟩
      have hpre_eq : UnitaryOracleAdversary.runUnitaryRounds (k + 1)
            (fun i => (C.preStep n (finCongr hk.symm i)).comp
              ((pruOraclePrepProg (ℓ_m n) n (U.ℓ n) (hℓ n)).onLeft (C.stateQ n)))
            (fun i => if i.val + 1 = k + 1 then
                (((QProg.reindex (finCongr (hℓ n))).onLeft (C.stateQ n)).comp
                  (C.preMerge n (finCongr hk.symm i))).comp (randChalProg n)
              else ((QProg.reindex (finCongr (hℓ n))).onLeft (C.stateQ n)).comp
                (C.preMerge n (finCongr hk.symm i)))
            V (C.initState n) =
          (randChalProg n).eval.applyState
            (TwoPhaseOracleAdversary.runRounds (k + 1)
              (fun i => C.preStep n (finCongr hk.symm i))
              (fun i => C.preMerge n (finCongr hk.symm i))
              (fun _ x => (CPTPChannel.ofUnitary (reindexUnitary (hℓ n) V)).applyState
                (joinState (basisState x) (maxMixedQubits n))) (C.initState n)) := by
        rw [UnitaryOracleAdversary.runUnitaryRounds_succ, TwoPhaseOracleAdversary.runRounds_succ]
        simp only [Fin.val_last, ↓reduceIte, QProg.eval_comp, CPTPChannel.comp_applyState]
        congr 2
        have hlt : (fun i : Fin k => if i.castSucc.val + 1 = k + 1 then
              (((QProg.reindex (finCongr (hℓ n))).onLeft (C.stateQ n)).comp
                (C.preMerge n (finCongr hk.symm i.castSucc))).comp (randChalProg n)
            else ((QProg.reindex (finCongr (hℓ n))).onLeft (C.stateQ n)).comp
              (C.preMerge n (finCongr hk.symm i.castSucc))) =
            (fun i : Fin k => ((QProg.reindex (finCongr (hℓ n))).onLeft (C.stateQ n)).comp
              (C.preMerge n (finCongr hk.symm i.castSucc))) := by
          funext i
          have hne : i.castSucc.val + 1 ≠ k + 1 := by have := i.isLt; simp; omega
          simp only [hne, ↓reduceIte]
        rw [hlt, runUnitaryRounds_sim (hℓ n), pruUnitaryStep_eq_classicalOracleStep (hℓ n) V]
      have hcast_eq : ∀ (m₁ m₂ : ℕ) (he : m₁ = m₂)
          (st1 : Fin m₁ → QProg (C.stateQ n) (U.ℓ n + C.stateQ n))
          (mg1 : Fin m₁ → QProg (U.ℓ n + C.stateQ n) (C.stateQ n)),
          UnitaryOracleAdversary.runUnitaryRounds m₁ st1 mg1 V (C.initState n) =
          UnitaryOracleAdversary.runUnitaryRounds m₂
            (fun i => st1 (finCongr he.symm i)) (fun i => mg1 (finCongr he.symm i))
            V (C.initState n) := by
        intro m₁ m₂ he st1 mg1; subst he; rfl
      have hcast_rr : ∀ (m₁ m₂ : ℕ) (he : m₁ = m₂)
          (st1 : Fin m₁ → QProg (C.stateQ n) (ℓ_m n + C.stateQ n))
          (mg1 : Fin m₁ → QProg ((ℓ_m n + n) + C.stateQ n) (C.stateQ n))
          (O : (Fin (ℓ_m n) → Bool) → QubitState (ℓ_m n + n)),
          TwoPhaseOracleAdversary.runRounds m₁ st1 mg1 (fun _ => O) (C.initState n) =
          TwoPhaseOracleAdversary.runRounds m₂
            (fun i => st1 (finCongr he.symm i)) (fun i => mg1 (finCongr he.symm i))
            (fun _ => O) (C.initState n) := by
        intro m₁ m₂ he st1 mg1 O; subst he; rfl
      rw [hcast_eq (C.q₁ n) (k + 1) hk, hcast_rr (C.q₁ n) (k + 1) hk]
      have hsimp : (fun i : Fin (k + 1) =>
            if (finCongr hk.symm i).val + 1 = C.q₁ n then
              (((QProg.reindex (finCongr (hℓ n))).onLeft (C.stateQ n)).comp
                (C.preMerge n (finCongr hk.symm i))).comp (randChalProg n)
            else ((QProg.reindex (finCongr (hℓ n))).onLeft (C.stateQ n)).comp
              (C.preMerge n (finCongr hk.symm i))) =
          (fun i : Fin (k + 1) =>
            if i.val + 1 = k + 1 then
              (((QProg.reindex (finCongr (hℓ n))).onLeft (C.stateQ n)).comp
                (C.preMerge n (finCongr hk.symm i))).comp (randChalProg n)
            else ((QProg.reindex (finCongr (hℓ n))).onLeft (C.stateQ n)).comp
              (C.preMerge n (finCongr hk.symm i))) := by
        funext i; simp [hk]
      rw [hsimp, hpre_eq, hrandChal_eval]
  -- Combine PRU security for `Areal` and `Arand` with `haar_oneTimePad_indist`.
  obtain ⟨ε₁, hε₁, hb₁⟩ := hU Areal
  obtain ⟨ε₂, hε₂, hb₂⟩ := hU Arand
  -- Information-theoretic term `2 * (C.q₁ n + C.q₂ n) / 2^n` is negligible.
  let εIT : ℕ → ℝ≥0 := fun n =>
    ((2 * (C.q₁ n + C.q₂ n) : ℕ) : ℝ≥0) * ((1 / 2 : ℝ≥0) ^ n)
  have hεIT : Negligible εIT :=
    (negligible_geometric (ratio := (1 / 2 : ℝ≥0)) (by norm_num)).polynomiallyBounded_mul
      ((PolynomiallyBounded.const 2).mul (C.polyQ₁.add C.polyQ₂))
  refine ⟨fun n => ε₁ n + ε₂ n + εIT n, (hε₁.add hε₂).add hεIT, fun n => ?_⟩
  rw [QuantumEncScheme.prProb_eq_half_add (pruEncScheme ℓ_m hℓm U hℓ) C n]
  change 1 / 2 +
      ((∑ p : (Fin n → Bool) × (Fin n → Bool),
          ((pruEncScheme ℓ_m hℓm U hℓ).genDist n p).toReal *
            (measureFirstBit (by omega)
              (C.runTwoPhase n ((pruEncScheme ℓ_m hℓm U hℓ).encState n p.1)
                (fun _ => maxMixedQubits (ℓ_m n + n))) true).toReal) -
       (∑ p : (Fin n → Bool) × (Fin n → Bool),
          ((pruEncScheme ℓ_m hℓm U hℓ).genDist n p).toReal *
            (measureFirstBit (by omega)
              (C.runTwoPhase n ((pruEncScheme ℓ_m hℓm U hℓ).encState n p.1)
                (fun m => (pruEncScheme ℓ_m hℓm U hℓ).encState n p.1 m)) true).toReal)) / 2 ≤
    1 / 2 + ((ε₁ n + ε₂ n + εIT n : ℝ≥0) : ℝ)
  have hsum_real : (∑ p : (Fin n → Bool) × (Fin n → Bool),
        ((pruEncScheme ℓ_m hℓm U hℓ).genDist n p).toReal *
          (measureFirstBit (by omega)
            (C.runTwoPhase n ((pruEncScheme ℓ_m hℓm U hℓ).encState n p.1)
              (fun m => (pruEncScheme ℓ_m hℓm U hℓ).encState n p.1 m)) true).toReal) =
      (∑ k : Fin n → Bool, Areal.succProb n (U.unitary n k)) / (2 : ℝ) ^ n := by
    rw [Fintype.sum_prod_type, Finset.sum_div]
    refine Finset.sum_congr rfl fun ek _ => ?_
    rw [Finset.sum_eq_single ek]
    · refine Eq.trans (congrArg (fun r => r * _)
        (pruEncScheme_genDist_apply ℓ_m hℓm U hℓ n ek ek)) ?_
      rw [UnitaryOracleAdversary.succProb_eq, hAreal_eq]
      simp only [↓reduceIte]
      have henc : (pruEncScheme ℓ_m hℓm U hℓ).encState n ek = fun x =>
          (CPTPChannel.ofUnitary (reindexUnitary (hℓ n) (U.unitary n ek))).applyState
            (joinState (basisState x) (maxMixedQubits n)) :=
        funext fun x => pruEncScheme_encState ℓ_m hℓm U hℓ n ek x
      rw [henc]; ring
    · intro dk _ hne
      refine Eq.trans (congrArg (fun r => r * _)
        (pruEncScheme_genDist_apply ℓ_m hℓm U hℓ n ek dk)) ?_
      simp [Ne.symm hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hsum_rand : (∑ p : (Fin n → Bool) × (Fin n → Bool),
        ((pruEncScheme ℓ_m hℓm U hℓ).genDist n p).toReal *
          (measureFirstBit (by omega)
            (C.runTwoPhase n ((pruEncScheme ℓ_m hℓm U hℓ).encState n p.1)
              (fun _ => maxMixedQubits (ℓ_m n + n))) true).toReal) =
      (∑ k : Fin n → Bool, Arand.succProb n (U.unitary n k)) / (2 : ℝ) ^ n := by
    rw [Fintype.sum_prod_type, Finset.sum_div]
    refine Finset.sum_congr rfl fun ek _ => ?_
    rw [Finset.sum_eq_single ek]
    · refine Eq.trans (congrArg (fun r => r * _)
        (pruEncScheme_genDist_apply ℓ_m hℓm U hℓ n ek ek)) ?_
      rw [UnitaryOracleAdversary.succProb_eq, hArand_eq]
      simp only [↓reduceIte]
      have henc : (pruEncScheme ℓ_m hℓm U hℓ).encState n ek = fun x =>
          (CPTPChannel.ofUnitary (reindexUnitary (hℓ n) (U.unitary n ek))).applyState
            (joinState (basisState x) (maxMixedQubits n)) :=
        funext fun x => pruEncScheme_encState ℓ_m hℓm U hℓ n ek x
      rw [henc]; ring
    · intro dk _ hne
      refine Eq.trans (congrArg (fun r => r * _)
        (pruEncScheme_genDist_apply ℓ_m hℓm U hℓ n ek dk)) ?_
      simp [Ne.symm hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hhaar_bd : |haarIntegral (Areal.succProb n) - haarIntegral (Arand.succProb n)| ≤
      (εIT n : ℝ) := by
    -- Build the constant-index `TwoPhaseOracleAdversary` at fixed `n` to apply
    -- `haar_oneTimePad_indist`.
    let Cn : TwoPhaseOracleAdversary (fun _ => ℓ_m n) (fun _ => ℓ_m n + n)
        (fun _ => ℓ_m n) (fun _ => ℓ_m n + n) (fun _ => 1) :=
      { q₁ := fun _ => C.q₁ n
        q₂ := fun _ => C.q₂ n
        polyQ₁ := PolynomiallyBounded.const (C.q₁ n)
        polyQ₂ := PolynomiallyBounded.const (C.q₂ n)
        stateQ := fun _ => C.stateQ n
        polyState := PolynomiallyBounded.const (C.stateQ n)
        initState := fun _ => C.initState n
        preStep := fun _ => C.preStep n
        preMerge := fun _ => C.preMerge n
        preFinish := fun _ => C.preFinish n
        postInit := fun _ => C.postInit n
        postStep := fun _ => C.postStep n
        postMerge := fun _ => C.postMerge n
        postFinish := fun _ => C.postFinish n
        polyCost := PolynomiallyBounded.const _ }
    have hIT := haar_oneTimePad_indist (ℓ_m n) n Cn
    have htransport : ∀ (u : ℕ) (hu : u = ℓ_m n + n)
        (f : unitaryGroup (Fin (ℓ_m n + n) → Bool) ℂ → ℝ),
        haarIntegral (fun V : unitaryGroup (Fin u → Bool) ℂ => f (reindexUnitary hu V)) =
          haarIntegral f := by
      intro u hu f; subst hu
      congr 1; funext V; rw [reindexUnitary_refl]
    have hA1 : haarIntegral (Areal.succProb n) = haarIntegral (fun V =>
        (measureFirstBit (by omega)
          (Cn.runTwoPhase 0
            (fun x => (CPTPChannel.ofUnitary V).applyState
              (joinState (basisState x) (maxMixedQubits n)))
            (fun x => (CPTPChannel.ofUnitary V).applyState
              (joinState (basisState x) (maxMixedQubits n)))) true).toReal) := by
      rw [← htransport (U.ℓ n) (hℓ n)]
      congr 1; funext V
      rw [UnitaryOracleAdversary.succProb_eq, hAreal_eq,
        TwoPhaseOracleAdversary.runTwoPhase_eq, TwoPhaseOracleAdversary.runTwoPhaseSeq_eq,
        TwoPhaseOracleAdversary.runTwoPhase_eq, TwoPhaseOracleAdversary.runTwoPhaseSeq_eq]
    have hA2 : haarIntegral (Arand.succProb n) = haarIntegral (fun V =>
        (measureFirstBit (by omega)
          (Cn.runTwoPhase 0
            (fun x => (CPTPChannel.ofUnitary V).applyState
              (joinState (basisState x) (maxMixedQubits n)))
            (fun _ => maxMixedQubits (ℓ_m n + n))) true).toReal) := by
      rw [← htransport (U.ℓ n) (hℓ n)]
      congr 1; funext V
      rw [UnitaryOracleAdversary.succProb_eq, hArand_eq,
        TwoPhaseOracleAdversary.runTwoPhase_eq, TwoPhaseOracleAdversary.runTwoPhaseSeq_eq,
        TwoPhaseOracleAdversary.runTwoPhase_eq, TwoPhaseOracleAdversary.runTwoPhaseSeq_eq]
    have hεeq : (2 * (Cn.q₁ 0 + Cn.q₂ 0) : ℝ) / (2 : ℝ) ^ n = (εIT n : ℝ) := by
      dsimp only [εIT, Cn]
      push_cast
      rw [one_div, inv_pow, div_eq_mul_inv]
    rw [hA1, hA2, ← hεeq]
    exact hIT
  have h1 := hb₁ n
  have h2 := hb₂ n
  rw [hsum_real, hsum_rand]
  have htri : |(∑ k : Fin n → Bool, Arand.succProb n (U.unitary n k)) / (2 : ℝ) ^ n -
      (∑ k : Fin n → Bool, Areal.succProb n (U.unitary n k)) / (2 : ℝ) ^ n| ≤
      (ε₁ n : ℝ) + (ε₂ n : ℝ) + (εIT n : ℝ) := by
    have hsub : (∑ k : Fin n → Bool, Arand.succProb n (U.unitary n k)) / (2 : ℝ) ^ n -
          (∑ k : Fin n → Bool, Areal.succProb n (U.unitary n k)) / (2 : ℝ) ^ n =
        (haarIntegral (Areal.succProb n) -
          (∑ k : Fin n → Bool, Areal.succProb n (U.unitary n k)) / (2 : ℝ) ^ n) -
        (haarIntegral (Arand.succProb n) -
          (∑ k : Fin n → Bool, Arand.succProb n (U.unitary n k)) / (2 : ℝ) ^ n) -
        (haarIntegral (Areal.succProb n) - haarIntegral (Arand.succProb n)) := by ring
    rw [hsub]
    have ha1 := abs_sub
      (haarIntegral (Areal.succProb n) -
        (∑ k : Fin n → Bool, Areal.succProb n (U.unitary n k)) / (2 : ℝ) ^ n -
       (haarIntegral (Arand.succProb n) -
        (∑ k : Fin n → Bool, Arand.succProb n (U.unitary n k)) / (2 : ℝ) ^ n))
      (haarIntegral (Areal.succProb n) - haarIntegral (Arand.succProb n))
    have ha2 := abs_sub
      (haarIntegral (Areal.succProb n) -
        (∑ k : Fin n → Bool, Areal.succProb n (U.unitary n k)) / (2 : ℝ) ^ n)
      (haarIntegral (Arand.succProb n) -
        (∑ k : Fin n → Bool, Arand.succProb n (U.unitary n k)) / (2 : ℝ) ^ n)
    linarith
  have hle := (abs_le.mp htri).2
  have hnn : (0 : ℝ) ≤ (ε₁ n : ℝ) + (ε₂ n : ℝ) + (εIT n : ℝ) := by positivity
  push_cast; linarith

/-- **Unconditional PRU → Normal-Form Pseudorandom SKE (`C:AnaQiaYue22`, `main.tex` L307, L742)**:
if pseudorandom unitaries exist, then for every polynomial message length `ℓ_m`, there exists a
normal-form, pseudorandom (hence reusable IND-CPA) symmetric encryption scheme with message length
`ℓ_m`. -/
theorem normalForm_pseudorandom_ske_of_pru (hPRU : PRUsExist)
    (ℓ_m : ℕ → ℕ) (hℓm : PolynomiallyBounded ℓ_m) :
    ∃ S : QuantumEncScheme,
      S.ℓ_m = ℓ_m ∧ S.IsNormalForm ∧ S.IsPseudorandom ∧ S.IsReusableINDCPA := by
  obtain ⟨U, hℓ, hU⟩ := hPRU (fun n => ℓ_m n + n) (hℓm.add PolynomiallyBounded.id)
  have hℓ' : ∀ n, U.ℓ n = ℓ_m n + n := fun n => congrFun hℓ n
  have hpr := pruEncScheme_isPseudorandom ℓ_m hℓm U hℓ' hU
  exact ⟨pruEncScheme ℓ_m hℓm U hℓ', rfl,
    pruEncScheme_isNormalForm ℓ_m hℓm U hℓ', hpr, hpr.isReusableINDCPA⟩

end

end Papers.arxiv_2605_27647
