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

public import Papers.arxiv_2605_27647.HaarTwirl
public import Papers.arxiv_2605_27647.QuantumPurify
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Register Combinators and Non-Uniform QPT Oracle Adversary Models

Tensor-power combinators, controlled unitaries, non-uniform QPT channel families, two-phase
adaptive classical-query oracle adversaries, and unitary oracle adversaries supporting the
definitions and security reductions of Bartusek–Goldin, *"A Note on Boosting Uncloneable
Encryption in Microcrypt"* (`arXiv:2605.27647`).

## Main definitions

* `tensorPowQubits`, `foldTensorChannel`, `ctrlUnitary`: tensor-power state/channel combinators
  and controlled-unitary lift.
* `QPTChannelFamily`: non-uniform QPT quantum algorithms with polynomial quantum advice.
* `TwoPhaseOracleAdversary`: adaptive two-phase classical-query oracle adversary with
  `runRounds`, `runTwoPhaseSeq`, `runTwoPhase`, `flipOutput`, and `compileRounds`.
* `UnitaryOracleAdversary`: non-uniform QPT unitary-oracle adversary with `runUnitaryOracle` and
  `succProb`.

## Main results

* `dist_joinState_right`, `dist_tensorPowQubits_le`, `foldTensorChannel_tensorPowQubits`.
* `ctrlUnitary_applyState_joinState_basisState`, `traceLeft_ctrlUnitary_maxMixed`.
* `TwoPhaseOracleAdversary.dist_runTwoPhaseSeq_le`, `TwoPhaseOracleAdversary.dist_runTwoPhase_le`,
  `TwoPhaseOracleAdversary.eval_compileRounds_applyState`.
* `UnitaryOracleAdversary.continuous_succProb`.
-/

namespace Papers.arxiv_2605_27647

open scoped Matrix ComplexOrder BigOperators NNReal ENNReal Kronecker
open Matrix Cslib Cslib.Quantum Cslib.Crypto Cslib.Probability

public section

/-! ### Register Combinators, Tensor Powers, and Controlled Unitaries -/

/-- Trace distance is non-increasing when tensoring a fixed state on the left. -/
theorem dist_joinState_right {m n : ℕ} (ρ : QubitState m) (σ₁ σ₂ : QubitState n) :
    (joinState ρ σ₁).dist (joinState ρ σ₂) ≤ σ₁.dist σ₂ := by
  let sw : (Fin (m + n) → Bool) ≃ (Fin (n + m) → Bool) :=
    (splitBitsEquiv m n).trans ((Equiv.prodComm _ _).trans (splitBitsEquiv n m).symm)
  have hsw : ∀ σ : QubitState n,
      (CPTPChannel.reindex sw.symm).applyState (joinState σ ρ) = joinState ρ σ := by
    intro σ
    apply DensityState.ext; ext a b
    simp only [CPTPChannel.reindex_applyState, reindexState_mat, submatrix_apply, joinState_mat,
      Equiv.symm_symm, sw, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.prodComm_apply,
      Prod.fst_swap, Prod.snd_swap, kroneckerMap_apply, mul_comm]
  rw [← hsw σ₁, ← hsw σ₂]
  exact (CPTPChannel.traceDistance_le _ _ _).trans (dist_joinState_left σ₁ σ₂ ρ).le

/-- `k`-fold tensor power `ρ^{⊗ k}` on `k * m` qubits. -/
noncomputable def tensorPowQubits {m : ℕ} : (k : ℕ) → QubitState m → QubitState (k * m)
  | 0, _ => reindexState (bitEquiv (finCongr (Nat.zero_mul m).symm)) (zeroState 0)
  | k + 1, ρ =>
      reindexState (bitEquiv (finCongr (Nat.succ_mul k m).symm))
        (joinState (tensorPowQubits k ρ) ρ)

/-- `tensorPowQubits 0 ρ` is the reindexed 0-qubit state. -/
theorem tensorPowQubits_zero {m : ℕ} (ρ : QubitState m) :
    tensorPowQubits 0 ρ =
      reindexState (bitEquiv (finCongr (Nat.zero_mul m).symm)) (zeroState 0) := by
  rfl

/-- Recursive unfolding of `tensorPowQubits (k + 1) ρ`. -/
theorem tensorPowQubits_succ {m : ℕ} (k : ℕ) (ρ : QubitState m) :
    tensorPowQubits (k + 1) ρ =
      reindexState (bitEquiv (finCongr (Nat.succ_mul k m).symm))
        (joinState (tensorPowQubits k ρ) ρ) := by
  rfl

/-- Subadditivity of trace distance on tensor powers: `D(ρ^{⊗ k}, σ^{⊗ k}) ≤ k · D(ρ, σ)`. -/
theorem dist_tensorPowQubits_le {m : ℕ} (k : ℕ) (ρ σ : QubitState m) :
    (tensorPowQubits k ρ).dist (tensorPowQubits k σ) ≤ (k : ℝ) * ρ.dist σ := by
  induction k with
  | zero =>
    rw [tensorPowQubits_zero, tensorPowQubits_zero, DensityState.dist_self]
    simp
  | succ k ih =>
    rw [tensorPowQubits_succ, tensorPowQubits_succ]
    have h1 : (reindexState (bitEquiv (finCongr (Nat.succ_mul k m).symm))
        (joinState (tensorPowQubits k ρ) ρ)).dist
        (reindexState (bitEquiv (finCongr (Nat.succ_mul k m).symm))
        (joinState (tensorPowQubits k σ) σ)) ≤
        (joinState (tensorPowQubits k ρ) ρ).dist (joinState (tensorPowQubits k σ) σ) := by
      simpa [CPTPChannel.reindex_applyState] using
        CPTPChannel.traceDistance_le
          (CPTPChannel.reindex (bitEquiv (finCongr (Nat.succ_mul k m).symm)))
          (joinState (tensorPowQubits k ρ) ρ) (joinState (tensorPowQubits k σ) σ)
    have htri : (joinState (tensorPowQubits k ρ) ρ).dist (joinState (tensorPowQubits k σ) σ) ≤
        (joinState (tensorPowQubits k ρ) ρ).dist (joinState (tensorPowQubits k σ) ρ) +
        (joinState (tensorPowQubits k σ) ρ).dist (joinState (tensorPowQubits k σ) σ) :=
      DensityState.dist_triangle _ _ _
    have hL := (dist_joinState_left (tensorPowQubits k ρ) (tensorPowQubits k σ) ρ).le
    have hR := dist_joinState_right (tensorPowQubits k σ) ρ σ
    push_cast
    linarith

/-- Parallel tensor product of `k` CPTP channels `Φ i : m → n` acting on `k * m` qubits. -/
noncomputable def foldTensorChannel {m n : ℕ} :
    (k : ℕ) → (Fin k → CPTPChannel (Fin m → Bool) (Fin n → Bool)) →
    CPTPChannel (Fin (k * m) → Bool) (Fin (k * n) → Bool)
  | 0, _ => CPTPChannel.reindex (bitEquiv (finCongr (by simp)))
  | k + 1, Φ =>
      (CPTPChannel.reindex (bitEquiv (finCongr (Nat.succ_mul k n).symm))).comp
        ((CPTPChannel.reindex (splitBitsEquiv (k * n) n).symm).comp
          (((foldTensorChannel k (fun i => Φ (Fin.castSucc i))).tensor (Φ (Fin.last k))).comp
            ((CPTPChannel.reindex (splitBitsEquiv (k * m) m)).comp
              (CPTPChannel.reindex (bitEquiv (finCongr (Nat.succ_mul k m)))))))

theorem foldTensorChannel_zero {m n : ℕ}
    (Φ : Fin 0 → CPTPChannel (Fin m → Bool) (Fin n → Bool)) :
    foldTensorChannel 0 Φ = CPTPChannel.reindex (bitEquiv (finCongr (by simp))) := by rfl

theorem foldTensorChannel_succ {m n : ℕ} (k : ℕ)
    (Φ : Fin (k + 1) → CPTPChannel (Fin m → Bool) (Fin n → Bool)) :
    foldTensorChannel (k + 1) Φ =
      (CPTPChannel.reindex (bitEquiv (finCongr (Nat.succ_mul k n).symm))).comp
        ((CPTPChannel.reindex (splitBitsEquiv (k * n) n).symm).comp
          (((foldTensorChannel k (fun i => Φ (Fin.castSucc i))).tensor (Φ (Fin.last k))).comp
            ((CPTPChannel.reindex (splitBitsEquiv (k * m) m)).comp
              (CPTPChannel.reindex (bitEquiv (finCongr (Nat.succ_mul k m))))))) := by rfl

/-- Evaluating `QProg.foldTensor k P` yields `foldTensorChannel k (fun i => (P i).eval)`. -/
theorem eval_foldTensor_eq {m n : ℕ} (k : ℕ) (P : Fin k → QProg m n) :
    (QProg.foldTensor k P).eval = foldTensorChannel k (fun i => (P i).eval) := by
  induction k with
  | zero =>
    rw [QProg.foldTensor_zero, QProg.eval_reindex, foldTensorChannel]
  | succ k ih =>
    rw [QProg.foldTensor_succ, foldTensorChannel, QProg.eval_comp, QProg.eval_comp,
      QProg.eval_reindex, QProg.eval_reindex, QProg.eval_tensor,
      ih (fun i => P (Fin.castSucc i))]
    simp only [CPTPChannel.comp_assoc]

/-- Applying `Φ^{⊗ k}` to `ρ^{⊗ k}` produces `(Φ(ρ))^{⊗ k}`. -/
theorem foldTensorChannel_tensorPowQubits {m n : ℕ} (k : ℕ)
    (Φ : CPTPChannel (Fin m → Bool) (Fin n → Bool)) (ρ : QubitState m) :
    (foldTensorChannel k (fun _ => Φ)).applyState (tensorPowQubits k ρ) =
      tensorPowQubits k (Φ.applyState ρ) := by
  induction k with
  | zero =>
    apply DensityState.ext; ext a b
    simp only [foldTensorChannel, tensorPowQubits_zero, CPTPChannel.reindex_applyState,
      reindexState_mat, submatrix_apply]
    congr 1 <;> exact Subsingleton.elim _ _
  | succ k ih =>
    have hcancel : (CPTPChannel.reindex (bitEquiv (finCongr (Nat.succ_mul k m)))).applyState
        (reindexState (bitEquiv (finCongr (Nat.succ_mul k m).symm))
          (joinState (tensorPowQubits k ρ) ρ)) = joinState (tensorPowQubits k ρ) ρ := by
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
        (joinState (tensorPowQubits k ρ) ρ) = tensorState (tensorPowQubits k ρ) ρ := by
      apply DensityState.ext; ext p q
      simp [CPTPChannel.reindex_applyState, reindexState_mat, joinState_mat]
    have hjoin : reindexState (splitBitsEquiv (k * n) n).symm
        (tensorState (tensorPowQubits k (Φ.applyState ρ)) (Φ.applyState ρ)) =
        joinState (tensorPowQubits k (Φ.applyState ρ)) (Φ.applyState ρ) := by
      apply DensityState.ext; ext p q
      simp [joinState_mat, reindexState_mat]
    simp only [foldTensorChannel, tensorPowQubits_succ, CPTPChannel.comp_applyState, hcancel,
      hsplit, CPTPChannel.tensor_tensorState, ih, CPTPChannel.reindex_applyState, hjoin]

/-- Controlled unitary `∑_x |x⟩⟨x| ⊗ U_x` on `k + ℓ` qubits. -/
noncomputable def ctrlUnitary {k ℓ : ℕ}
    (U : (Fin k → Bool) → unitaryGroup (Fin ℓ → Bool) ℂ) :
    unitaryGroup (Fin (k + ℓ) → Bool) ℂ :=
  ⟨Matrix.of fun y x =>
      if (splitBitsEquiv k ℓ y).1 = (splitBitsEquiv k ℓ x).1 then
        (U (splitBitsEquiv k ℓ x).1).val (splitBitsEquiv k ℓ y).2 (splitBitsEquiv k ℓ x).2
      else 0, by
    rw [Matrix.mem_unitaryGroup_iff']
    ext x y
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, conjTranspose_apply,
      Matrix.of_apply, Matrix.one_apply]
    rw [← (splitBitsEquiv k ℓ).symm.sum_comp]
    simp only [Equiv.apply_symm_apply, Fintype.sum_prod_type]
    by_cases h1 : (splitBitsEquiv k ℓ x).1 = (splitBitsEquiv k ℓ y).1
    · rw [Finset.sum_eq_single (splitBitsEquiv k ℓ x).1]
      · simp only [ite_true, h1]
        have hU := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp
          (U (splitBitsEquiv k ℓ y).1).2) (splitBitsEquiv k ℓ x).2) (splitBitsEquiv k ℓ y).2
        simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, conjTranspose_apply,
          Matrix.one_apply] at hU
        rw [hU]
        by_cases h2 : (splitBitsEquiv k ℓ x).2 = (splitBitsEquiv k ℓ y).2
        · have hxy : x = y := (splitBitsEquiv k ℓ).injective (Prod.ext h1 h2)
          simp [hxy]
        · have hxy : x ≠ y := fun h => h2 (by rw [h])
          simp [h2, hxy]
      · intro c _ hc; simp [hc]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hxy : x ≠ y := fun h => h1 (by rw [h])
      simp only [hxy, ite_false]
      refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun z _ => ?_
      by_cases hcx : c = (splitBitsEquiv k ℓ x).1
      · have hcy : c ≠ (splitBitsEquiv k ℓ y).1 := fun h => h1 (hcx.symm.trans h)
        simp [hcy]
      · simp [hcx]⟩

/-- Controlled identity unitary equals the identity unitary. -/
theorem ctrlUnitary_one (k ℓ : ℕ) :
    ctrlUnitary (fun _ : Fin k → Bool => (1 : unitaryGroup (Fin ℓ → Bool) ℂ)) = 1 := by
  apply Subtype.ext; ext y x
  simp only [ctrlUnitary, Matrix.of_apply, Submonoid.coe_one, Matrix.one_apply]
  by_cases h1 : (splitBitsEquiv k ℓ y).1 = (splitBitsEquiv k ℓ x).1
  · simp only [h1, ite_true]
    by_cases h2 : (splitBitsEquiv k ℓ y).2 = (splitBitsEquiv k ℓ x).2
    · have hyx : y = x := (splitBitsEquiv k ℓ).injective (Prod.ext h1 h2)
      simp [hyx]
    · have hyx : y ≠ x := fun h => h2 (by rw [h])
      simp [h2, hyx]
  · have hyx : y ≠ x := fun h => h1 (by rw [h])
    simp [h1, hyx]

/-- Action of `ctrlUnitary U` on a basis control state `|x⟩⟨x| ⊗ ρ`. -/
theorem ctrlUnitary_applyState_joinState_basisState {k ℓ : ℕ}
    (U : (Fin k → Bool) → unitaryGroup (Fin ℓ → Bool) ℂ)
    (x : Fin k → Bool) (ρ : QubitState ℓ) :
    (CPTPChannel.ofUnitary (ctrlUnitary U)).applyState (joinState (basisState x) ρ) =
      joinState (basisState x) ((CPTPChannel.ofUnitary (U x)).applyState ρ) := by
  apply DensityState.ext; ext a b
  simp only [CPTPChannel.ofUnitary_applyState_mat, joinState_mat, submatrix_apply,
    kroneckerMap_apply, basisState_mat_apply, Matrix.mul_apply, conjTranspose_apply,
    ctrlUnitary, Matrix.of_apply]
  rw [← (splitBitsEquiv k ℓ).symm.sum_comp]
  simp only [Equiv.apply_symm_apply, Fintype.sum_prod_type]
  by_cases ha : (splitBitsEquiv k ℓ a).1 = x <;> by_cases hb : (splitBitsEquiv k ℓ b).1 = x
  · rw [Finset.sum_eq_single x]
    · simp only [ha, hb, ite_true, one_mul, and_self]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [← (splitBitsEquiv k ℓ).symm.sum_comp]
      simp only [Equiv.apply_symm_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single x]
      · simp
      · intro c _ hc; simp [hc]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro c _ hc
      refine Finset.sum_eq_zero fun w _ => ?_
      have : (splitBitsEquiv k ℓ b).1 ≠ c := fun h => hc (hb.symm.trans h).symm
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [hb, and_false, ite_false, zero_mul]
    refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun w _ => ?_
    by_cases hbc : (splitBitsEquiv k ℓ b).1 = c
    · have hcx : c ≠ x := fun h => hb (hbc.trans h)
      have h0 : (∑ z, (if (splitBitsEquiv k ℓ a).1 = (splitBitsEquiv k ℓ z).1 then
            (U (splitBitsEquiv k ℓ z).1).val (splitBitsEquiv k ℓ a).2 (splitBitsEquiv k ℓ z).2
            else 0) *
          ((if (splitBitsEquiv k ℓ z).1 = x ∧ c = x then (1 : ℂ) else 0) *
            ρ.mat (splitBitsEquiv k ℓ z).2 w)) = 0 :=
        Finset.sum_eq_zero fun z _ => by simp [hcx]
      rw [h0, zero_mul]
    · simp [hbc]
  · simp only [ha, false_and, ite_false, zero_mul]
    refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun w _ => ?_
    have h0 : (∑ z, (if (splitBitsEquiv k ℓ a).1 = (splitBitsEquiv k ℓ z).1 then
          (U (splitBitsEquiv k ℓ z).1).val (splitBitsEquiv k ℓ a).2 (splitBitsEquiv k ℓ z).2
          else 0) *
        ((if (splitBitsEquiv k ℓ z).1 = x ∧ c = x then (1 : ℂ) else 0) *
          ρ.mat (splitBitsEquiv k ℓ z).2 w)) = 0 := by
      refine Finset.sum_eq_zero fun z _ => ?_
      by_cases hz : (splitBitsEquiv k ℓ z).1 = x
      · have haz : (splitBitsEquiv k ℓ a).1 ≠ (splitBitsEquiv k ℓ z).1 :=
          fun h => ha (h.trans hz)
        simp [haz]
      · simp [hz]
    rw [h0, zero_mul]
  · simp only [ha, false_and, ite_false, zero_mul]
    refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun w _ => ?_
    have h0 : (∑ z, (if (splitBitsEquiv k ℓ a).1 = (splitBitsEquiv k ℓ z).1 then
          (U (splitBitsEquiv k ℓ z).1).val (splitBitsEquiv k ℓ a).2 (splitBitsEquiv k ℓ z).2
          else 0) *
        ((if (splitBitsEquiv k ℓ z).1 = x ∧ c = x then (1 : ℂ) else 0) *
          ρ.mat (splitBitsEquiv k ℓ z).2 w)) = 0 := by
      refine Finset.sum_eq_zero fun z _ => ?_
      by_cases hz : (splitBitsEquiv k ℓ z).1 = x
      · have haz : (splitBitsEquiv k ℓ a).1 ≠ (splitBitsEquiv k ℓ z).1 :=
          fun h => ha (h.trans hz)
        simp [haz]
      · simp [hz]
    rw [h0, zero_mul]

/-- Applying a controlled unitary `∑_k |k⟩⟨k| ⊗ U_k` to `maxMixedQubits k ⊗ ρ` and tracing out
the control register yields the uniform mixture `𝔼_k [U_k ρ U_k†]`. -/
theorem traceLeft_ctrlUnitary_maxMixed {k ℓ : ℕ}
    (U : (Fin k → Bool) → unitaryGroup (Fin ℓ → Bool) ℂ) (ρ : QubitState ℓ) :
    (CPTPChannel.partialTraceLeft.comp
      ((CPTPChannel.reindex (splitBitsEquiv k ℓ)).comp
        (CPTPChannel.ofUnitary (ctrlUnitary U)))).applyState
        (joinState (maxMixedQubits k) ρ) =
      uniformMixState (fun x => (CPTPChannel.ofUnitary (U x)).applyState ρ) := by
  have hmax : maxMixedQubits k = uniformMixState (fun x : Fin k → Bool => basisState x) := by
    apply DensityState.ext; ext a b
    rw [maxMixedQubits_mat, uniformMixState_mat]
    simp only [Matrix.smul_apply, Matrix.one_apply, Matrix.sum_apply, basisState_mat_apply,
      smul_eq_mul, Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    rw [Finset.sum_eq_single a]
    · by_cases hab : a = b
      · subst hab; simp
      · simp [hab, Ne.symm hab]
    · intro x _ hxa; simp [Ne.symm hxa]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hjoin_mix : joinState (uniformMixState (fun x : Fin k → Bool => basisState x)) ρ =
      uniformMixState (fun x : Fin k → Bool => joinState (basisState x) ρ) := by
    apply DensityState.ext; ext a b
    simp only [joinState_mat, submatrix_apply, kroneckerMap_apply, uniformMixState_mat,
      Matrix.smul_apply, Matrix.sum_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => smul_mul_assoc _ _ _
  rw [hmax, hjoin_mix, CPTPChannel.applyState_uniformMixState]
  congr 1; funext x
  simp only [CPTPChannel.comp_applyState, ctrlUnitary_applyState_joinState_basisState]
  have hre : (CPTPChannel.reindex (splitBitsEquiv k ℓ)).applyState
      (joinState (basisState x) ((CPTPChannel.ofUnitary (U x)).applyState ρ)) =
      tensorState (basisState x) ((CPTPChannel.ofUnitary (U x)).applyState ρ) := by
    apply DensityState.ext; ext p q
    simp [CPTPChannel.reindex_applyState, reindexState_mat, joinState_mat]
  rw [hre]
  apply DensityState.ext; ext a b
  simp only [CPTPChannel.partialTraceLeft_applyState_mat, tensorState_mat]
  have htr : Cslib.Quantum.partialTraceLeft
      ((basisState x).mat ⊗ₖ ((CPTPChannel.ofUnitary (U x)).applyState ρ).mat) =
      (basisState x).mat.trace • ((CPTPChannel.ofUnitary (U x)).applyState ρ).mat := by
    ext i j
    simp only [partialTraceLeft_apply, kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.trace, Matrix.diag_apply, Finset.sum_mul]
  rw [htr, (basisState x).trace_eq_one, one_smul]

/-- Flipping a 1-qubit state with `Gate.not` complements its `true` measurement probability. -/
theorem measureFirstBit_not_true (ρ : QubitState 1) :
    (measureFirstBit (by omega) ((QProg.singleGate StdGate.not 0).eval.applyState ρ) true).toReal =
      1 - (measureFirstBit (by omega) ρ true).toReal := by
  have hsum : (measureFirstBit (by omega) ρ false).toReal +
      (measureFirstBit (by omega) ρ true).toReal = 1 := by
    have h1 : ∑ b : Bool, (measureFirstBit (by omega) ρ b).toReal = 1 := by
      have htsum := (measureFirstBit (by omega) ρ).tsum_coe
      rw [tsum_fintype] at htsum
      have hto : (∑ b : Bool, measureFirstBit (by omega) ρ b).toReal = 1 := by rw [htsum]; simp
      rw [ENNReal.toReal_sum (fun b _ => PMF.apply_ne_top _ b)] at hto
      exact hto
    simpa [Fintype.sum_bool, add_comm] using h1
  have hnot_eq : (QProg.singleGate StdGate.not 0).eval =
      CPTPChannel.reindex
        { toFun := fun z : Fin 1 → Bool => fun _ => !z 0
          invFun := fun z : Fin 1 → Bool => fun _ => !z 0
          left_inv := fun z => by ext i; rw [Subsingleton.elim i 0]; simp
          right_inv := fun z => by ext i; rw [Subsingleton.elim i 0]; simp } := by
    let emb : Fin 1 ↪ Fin 1 := ⟨![0], fun i j _ => Subsingleton.elim i j⟩
    let e : Equiv.Perm (Fin 1 → Bool) :=
      { toFun := fun z : Fin 1 → Bool => fun _ => !z 0
        invFun := fun z : Fin 1 → Bool => fun _ => !z 0
        left_inv := fun z => by ext i; rw [Subsingleton.elim i 0]; simp
        right_inv := fun z => by ext i; rw [Subsingleton.elim i 0]; simp }
    have hmat : (QProg.singleGate StdGate.not 0).eval = CPTPChannel.ofUnitary
        (equivUnitary e) := by
      rw [QProg.eval_singleGate, StdGate.toGate_not]
      congr 1
      apply Subtype.ext
      ext y x
      rw [PlacedGate.matrix_apply, equivUnitary_apply]
      have hcond : ∀ j : Fin 1, (¬∃ i : Fin 1, emb i = j) → y j = x j :=
        fun j hj => absurd ⟨0, Subsingleton.elim _ _⟩ hj
      have hcomp : ∀ z : Fin 1 → Bool, z ∘ emb = z := fun z => by
        ext i; rw [Subsingleton.elim i 0]; rfl
      change (if ∀ j : Fin 1, (¬∃ i : Fin 1, emb i = j) → y j = x j then
          (Gate.not : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (y ∘ emb) (x ∘ emb) else 0) = _
      rw [ite_eq_left_iff.mpr (fun h => absurd hcond h), hcomp, hcomp]
      change (Gate.ofPerm (Function.Involutive.toPerm (fun u : Fin 1 → Bool => fun _ => !u 0)
          (fun u => by funext i; fin_cases i; simp)) : Matrix _ _ ℂ) y x = _
      rw [Gate.ofPerm_apply]
      rfl
    rw [hmat, ofUnitary_equivUnitary]
  have hflip : measureFirstBit (by omega)
        ((QProg.singleGate StdGate.not 0).eval.applyState ρ) true =
      measureFirstBit (by omega) ρ false := by
    rw [hnot_eq, measureFirstBit_eq, measureFirstBit_eq, measureMap_apply, measureMap_apply]
    simp only [CPTPChannel.reindex_applyState, reindexState_mat, submatrix_apply,
      Equiv.coe_fn_symm_mk]
    have h1 : (fun x : Fin 1 → Bool => if true = x 0 then
        ENNReal.ofReal (ρ.mat (fun _ => !x 0) (fun _ => !x 0)).re else 0) =
        (fun x : Fin 1 → Bool => if x = (fun _ => true) then
          ENNReal.ofReal (ρ.mat (fun _ => false) (fun _ => false)).re else 0) := by
      funext x
      by_cases hx : x 0 = true
      · have hxe : x = fun _ => true := by ext i; rw [Subsingleton.elim i 0]; exact hx
        simp [hxe]
      · have hxe : x ≠ fun _ => true := fun h => hx (by rw [h])
        simp [Ne.symm hx, hxe]
    have h2 : (fun x : Fin 1 → Bool => if false = x 0 then
        ENNReal.ofReal (ρ.mat x x).re else 0) =
        (fun x : Fin 1 → Bool => if x = (fun _ => false) then
          ENNReal.ofReal (ρ.mat (fun _ => false) (fun _ => false)).re else 0) := by
      funext x
      by_cases hx : x 0 = false
      · have hxe : x = fun _ => false := by ext i; rw [Subsingleton.elim i 0]; exact hx
        simp [hxe]
      · have hxe : x ≠ fun _ => false := fun h => hx (by rw [h])
        simp [Ne.symm hx, hxe]
    change (∑ x : Fin 1 → Bool, if true = x 0 then
        ENNReal.ofReal (ρ.mat (fun _ => !x 0) (fun _ => !x 0)).re else 0) =
      ∑ x : Fin 1 → Bool, if false = x 0 then ENNReal.ofReal (ρ.mat x x).re else 0
    rw [h1, h2, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp
  rw [hflip]
  linarith

/-! ### Non-Uniform QPT Families and Oracle Adversaries -/

/-- A non-uniform quantum polynomial-time (QPT) channel family mapping `inQ n` qubits to `outQ n`
qubits, parameterized by a polynomial-width quantum advice state `advice n` and a polynomial-cost
concrete quantum program `prog n`. -/
structure QPTChannelFamily (inQ outQ : ℕ → ℕ) : Type where
  /-- Width of the non-uniform quantum advice register. -/
  adviceQ : ℕ → ℕ
  /-- Non-uniform quantum advice state for each security parameter `n`. -/
  advice : ∀ n, QubitState (adviceQ n)
  /-- Concrete quantum program acting on `(input, advice)`. -/
  prog : ∀ n, QProg (inQ n + adviceQ n) (outQ n)
  /-- Polynomial bound on the advice width. -/
  polyAdvice : PolynomiallyBounded adviceQ
  /-- Polynomial bound on the gate/operation cost. -/
  polyCost : PolynomiallyBounded (fun n => (prog n).cost)

namespace QPTChannelFamily

/-- Exact CPTP channel semantics of `F` at security parameter `n`. -/
noncomputable def run {inQ outQ : ℕ → ℕ} (F : QPTChannelFamily inQ outQ) (n : ℕ) :
    CPTPChannel (Fin (inQ n) → Bool) (Fin (outQ n) → Bool) :=
  (F.prog n).eval.comp
    ((CPTPChannel.reindex (splitBitsEquiv (inQ n) (F.adviceQ n)).symm).comp
      (CPTPChannel.appendAncilla (F.advice n)))

/-- Action of `F.run n` on an input state `ρ`. -/
theorem run_applyState {inQ outQ : ℕ → ℕ} (F : QPTChannelFamily inQ outQ) (n : ℕ)
    (ρ : QubitState (inQ n)) :
    (F.run n).applyState ρ = (F.prog n).eval.applyState (joinState ρ (F.advice n)) := by
  simp only [run, CPTPChannel.comp_applyState, CPTPChannel.appendAncilla_applyState,
    CPTPChannel.reindex_applyState]
  congr 1
  apply DensityState.ext; ext a b
  simp [joinState_mat, reindexState_mat]

end QPTChannelFamily

/-- A non-uniform QPT two-phase adaptive oracle adversary making `q₁ n` pre-challenge classical
queries to an oracle `O : qIn n → QubitState (qOut n)`, emitting a classical challenge input
`preOut n`, receiving a quantum challenge state on `chalIn n` qubits alongside its quantum state,
making `q₂ n` post-challenge oracle queries, and outputting a `finalOut n`-qubit state. -/
structure TwoPhaseOracleAdversary (qIn qOut preOut chalIn finalOut : ℕ → ℕ) : Type where
  /-- Number of pre-challenge oracle queries. -/
  q₁ : ℕ → ℕ
  /-- Number of post-challenge oracle queries. -/
  q₂ : ℕ → ℕ
  /-- Polynomial bound on pre-challenge query count. -/
  polyQ₁ : PolynomiallyBounded q₁
  /-- Polynomial bound on post-challenge query count. -/
  polyQ₂ : PolynomiallyBounded q₂
  /-- Internal quantum workspace width. -/
  stateQ : ℕ → ℕ
  /-- Polynomial bound on workspace width. -/
  polyState : PolynomiallyBounded stateQ
  /-- Initial workspace state (incorporating any non-uniform quantum advice). -/
  initState : ∀ n, QubitState (stateQ n)
  /-- Pre-challenge step preparing query `i` and residual workspace. -/
  preStep : ∀ n, Fin (q₁ n) → QProg (stateQ n) (qIn n + stateQ n)
  /-- Pre-challenge step merging oracle answer `i` into the workspace. -/
  preMerge : ∀ n, Fin (q₁ n) → QProg (qOut n + stateQ n) (stateQ n)
  /-- Final pre-challenge step outputting the classical challenge query and residual state `st`. -/
  preFinish : ∀ n, QProg (stateQ n) (preOut n + stateQ n)
  /-- First post-challenge step absorbing the challenge state together with `st`. -/
  postInit : ∀ n, QProg (chalIn n + stateQ n) (stateQ n)
  /-- Post-challenge step preparing query `j` and residual workspace. -/
  postStep : ∀ n, Fin (q₂ n) → QProg (stateQ n) (qIn n + stateQ n)
  /-- Post-challenge step merging oracle answer `j` into the workspace. -/
  postMerge : ∀ n, Fin (q₂ n) → QProg (qOut n + stateQ n) (stateQ n)
  /-- Final post-challenge step producing the output register. -/
  postFinish : ∀ n, QProg (stateQ n) (finalOut n)
  /-- Polynomial bound on the total gate/operation cost across both phases. -/
  polyCost : PolynomiallyBounded fun n =>
    (∑ i : Fin (q₁ n), ((preStep n i).cost + (preMerge n i).cost)) +
    (preFinish n).cost + (postInit n).cost +
    (∑ j : Fin (q₂ n), ((postStep n j).cost + (postMerge n j).cost)) +
    (postFinish n).cost

namespace TwoPhaseOracleAdversary

/-- Execute `k` consecutive oracle rounds `0, ..., k - 1` starting from `ρ`. -/
noncomputable def runRounds {qIn qOut stateQ : ℕ} :
    (k : ℕ) →
    (Fin k → QProg stateQ (qIn + stateQ)) →
    (Fin k → QProg (qOut + stateQ) stateQ) →
    (Fin k → (Fin qIn → Bool) → QubitState qOut) →
    QubitState stateQ → QubitState stateQ
  | 0, _, _, _, ρ => ρ
  | k + 1, step, merge, O, ρ =>
      let ρprev := runRounds k (fun i => step i.castSucc) (fun i => merge i.castSucc)
        (fun i => O i.castSucc) ρ
      let ρq := (step (Fin.last k)).eval.applyState ρprev
      let ρans := (classicalOracleStep (stateQ := stateQ) (O (Fin.last k))).applyState ρq
      (merge (Fin.last k)).eval.applyState ρans

@[simp]
theorem runRounds_zero {qIn qOut stateQ : ℕ}
    (step : Fin 0 → QProg stateQ (qIn + stateQ))
    (merge : Fin 0 → QProg (qOut + stateQ) stateQ)
    (O : Fin 0 → (Fin qIn → Bool) → QubitState qOut)
    (ρ : QubitState stateQ) :
    runRounds 0 step merge O ρ = ρ := by rfl

theorem runRounds_succ {qIn qOut stateQ : ℕ} (k : ℕ)
    (step : Fin (k + 1) → QProg stateQ (qIn + stateQ))
    (merge : Fin (k + 1) → QProg (qOut + stateQ) stateQ)
    (O : Fin (k + 1) → (Fin qIn → Bool) → QubitState qOut)
    (ρ : QubitState stateQ) :
    runRounds (k + 1) step merge O ρ =
      (merge (Fin.last k)).eval.applyState
        ((classicalOracleStep (stateQ := stateQ) (O (Fin.last k))).applyState
          ((step (Fin.last k)).eval.applyState
            (runRounds k (fun i => step i.castSucc) (fun i => merge i.castSucc)
              (fun i => O i.castSucc) ρ))) := by rfl

/-- Per-round trace-distance telescoping bound for `runRounds`. -/
theorem dist_runRounds_le {qIn qOut stateQ : ℕ} (k : ℕ)
    (step : Fin k → QProg stateQ (qIn + stateQ))
    (merge : Fin k → QProg (qOut + stateQ) stateQ)
    (O₁ O₂ : Fin k → (Fin qIn → Bool) → QubitState qOut)
    (ε : Fin k → ℝ) (hε : ∀ i x, (O₁ i x).dist (O₂ i x) ≤ ε i)
    (ρ₁ ρ₂ : QubitState stateQ) :
    (runRounds k step merge O₁ ρ₁).dist (runRounds k step merge O₂ ρ₂) ≤
      ρ₁.dist ρ₂ + ∑ i : Fin k, ε i := by
  induction k with
  | zero => simp [runRounds]
  | succ k ih =>
    simp only [runRounds, Fin.sum_univ_castSucc]
    let p₁ := runRounds k (fun i => step i.castSucc) (fun i => merge i.castSucc)
      (fun i => O₁ i.castSucc) ρ₁
    let p₂ := runRounds k (fun i => step i.castSucc) (fun i => merge i.castSucc)
      (fun i => O₂ i.castSucc) ρ₂
    have hih := ih (fun i => step i.castSucc) (fun i => merge i.castSucc)
      (fun i => O₁ i.castSucc) (fun i => O₂ i.castSucc) (fun i => ε i.castSucc)
      (fun i x => hε i.castSucc x)
    have h1 := CPTPChannel.traceDistance_le (merge (Fin.last k)).eval
      ((classicalOracleStep (stateQ := stateQ) (O₁ (Fin.last k))).applyState
        ((step (Fin.last k)).eval.applyState p₁))
      ((classicalOracleStep (stateQ := stateQ) (O₂ (Fin.last k))).applyState
        ((step (Fin.last k)).eval.applyState p₂))
    have htri := DensityState.dist_triangle
      ((classicalOracleStep (stateQ := stateQ) (O₁ (Fin.last k))).applyState
        ((step (Fin.last k)).eval.applyState p₁))
      ((classicalOracleStep (stateQ := stateQ) (O₁ (Fin.last k))).applyState
        ((step (Fin.last k)).eval.applyState p₂))
      ((classicalOracleStep (stateQ := stateQ) (O₂ (Fin.last k))).applyState
        ((step (Fin.last k)).eval.applyState p₂))
    have h2 := (CPTPChannel.traceDistance_le
      (classicalOracleStep (stateQ := stateQ) (O₁ (Fin.last k)))
      ((step (Fin.last k)).eval.applyState p₁) ((step (Fin.last k)).eval.applyState p₂)).trans
      (CPTPChannel.traceDistance_le (step (Fin.last k)).eval p₁ p₂)
    have h3 := classicalOracleStep_dist_le (stateQ := stateQ) (O₁ (Fin.last k)) (O₂ (Fin.last k))
      (hε (Fin.last k)) ((step (Fin.last k)).eval.applyState p₂)
    linarith

/-- Execute a `TwoPhaseOracleAdversary` with per-query pre/post oracles `Opre`, `Opost` and
challenge oracle `chal`. -/
noncomputable def runTwoPhaseSeq {qIn qOut preOut chalIn finalOut : ℕ → ℕ}
    (A : TwoPhaseOracleAdversary qIn qOut preOut chalIn finalOut) (n : ℕ)
    (Opre : Fin (A.q₁ n) → (Fin (qIn n) → Bool) → QubitState (qOut n))
    (chal : (Fin (preOut n) → Bool) → QubitState (chalIn n))
    (Opost : Fin (A.q₂ n) → (Fin (qIn n) → Bool) → QubitState (qOut n)) :
    QubitState (finalOut n) :=
  let st₁ := runRounds (A.q₁ n) (A.preStep n) (A.preMerge n) Opre (A.initState n)
  let preOutSt := (A.preFinish n).eval.applyState st₁
  let chalSt := (classicalOracleStep (stateQ := A.stateQ n) chal).applyState preOutSt
  let st₂ := (A.postInit n).eval.applyState chalSt
  let st₃ := runRounds (A.q₂ n) (A.postStep n) (A.postMerge n) Opost st₂
  (A.postFinish n).eval.applyState st₃

/-- Unfolding equation for `runTwoPhaseSeq`. -/
theorem runTwoPhaseSeq_eq {qIn qOut preOut chalIn finalOut : ℕ → ℕ}
    (A : TwoPhaseOracleAdversary qIn qOut preOut chalIn finalOut) (n : ℕ)
    (Opre : Fin (A.q₁ n) → (Fin (qIn n) → Bool) → QubitState (qOut n))
    (chal : (Fin (preOut n) → Bool) → QubitState (chalIn n))
    (Opost : Fin (A.q₂ n) → (Fin (qIn n) → Bool) → QubitState (qOut n)) :
    A.runTwoPhaseSeq n Opre chal Opost =
      (A.postFinish n).eval.applyState
        (runRounds (A.q₂ n) (A.postStep n) (A.postMerge n) Opost
          ((A.postInit n).eval.applyState
            ((classicalOracleStep (stateQ := A.stateQ n) chal).applyState
              ((A.preFinish n).eval.applyState
                (runRounds (A.q₁ n) (A.preStep n) (A.preMerge n) Opre (A.initState n)))))) := by
  rfl

/-- Execute a `TwoPhaseOracleAdversary` with a single stationary oracle `O` across both phases
and challenge oracle `chal`. -/
noncomputable def runTwoPhase {qIn qOut preOut chalIn finalOut : ℕ → ℕ}
    (A : TwoPhaseOracleAdversary qIn qOut preOut chalIn finalOut) (n : ℕ)
    (O : (Fin (qIn n) → Bool) → QubitState (qOut n))
    (chal : (Fin (preOut n) → Bool) → QubitState (chalIn n)) :
    QubitState (finalOut n) :=
  A.runTwoPhaseSeq n (fun _ => O) chal (fun _ => O)

/-- Unfolding equation for `runTwoPhase`. -/
theorem runTwoPhase_eq {qIn qOut preOut chalIn finalOut : ℕ → ℕ}
    (A : TwoPhaseOracleAdversary qIn qOut preOut chalIn finalOut) (n : ℕ)
    (O : (Fin (qIn n) → Bool) → QubitState (qOut n))
    (chal : (Fin (preOut n) → Bool) → QubitState (chalIn n)) :
    A.runTwoPhase n O chal = A.runTwoPhaseSeq n (fun _ => O) chal (fun _ => O) := by
  rfl

/-- Per-query trace-distance telescoping bound for `runTwoPhaseSeq`. -/
theorem dist_runTwoPhaseSeq_le {qIn qOut preOut chalIn finalOut : ℕ → ℕ}
    (A : TwoPhaseOracleAdversary qIn qOut preOut chalIn finalOut) (n : ℕ)
    (Opre₁ Opre₂ : Fin (A.q₁ n) → (Fin (qIn n) → Bool) → QubitState (qOut n))
    (chal₁ chal₂ : (Fin (preOut n) → Bool) → QubitState (chalIn n))
    (Opost₁ Opost₂ : Fin (A.q₂ n) → (Fin (qIn n) → Bool) → QubitState (qOut n))
    (εpre : Fin (A.q₁ n) → ℝ) (εc : ℝ) (εpost : Fin (A.q₂ n) → ℝ)
    (hpre : ∀ i x, (Opre₁ i x).dist (Opre₂ i x) ≤ εpre i)
    (hchal : ∀ y, (chal₁ y).dist (chal₂ y) ≤ εc)
    (hpost : ∀ j x, (Opost₁ j x).dist (Opost₂ j x) ≤ εpost j) :
    (A.runTwoPhaseSeq n Opre₁ chal₁ Opost₁).dist (A.runTwoPhaseSeq n Opre₂ chal₂ Opost₂) ≤
      (∑ i : Fin (A.q₁ n), εpre i) + εc + (∑ j : Fin (A.q₂ n), εpost j) := by
  simp only [runTwoPhaseSeq]
  have h1 := dist_runRounds_le (A.q₁ n) (A.preStep n) (A.preMerge n) Opre₁ Opre₂ εpre hpre
    (A.initState n) (A.initState n)
  rw [DensityState.dist_self, zero_add] at h1
  set st₁A := runRounds (A.q₁ n) (A.preStep n) (A.preMerge n) Opre₁ (A.initState n)
  set st₁B := runRounds (A.q₁ n) (A.preStep n) (A.preMerge n) Opre₂ (A.initState n)
  have h2 : ((classicalOracleStep (stateQ := A.stateQ n) chal₁).applyState
        ((A.preFinish n).eval.applyState st₁A)).dist
      ((classicalOracleStep (stateQ := A.stateQ n) chal₂).applyState
        ((A.preFinish n).eval.applyState st₁B)) ≤ (∑ i, εpre i) + εc := by
    have htri := DensityState.dist_triangle
      ((classicalOracleStep (stateQ := A.stateQ n) chal₁).applyState
        ((A.preFinish n).eval.applyState st₁A))
      ((classicalOracleStep (stateQ := A.stateQ n) chal₁).applyState
        ((A.preFinish n).eval.applyState st₁B))
      ((classicalOracleStep (stateQ := A.stateQ n) chal₂).applyState
        ((A.preFinish n).eval.applyState st₁B))
    have hL := (CPTPChannel.traceDistance_le
      (classicalOracleStep (stateQ := A.stateQ n) chal₁) _ _).trans
      ((CPTPChannel.traceDistance_le (A.preFinish n).eval st₁A st₁B).trans h1)
    have hR := classicalOracleStep_dist_le (stateQ := A.stateQ n) chal₁ chal₂ hchal
      ((A.preFinish n).eval.applyState st₁B)
    linarith
  have h3 := (CPTPChannel.traceDistance_le (A.postInit n).eval _ _).trans h2
  have h4 := dist_runRounds_le (A.q₂ n) (A.postStep n) (A.postMerge n) Opost₁ Opost₂ εpost hpost
    ((A.postInit n).eval.applyState ((classicalOracleStep (stateQ := A.stateQ n) chal₁).applyState
      ((A.preFinish n).eval.applyState st₁A)))
    ((A.postInit n).eval.applyState ((classicalOracleStep (stateQ := A.stateQ n) chal₂).applyState
      ((A.preFinish n).eval.applyState st₁B)))
  have h5 := CPTPChannel.traceDistance_le (A.postFinish n).eval
    (runRounds (A.q₂ n) (A.postStep n) (A.postMerge n) Opost₁
      ((A.postInit n).eval.applyState ((classicalOracleStep (stateQ := A.stateQ n) chal₁).applyState
        ((A.preFinish n).eval.applyState st₁A))))
    (runRounds (A.q₂ n) (A.postStep n) (A.postMerge n) Opost₂
      ((A.postInit n).eval.applyState ((classicalOracleStep (stateQ := A.stateQ n) chal₂).applyState
        ((A.preFinish n).eval.applyState st₁B))))
  linarith

/-- Stationary-oracle trace-distance telescoping bound for `runTwoPhase`. -/
theorem dist_runTwoPhase_le {qIn qOut preOut chalIn finalOut : ℕ → ℕ}
    (A : TwoPhaseOracleAdversary qIn qOut preOut chalIn finalOut) (n : ℕ)
    (O₁ O₂ : (Fin (qIn n) → Bool) → QubitState (qOut n))
    (chal₁ chal₂ : (Fin (preOut n) → Bool) → QubitState (chalIn n))
    (εO εc : ℝ) (hO : ∀ x, (O₁ x).dist (O₂ x) ≤ εO)
    (hchal : ∀ y, (chal₁ y).dist (chal₂ y) ≤ εc) :
    (A.runTwoPhase n O₁ chal₁).dist (A.runTwoPhase n O₂ chal₂) ≤
      ((A.q₁ n + A.q₂ n : ℕ) : ℝ) * εO + εc := by
  rw [runTwoPhase, runTwoPhase]
  have h := A.dist_runTwoPhaseSeq_le n (fun _ => O₁) (fun _ => O₂) chal₁ chal₂
    (fun _ => O₁) (fun _ => O₂) (fun _ => εO) εc (fun _ => εO)
    (fun _ x => hO x) hchal (fun _ x => hO x)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  push_cast
  linarith

/-- Flip the output bit of a 1-bit `TwoPhaseOracleAdversary` by appending a single `NOT` gate. -/
noncomputable def flipOutput {qIn qOut preOut chalIn : ℕ → ℕ}
    (A : TwoPhaseOracleAdversary qIn qOut preOut chalIn (fun _ => 1)) :
    TwoPhaseOracleAdversary qIn qOut preOut chalIn (fun _ => 1) where
  q₁ := A.q₁
  q₂ := A.q₂
  polyQ₁ := A.polyQ₁
  polyQ₂ := A.polyQ₂
  stateQ := A.stateQ
  polyState := A.polyState
  initState := A.initState
  preStep := A.preStep
  preMerge := A.preMerge
  preFinish := A.preFinish
  postInit := A.postInit
  postStep := A.postStep
  postMerge := A.postMerge
  postFinish n := (A.postFinish n).comp (QProg.singleGate StdGate.not 0)
  polyCost := by
    refine (A.polyCost.add (PolynomiallyBounded.const 1)).mono_of_le fun n => ?_
    simp only [QProg.cost_comp, QProg.cost_singleGate]
    omega

/-- Output state of `A.flipOutput` is `NOT` applied to `A.runTwoPhase`. -/
theorem runTwoPhase_flipOutput {qIn qOut preOut chalIn : ℕ → ℕ}
    (A : TwoPhaseOracleAdversary qIn qOut preOut chalIn (fun _ => 1)) (n : ℕ)
    (O : (Fin (qIn n) → Bool) → QubitState (qOut n))
    (chal : (Fin (preOut n) → Bool) → QubitState (chalIn n)) :
    A.flipOutput.runTwoPhase n O chal =
      (QProg.singleGate StdGate.not 0).eval.applyState (A.runTwoPhase n O chal) := by
  simp only [flipOutput, runTwoPhase, runTwoPhaseSeq, QProg.eval_comp]
  exact CPTPChannel.comp_applyState _ _ _

/-- Concrete `QProg` executing `k` oracle rounds when each round's oracle is implemented by
`PO i : QProg qIn qOut`. -/
def compileRounds {qIn qOut stateQ : ℕ} :
    (k : ℕ) →
    (Fin k → QProg stateQ (qIn + stateQ)) →
    (Fin k → QProg (qOut + stateQ) stateQ) →
    (Fin k → QProg qIn qOut) →
    QProg stateQ stateQ
  | 0, _, _, _ => QProg.id stateQ
  | k + 1, step, merge, PO =>
      (compileRounds k (fun i => step i.castSucc) (fun i => merge i.castSucc)
        (fun i => PO i.castSucc)).comp
        ((step (Fin.last k)).comp
          ((((QProg.dephase qIn).comp (PO (Fin.last k))).onLeft stateQ).comp
            (merge (Fin.last k))))

/-- Exact operation cost of `compileRounds`. -/
theorem cost_compileRounds {qIn qOut stateQ : ℕ} (k : ℕ)
    (step : Fin k → QProg stateQ (qIn + stateQ))
    (merge : Fin k → QProg (qOut + stateQ) stateQ)
    (PO : Fin k → QProg qIn qOut) :
    (compileRounds k step merge PO).cost =
      ∑ i : Fin k, ((step i).cost + qIn + (PO i).cost + (merge i).cost) := by
  induction k with
  | zero => simp [compileRounds]
  | succ k ih =>
    simp only [compileRounds, QProg.cost_comp, QProg.cost_onLeft, QProg.cost_dephase,
      ih (fun i => step i.castSucc) (fun i => merge i.castSucc) (fun i => PO i.castSucc),
      Fin.sum_univ_castSucc]
    omega

/-- Compiled oracle rounds match `runRounds` exactly on any input state `ρ`. -/
theorem eval_compileRounds_applyState {qIn qOut stateQ : ℕ} (k : ℕ)
    (step : Fin k → QProg stateQ (qIn + stateQ))
    (merge : Fin k → QProg (qOut + stateQ) stateQ)
    (PO : Fin k → QProg qIn qOut)
    (O : Fin k → (Fin qIn → Bool) → QubitState qOut)
    (hO : ∀ i x, (PO i).eval.applyState (basisState x) = O i x)
    (ρ : QubitState stateQ) :
    (compileRounds k step merge PO).eval.applyState ρ =
      runRounds k step merge O ρ := by
  induction k with
  | zero => simp [compileRounds, runRounds]
  | succ k ih =>
    simp only [compileRounds, runRounds, QProg.eval_comp, CPTPChannel.comp_applyState]
    rw [ih (fun i => step i.castSucc) (fun i => merge i.castSucc) (fun i => PO i.castSucc)
      (fun i => O i.castSucc) (fun i x => hO i.castSucc x)]
    have hstep := QProg.eval_dephase_comp_onLeft_eq_classicalOracleStep (stateQ := stateQ)
      (PO (Fin.last k)) (O (Fin.last k)) (hO (Fin.last k))
    rw [hstep]

end TwoPhaseOracleAdversary

/-- A non-uniform QPT quantum oracle adversary making `q n` queries to an arbitrary unitary
`U ∈ U(2^{uQ n})` (Definition 4.2, `main.tex` L672–675). -/
structure UnitaryOracleAdversary (uQ : ℕ → ℕ) : Type where
  /-- Number of unitary oracle queries. -/
  q : ℕ → ℕ
  /-- Polynomial bound on query count. -/
  polyQ : PolynomiallyBounded q
  /-- Internal quantum workspace width. -/
  stateQ : ℕ → ℕ
  /-- Polynomial bound on workspace width. -/
  polyState : PolynomiallyBounded stateQ
  /-- Initial workspace state (including any non-uniform quantum advice). -/
  initState : ∀ n, QubitState (stateQ n)
  /-- Step `i` preparing the `uQ n`-qubit unitary query and residual state. -/
  step : ∀ n, Fin (q n) → QProg (stateQ n) (uQ n + stateQ n)
  /-- Step `i` absorbing the unitary query output into the workspace. -/
  merge : ∀ n, Fin (q n) → QProg (uQ n + stateQ n) (stateQ n)
  /-- Final measurement-preparation step outputting 1 decision qubit. -/
  finish : ∀ n, QProg (stateQ n) 1
  /-- Polynomial bound on total gate/operation cost. -/
  polyCost : PolynomiallyBounded fun n =>
    (∑ i : Fin (q n), ((step n i).cost + (merge n i).cost)) + (finish n).cost

namespace UnitaryOracleAdversary

/-- Apply unitary `U` on the left `uQ` qubits and identity on `stateQ` right qubits. -/
noncomputable def unitaryQueryChannel {uQ stateQ : ℕ}
    (U : unitaryGroup (Fin uQ → Bool) ℂ) :
    CPTPChannel (Fin (uQ + stateQ) → Bool) (Fin (uQ + stateQ) → Bool) :=
  (CPTPChannel.reindex (splitBitsEquiv uQ stateQ).symm).comp
    (((CPTPChannel.ofUnitary U).onLeft (Fin stateQ → Bool)).comp
      (CPTPChannel.reindex (splitBitsEquiv uQ stateQ)))

/-- Execute `k` unitary oracle rounds `0, ..., k - 1`. -/
noncomputable def runUnitaryRounds {uQ stateQ : ℕ} :
    (k : ℕ) →
    (Fin k → QProg stateQ (uQ + stateQ)) →
    (Fin k → QProg (uQ + stateQ) stateQ) →
    unitaryGroup (Fin uQ → Bool) ℂ →
    QubitState stateQ → QubitState stateQ
  | 0, _, _, _, ρ => ρ
  | k + 1, step, merge, U, ρ =>
      let ρprev := runUnitaryRounds k (fun i => step i.castSucc) (fun i => merge i.castSucc) U ρ
      let ρq := (step (Fin.last k)).eval.applyState ρprev
      let ρu := (unitaryQueryChannel (stateQ := stateQ) U).applyState ρq
      (merge (Fin.last k)).eval.applyState ρu

/-- Final 1-qubit state produced by `A` with oracle `U`. -/
noncomputable def runUnitaryOracle {uQ : ℕ → ℕ} (A : UnitaryOracleAdversary uQ) (n : ℕ)
    (U : unitaryGroup (Fin (uQ n) → Bool) ℂ) : QubitState 1 :=
  (A.finish n).eval.applyState
    (runUnitaryRounds (A.q n) (A.step n) (A.merge n) U (A.initState n))

/-- Acceptance probability `Pr[A^U → 1]`. -/
noncomputable def succProb {uQ : ℕ → ℕ} (A : UnitaryOracleAdversary uQ) (n : ℕ)
    (U : unitaryGroup (Fin (uQ n) → Bool) ℂ) : ℝ :=
  (measureFirstBit (by omega) (A.runUnitaryOracle n U) true).toReal

/-- Acceptance probability `U ↦ Pr[A^U → 1]` is continuous on the compact unitary group. -/
theorem continuous_succProb {uQ : ℕ → ℕ} (A : UnitaryOracleAdversary uQ) (n : ℕ) :
    Continuous (A.succProb n) := by
  have hlin : ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
      (Φ : CPTPChannel α β), Continuous (Φ.toLinearMap : Matrix α α ℂ → Matrix β β ℂ) :=
    fun Φ => LinearMap.continuous_of_finiteDimensional Φ.toLinearMap
  have hstep : ∀ {d s : ℕ} (k : ℕ)
      (st : Fin k → QProg s (d + s)) (mg : Fin k → QProg (d + s) s) (ρ : QubitState s),
      Continuous (fun U : unitaryGroup (Fin d → Bool) ℂ =>
        (runUnitaryRounds k st mg U ρ).mat) := by
    intro d s k st mg ρ
    induction k with
    | zero =>
      change Continuous (fun _ : unitaryGroup (Fin d → Bool) ℂ => ρ.mat)
      exact continuous_const
    | succ k ih =>
      have hprev := ih (fun i => st i.castSucc) (fun i => mg i.castSucc)
      have hq : Continuous (fun U : unitaryGroup (Fin d → Bool) ℂ =>
          ((st (Fin.last k)).eval.applyState
            (runUnitaryRounds k (fun i => st i.castSucc) (fun i => mg i.castSucc) U ρ)).mat) := by
        simp_rw [CPTPChannel.applyState_mat]
        exact (hlin (st (Fin.last k)).eval).comp hprev
      have hu : Continuous (fun U : unitaryGroup (Fin d → Bool) ℂ =>
          ((unitaryQueryChannel (stateQ := s) U).applyState
            ((st (Fin.last k)).eval.applyState
              (runUnitaryRounds k (fun i => st i.castSucc)
                (fun i => mg i.castSucc) U ρ))).mat) := by
        refine continuous_matrix fun a b => ?_
        have hval : ∀ U : unitaryGroup (Fin d → Bool) ℂ,
            ((unitaryQueryChannel (stateQ := s) U).applyState
              ((st (Fin.last k)).eval.applyState
                (runUnitaryRounds k (fun i => st i.castSucc) (fun i => mg i.castSucc) U ρ))).mat
              a b =
            ∑ y : Fin d → Bool, ∑ z : Fin d → Bool,
              U.val (splitBitsEquiv d s a).1 z *
                ((st (Fin.last k)).eval.applyState
                  (runUnitaryRounds k (fun i => st i.castSucc) (fun i => mg i.castSucc) U ρ)).mat
                  ((splitBitsEquiv d s).symm (z, (splitBitsEquiv d s a).2))
                  ((splitBitsEquiv d s).symm (y, (splitBitsEquiv d s b).2)) *
                star (U.val (splitBitsEquiv d s b).1 y) := by
          intro U
          simp only [unitaryQueryChannel, CPTPChannel.applyState_mat, CPTPChannel.comp_toLinearMap,
            LinearMap.comp_apply, CPTPChannel.reindex_toLinearMap_apply,
            CPTPChannel.onLeft_toLinearMap_apply, CPTPChannel.ofUnitary_toLinearMap,
            Equiv.symm_symm, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply,
            Finset.sum_mul]
        have hcsum : ∀ {ι : Type} (s : Finset ι)
            (f : ι → unitaryGroup (Fin d → Bool) ℂ → ℂ),
            (∀ i ∈ s, Continuous (f i)) → Continuous (fun U => ∑ i ∈ s, f i U) := by
          intro ι s f hf
          classical
          induction s using Finset.induction_on with
          | empty => simpa using continuous_const
          | insert x t hx ih =>
            have h1 : (fun U => ∑ i ∈ insert x t, f i U) =
                fun U => f x U + ∑ i ∈ t, f i U := by
              funext U; exact Finset.sum_insert hx
            rw [h1]
            exact (hf x (Finset.mem_insert_self x t)).add
              (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
        simp_rw [hval]
        refine hcsum _ _ fun y _ => hcsum _ _ fun z _ => ?_
        have hU1 : Continuous (fun U : unitaryGroup (Fin d → Bool) ℂ =>
            U.val (splitBitsEquiv d s a).1 z) :=
          ((continuous_apply z).comp ((continuous_apply (splitBitsEquiv d s a).1).comp
            continuous_subtype_val))
        have hU2 : Continuous (fun U : unitaryGroup (Fin d → Bool) ℂ =>
            star (U.val (splitBitsEquiv d s b).1 y)) :=
          continuous_star.comp ((continuous_apply y).comp
            ((continuous_apply (splitBitsEquiv d s b).1).comp continuous_subtype_val))
        have hM : Continuous (fun U : unitaryGroup (Fin d → Bool) ℂ =>
            ((st (Fin.last k)).eval.applyState
              (runUnitaryRounds k (fun i => st i.castSucc) (fun i => mg i.castSucc) U ρ)).mat
              ((splitBitsEquiv d s).symm (z, (splitBitsEquiv d s a).2))
              ((splitBitsEquiv d s).symm (y, (splitBitsEquiv d s b).2))) :=
          (continuous_apply _).comp ((continuous_apply _).comp hq)
        exact (hU1.mul hM).mul hU2
      simp only [runUnitaryRounds, CPTPChannel.applyState_mat]
      exact (hlin (mg (Fin.last k)).eval).comp (by simpa [CPTPChannel.applyState_mat] using hu)
  have hfin : Continuous (fun U : unitaryGroup (Fin (uQ n) → Bool) ℂ =>
      (A.runUnitaryOracle n U).mat) := by
    simp only [runUnitaryOracle, CPTPChannel.applyState_mat]
    exact (hlin (A.finish n).eval).comp (hstep (A.q n) (A.step n) (A.merge n) (A.initState n))
  have hprob : ∀ U : unitaryGroup (Fin (uQ n) → Bool) ℂ,
      A.succProb n U = ((A.runUnitaryOracle n U).mat (fun _ => true) (fun _ => true)).re := by
    intro U
    rw [succProb, measureFirstBit_eq, measureMap_apply]
    have hsingle : (∑ x : Fin 1 → Bool, if true = x 0 then
        ENNReal.ofReal ((A.runUnitaryOracle n U).mat x x).re else 0) =
        ENNReal.ofReal ((A.runUnitaryOracle n U).mat (fun _ => true) (fun _ => true)).re := by
      rw [Finset.sum_eq_single (fun _ : Fin 1 => true)]
      · simp
      · intro x _ hx
        have h0 : true ≠ x 0 := fun h => hx (by ext i; rw [Subsingleton.elim i 0]; exact h.symm)
        simp [h0]
      · intro h; exact absurd (Finset.mem_univ _) h
    change (∑ x : Fin 1 → Bool, if true = x 0 then
        ENNReal.ofReal ((A.runUnitaryOracle n U).mat x x).re else 0).toReal = _
    rw [hsingle, ENNReal.toReal_ofReal]
    simpa [POVM.densityProb_basis] using
      POVM.basis.densityProb_nonneg (A.runUnitaryOracle n U).posSemidef (fun _ => true)
  rw [show A.succProb n = fun U => ((A.runUnitaryOracle n U).mat (fun _ => true)
      (fun _ => true)).re from funext hprob]
  exact Complex.continuous_re.comp ((continuous_apply _).comp ((continuous_apply _).comp hfin))

/-- Equation lemma for `unitaryQueryChannel`. -/
theorem unitaryQueryChannel_eq {uQ stateQ : ℕ} (U : unitaryGroup (Fin uQ → Bool) ℂ) :
    unitaryQueryChannel (stateQ := stateQ) U =
      (CPTPChannel.reindex (splitBitsEquiv uQ stateQ).symm).comp
        (((CPTPChannel.ofUnitary U).onLeft (Fin stateQ → Bool)).comp
          (CPTPChannel.reindex (splitBitsEquiv uQ stateQ))) := by
  rfl

/-- Base unfolding of `runUnitaryRounds` at `k = 0`. -/
theorem runUnitaryRounds_zero {uQ stateQ : ℕ}
    (step : Fin 0 → QProg stateQ (uQ + stateQ))
    (merge : Fin 0 → QProg (uQ + stateQ) stateQ)
    (U : unitaryGroup (Fin uQ → Bool) ℂ) (ρ : QubitState stateQ) :
    runUnitaryRounds 0 step merge U ρ = ρ := by
  rfl

/-- Recursive unfolding of `runUnitaryRounds` at `k + 1`. -/
theorem runUnitaryRounds_succ {uQ stateQ : ℕ} (k : ℕ)
    (step : Fin (k + 1) → QProg stateQ (uQ + stateQ))
    (merge : Fin (k + 1) → QProg (uQ + stateQ) stateQ)
    (U : unitaryGroup (Fin uQ → Bool) ℂ) (ρ : QubitState stateQ) :
    runUnitaryRounds (k + 1) step merge U ρ =
      (merge (Fin.last k)).eval.applyState
        ((unitaryQueryChannel (stateQ := stateQ) U).applyState
          ((step (Fin.last k)).eval.applyState
            (runUnitaryRounds k (fun i => step i.castSucc) (fun i => merge i.castSucc) U ρ))) := by
  rfl

/-- Equation lemma for `runUnitaryOracle`. -/
theorem runUnitaryOracle_eq {uQ : ℕ → ℕ} (A : UnitaryOracleAdversary uQ) (n : ℕ)
    (U : unitaryGroup (Fin (uQ n) → Bool) ℂ) :
    A.runUnitaryOracle n U =
      (A.finish n).eval.applyState
        (runUnitaryRounds (A.q n) (A.step n) (A.merge n) U (A.initState n)) := by
  rfl

/-- Equation lemma for `succProb`. -/
theorem succProb_eq {uQ : ℕ → ℕ} (A : UnitaryOracleAdversary uQ) (n : ℕ)
    (U : unitaryGroup (Fin (uQ n) → Bool) ℂ) :
    A.succProb n U = (measureFirstBit (by omega) (A.runUnitaryOracle n U) true).toReal := by
  rfl

end UnitaryOracleAdversary

end

end Papers.arxiv_2605_27647
