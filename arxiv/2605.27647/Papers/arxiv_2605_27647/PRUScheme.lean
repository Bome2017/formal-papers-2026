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

public import Papers.arxiv_2605_27647.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Normal-Form Pseudorandom Symmetric Encryption from Pseudorandom Unitaries

Unconditional Lean 4 proof (under standard Lean axioms) of the folklore / Ananth–Qian–Yuen
(`C:AnaQiaYue22`) construction invoked in `main.tex` (L307, L742): pseudorandom unitaries imply a
normal-form, pseudorandom (hence reusable IND-CPA) symmetric encryption scheme for any polynomial
message length `ℓ_m(λ)`.

## Construction

Given a pseudorandom unitary family `{U_k}_{k ∈ {0,1}^λ}` on `ℓ_m(λ) + λ` qubits:
* `Gen(1^λ)` samples a uniform key `k ← {0,1}^λ` and outputs `(k, k)` (normal form).
* `Enc(1^λ, k, m)` outputs `U_k (|m⟩⟨m| ⊗ I / 2^λ) U_k†`.
* `Dec(1^λ, k, ρ)` applies `U_k†`, traces out the `λ`-qubit randomness register, and measures `m`.

## Main definitions

* `reindexUnitary`: transport a unitary matrix along a qubit-width equality `d₁ = d₂`.
* `pruEncScheme`: normal-form symmetric encryption scheme built from a `PseudorandomUnitary`.

## Main results

* `pruEncScheme_isCorrect`, `pruEncScheme_isNormalForm`: exact correctness and normal form.
* `haar_oneTimePad_indist`: information-theoretic Haar-random unitary bound `≤ 2(q₁ + q₂) / 2^n`.
* `pruEncScheme_isPseudorandom`, `normalForm_pseudorandom_ske_of_pru`: unconditional
  pseudorandomness (and hence reusable IND-CPA security) from PRU security.
-/

namespace Papers.arxiv_2605_27647

open scoped Matrix ComplexOrder BigOperators NNReal ENNReal
open Matrix Cslib Cslib.Quantum Cslib.Crypto Cslib.Probability

public section

/-! ### Unitary Transport Along Width Equalities -/

/-- Transport a unitary matrix `V ∈ U(2^{d₁})` along a qubit-count equality `h : d₁ = d₂`. -/
noncomputable def reindexUnitary {d₁ d₂ : ℕ} (h : d₁ = d₂)
    (V : unitaryGroup (Fin d₁ → Bool) ℂ) : unitaryGroup (Fin d₂ → Bool) ℂ :=
  ⟨V.val.submatrix (bitEquiv (finCongr h)).symm (bitEquiv (finCongr h)).symm, by
    rw [Matrix.mem_unitaryGroup_iff']
    ext a b
    have hU := Matrix.mem_unitaryGroup_iff'.mp V.2
    simp only [Matrix.mul_apply, Matrix.star_apply, submatrix_apply, Matrix.one_apply]
    rw [Fintype.sum_equiv (bitEquiv (finCongr h)).symm _
      (fun y => star (V.val y ((bitEquiv (finCongr h)).symm a)) *
        V.val y ((bitEquiv (finCongr h)).symm b)) (fun _ => rfl)]
    have hval := congrFun (congrFun hU ((bitEquiv (finCongr h)).symm a))
      ((bitEquiv (finCongr h)).symm b)
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, Equiv.apply_eq_iff_eq] at hval
    simpa [Equiv.apply_eq_iff_eq] using hval⟩

/-- Channel conjugation identity for `reindexUnitary`. -/
theorem ofUnitary_reindexUnitary {d₁ d₂ : ℕ} (h : d₁ = d₂)
    (V : unitaryGroup (Fin d₁ → Bool) ℂ) :
    CPTPChannel.ofUnitary (reindexUnitary h V) =
      (CPTPChannel.reindex (bitEquiv (finCongr h))).comp
        ((CPTPChannel.ofUnitary V).comp
          (CPTPChannel.reindex (bitEquiv (finCongr h)).symm)) := by
  apply CPTPChannel.ext; ext M a b
  simp only [CPTPChannel.ofUnitary_toLinearMap, CPTPChannel.comp_toLinearMap, LinearMap.comp_apply,
    CPTPChannel.reindex_toLinearMap_apply, Equiv.symm_symm, reindexUnitary, Matrix.mul_apply,
    conjTranspose_apply, submatrix_apply]
  refine Fintype.sum_equiv (bitEquiv (finCongr h)).symm _ _ fun y => ?_
  congr 1
  refine Fintype.sum_equiv (bitEquiv (finCongr h)).symm _ _ fun x => ?_
  simp

/-- Transporting a unitary along `rfl` is the identity. -/
theorem reindexUnitary_refl {d : ℕ} (V : unitaryGroup (Fin d → Bool) ℂ) :
    reindexUnitary rfl V = V := by
  apply Subtype.ext; ext a b
  have hre : ∀ z : Fin d → Bool, (bitEquiv (Equiv.refl (Fin d))).symm z = z := fun z => by
    ext i; rw [bitEquiv_symm_apply]; rfl
  simp [reindexUnitary, hre]

/-- Inverse commutes with `reindexUnitary`. -/
theorem reindexUnitary_inv {d₁ d₂ : ℕ} (h : d₁ = d₂) (V : unitaryGroup (Fin d₁ → Bool) ℂ) :
    (reindexUnitary h V)⁻¹ = reindexUnitary h V⁻¹ := by
  apply Subtype.ext; ext a b
  change (reindexUnitary h V).valᴴ a b = (V.valᴴ).submatrix _ _ a b
  simp [reindexUnitary, conjTranspose_apply]

/-- Controlled unitary transported across a target-register width equality `h : d₁ = d₂`. -/
theorem reindex_ctrlUnitary_applyState {k d₁ d₂ : ℕ} (h : d₁ = d₂)
    (U : (Fin k → Bool) → unitaryGroup (Fin d₁ → Bool) ℂ)
    (x : Fin k → Bool) (ρ : QubitState d₂) :
    (((QProg.reindex (finCongr (by rw [h] : k + d₁ = k + d₂))).eval).comp
      ((CPTPChannel.ofUnitary (ctrlUnitary U)).comp
        (QProg.reindex (finCongr (by rw [h] : k + d₂ = k + d₁))).eval)).applyState
        (joinState (basisState x) ρ) =
      joinState (basisState x) ((CPTPChannel.ofUnitary (reindexUnitary h (U x))).applyState ρ) := by
  subst h
  have hre : ∀ {m : ℕ} (z : Fin m → Bool), (bitEquiv (Equiv.refl (Fin m))).symm z = z := fun z => by
    ext i; rw [bitEquiv_symm_apply]; rfl
  have hid : ∀ {m : ℕ} (σ : QubitState m),
      (QProg.reindex (finCongr (rfl : m = m))).eval.applyState σ = σ := fun σ => by
    apply DensityState.ext; ext a b
    simp [QProg.eval_reindex, CPTPChannel.reindex_applyState, reindexState_mat, hre]
  have hUeq : reindexUnitary rfl (U x) = U x := by
    apply Subtype.ext; ext a b; simp [reindexUnitary, hre]
  simp only [CPTPChannel.comp_applyState, hid, ctrlUnitary_applyState_joinState_basisState, hUeq]

/-! ### PRU-Based Normal-Form Pseudorandom Symmetric Encryption Scheme -/

/-- Normal-form symmetric encryption scheme constructed from a pseudorandom unitary family
`U` acting on `ℓ_m(λ) + λ` qubits (`C:AnaQiaYue22`, invoked in `main.tex` L307 & L742). -/
@[expose]
noncomputable def pruEncScheme (ℓ_m : ℕ → ℕ) (hℓm : PolynomiallyBounded ℓ_m)
    (U : PseudorandomUnitary) (hℓ : ∀ n, U.ℓ n = ℓ_m n + n) : QuantumEncScheme where
  ℓ_ek n := n
  ℓ_dk n := n
  ℓ_m := ℓ_m
  ℓ_ct n := ℓ_m n + n
  polyEk := PolynomiallyBounded.id
  polyDk := PolynomiallyBounded.id
  polyM := hℓm
  polyCt := hℓm.add PolynomiallyBounded.id
  gen n := (QProg.prepareMaxMixed n).comp (QProg.copyBits n)
  enc n :=
    let prepR : QProg (n + ℓ_m n) (n + (ℓ_m n + n)) :=
      ((QProg.reindex (finCongr (Nat.add_zero (n + ℓ_m n)).symm)).comp
        ((QProg.id (n + ℓ_m n)).tensor (QProg.prepareMaxMixed n))).comp
        (QProg.assocLR n (ℓ_m n) n)
    let runU : QProg (n + (ℓ_m n + n)) (n + (ℓ_m n + n)) :=
      ((QProg.reindex (finCongr (by rw [hℓ n] : n + (ℓ_m n + n) = n + U.ℓ n))).comp
        (U.applyProg n)).comp
        (QProg.reindex (finCongr (by rw [hℓ n] : n + U.ℓ n = n + (ℓ_m n + n))))
    let dropK : QProg (n + (ℓ_m n + n)) (ℓ_m n + n) :=
      (QProg.swap n (ℓ_m n + n)).comp (QProg.traceRight (ℓ_m n + n) n)
    (prepR.comp runU).comp dropK
  dec n :=
    let runUinv : QProg (n + (ℓ_m n + n)) (n + (ℓ_m n + n)) :=
      ((QProg.reindex (finCongr (by rw [hℓ n] : n + (ℓ_m n + n) = n + U.ℓ n))).comp
        (U.invProg n)).comp
        (QProg.reindex (finCongr (by rw [hℓ n] : n + U.ℓ n = n + (ℓ_m n + n))))
    let dropKR : QProg (n + (ℓ_m n + n)) (ℓ_m n) :=
      ((QProg.swap n (ℓ_m n + n)).comp (QProg.traceRight (ℓ_m n + n) n)).comp
        (QProg.traceRight (ℓ_m n) n)
    runUinv.comp dropKR
  polyGen := by
    refine ((PolynomiallyBounded.id.mul (PolynomiallyBounded.const 5)).add
      (PolynomiallyBounded.const 4)).mono_of_le fun n => ?_
    simp only [QProg.cost_comp, QProg.cost_copyBits]
    have := QProg.cost_prepareMaxMixed n
    omega
  polyEnc := by
    refine (((U.polyCost.add (hℓm.mul (PolynomiallyBounded.const 6))).add
      (PolynomiallyBounded.id.mul (PolynomiallyBounded.const 15))).add
      (PolynomiallyBounded.const 4)).mono_of_le fun n => ?_
    simp only [QProg.cost_comp, QProg.cost_reindex, QProg.cost_tensor, QProg.cost_id,
      QProg.cost_assocLR, QProg.cost_swap, QProg.cost_traceRight]
    have := QProg.cost_prepareMaxMixed n
    have := hℓ n
    omega
  polyDec := by
    refine ((U.polyInvCost.add (hℓm.mul (PolynomiallyBounded.const 4))).add
      (PolynomiallyBounded.id.mul (PolynomiallyBounded.const 10))).mono_of_le fun n => ?_
    simp only [QProg.cost_comp, QProg.cost_reindex, QProg.cost_swap, QProg.cost_traceRight]
    have := hℓ n
    omega

/-- Exact key-generation distribution of `pruEncScheme`: uniform diagonal `(k, k)`. -/
theorem pruEncScheme_genDist_apply (ℓ_m : ℕ → ℕ) (hℓm : PolynomiallyBounded ℓ_m)
    (U : PseudorandomUnitary) (hℓ : ∀ n, U.ℓ n = ℓ_m n + n) (n : ℕ)
    (ek dk : Fin n → Bool) :
    ((pruEncScheme ℓ_m hℓm U hℓ).genDist n (ek, dk)).toReal =
      if ek = dk then (1 : ℝ) / (2 : ℝ) ^ n else 0 := by
  have hgen : ((QProg.prepareMaxMixed n).comp (QProg.copyBits n)).eval.applyState (zeroState 0) =
      uniformMixState (fun k : Fin n → Bool => basisState (appendBits k k)) := by
    rw [QProg.eval_comp, CPTPChannel.comp_applyState, QProg.eval_prepareMaxMixed]
    have hmax : maxMixedQubits n = uniformMixState (fun k : Fin n → Bool => basisState k) := by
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
    rw [hmax, CPTPChannel.applyState_uniformMixState]
    congr 1; funext k; exact QProg.eval_copyBits_basisState k
  have hg := QuantumEncScheme.genDist_eq (pruEncScheme ℓ_m hℓm U hℓ) n
  rw [hg]
  change (measureMap (splitBitsEquiv n n)
    (((QProg.prepareMaxMixed n).comp (QProg.copyBits n)).eval.applyState (zeroState 0))
    (ek, dk)).toReal = _
  rw [hgen, uniformMixState_eq, measureMap_mixState]
  simp only [PMF.bind_apply, PMF.uniformOfFintype_apply, measureMap_apply]
  rw [tsum_fintype, ENNReal.toReal_sum (fun _ _ => ENNReal.mul_ne_top (by simp) (by
    exact ENNReal.sum_ne_top.mpr fun _ _ => by split_ifs <;> simp))]
  have hterm : ∀ k : Fin n → Bool,
      ((Fintype.card (Fin n → Bool) : ℝ≥0∞)⁻¹ *
        ∑ x : Fin (n + n) → Bool, if (ek, dk) = splitBitsEquiv n n x then
          ENNReal.ofReal ((basisState (appendBits k k)).mat x x).re else 0).toReal =
      if ek = k ∧ dk = k then (1 : ℝ) / (2 : ℝ) ^ n else 0 := by
    intro k
    rw [Finset.sum_eq_single (appendBits k k)]
    · rw [splitBitsEquiv_appendBits, basisState_mat_apply]
      by_cases h : ek = k ∧ dk = k
      · simp [h]
      · have hp : (ek, dk) ≠ (k, k) := fun he =>
          h ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩
        simp [h, hp]
    · intro x _ hx; simp [basisState_mat_apply, hx]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  simp_rw [hterm]
  by_cases he : ek = dk
  · subst he
    rw [Finset.sum_eq_single ek]
    · simp
    · intro k _ hk; simp [Ne.symm hk]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · simp only [he, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hn : ¬(ek = k ∧ dk = k) := fun h => he (h.1.trans h.2.symm)
    simp [hn]

/-- Exact ciphertext state of `pruEncScheme`: `U_k (|m⟩⟨m| ⊗ I/2^n) U_k†`. -/
theorem pruEncScheme_encState (ℓ_m : ℕ → ℕ) (hℓm : PolynomiallyBounded ℓ_m)
    (U : PseudorandomUnitary) (hℓ : ∀ n, U.ℓ n = ℓ_m n + n) (n : ℕ)
    (ek : Fin n → Bool) (m : Fin (ℓ_m n) → Bool) :
    (pruEncScheme ℓ_m hℓm U hℓ).encState n ek m =
      (CPTPChannel.ofUnitary (reindexUnitary (hℓ n) (U.unitary n ek))).applyState
        (joinState (basisState m) (maxMixedQubits n)) := by
  have henc := QuantumEncScheme.encState_eq (pruEncScheme ℓ_m hℓm U hℓ) n ek m
  rw [henc]
  let prepR : QProg (n + ℓ_m n) (n + (ℓ_m n + n)) :=
    ((QProg.reindex (finCongr (Nat.add_zero (n + ℓ_m n)).symm)).comp
      ((QProg.id (n + ℓ_m n)).tensor (QProg.prepareMaxMixed n))).comp
      (QProg.assocLR n (ℓ_m n) n)
  have hprep : prepR.eval.applyState (basisState (appendBits ek m)) =
      joinState (basisState ek) (joinState (basisState m) (maxMixedQubits n)) := by
    have hpad0 : (QProg.reindex (finCongr (Nat.add_zero (n + ℓ_m n)).symm)).eval.applyState
          (basisState (appendBits ek m)) =
        joinState (basisState (appendBits ek m)) (zeroState 0) := by
      rw [QProg.eval_reindex_basisState, zeroState_eq, joinState_basisState]
      congr 1; ext i
      have hi : i.val < n + ℓ_m n := by have := i.isLt; omega
      simp [bitEquiv_apply, appendBits_apply, hi]
    dsimp only [prepR]
    rw [QProg.eval_comp, QProg.eval_comp, CPTPChannel.comp_applyState, CPTPChannel.comp_applyState,
      hpad0, QProg.eval_tensor_joinState, QProg.eval_id, CPTPChannel.id_applyState,
      QProg.eval_prepareMaxMixed, ← joinState_basisState, QProg.eval_assocLR_joinState]
  let runU : QProg (n + (ℓ_m n + n)) (n + (ℓ_m n + n)) :=
    ((QProg.reindex (finCongr (by rw [hℓ n] : n + (ℓ_m n + n) = n + U.ℓ n))).comp
      (U.applyProg n)).comp
      (QProg.reindex (finCongr (by rw [hℓ n] : n + U.ℓ n = n + (ℓ_m n + n))))
  let dropK : QProg (n + (ℓ_m n + n)) (ℓ_m n + n) :=
    (QProg.swap n (ℓ_m n + n)).comp (QProg.traceRight (ℓ_m n + n) n)
  change ((prepR.comp runU).comp dropK).eval.applyState (basisState (appendBits ek m)) = _
  simp only [QProg.eval_comp, CPTPChannel.comp_applyState]
  rw [hprep]
  dsimp only [runU, dropK]
  have hrun := reindex_ctrlUnitary_applyState (hℓ n) (U.unitary n) ek
    (joinState (basisState m) (maxMixedQubits n))
  simp only [QProg.eval_comp, CPTPChannel.comp_applyState, U.eval_applyProg] at hrun ⊢
  rw [hrun, QProg.eval_swap_joinState, QProg.eval_traceRight_joinState]

/-- `pruEncScheme` satisfies perfect correctness. -/
theorem pruEncScheme_isCorrect (ℓ_m : ℕ → ℕ) (hℓm : PolynomiallyBounded ℓ_m)
    (U : PseudorandomUnitary) (hℓ : ∀ n, U.ℓ n = ℓ_m n + n) :
    (pruEncScheme ℓ_m hℓm U hℓ).IsCorrect := by
  rw [QuantumEncScheme.isCorrect_iff_support]
  intro n m ek dk hsupp
  dsimp only [pruEncScheme] at m ek dk
  have heq : ek = dk := by
    by_contra hne
    have h0 := pruEncScheme_genDist_apply ℓ_m hℓm U hℓ n ek dk
    simp only [hne, ↓reduceIte] at h0
    have hpos : 0 < ((pruEncScheme ℓ_m hℓm U hℓ).genDist n (ek, dk)).toReal :=
      ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hsupp) (PMF.apply_ne_top _ _)
    linarith
  subst heq
  rw [pruEncScheme_encState]
  have hdec := QuantumEncScheme.decDist_eq (pruEncScheme ℓ_m hℓm U hℓ) n ek
    ((CPTPChannel.ofUnitary (reindexUnitary (hℓ n) (U.unitary n ek))).applyState
      (joinState (basisState m) (maxMixedQubits n)))
  rw [hdec]
  change measureBasis
    (((((QProg.reindex (finCongr (by rw [hℓ n] : n + (ℓ_m n + n) = n + U.ℓ n))).comp
        (U.invProg n)).comp
        (QProg.reindex (finCongr (by rw [hℓ n] : n + U.ℓ n = n + (ℓ_m n + n))))).comp
      (((QProg.swap n (ℓ_m n + n)).comp (QProg.traceRight (ℓ_m n + n) n)).comp
        (QProg.traceRight (ℓ_m n) n))).eval.applyState
      (joinState (basisState ek)
        ((CPTPChannel.ofUnitary (reindexUnitary (hℓ n) (U.unitary n ek))).applyState
          (joinState (basisState m) (maxMixedQubits n))))) m = 1
  have hrun := reindex_ctrlUnitary_applyState (hℓ n) (fun k => (U.unitary n k)⁻¹) ek
    ((CPTPChannel.ofUnitary (reindexUnitary (hℓ n) (U.unitary n ek))).applyState
      (joinState (basisState m) (maxMixedQubits n)))
  simp only [QProg.eval_comp, CPTPChannel.comp_applyState, U.eval_invProg] at hrun ⊢
  rw [hrun, ← reindexUnitary_inv]
  have hcancel : (CPTPChannel.ofUnitary (reindexUnitary (hℓ n) (U.unitary n ek))⁻¹).applyState
      ((CPTPChannel.ofUnitary (reindexUnitary (hℓ n) (U.unitary n ek))).applyState
        (joinState (basisState m) (maxMixedQubits n))) =
      joinState (basisState m) (maxMixedQubits n) := by
    apply DensityState.ext
    simp only [CPTPChannel.ofUnitary_applyState_mat]
    set V := reindexUnitary (hℓ n) (U.unitary n ek)
    have hL : (V⁻¹).val * V.val = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp V.2
    have hR : V.valᴴ * (V⁻¹).valᴴ = 1 := by
      rw [← conjTranspose_mul, hL, conjTranspose_one]
    calc (V⁻¹).val * (V.val * (joinState (basisState m) (maxMixedQubits n)).mat * V.valᴴ) *
            (V⁻¹).valᴴ
        = ((V⁻¹).val * V.val) * (joinState (basisState m) (maxMixedQubits n)).mat *
            (V.valᴴ * (V⁻¹).valᴴ) := by simp only [Matrix.mul_assoc]
      _ = (joinState (basisState m) (maxMixedQubits n)).mat := by
          rw [hL, hR, Matrix.one_mul, Matrix.mul_one]
  rw [hcancel, QProg.eval_swap_joinState, QProg.eval_traceRight_joinState,
    QProg.eval_traceRight_joinState, measureBasis_basisState, PMF.pure_apply]
  simp

/-- `pruEncScheme` is in normal form (`ek = dk` with probability `1`). -/
theorem pruEncScheme_isNormalForm (ℓ_m : ℕ → ℕ) (hℓm : PolynomiallyBounded ℓ_m)
    (U : PseudorandomUnitary) (hℓ : ∀ n, U.ℓ n = ℓ_m n + n) :
    (pruEncScheme ℓ_m hℓm U hℓ).IsNormalForm := by
  rw [QuantumEncScheme.isNormalForm_iff_support]
  refine ⟨rfl, fun n ek dk hsupp => ?_⟩
  dsimp only [pruEncScheme] at ek dk
  have heq : ek = dk := by
    by_contra hne
    have h0 := pruEncScheme_genDist_apply ℓ_m hℓm U hℓ n ek dk
    simp only [hne, ↓reduceIte] at h0
    have hpos : 0 < ((pruEncScheme ℓ_m hℓm U hℓ).genDist n (ek, dk)).toReal :=
      ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hsupp) (PMF.apply_ne_top _ _)
    linarith
  change ek = bitEquiv (finCongr (rfl : n = n)) dk
  rw [bitEquiv_finCongr_refl]
  exact heq

/-! ### Information-Theoretic Haar-Random Unitary Indistinguishability -/

private theorem uniformMixState_congr_equiv {α β γ : Type*}
    [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] [Fintype γ]
    (e : α ≃ β) (f : β → DensityState γ) :
    uniformMixState (fun a => f (e a)) = uniformMixState f := by
  apply DensityState.ext; ext p q
  rw [uniformMixState_mat, uniformMixState_mat]
  simp only [Matrix.sum_apply, Matrix.smul_apply, Fintype.card_congr e]
  exact e.sum_comp (fun b => ((Fintype.card β : ℝ)⁻¹) • (f b).mat p q)

private theorem uniformMixState_prod {α β γ : Type*}
    [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] [Fintype γ]
    (f : α → β → DensityState γ) :
    uniformMixState (fun a => uniformMixState (fun b => f a b)) =
      uniformMixState (fun p : α × β => f p.1 p.2) := by
  apply DensityState.ext; ext x y
  simp only [uniformMixState_mat, Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul,
    Fintype.card_prod, Nat.cast_mul, mul_inv, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => by push_cast; ring

private theorem classicalOracleStep_uniformMixState {qIn qOut W : ℕ} {α : Type*}
    [Fintype α] [Nonempty α]
    (O : α → (Fin qIn → Bool) → QubitState qOut) (ρ : QubitState (qIn + W)) :
    (classicalOracleStep (stateQ := W) (fun x => uniformMixState (fun a => O a x))).applyState ρ =
      uniformMixState (fun a => (classicalOracleStep (stateQ := W) (O a)).applyState ρ) := by
  apply DensityState.ext; ext p q
  simp only [CPTPChannel.applyState_mat, classicalOracleStep_toLinearMap_apply,
    uniformMixState_mat, Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => by ring

private theorem runRounds_uniformMixState {qIn qOut W : ℕ} {α : Type*}
    [Fintype α] [Nonempty α] (k : ℕ)
    (step : Fin k → QProg W (qIn + W)) (merge : Fin k → QProg (qOut + W) W)
    (O : Fin k → α → (Fin qIn → Bool) → QubitState qOut) (ρ : QubitState W) :
    TwoPhaseOracleAdversary.runRounds k step merge
        (fun i x => uniformMixState (fun a => O i a x)) ρ =
      uniformMixState (fun R : Fin k → α =>
        TwoPhaseOracleAdversary.runRounds k step merge (fun i => O i (R i)) ρ) := by
  induction k with
  | zero =>
    rw [TwoPhaseOracleAdversary.runRounds_zero]
    apply DensityState.ext; ext p q
    simp [uniformMixState_mat, TwoPhaseOracleAdversary.runRounds_zero]
  | succ k ih =>
    rw [TwoPhaseOracleAdversary.runRounds_succ]
    rw [ih (fun i => step i.castSucc) (fun i => merge i.castSucc) (fun i => O i.castSucc)]
    rw [CPTPChannel.applyState_uniformMixState, CPTPChannel.applyState_uniformMixState]
    simp_rw [classicalOracleStep_uniformMixState]
    rw [CPTPChannel.applyState_uniformMixState]
    simp_rw [CPTPChannel.applyState_uniformMixState]
    rw [uniformMixState_prod]
    let e : (Fin k → α) × α ≃ (Fin (k + 1) → α) :=
      { toFun := fun p => Fin.snoc p.1 p.2
        invFun := fun R => (Fin.init R, R (Fin.last k))
        left_inv := fun p => by ext <;> simp
        right_inv := fun R => by simp }
    rw [← uniformMixState_congr_equiv e]
    congr 1; funext p
    rw [TwoPhaseOracleAdversary.runRounds_succ]
    simp only [e, Equiv.coe_fn_mk, Fin.snoc_castSucc, Fin.snoc_last]

private theorem measureFirstBit_uniformMixState_toReal {α : Type*} [Fintype α] [Nonempty α]
    (ρ : α → QubitState 1) :
    (measureFirstBit (by omega) (uniformMixState ρ) true).toReal =
      ((Fintype.card α : ℝ)⁻¹) * ∑ a : α, (measureFirstBit (by omega) (ρ a) true).toReal := by
  have h1 : ∀ σ : QubitState 1,
      (measureFirstBit (by omega) σ true).toReal = (σ.mat (fun _ => true) (fun _ => true)).re := by
    intro σ
    rw [measureFirstBit_eq, measureMap_apply]
    have hsingle : (∑ x : Fin 1 → Bool, if true = x 0 then
        ENNReal.ofReal (σ.mat x x).re else 0) =
        ENNReal.ofReal (σ.mat (fun _ => true) (fun _ => true)).re := by
      rw [Finset.sum_eq_single (fun _ : Fin 1 => true)]
      · simp
      · intro x _ hx
        have h0 : true ≠ x 0 := fun h => hx (by ext i; rw [Subsingleton.elim i 0]; exact h.symm)
        simp [h0]
      · intro h; exact absurd (Finset.mem_univ _) h
    change (∑ x : Fin 1 → Bool, if true = x 0 then
        ENNReal.ofReal (σ.mat x x).re else 0).toReal = _
    rw [hsingle, ENNReal.toReal_ofReal]
    simpa [POVM.densityProb_basis] using
      POVM.basis.densityProb_nonneg σ.posSemidef (fun _ => true)
  rw [h1]
  simp_rw [h1]
  rw [uniformMixState_mat, Matrix.sum_apply, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.smul_apply, Complex.real_smul, Complex.re_ofReal_mul]

private theorem haarIntegral_inv_nat_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ℕ) (hk : 0 < k) {f : unitaryGroup ι ℂ → ℝ} (hf : Continuous f) :
    haarIntegral (fun U => ((k : ℝ)⁻¹) * f U) = ((k : ℝ)⁻¹) * haarIntegral f := by
  have hsum := haarIntegral_finset_sum (Finset.univ : Finset (Fin k))
    (fun (_ : Fin k) U => ((k : ℝ)⁻¹) * f U) (fun _ _ => continuous_const.mul hf)
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hL : (fun U => ∑ _i : Fin k, ((k : ℝ)⁻¹) * f U) = f := by
    funext U
    simp [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hk0]
  rw [hL, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  calc haarIntegral (fun U => (k : ℝ)⁻¹ * f U)
      = (k : ℝ)⁻¹ * ((k : ℝ) * haarIntegral (fun U => (k : ℝ)⁻¹ * f U)) := by
          rw [← mul_assoc, inv_mul_cancel₀ hk0, one_mul]
    _ = (k : ℝ)⁻¹ * haarIntegral f := by rw [← hsum]

private theorem continuous_runTwoPhaseSeq_unitary {m n : ℕ}
    (A : TwoPhaseOracleAdversary (fun _ => m) (fun _ => m + n)
      (fun _ => m) (fun _ => m + n) (fun _ => 1))
    (rPre : Fin (A.q₁ 0) → (Fin n → Bool))
    (rPost : Fin (A.q₂ 0) → (Fin n → Bool))
    (chal : unitaryGroup (Fin (m + n) → Bool) ℂ → (Fin m → Bool) → QubitState (m + n))
    (hchal : ∀ x a b, Continuous (fun V => (chal V x).mat a b)) :
    Continuous (fun V : unitaryGroup (Fin (m + n) → Bool) ℂ =>
      (measureFirstBit (by omega)
        (A.runTwoPhaseSeq 0
          (fun i x => (CPTPChannel.ofUnitary V).applyState (basisState (appendBits x (rPre i))))
          (chal V)
          (fun j x => (CPTPChannel.ofUnitary V).applyState (basisState (appendBits x (rPost j)))))
        true).toReal) := by
  have hlin : ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
      (Φ : CPTPChannel α β), Continuous (Φ.toLinearMap : Matrix α α ℂ → Matrix β β ℂ) :=
    fun Φ => LinearMap.continuous_of_finiteDimensional Φ.toLinearMap
  have hcsum : ∀ {ι : Type} (s : Finset ι)
      (f : ι → unitaryGroup (Fin (m + n) → Bool) ℂ → ℂ),
      (∀ i ∈ s, Continuous (f i)) → Continuous (fun V => ∑ i ∈ s, f i V) := by
    intro ι s f hf
    classical
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert x t hx ih =>
      have h1 : (fun V => ∑ i ∈ insert x t, f i V) = fun V => f x V + ∑ i ∈ t, f i V := by
        funext V; exact Finset.sum_insert hx
      rw [h1]
      exact (hf x (Finset.mem_insert_self x t)).add
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
  have hU_basis : ∀ (z : Fin (m + n) → Bool) (a b : Fin (m + n) → Bool),
      Continuous (fun V : unitaryGroup (Fin (m + n) → Bool) ℂ =>
        ((CPTPChannel.ofUnitary V).applyState (basisState z)).mat a b) := by
    intro z a b
    have hV : Continuous (fun V : unitaryGroup (Fin (m + n) → Bool) ℂ =>
        (V : Matrix (Fin (m + n) → Bool) (Fin (m + n) → Bool) ℂ)) := continuous_subtype_val
    have hF : Continuous (fun V : unitaryGroup (Fin (m + n) → Bool) ℂ =>
        V.val * (basisState z).mat * V.valᴴ) :=
      (hV.matrix_mul continuous_const).matrix_mul hV.matrix_conjTranspose
    have hFa : Continuous (fun V : unitaryGroup (Fin (m + n) → Bool) ℂ =>
        (V.val * (basisState z).mat * V.valᴴ) a) := (continuous_apply a).comp hF
    simp only [CPTPChannel.ofUnitary_applyState_mat]
    exact (continuous_apply b).comp hFa
  have hstep_ch : ∀ {st : ℕ}
      (O : unitaryGroup (Fin (m + n) → Bool) ℂ → (Fin m → Bool) → QubitState (m + n))
      (_hO : ∀ x a b, Continuous (fun V => (O V x).mat a b))
      (ρ : unitaryGroup (Fin (m + n) → Bool) ℂ → QubitState (m + st))
      (_hρ : Continuous (fun V => (ρ V).mat)),
      Continuous (fun V => ((classicalOracleStep (stateQ := st) (O V)).applyState (ρ V)).mat) := by
    intro st O hO ρ hρ
    refine continuous_matrix fun a b => ?_
    simp_rw [CPTPChannel.applyState_mat, classicalOracleStep_toLinearMap_apply]
    refine hcsum Finset.univ _ fun x _ => ?_
    have hρ1 : Continuous (fun V => (ρ V).mat (appendBits x (splitBitsEquiv (m + n) st a).2)) :=
      (continuous_apply (appendBits x (splitBitsEquiv (m + n) st a).2)).comp hρ
    exact (hO x _ _).mul
      ((continuous_apply (appendBits x (splitBitsEquiv (m + n) st b).2)).comp hρ1)
  have hrounds : ∀ (k : ℕ)
      (stP : Fin k → QProg (A.stateQ 0) (m + A.stateQ 0))
      (mgP : Fin k → QProg ((m + n) + A.stateQ 0) (A.stateQ 0))
      (rF : Fin k → (Fin n → Bool))
      (ρ : unitaryGroup (Fin (m + n) → Bool) ℂ → QubitState (A.stateQ 0)),
      Continuous (fun V => (ρ V).mat) →
      Continuous (fun V => (TwoPhaseOracleAdversary.runRounds k stP mgP
        (fun i x => (CPTPChannel.ofUnitary V).applyState (basisState (appendBits x (rF i))))
        (ρ V)).mat) := by
    intro k stP mgP rF ρ hρ
    induction k with
    | zero => simpa [TwoPhaseOracleAdversary.runRounds_zero] using hρ
    | succ k ih =>
      simp_rw [TwoPhaseOracleAdversary.runRounds_succ]
      have h1 := ih (fun i => stP i.castSucc) (fun i => mgP i.castSucc) (fun i => rF i.castSucc)
      have h2 : Continuous (fun V => ((stP (Fin.last k)).eval.applyState
          (TwoPhaseOracleAdversary.runRounds k (fun i => stP i.castSucc) (fun i => mgP i.castSucc)
            (fun i x => (CPTPChannel.ofUnitary V).applyState
              (basisState (appendBits x (rF i.castSucc)))) (ρ V))).mat) := by
        simp_rw [CPTPChannel.applyState_mat]; exact (hlin _).comp h1
      have h3 := hstep_ch
        (fun V x => (CPTPChannel.ofUnitary V).applyState
          (basisState (appendBits x (rF (Fin.last k)))))
        (fun x a b => hU_basis (appendBits x (rF (Fin.last k))) a b) _ h2
      simp_rw [CPTPChannel.applyState_mat]
      exact (hlin _).comp (by simpa [CPTPChannel.applyState_mat] using h3)
  have hch_cont : ∀ {d₁ d₂ : ℕ} (P : QProg d₁ d₂)
      (ρ : unitaryGroup (Fin (m + n) → Bool) ℂ → QubitState d₁),
      Continuous (fun V => (ρ V).mat) →
      Continuous (fun V => (P.eval.applyState (ρ V)).mat) := fun P ρ hρ => by
    simp_rw [CPTPChannel.applyState_mat]
    exact (hlin P.eval).comp hρ
  have h1 := hrounds (A.q₁ 0) (A.preStep 0) (A.preMerge 0) rPre (fun _ => A.initState 0)
    continuous_const
  have h2 := hch_cont (A.preFinish 0) _ h1
  have h3 := hstep_ch chal hchal _ h2
  have h4 := hch_cont (A.postInit 0) _ h3
  have h5 := hrounds (A.q₂ 0) (A.postStep 0) (A.postMerge 0) rPost _ h4
  have h6 := hch_cont (A.postFinish 0) _ h5
  have hprob : ∀ σ : QubitState 1,
      (measureFirstBit (by omega) σ true).toReal = (σ.mat (fun _ => true) (fun _ => true)).re := by
    intro σ
    rw [measureFirstBit_eq, measureMap_apply]
    have hsingle : (∑ x : Fin 1 → Bool, if true = x 0 then
        ENNReal.ofReal (σ.mat x x).re else 0) =
        ENNReal.ofReal (σ.mat (fun _ => true) (fun _ => true)).re := by
      rw [Finset.sum_eq_single (fun _ : Fin 1 => true)]
      · simp
      · intro x _ hx
        have h0 : true ≠ x 0 := fun h => hx (by ext i; rw [Subsingleton.elim i 0]; exact h.symm)
        simp [h0]
      · intro h; exact absurd (Finset.mem_univ _) h
    change (∑ x : Fin 1 → Bool, if true = x 0 then
        ENNReal.ofReal (σ.mat x x).re else 0).toReal = _
    rw [hsingle, ENNReal.toReal_ofReal]
    simpa [POVM.densityProb_basis] using
      POVM.basis.densityProb_nonneg σ.posSemidef (fun _ => true)
  simp_rw [TwoPhaseOracleAdversary.runTwoPhaseSeq_eq, hprob]
  have h6a : Continuous (fun V =>
      ((A.postFinish 0).eval.applyState
        (TwoPhaseOracleAdversary.runRounds (A.q₂ 0) (A.postStep 0) (A.postMerge 0)
          (fun j x => (CPTPChannel.ofUnitary V).applyState (basisState (appendBits x (rPost j))))
          ((A.postInit 0).eval.applyState
            ((classicalOracleStep (stateQ := A.stateQ 0) (chal V)).applyState
              ((A.preFinish 0).eval.applyState
                (TwoPhaseOracleAdversary.runRounds (A.q₁ 0) (A.preStep 0) (A.preMerge 0)
                  (fun i x => (CPTPChannel.ofUnitary V).applyState
                    (basisState (appendBits x (rPre i))))
                  (A.initState 0))))))).mat (fun _ => true)) :=
    (continuous_apply (fun _ => true)).comp h6
  exact Complex.continuous_re.comp ((continuous_apply (fun _ => true)).comp h6a)

/-- **Information-theoretic Haar-random encryption bound (`C:AnaQiaYue22`)**: for any adaptive
two-phase oracle adversary `A` making `q₁` pre-queries and `q₂` post-queries to
`m ↦ V (|m⟩⟨m| ⊗ I/2^n) V†`, the real-vs-maximally-mixed distinguishing advantage averaged over
Haar-random `V ∈ U(2^{m + n})` is at most `2 * (q₁ + q₂) / 2^n`. -/
theorem haar_oneTimePad_indist (m n : ℕ)
    (A : TwoPhaseOracleAdversary (fun _ => m) (fun _ => m + n)
      (fun _ => m) (fun _ => m + n) (fun _ => 1)) :
    |haarIntegral (fun V : unitaryGroup (Fin (m + n) → Bool) ℂ =>
        (measureFirstBit (by omega)
          (A.runTwoPhase 0
            (fun x => (CPTPChannel.ofUnitary V).applyState
              (joinState (basisState x) (maxMixedQubits n)))
            (fun x => (CPTPChannel.ofUnitary V).applyState
              (joinState (basisState x) (maxMixedQubits n)))) true).toReal) -
     haarIntegral (fun V : unitaryGroup (Fin (m + n) → Bool) ℂ =>
        (measureFirstBit (by omega)
          (A.runTwoPhase 0
            (fun x => (CPTPChannel.ofUnitary V).applyState
              (joinState (basisState x) (maxMixedQubits n)))
            (fun _ => maxMixedQubits (m + n))) true).toReal)| ≤
      (2 * (A.q₁ 0 + A.q₂ 0) : ℝ) / (2 : ℝ) ^ n := by
  let RType := (Fin (A.q₁ 0) → (Fin n → Bool)) × (Fin n → Bool) × (Fin (A.q₂ 0) → (Fin n → Bool))
  have hmax_mix : ∀ (V : unitaryGroup (Fin (m + n) → Bool) ℂ) (x : Fin m → Bool),
      (CPTPChannel.ofUnitary V).applyState (joinState (basisState x) (maxMixedQubits n)) =
        uniformMixState (fun r : Fin n → Bool =>
          (CPTPChannel.ofUnitary V).applyState (basisState (appendBits x r))) := by
    intro V x
    have hjoin : joinState (basisState x) (maxMixedQubits n) =
        uniformMixState (fun r : Fin n → Bool => basisState (appendBits x r)) := by
      apply DensityState.ext; ext a b
      rw [joinState_mat, maxMixedQubits_mat, uniformMixState_mat]
      simp only [submatrix_apply, kroneckerMap_apply, basisState_mat_apply, Matrix.smul_apply,
        Matrix.one_apply, Matrix.sum_apply, smul_eq_mul, Fintype.card_pi, Fintype.card_bool,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      by_cases hx : (splitBitsEquiv m n a).1 = x ∧ (splitBitsEquiv m n b).1 = x
      · simp only [hx, and_self, ↓reduceIte, one_mul]
        by_cases hr : (splitBitsEquiv m n a).2 = (splitBitsEquiv m n b).2
        · simp only [hr, ↓reduceIte, mul_one]
          rw [Finset.sum_eq_single (splitBitsEquiv m n a).2]
          · have ha : a = appendBits x (splitBitsEquiv m n a).2 := by
              rw [← hx.1, ← splitBitsEquiv_symm_apply]
              exact ((splitBitsEquiv m n).symm_apply_apply a).symm
            have hb : b = appendBits x (splitBitsEquiv m n a).2 := by
              rw [← hx.2, hr, ← splitBitsEquiv_symm_apply]
              exact ((splitBitsEquiv m n).symm_apply_apply b).symm
            rw [ha, hb]
            simp [Complex.real_smul]
          · intro r _ hne
            have ha : a ≠ appendBits x r := fun h => hne (by
              have := congrArg (fun z => (splitBitsEquiv m n z).2) h
              simpa [splitBitsEquiv_appendBits] using this.symm)
            simp [ha]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · simp only [hr, ↓reduceIte, mul_zero]
          symm
          refine Finset.sum_eq_zero fun r _ => ?_
          by_cases ha : a = appendBits x r
          · have hb : b ≠ appendBits x r := fun h => hr (by
              have h1 := congrArg (fun z => (splitBitsEquiv m n z).2) ha
              have h2 := congrArg (fun z => (splitBitsEquiv m n z).2) h
              simp only [splitBitsEquiv_appendBits] at h1 h2
              exact h1.trans h2.symm)
            simp [hb]
          · simp [ha]
      · simp only [hx, ↓reduceIte, zero_mul]
        symm
        refine Finset.sum_eq_zero fun r _ => ?_
        have hne : ¬(a = appendBits x r ∧ b = appendBits x r) := fun h => hx ⟨by
          have := congrArg (fun z => (splitBitsEquiv m n z).1) h.1
          simpa [splitBitsEquiv_appendBits] using this, by
          have := congrArg (fun z => (splitBitsEquiv m n z).1) h.2
          simpa [splitBitsEquiv_appendBits] using this⟩
        simp [hne]
    rw [hjoin, CPTPChannel.applyState_uniformMixState]
  let fReal (R : RType) (V : unitaryGroup (Fin (m + n) → Bool) ℂ) : ℝ :=
    (measureFirstBit (by omega)
      (A.runTwoPhaseSeq 0
        (fun i x => (CPTPChannel.ofUnitary V).applyState (basisState (appendBits x (R.1 i))))
        (fun x => (CPTPChannel.ofUnitary V).applyState (basisState (appendBits x R.2.1)))
        (fun j x => (CPTPChannel.ofUnitary V).applyState (basisState (appendBits x (R.2.2 j)))))
      true).toReal
  let fRand (R : RType) (V : unitaryGroup (Fin (m + n) → Bool) ℂ) : ℝ :=
    (measureFirstBit (by omega)
      (A.runTwoPhaseSeq 0
        (fun i x => (CPTPChannel.ofUnitary V).applyState (basisState (appendBits x (R.1 i))))
        (fun _ => maxMixedQubits (m + n))
        (fun j x => (CPTPChannel.ofUnitary V).applyState (basisState (appendBits x (R.2.2 j)))))
      true).toReal
  have hexpand_real : ∀ V : unitaryGroup (Fin (m + n) → Bool) ℂ,
      (measureFirstBit (by omega)
        (A.runTwoPhase 0
          (fun x => (CPTPChannel.ofUnitary V).applyState
            (joinState (basisState x) (maxMixedQubits n)))
          (fun x => (CPTPChannel.ofUnitary V).applyState
            (joinState (basisState x) (maxMixedQubits n)))) true).toReal =
      ((Fintype.card RType : ℝ)⁻¹) * ∑ R : RType, fReal R V := by
    intro V
    have hst : A.runTwoPhase 0
          (fun x => (CPTPChannel.ofUnitary V).applyState
            (joinState (basisState x) (maxMixedQubits n)))
          (fun x => (CPTPChannel.ofUnitary V).applyState
            (joinState (basisState x) (maxMixedQubits n))) =
        uniformMixState fun R : RType =>
          A.runTwoPhaseSeq 0
            (fun i x => (CPTPChannel.ofUnitary V).applyState (basisState (appendBits x (R.1 i))))
            (fun x => (CPTPChannel.ofUnitary V).applyState (basisState (appendBits x R.2.1)))
            (fun j x => (CPTPChannel.ofUnitary V).applyState
              (basisState (appendBits x (R.2.2 j)))) := by
      rw [TwoPhaseOracleAdversary.runTwoPhase_eq, TwoPhaseOracleAdversary.runTwoPhaseSeq_eq]
      simp_rw [hmax_mix V]
      rw [runRounds_uniformMixState (A.q₁ 0), CPTPChannel.applyState_uniformMixState,
        CPTPChannel.applyState_uniformMixState]
      simp_rw [classicalOracleStep_uniformMixState]
      rw [uniformMixState_prod, CPTPChannel.applyState_uniformMixState]
      have hpost : ∀ σ : QubitState (A.stateQ 0),
          TwoPhaseOracleAdversary.runRounds (A.q₂ 0) (A.postStep 0) (A.postMerge 0)
            (fun _ x => uniformMixState fun r => (CPTPChannel.ofUnitary V).applyState
              (basisState (appendBits x r))) σ =
          uniformMixState fun rPost : Fin (A.q₂ 0) → (Fin n → Bool) =>
            TwoPhaseOracleAdversary.runRounds (A.q₂ 0) (A.postStep 0) (A.postMerge 0)
              (fun j x => (CPTPChannel.ofUnitary V).applyState
                (basisState (appendBits x (rPost j)))) σ :=
        fun σ => runRounds_uniformMixState (A.q₂ 0) (A.postStep 0) (A.postMerge 0) _ σ
      -- Rewrite `runRounds` on `uniformMixState` via linearity of `runRounds`.
      have hlin_rr : ∀ (k : ℕ) (stP : Fin k → QProg (A.stateQ 0) (m + A.stateQ 0))
          (mgP : Fin k → QProg ((m + n) + A.stateQ 0) (A.stateQ 0))
          (O : Fin k → (Fin m → Bool) → QubitState (m + n))
          {ι : Type} [Fintype ι] [Nonempty ι] (σ : ι → QubitState (A.stateQ 0)),
          TwoPhaseOracleAdversary.runRounds k stP mgP O (uniformMixState σ) =
            uniformMixState (fun a => TwoPhaseOracleAdversary.runRounds k stP mgP O (σ a)) := by
        intro k stP mgP O ι _ _ σ
        induction k with
        | zero => simp [TwoPhaseOracleAdversary.runRounds_zero]
        | succ k ih =>
          simp only [TwoPhaseOracleAdversary.runRounds_succ]
          rw [ih (fun i => stP i.castSucc) (fun i => mgP i.castSucc) (fun i => O i.castSucc)]
          simp only [CPTPChannel.applyState_uniformMixState]
      rw [hlin_rr]
      simp_rw [hpost]
      rw [uniformMixState_prod, CPTPChannel.applyState_uniformMixState]
      let e : ((Fin (A.q₁ 0) → (Fin n → Bool)) × (Fin n → Bool)) ×
          (Fin (A.q₂ 0) → (Fin n → Bool)) ≃ RType :=
        Equiv.prodAssoc _ _ _
      rw [← uniformMixState_congr_equiv e.symm]
      congr 1; funext ⟨r1, r2, r3⟩
      simp only [e, TwoPhaseOracleAdversary.runTwoPhaseSeq_eq]
      rfl
    rw [hst, measureFirstBit_uniformMixState_toReal]
  have hexpand_rand : ∀ V : unitaryGroup (Fin (m + n) → Bool) ℂ,
      (measureFirstBit (by omega)
        (A.runTwoPhase 0
          (fun x => (CPTPChannel.ofUnitary V).applyState
            (joinState (basisState x) (maxMixedQubits n)))
          (fun _ => maxMixedQubits (m + n))) true).toReal =
      ((Fintype.card RType : ℝ)⁻¹) * ∑ R : RType, fRand R V := by
    intro V
    have hconst_mix : ∀ (x : Fin m → Bool),
        maxMixedQubits (m + n) = uniformMixState (fun _ : Fin n → Bool => maxMixedQubits (m + n)) :=
      fun _ => by
        apply DensityState.ext; ext a b
        have hne : (Fintype.card (Fin n → Bool) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        simp only [uniformMixState_mat, Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [← mul_assoc, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, mul_inv_cancel₀ hne,
          Complex.ofReal_one, one_mul]
    have hst : A.runTwoPhase 0
          (fun x => (CPTPChannel.ofUnitary V).applyState
            (joinState (basisState x) (maxMixedQubits n)))
          (fun _ => maxMixedQubits (m + n)) =
        uniformMixState fun R : RType =>
          A.runTwoPhaseSeq 0
            (fun i x => (CPTPChannel.ofUnitary V).applyState (basisState (appendBits x (R.1 i))))
            (fun _ => maxMixedQubits (m + n))
            (fun j x => (CPTPChannel.ofUnitary V).applyState
              (basisState (appendBits x (R.2.2 j)))) := by
      rw [TwoPhaseOracleAdversary.runTwoPhase_eq, TwoPhaseOracleAdversary.runTwoPhaseSeq_eq]
      simp_rw [hmax_mix V]
      have hcm : (fun _ : Fin m → Bool => maxMixedQubits (m + n)) =
          (fun _ => uniformMixState (fun _ : Fin n → Bool => maxMixedQubits (m + n))) :=
        funext hconst_mix
      rw [hcm, runRounds_uniformMixState (A.q₁ 0), CPTPChannel.applyState_uniformMixState,
        CPTPChannel.applyState_uniformMixState]
      simp_rw [classicalOracleStep_uniformMixState]
      rw [uniformMixState_prod, CPTPChannel.applyState_uniformMixState]
      have hpost : ∀ σ : QubitState (A.stateQ 0),
          TwoPhaseOracleAdversary.runRounds (A.q₂ 0) (A.postStep 0) (A.postMerge 0)
            (fun _ x => uniformMixState fun r => (CPTPChannel.ofUnitary V).applyState
              (basisState (appendBits x r))) σ =
          uniformMixState fun rPost : Fin (A.q₂ 0) → (Fin n → Bool) =>
            TwoPhaseOracleAdversary.runRounds (A.q₂ 0) (A.postStep 0) (A.postMerge 0)
              (fun j x => (CPTPChannel.ofUnitary V).applyState
                (basisState (appendBits x (rPost j)))) σ :=
        fun σ => runRounds_uniformMixState (A.q₂ 0) (A.postStep 0) (A.postMerge 0) _ σ
      have hlin_rr : ∀ (k : ℕ) (stP : Fin k → QProg (A.stateQ 0) (m + A.stateQ 0))
          (mgP : Fin k → QProg ((m + n) + A.stateQ 0) (A.stateQ 0))
          (O : Fin k → (Fin m → Bool) → QubitState (m + n))
          {ι : Type} [Fintype ι] [Nonempty ι] (σ : ι → QubitState (A.stateQ 0)),
          TwoPhaseOracleAdversary.runRounds k stP mgP O (uniformMixState σ) =
            uniformMixState (fun a => TwoPhaseOracleAdversary.runRounds k stP mgP O (σ a)) := by
        intro k stP mgP O ι _ _ σ
        induction k with
        | zero => simp [TwoPhaseOracleAdversary.runRounds_zero]
        | succ k ih =>
          simp only [TwoPhaseOracleAdversary.runRounds_succ]
          rw [ih (fun i => stP i.castSucc) (fun i => mgP i.castSucc) (fun i => O i.castSucc)]
          simp only [CPTPChannel.applyState_uniformMixState]
      rw [hlin_rr]
      simp_rw [hpost]
      rw [uniformMixState_prod, CPTPChannel.applyState_uniformMixState]
      let e : ((Fin (A.q₁ 0) → (Fin n → Bool)) × (Fin n → Bool)) ×
          (Fin (A.q₂ 0) → (Fin n → Bool)) ≃ RType :=
        Equiv.prodAssoc _ _ _
      rw [← uniformMixState_congr_equiv e.symm]
      congr 1; funext ⟨r1, r2, r3⟩
      simp only [e, TwoPhaseOracleAdversary.runTwoPhaseSeq_eq, ← hcm]
      rfl
    rw [hst, measureFirstBit_uniformMixState_toReal]
  have hfReal_cont : ∀ R : RType, Continuous (fReal R) := fun R =>
    continuous_runTwoPhaseSeq_unitary A R.1 R.2.2
      (fun V x => (CPTPChannel.ofUnitary V).applyState (basisState (appendBits x R.2.1)))
      (fun x a b => by
        have hV : Continuous (fun V : unitaryGroup (Fin (m + n) → Bool) ℂ =>
            (V : Matrix (Fin (m + n) → Bool) (Fin (m + n) → Bool) ℂ)) := continuous_subtype_val
        have hF : Continuous (fun V : unitaryGroup (Fin (m + n) → Bool) ℂ =>
            V.val * (basisState (appendBits x R.2.1)).mat * V.valᴴ) :=
          (hV.matrix_mul continuous_const).matrix_mul hV.matrix_conjTranspose
        have hFa : Continuous (fun V : unitaryGroup (Fin (m + n) → Bool) ℂ =>
            (V.val * (basisState (appendBits x R.2.1)).mat * V.valᴴ) a) :=
          (continuous_apply a).comp hF
        simp only [CPTPChannel.ofUnitary_applyState_mat]
        exact (continuous_apply b).comp hFa)
  have hfRand_cont : ∀ R : RType, Continuous (fRand R) := fun R =>
    continuous_runTwoPhaseSeq_unitary A R.1 R.2.2
      (fun _ _ => maxMixedQubits (m + n)) (fun _ _ _ => continuous_const)
  have hsum_cont : ∀ (f : RType → unitaryGroup (Fin (m + n) → Bool) ℂ → ℝ),
      (∀ R, Continuous (f R)) → Continuous (fun V => ∑ R : RType, f R V) := by
    intro f hf
    have hgo : ∀ s : Finset RType, Continuous (fun V => ∑ R ∈ s, f R V) := by
      intro s; classical
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a s ha ih =>
        have h1 : (fun V => ∑ R ∈ insert a s, f R V) = fun V => f a V + ∑ R ∈ s, f R V := by
          funext V; exact Finset.sum_insert ha
        rw [h1]; exact (hf a).add ih
    exact hgo Finset.univ
  -- Pull the finite average over `RType` out of `haarIntegral`.
  have hI_real : haarIntegral (fun V =>
        (measureFirstBit (by omega)
          (A.runTwoPhase 0
            (fun x => (CPTPChannel.ofUnitary V).applyState
              (joinState (basisState x) (maxMixedQubits n)))
            (fun x => (CPTPChannel.ofUnitary V).applyState
              (joinState (basisState x) (maxMixedQubits n)))) true).toReal) =
      ((Fintype.card RType : ℝ)⁻¹) * ∑ R : RType, haarIntegral (fReal R) := by
    simp_rw [hexpand_real]
    rw [haarIntegral_inv_nat_mul (Fintype.card RType) Fintype.card_pos
      (hsum_cont fReal hfReal_cont)]
    rw [haarIntegral_finset_sum Finset.univ fReal (fun R _ => hfReal_cont R)]
  have hI_rand : haarIntegral (fun V =>
        (measureFirstBit (by omega)
          (A.runTwoPhase 0
            (fun x => (CPTPChannel.ofUnitary V).applyState
              (joinState (basisState x) (maxMixedQubits n)))
            (fun _ => maxMixedQubits (m + n))) true).toReal) =
      ((Fintype.card RType : ℝ)⁻¹) * ∑ R : RType, haarIntegral (fRand R) := by
    simp_rw [hexpand_rand]
    rw [haarIntegral_inv_nat_mul (Fintype.card RType) Fintype.card_pos
      (hsum_cont fRand hfRand_cont)]
    rw [haarIntegral_finset_sum Finset.univ fRand (fun R _ => hfRand_cont R)]
  -- For each `R = (rPre, r*, rPost)`, define the set `S` of used randomness strings.
  let usedS (rPre : Fin (A.q₁ 0) → (Fin n → Bool)) (rPost : Fin (A.q₂ 0) → (Fin n → Bool)) :
      Finset (Fin n → Bool) :=
    (Finset.univ.image rPre) ∪ (Finset.univ.image rPost)
  have hS_card : ∀ rPre rPost, (usedS rPre rPost).card ≤ A.q₁ 0 + A.q₂ 0 := fun rPre rPost => by
    calc (usedS rPre rPost).card
        ≤ (Finset.univ.image rPre).card + (Finset.univ.image rPost).card :=
          Finset.card_union_le _ _
      _ ≤ Finset.univ.card + Finset.univ.card :=
          Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = A.q₁ 0 + A.q₂ 0 := by simp
  -- Good-tuple bound: when `r* ∉ usedS rPre rPost`, signed-permutation twirling bounds the Haar
  -- integral difference by `(A.q₁ 0 + A.q₂ 0) / 2^n`.
  have hgood : ∀ (rPre : Fin (A.q₁ 0) → (Fin n → Bool)) (rStar : Fin n → Bool)
      (rPost : Fin (A.q₂ 0) → (Fin n → Bool)),
      rStar ∉ usedS rPre rPost →
      |haarIntegral (fReal (rPre, rStar, rPost)) - haarIntegral (fRand (rPre, rStar, rPost))| ≤
        ((A.q₁ 0 + A.q₂ 0 : ℕ) : ℝ) / (2 : ℝ) ^ n := by
    intro rPre rStar rPost hnotmem
    let S := usedS rPre rPost
    let T : Finset (Fin (m + n) → Bool) :=
      Finset.univ.filter (fun z => (splitBitsEquiv m n z).2 ∈ S)
    have hT_card : T.card = 2 ^ m * S.card := by
      let e := (splitBitsEquiv m n).symm
      have hbij : T = (Finset.univ ×ˢ S).map e.toEmbedding := by
        ext z
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Finset.mem_product, Equiv.toEmbedding_apply, e]
        constructor
        · intro hz
          exact ⟨splitBitsEquiv m n z, hz, (splitBitsEquiv m n).symm_apply_apply z⟩
        · rintro ⟨p, hp, rfl⟩
          simpa using hp
      rw [hbij, Finset.card_map, Finset.card_product, Finset.card_univ, Fintype.card_pi]
      simp
    have hT_lt : T.card < Fintype.card (Fin (m + n) → Bool) := by
      have hS_lt : S.card < Fintype.card (Fin n → Bool) :=
        Finset.card_lt_card (Finset.ssubset_univ_iff.mpr fun h =>
          hnotmem (by rw [show usedS rPre rPost = S from rfl, h]; exact Finset.mem_univ _))
      have hcard_mn : Fintype.card (Fin (m + n) → Bool) = 2 ^ m * Fintype.card (Fin n → Bool) := by
        simp [Fintype.card_pi, pow_add]
      rw [hT_card, hcard_mn]
      exact Nat.mul_lt_mul_of_pos_left hS_lt (by positivity)
    have hx_not_T : ∀ x : Fin m → Bool, appendBits x rStar ∉ T := fun x hmem => by
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, splitBitsEquiv_appendBits] at hmem
      exact hnotmem hmem
    have hpre_in_T : ∀ (i : Fin (A.q₁ 0)) (x : Fin m → Bool), appendBits x (rPre i) ∈ T :=
      fun i x => by
        simp only [T, S, usedS, Finset.mem_filter, Finset.mem_univ, true_and,
          splitBitsEquiv_appendBits, Finset.mem_union, Finset.mem_image]
        exact Or.inl ⟨i, rfl⟩
    have hpost_in_T : ∀ (j : Fin (A.q₂ 0)) (x : Fin m → Bool), appendBits x (rPost j) ∈ T :=
      fun j x => by
        simp only [T, S, usedS, Finset.mem_filter, Finset.mem_univ, true_and,
          splitBitsEquiv_appendBits, Finset.mem_union, Finset.mem_image]
        exact Or.inr ⟨j, rfl⟩
    -- Signed-permutation subgroup fixing `T` pointwise.
    let P := Equiv.Perm {z : Fin (m + n) → Bool // z ∉ T} ×
      ({z : Fin (m + n) → Bool // z ∉ T} → Bool)
    have hW_fix : ∀ (p : P) (z : Fin (m + n) → Bool), z ∈ T →
        (CPTPChannel.ofUnitary (signedPermUnitary T p.1 p.2)).applyState (basisState z) =
          basisState z := by
      intro p z hz
      apply DensityState.ext; ext a b
      simp only [CPTPChannel.ofUnitary_applyState_mat, Matrix.mul_apply, conjTranspose_apply,
        basisState_mat_apply]
      have hcol : ∀ u : Fin (m + n) → Bool,
          (signedPermUnitary T p.1 p.2 : Matrix _ _ ℂ) u z = if u = z then 1 else 0 := fun u =>
        signedPermUnitary_apply_mem T p.1 p.2 hz
      rw [Finset.sum_eq_single z]
      · rw [Finset.sum_eq_single z]
        · simp only [and_self, ↓reduceIte, mul_one, hcol]
          by_cases ha : a = z <;> by_cases hb : b = z <;> simp [ha, hb]
        · intro x _ hx; simp [hx]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro y _ hy
        have h0 : ∑ x, (signedPermUnitary T p.1 p.2 : Matrix _ _ ℂ) a x *
            (if x = z ∧ y = z then (1 : ℂ) else 0) = 0 :=
          Finset.sum_eq_zero fun x _ => by simp [hy]
        rw [h0, zero_mul]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hVW_mul : ∀ (V W : unitaryGroup (Fin (m + n) → Bool) ℂ) (σ : QubitState (m + n)),
        (CPTPChannel.ofUnitary (V * W)).applyState σ =
          (CPTPChannel.ofUnitary V).applyState ((CPTPChannel.ofUnitary W).applyState σ) := by
      intro V W σ
      apply DensityState.ext
      simp only [CPTPChannel.ofUnitary_applyState_mat, Submonoid.coe_mul, conjTranspose_mul,
        Matrix.mul_assoc]
    -- Pointwise average over `P` turns the challenge state into `V (complementUniformState T) V†`
    -- while leaving all pre/post queries completely untouched!
    let fTwirl (V : unitaryGroup (Fin (m + n) → Bool) ℂ) : ℝ :=
      (measureFirstBit (by omega)
        (A.runTwoPhaseSeq 0
          (fun i x => (CPTPChannel.ofUnitary V).applyState (basisState (appendBits x (rPre i))))
          (fun _ => (CPTPChannel.ofUnitary V).applyState (complementUniformState T hT_lt))
          (fun j x => (CPTPChannel.ofUnitary V).applyState (basisState (appendBits x (rPost j)))))
        true).toReal
    have htwirl_eq : ∀ V : unitaryGroup (Fin (m + n) → Bool) ℂ,
        ((Fintype.card P : ℝ)⁻¹) *
          ∑ p : P, fReal (rPre, rStar, rPost) (V * signedPermUnitary T p.1 p.2) = fTwirl V := by
      intro V
      have havg_st : ∀ x : Fin m → Bool,
          uniformMixState (fun p : P =>
            (CPTPChannel.ofUnitary (V * signedPermUnitary T p.1 p.2)).applyState
              (basisState (appendBits x rStar))) =
          (CPTPChannel.ofUnitary V).applyState (complementUniformState T hT_lt) := by
        intro x
        simp_rw [hVW_mul]
        rw [← CPTPChannel.applyState_uniformMixState]
        congr 1
        apply DensityState.ext
        exact avg_signedPermUnitary_basisState T hT_lt (hx_not_T x)
      have hlin_st : uniformMixState (fun p : P =>
          A.runTwoPhaseSeq 0
            (fun i x => (CPTPChannel.ofUnitary (V * signedPermUnitary T p.1 p.2)).applyState
              (basisState (appendBits x (rPre i))))
            (fun x => (CPTPChannel.ofUnitary (V * signedPermUnitary T p.1 p.2)).applyState
              (basisState (appendBits x rStar)))
            (fun j x => (CPTPChannel.ofUnitary (V * signedPermUnitary T p.1 p.2)).applyState
              (basisState (appendBits x (rPost j))))) =
          A.runTwoPhaseSeq 0
            (fun i x => (CPTPChannel.ofUnitary V).applyState (basisState (appendBits x (rPre i))))
            (fun _ => (CPTPChannel.ofUnitary V).applyState (complementUniformState T hT_lt))
            (fun j x => (CPTPChannel.ofUnitary V).applyState
              (basisState (appendBits x (rPost j)))) := by
        have hfix_step : ∀ p : P,
            A.runTwoPhaseSeq 0
              (fun i x => (CPTPChannel.ofUnitary (V * signedPermUnitary T p.1 p.2)).applyState
                (basisState (appendBits x (rPre i))))
              (fun x => (CPTPChannel.ofUnitary (V * signedPermUnitary T p.1 p.2)).applyState
                (basisState (appendBits x rStar)))
              (fun j x => (CPTPChannel.ofUnitary (V * signedPermUnitary T p.1 p.2)).applyState
                (basisState (appendBits x (rPost j)))) =
            A.runTwoPhaseSeq 0
              (fun i x => (CPTPChannel.ofUnitary V).applyState (basisState (appendBits x (rPre i))))
              (fun x => (CPTPChannel.ofUnitary (V * signedPermUnitary T p.1 p.2)).applyState
                (basisState (appendBits x rStar)))
              (fun j x => (CPTPChannel.ofUnitary V).applyState
                (basisState (appendBits x (rPost j)))) := fun p => by
          congr 1
          · funext i x; rw [hVW_mul, hW_fix p _ (hpre_in_T i x)]
          · funext j x; rw [hVW_mul, hW_fix p _ (hpost_in_T j x)]
        simp_rw [hfix_step, TwoPhaseOracleAdversary.runTwoPhaseSeq_eq]
        have hlin_rr : ∀ (k : ℕ) (stP : Fin k → QProg (A.stateQ 0) (m + A.stateQ 0))
            (mgP : Fin k → QProg ((m + n) + A.stateQ 0) (A.stateQ 0))
            (O : Fin k → (Fin m → Bool) → QubitState (m + n))
            (σ : P → QubitState (A.stateQ 0)),
            TwoPhaseOracleAdversary.runRounds k stP mgP O (uniformMixState σ) =
              uniformMixState (fun a => TwoPhaseOracleAdversary.runRounds k stP mgP O (σ a)) := by
          intro k stP mgP O σ
          induction k with
          | zero => simp [TwoPhaseOracleAdversary.runRounds_zero]
          | succ k ih =>
            simp only [TwoPhaseOracleAdversary.runRounds_succ]
            rw [ih (fun i => stP i.castSucc) (fun i => mgP i.castSucc) (fun i => O i.castSucc)]
            simp only [CPTPChannel.applyState_uniformMixState]
        rw [← CPTPChannel.applyState_uniformMixState, ← hlin_rr,
          ← CPTPChannel.applyState_uniformMixState, ← classicalOracleStep_uniformMixState]
        have hfun : (fun x : Fin m → Bool =>
            uniformMixState fun a : P =>
              (CPTPChannel.ofUnitary (V * signedPermUnitary T a.1 a.2)).applyState
                (basisState (appendBits x rStar))) =
            fun _ => (CPTPChannel.ofUnitary V).applyState (complementUniformState T hT_lt) :=
          funext havg_st
        rw [hfun]
      rw [← measureFirstBit_uniformMixState_toReal, hlin_st]
    -- Haar right-invariance identifies `haarIntegral (fReal ...)` with `haarIntegral fTwirl`.
    have hhaar_twirl : haarIntegral (fReal (rPre, rStar, rPost)) = haarIntegral fTwirl := by
      have hPcont : ∀ p : P, Continuous (fun V => fReal (rPre, rStar, rPost)
          (V * signedPermUnitary T p.1 p.2)) := fun p =>
        (hfReal_cont (rPre, rStar, rPost)).comp (continuous_mul_const _)
      have hsumP : Continuous (fun V => ∑ p : P, fReal (rPre, rStar, rPost)
          (V * signedPermUnitary T p.1 p.2)) := by
        have hgo : ∀ s : Finset P, Continuous (fun V => ∑ p ∈ s,
            fReal (rPre, rStar, rPost) (V * signedPermUnitary T p.1 p.2)) := by
          intro s; classical
          induction s using Finset.induction_on with
          | empty => simpa using continuous_const
          | insert a s ha ih =>
            have h1 : (fun V => ∑ p ∈ insert a s,
                  fReal (rPre, rStar, rPost) (V * signedPermUnitary T p.1 p.2)) =
                fun V => fReal (rPre, rStar, rPost) (V * signedPermUnitary T a.1 a.2) +
                  ∑ p ∈ s, fReal (rPre, rStar, rPost) (V * signedPermUnitary T p.1 p.2) := by
              funext V; exact Finset.sum_insert ha
            rw [h1]; exact (hPcont a).add ih
        exact hgo Finset.univ
      have hP0 : (Fintype.card P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      symm
      calc haarIntegral fTwirl
          = haarIntegral (fun V => ((Fintype.card P : ℝ)⁻¹) *
              ∑ p : P, fReal (rPre, rStar, rPost) (V * signedPermUnitary T p.1 p.2)) := by
              congr 1; funext V; exact (htwirl_eq V).symm
        _ = ((Fintype.card P : ℝ)⁻¹) *
              ∑ p : P, haarIntegral (fun V => fReal (rPre, rStar, rPost)
                (V * signedPermUnitary T p.1 p.2)) := by
              rw [haarIntegral_inv_nat_mul (Fintype.card P) Fintype.card_pos hsumP,
                haarIntegral_finset_sum Finset.univ _ (fun p _ => hPcont p)]
        _ = ((Fintype.card P : ℝ)⁻¹) *
              ∑ _p : P, haarIntegral (fReal (rPre, rStar, rPost)) := by
              congr 1; refine Finset.sum_congr rfl fun p _ => haarIntegral_mulRight _ _
        _ = haarIntegral (fReal (rPre, rStar, rPost)) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
                inv_mul_cancel₀ hP0, one_mul]
    have hfTwirl_cont : Continuous fTwirl := by
      refine continuous_runTwoPhaseSeq_unitary A rPre rPost
        (fun V _ => (CPTPChannel.ofUnitary V).applyState (complementUniformState T hT_lt))
        (fun _ a b => ?_)
      have hV : Continuous (fun V : unitaryGroup (Fin (m + n) → Bool) ℂ =>
          (V : Matrix (Fin (m + n) → Bool) (Fin (m + n) → Bool) ℂ)) := continuous_subtype_val
      have hF : Continuous (fun V : unitaryGroup (Fin (m + n) → Bool) ℂ =>
          V.val * (complementUniformState T hT_lt).mat * V.valᴴ) :=
        (hV.matrix_mul continuous_const).matrix_mul hV.matrix_conjTranspose
      have hFa : Continuous (fun V : unitaryGroup (Fin (m + n) → Bool) ℂ =>
          (V.val * (complementUniformState T hT_lt).mat * V.valᴴ) a) :=
        (continuous_apply a).comp hF
      simp only [CPTPChannel.ofUnitary_applyState_mat]
      exact (continuous_apply b).comp hFa
    rw [hhaar_twirl, ← haarIntegral_sub hfTwirl_cont (hfRand_cont (rPre, rStar, rPost))]
    change ‖haarIntegral (fun V => fTwirl V - fRand (rPre, rStar, rPost) V)‖ ≤ _
    refine norm_haarIntegral_le_of_le fun V => ?_
    change |fTwirl V - fRand (rPre, rStar, rPost) V| ≤ _
    have hV_max : (CPTPChannel.ofUnitary V).applyState (maxMixedQubits (m + n)) =
        maxMixedQubits (m + n) := by
      apply DensityState.ext
      have hU : V.val * V.valᴴ = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp V.2
      simp only [CPTPChannel.ofUnitary_applyState_mat, maxMixedQubits_mat, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_one, hU]
    have hchal_dist : ((CPTPChannel.ofUnitary V).applyState (complementUniformState T hT_lt)).dist
          (maxMixedQubits (m + n)) ≤ ((A.q₁ 0 + A.q₂ 0 : ℕ) : ℝ) / (2 : ℝ) ^ n := by
      rw [← hV_max]
      have h1 := CPTPChannel.traceDistance_le (CPTPChannel.ofUnitary V)
        (complementUniformState T hT_lt) (maxMixedQubits (m + n))
      have h2 := traceDistance_complementUniformState_maxMixed T hT_lt
      have hmax_eq : maxMixed (Fin (m + n) → Bool) = maxMixedQubits (m + n) := by
        apply DensityState.ext; ext a b
        simp [maxMixed_mat, maxMixedQubits_mat, Fintype.card_pi]
      rw [hmax_eq] at h2
      have hratio : (T.card : ℝ) / (Fintype.card (Fin (m + n) → Bool) : ℝ) ≤
          ((A.q₁ 0 + A.q₂ 0 : ℕ) : ℝ) / (2 : ℝ) ^ n := by
        have hcard_mn : (Fintype.card (Fin (m + n) → Bool) : ℝ) = (2 : ℝ) ^ m * (2 : ℝ) ^ n := by
          simp [Fintype.card_pi, pow_add]
        rw [hT_card, hcard_mn]
        push_cast
        rw [mul_div_mul_left _ _ (by positivity)]
        exact div_le_div_of_nonneg_right (by exact_mod_cast hS_card rPre rPost) (by positivity)
      linarith
    have hstep := A.dist_runTwoPhaseSeq_le 0
      (fun i x => (CPTPChannel.ofUnitary V).applyState (basisState (appendBits x (rPre i))))
      (fun i x => (CPTPChannel.ofUnitary V).applyState (basisState (appendBits x (rPre i))))
      (fun _ => (CPTPChannel.ofUnitary V).applyState (complementUniformState T hT_lt))
      (fun _ => maxMixedQubits (m + n))
      (fun j x => (CPTPChannel.ofUnitary V).applyState (basisState (appendBits x (rPost j))))
      (fun j x => (CPTPChannel.ofUnitary V).applyState (basisState (appendBits x (rPost j))))
      (fun _ => 0) (((A.q₁ 0 + A.q₂ 0 : ℕ) : ℝ) / (2 : ℝ) ^ n) (fun _ => 0)
      (fun _ _ => by simp) (fun _ => hchal_dist) (fun _ _ => by simp)
    simp only [Finset.sum_const_zero, zero_add, add_zero] at hstep
    have hmeas : |fTwirl V - fRand (rPre, rStar, rPost) V| ≤
        (A.runTwoPhaseSeq 0
          (fun i x => (CPTPChannel.ofUnitary V).applyState (basisState (appendBits x (rPre i))))
          (fun _ => (CPTPChannel.ofUnitary V).applyState (complementUniformState T hT_lt))
          (fun j x => (CPTPChannel.ofUnitary V).applyState
            (basisState (appendBits x (rPost j))))).dist
        (A.runTwoPhaseSeq 0
          (fun i x => (CPTPChannel.ofUnitary V).applyState (basisState (appendBits x (rPre i))))
          (fun _ => maxMixedQubits (m + n))
          (fun j x => (CPTPChannel.ofUnitary V).applyState
            (basisState (appendBits x (rPost j))))) := by
      have hadv := game_advantage_measureMap_le_traceDistance
        (fun x : Fin 1 → Bool => x ⟨0, by omega⟩)
        (A.runTwoPhaseSeq 0
          (fun i x => (CPTPChannel.ofUnitary V).applyState (basisState (appendBits x (rPre i))))
          (fun _ => (CPTPChannel.ofUnitary V).applyState (complementUniformState T hT_lt))
          (fun j x => (CPTPChannel.ofUnitary V).applyState (basisState (appendBits x (rPost j)))))
        (A.runTwoPhaseSeq 0
          (fun i x => (CPTPChannel.ofUnitary V).applyState (basisState (appendBits x (rPre i))))
          (fun _ => maxMixedQubits (m + n))
          (fun j x => (CPTPChannel.ofUnitary V).applyState (basisState (appendBits x (rPost j)))))
      simpa only [Game.coe_advantage, Game.succProbability, ENNReal.coe_toNNReal_eq_toReal,
        measureFirstBit_eq, fTwirl, fRand] using hadv
    exact hmeas.trans hstep
  -- Bad-tuple bound: any single tuple has `|haarIntegral fReal - haarIntegral fRand| ≤ 1`.
  have hbad : ∀ R : RType, |haarIntegral (fReal R) - haarIntegral (fRand R)| ≤ 1 := by
    intro R
    rw [← haarIntegral_sub (hfReal_cont R) (hfRand_cont R)]
    change ‖haarIntegral (fun V => fReal R V - fRand R V)‖ ≤ 1
    refine norm_haarIntegral_le_of_le fun V => ?_
    change |fReal R V - fRand R V| ≤ 1
    have h1 : 0 ≤ fReal R V ∧ fReal R V ≤ 1 :=
      ⟨ENNReal.toReal_nonneg, by
        simpa only [ENNReal.toReal_one] using
          ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ true)⟩
    have h2 : 0 ≤ fRand R V ∧ fRand R V ≤ 1 :=
      ⟨ENNReal.toReal_nonneg, by
        simpa only [ENNReal.toReal_one] using
          ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ true)⟩
    rw [abs_le]; constructor <;> linarith
  -- Combine good and bad tuples over `R = (rPre, rStar, rPost)`.
  rw [hI_real, hI_rand, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  have hsum_le : |∑ R : RType, (haarIntegral (fReal R) - haarIntegral (fRand R))| ≤
      ∑ R : RType, |haarIntegral (fReal R) - haarIntegral (fRand R)| :=
    Finset.abs_sum_le_sum_abs _ _
  have hterm_le : ∀ R : RType,
      |haarIntegral (fReal R) - haarIntegral (fRand R)| ≤
        ((A.q₁ 0 + A.q₂ 0 : ℕ) : ℝ) / (2 : ℝ) ^ n +
        (if R.2.1 ∈ usedS R.1 R.2.2 then (1 : ℝ) else 0) := fun R => by
    by_cases hm : R.2.1 ∈ usedS R.1 R.2.2
    · simp only [hm, ↓reduceIte]
      have hnn : (0 : ℝ) ≤ ((A.q₁ 0 + A.q₂ 0 : ℕ) : ℝ) / (2 : ℝ) ^ n := by positivity
      linarith [hbad R]
    · simp only [hm, ↓reduceIte, add_zero]
      exact hgood R.1 R.2.1 R.2.2 hm
  have hbad_sum : ∑ R : RType, (if R.2.1 ∈ usedS R.1 R.2.2 then (1 : ℝ) else 0) ≤
      (Fintype.card RType : ℝ) * (((A.q₁ 0 + A.q₂ 0 : ℕ) : ℝ) / (2 : ℝ) ^ n) := by
    simp only [RType, Fintype.sum_prod_type]
    have hinner : ∀ (rPre : Fin (A.q₁ 0) → (Fin n → Bool))
        (rPost : Fin (A.q₂ 0) → (Fin n → Bool)),
        ∑ rStar : Fin n → Bool, (if rStar ∈ usedS rPre rPost then (1 : ℝ) else 0) ≤
          ((A.q₁ 0 + A.q₂ 0 : ℕ) : ℝ) := fun rPre rPost => by
      simp only [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
      exact_mod_cast hS_card rPre rPost
    have hsw : (∑ rPre : Fin (A.q₁ 0) → (Fin n → Bool),
          ∑ rStar : Fin n → Bool,
            ∑ rPost : Fin (A.q₂ 0) → (Fin n → Bool),
              if rStar ∈ usedS rPre rPost then (1 : ℝ) else 0) =
        ∑ rPre : Fin (A.q₁ 0) → (Fin n → Bool),
          ∑ rPost : Fin (A.q₂ 0) → (Fin n → Bool),
            ∑ rStar : Fin n → Bool, if rStar ∈ usedS rPre rPost then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hsw]
    calc (∑ rPre : Fin (A.q₁ 0) → (Fin n → Bool),
            ∑ rPost : Fin (A.q₂ 0) → (Fin n → Bool),
              ∑ rStar : Fin n → Bool, (if rStar ∈ usedS rPre rPost then (1 : ℝ) else 0))
        ≤ ∑ _rPre : Fin (A.q₁ 0) → (Fin n → Bool),
            ∑ _rPost : Fin (A.q₂ 0) → (Fin n → Bool),
              ((A.q₁ 0 + A.q₂ 0 : ℕ) : ℝ) :=
          Finset.sum_le_sum fun rPre _ => Finset.sum_le_sum fun rPost _ => hinner rPre rPost
      _ = (Fintype.card (Fin (A.q₁ 0) → (Fin n → Bool)) : ℝ) *
            ((Fintype.card (Fin (A.q₂ 0) → (Fin n → Bool)) : ℝ) *
              ((A.q₁ 0 + A.q₂ 0 : ℕ) : ℝ)) := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
      _ = (Fintype.card RType : ℝ) * (((A.q₁ 0 + A.q₂ 0 : ℕ) : ℝ) / (2 : ℝ) ^ n) := by
          have hcardR : (Fintype.card RType : ℝ) =
              (Fintype.card (Fin (A.q₁ 0) → (Fin n → Bool)) : ℝ) *
                ((2 : ℝ) ^ n * (Fintype.card (Fin (A.q₂ 0) → (Fin n → Bool)) : ℝ)) := by
            simp [RType, Fintype.card_prod, Fintype.card_pi]
          rw [hcardR]
          have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
          field_simp [h2]
  have hRpos : (0 : ℝ) < (Fintype.card RType : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have htot : ∑ R : RType, |haarIntegral (fReal R) - haarIntegral (fRand R)| ≤
      (Fintype.card RType : ℝ) * (((A.q₁ 0 + A.q₂ 0 : ℕ) : ℝ) / (2 : ℝ) ^ n) +
      (Fintype.card RType : ℝ) * (((A.q₁ 0 + A.q₂ 0 : ℕ) : ℝ) / (2 : ℝ) ^ n) := by
    calc ∑ R : RType, |haarIntegral (fReal R) - haarIntegral (fRand R)|
        ≤ ∑ R : RType, (((A.q₁ 0 + A.q₂ 0 : ℕ) : ℝ) / (2 : ℝ) ^ n +
            if R.2.1 ∈ usedS R.1 R.2.2 then (1 : ℝ) else 0) :=
          Finset.sum_le_sum fun R _ => hterm_le R
      _ = (Fintype.card RType : ℝ) * (((A.q₁ 0 + A.q₂ 0 : ℕ) : ℝ) / (2 : ℝ) ^ n) +
            ∑ R : RType, (if R.2.1 ∈ usedS R.1 R.2.2 then (1 : ℝ) else 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ _ := by linarith [hbad_sum]
  calc (Fintype.card RType : ℝ)⁻¹ *
        |∑ R : RType, (haarIntegral (fReal R) - haarIntegral (fRand R))|
      ≤ (Fintype.card RType : ℝ)⁻¹ *
          ((Fintype.card RType : ℝ) * (((A.q₁ 0 + A.q₂ 0 : ℕ) : ℝ) / (2 : ℝ) ^ n) +
           (Fintype.card RType : ℝ) * (((A.q₁ 0 + A.q₂ 0 : ℕ) : ℝ) / (2 : ℝ) ^ n)) :=
        mul_le_mul_of_nonneg_left (hsum_le.trans htot) (inv_nonneg.mpr (le_of_lt hRpos))
    _ = (2 * (A.q₁ 0 + A.q₂ 0) : ℝ) / (2 : ℝ) ^ n := by
        have hR0 : (Fintype.card RType : ℝ) ≠ 0 := ne_of_gt hRpos
        push_cast; field_simp [hR0]; ring

end

end Papers.arxiv_2605_27647
