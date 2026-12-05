module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyoon Ragavan, "Efficient Unclonable
   Encryption from Pauli Eigenstates", arXiv:2607.21811, https://arxiv.org/abs/2607.21811.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_21811.HaarScheme
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Intended-Domain Joint Non-Vacuity Witnesses

Concrete non-degenerate witnesses inhabiting all hypotheses of the headline theorems of
`Papers.arxiv_2607_21811`:

* `Papers.arxiv_2607_21811.forwardToBobAttack` and
  `Papers.arxiv_2607_21811.cloningWinProb_forwardToBobAttack`: baseline strategy from
  Section 1 forwarding Alice's `n`-qubit ciphertext to Bob (who decrypts honestly) while Charlie
  guesses `0`, achieving winning probability exactly `1 / 2` and jointly witnessing
  Theorem 5.1 and Main Theorem 1 for every `n ≥ 1`.
* `Papers.arxiv_2607_21811.pauli_main_witness_n2`: 2-qubit (`n = 2`, 15 non-identity Pauli
  keys) joint non-vacuity witness for Main Theorem 1.
* `Papers.arxiv_2607_21811.separator_witness_noncommuting`: non-commuting `2 × 2` Hermitian
  witness (`S_B = X`, `S_C = Z`, `D = I`, `δ = 1`, `γ = 1/2`) jointly inhabiting all hypotheses
  of Theorem 6.2 (`separator_bound`).
* `Papers.arxiv_2607_21811.haar_witness_U4`: concrete witness on the compact non-abelian
  unitary group `U(4)` (`n = 2`) with normalized Haar probability measure and honest-Bob /
  guessing-Charlie attack, achieving Haar-averaged winning probability `1 / 2` and jointly
  witnessing Theorem 7.2 (`haar_unclonable_security`).
-/

public section

namespace Papers.arxiv_2607_21811

open Matrix Cslib.BitString Cslib.Quantum MeasureTheory
open scoped ComplexOrder Kronecker

/-! ### Baseline Forwarding Attack Witness (Section 1, Theorem 5.1 & Main Theorem 1) -/

/-- The isometry `|ψ⟩ ↦ |ψ⟩ ⊗ |false⟩` embedding `ιA` into `ιA × Bool`. -/
private def forwardIsometry (ιA : Type*) [DecidableEq ιA] :
    Matrix (ιA × Bool) ιA ℂ :=
  Matrix.of fun p a => if p = (a, false) then 1 else 0

private theorem forwardIsometry_isometry (ιA : Type*) [Fintype ιA] [DecidableEq ιA] :
    (forwardIsometry ιA)ᴴ * forwardIsometry ιA = 1 := by
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type]
  by_cases h : a = b
  · subst h; simp [forwardIsometry, Matrix.conjTranspose_apply, ite_and]
  · simp [forwardIsometry, Matrix.conjTranspose_apply, ite_and, h, Ne.symm h]

/-- Forwarding channel `Φ(ρ) = ρ ⊗ |false⟩⟨false|` sending the ciphertext intact to Bob and a
fixed `|0⟩` ancilla to Charlie. -/
noncomputable def forwardToBobChannel (ιA : Type*) [Fintype ιA] [DecidableEq ιA] :
    QuantumChannel ιA (ιA × Bool) :=
  QuantumChannel.ofIsometry (forwardIsometry ιA) (forwardIsometry_isometry ιA)

theorem forwardToBobChannel_apply {ιA : Type*} [Fintype ιA] [DecidableEq ιA]
    (ρ : Matrix ιA ιA ℂ) :
    (forwardToBobChannel ιA).toLinearMap ρ = ρ ⊗ₖ Matrix.single false false (1 : ℂ) := by
  rw [forwardToBobChannel, QuantumChannel.ofIsometry_apply]
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  rw [kroneckerMap_apply, Matrix.single_apply, Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, forwardIsometry, Matrix.conjTranspose_apply, Matrix.of_apply]
  cases b₁ <;> cases b₂
  · simp only [↓reduceIte, and_self, mul_one]
    rw [Finset.sum_eq_single a₂]
    · rw [Finset.sum_eq_single a₁]
      · simp
      · intro k _ hk; simp [hk.symm]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro k _ hk; simp [hk.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · simp
  · simp
  · simp

/-- The baseline splitting attack of Section 1 against Construction 1: cloner forwards Alice's
ciphertext to Bob, Bob decrypts honestly, and Charlie always guesses `false` (`0`). -/
noncomputable def forwardToBobAttack {Θ ιA : Type*} [Fintype ιA] [DecidableEq ιA]
    (E : ReflectionEnsemble Θ ιA) : SplittingAttack Θ ιA ιA Bool where
  cloner := forwardToBobChannel ιA
  bob := E.decPOVM
  charlie := fun _ => POVM.const false

/-- The baseline forwarding attack achieves winning probability exactly `1 / 2` on every
`ReflectionEnsemble` (and in particular on the `n`-qubit Pauli scheme for every `n ≥ 1`). -/
theorem cloningWinProb_forwardToBobAttack {Θ ιA : Type*} [Fintype Θ] [Nonempty Θ]
    [Fintype ιA] [DecidableEq ιA] [Nonempty ιA]
    (E : ReflectionEnsemble Θ ιA) :
    cloningWinProb E.encState (forwardToBobAttack E) = (1 : ℝ) / 2 := by
  have hMpos : (Fintype.card Θ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [cloningWinProb_eq_sum_densityProb]
  have hterm : ∀ θ : Θ,
      ∑ a : Bool,
        (((forwardToBobAttack E).bob θ).kronecker ((forwardToBobAttack E).charlie θ)).densityProb
          ((forwardToBobAttack E).cloner.toLinearMap (E.encState θ a)) (a, a) = 1 := by
    intro θ
    rw [Fintype.sum_bool]
    have hfalse : (((forwardToBobAttack E).bob θ).effect false ⊗ₖ
        ((forwardToBobAttack E).charlie θ).effect false *
        (forwardToBobAttack E).cloner.toLinearMap (E.encState θ false)).trace.re = 1 := by
      dsimp only [forwardToBobAttack]
      rw [forwardToBobChannel_apply, ← mul_kronecker_mul, Matrix.trace_kronecker]
      have hC : ((POVM.const (ι := Bool) false).effect false *
          Matrix.single false false (1 : ℂ)).trace = 1 := by
        simp [POVM.const, Matrix.trace]
      rw [hC, mul_one]
      exact E.perfectlyCorrect θ false
    have htrue : (((forwardToBobAttack E).bob θ).effect true ⊗ₖ
        ((forwardToBobAttack E).charlie θ).effect true *
        (forwardToBobAttack E).cloner.toLinearMap (E.encState θ true)).trace.re = 0 := by
      dsimp only [forwardToBobAttack]
      rw [forwardToBobChannel_apply, ← mul_kronecker_mul, Matrix.trace_kronecker]
      have hC : ((POVM.const (ι := Bool) false).effect true *
          Matrix.single false false (1 : ℂ)).trace = 0 := by
        simp [POVM.const, Matrix.trace]
      rw [hC, mul_zero, Complex.zero_re]
    change (((forwardToBobAttack E).bob θ).effect true ⊗ₖ
        ((forwardToBobAttack E).charlie θ).effect true *
        (forwardToBobAttack E).cloner.toLinearMap (E.encState θ true)).trace.re +
      (((forwardToBobAttack E).bob θ).effect false ⊗ₖ
        ((forwardToBobAttack E).charlie θ).effect false *
        (forwardToBobAttack E).cloner.toLinearMap (E.encState θ false)).trace.re = 1
    rw [htrue, hfalse, zero_add]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  field_simp [hMpos]

/-- Joint non-vacuity witness for **Main Theorem 1** on the 2-qubit Pauli scheme (`n = 2`,
15 non-identity Pauli keys on `ℂ^4`). -/
theorem pauli_main_witness_n2 :
    cloningWinProb (pauliReflectionEnsemble 2).encState
      (forwardToBobAttack (pauliReflectionEnsemble 2)) = (1 : ℝ) / 2 ∧
    cloningWinProb (pauliReflectionEnsemble 2).encState
      (forwardToBobAttack (pauliReflectionEnsemble 2)) ≤
      (1 : ℝ) / 2 + (1 / 2) * Real.sqrt ((2 : ℝ) ^ 2 / ((4 : ℝ) ^ 2 - 1)) := by
  have _ : Nonempty (NonIdPauliLabel 2) := nonempty_nonIdPauliLabel (by decide)
  exact ⟨cloningWinProb_forwardToBobAttack (pauliReflectionEnsemble 2),
    pauli_unclonable_security (by decide) (forwardToBobAttack (pauliReflectionEnsemble 2))⟩

/-! ### Non-Commuting Witness for Theorem 6.2 (`separator_bound`) -/

/-- Non-commuting `2 × 2` Hermitian witness (`S_B = X`, `S_C = Z`, `D = I`, `δ = 1`, `γ = 1/2`)
jointly inhabiting every hypothesis of Theorem 6.2 (`separator_bound`). -/
theorem separator_witness_noncommuting :
    pauliX * pauliZ ≠ pauliZ * pauliX ∧
    pauliX.IsHermitian ∧ pauliZ.IsHermitian ∧ (1 : Matrix Bool Bool ℂ).IsHermitian ∧
    ((1 : Matrix Bool Bool ℂ) - (2 : ℂ)⁻¹ • (pauliX - pauliZ)).PosSemidef ∧
    ((1 : Matrix Bool Bool ℂ) - (2 : ℂ)⁻¹ • (pauliZ - pauliX)).PosSemidef ∧
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
      (pauliX * ((1 : Matrix Bool Bool ℂ) + (1 : ℂ) • 1)⁻¹ * pauliZ)‖ ≤ (1 / 2 : ℝ) ∧
    (((max (1 : ℝ) (1 / 2 : ℝ) : ℝ) : ℂ) • (1 : Matrix Bool Bool ℂ) -
      ((2 : ℂ)⁻¹ • (pauliX + pauliZ) - 1)).PosSemidef := by
  have hnc : pauliX * pauliZ ≠ pauliZ * pauliX := by
    intro h
    have h01 := congrFun (congrFun h false) true
    simp [Matrix.mul_apply, pauliX_apply, pauliZ_apply] at h01
    norm_num at h01
  have hpsd_diff : ∀ s : ℝ, s * s = 1 →
      ((1 : Matrix Bool Bool ℂ) - (2 : ℂ)⁻¹ • ((s : ℂ) • (pauliX - pauliZ))).PosSemidef := by
    intro s hs
    have hsc : (s : ℂ) * (s : ℂ) = 1 := by exact_mod_cast hs
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    have hH :
        ((1 : Matrix Bool Bool ℂ) - (2 : ℂ)⁻¹ • ((s : ℂ) • (pauliX - pauliZ))).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
        Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
        pauliX_isHermitian.eq, pauliZ_isHermitian.eq]
      simp
    refine ⟨hH, fun x => ?_⟩
    have hsq : ((1 : Matrix Bool Bool ℂ) - (2 : ℂ)⁻¹ • ((s : ℂ) • (pauliX - pauliZ))) =
        (2 : ℂ)⁻¹ • ((1 : Matrix Bool Bool ℂ) - (2 : ℂ)⁻¹ • ((s : ℂ) • (pauliX - pauliZ)))ᴴ *
          ((1 : Matrix Bool Bool ℂ) - (2 : ℂ)⁻¹ • ((s : ℂ) • (pauliX - pauliZ))) +
        (4 : ℂ)⁻¹ • (1 : Matrix Bool Bool ℂ) := by
      rw [hH.eq]
      ext b c
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
        Matrix.mul_one, smul_smul, pauliX_mul_self, pauliZ_mul_self, pauliZ_mul_pauliX,
        Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
      linear_combination (-(1 / 4 : ℂ)) * (1 : Matrix Bool Bool ℂ) b c * hsc
    have hquad_nn : (((1 : Matrix Bool Bool ℂ) -
        (2 : ℂ)⁻¹ • ((s : ℂ) • (pauliX - pauliZ)))ᴴ *
        ((1 : Matrix Bool Bool ℂ) - (2 : ℂ)⁻¹ • ((s : ℂ) • (pauliX - pauliZ)))).PosSemidef :=
      Matrix.posSemidef_conjTranspose_mul_self _
    have hsum_psd : ((2 : ℂ)⁻¹ • (((1 : Matrix Bool Bool ℂ) -
        (2 : ℂ)⁻¹ • ((s : ℂ) • (pauliX - pauliZ)))ᴴ *
        ((1 : Matrix Bool Bool ℂ) - (2 : ℂ)⁻¹ • ((s : ℂ) • (pauliX - pauliZ)))) +
        (4 : ℂ)⁻¹ • (1 : Matrix Bool Bool ℂ)).PosSemidef := by
      have h1 : ((2 : ℂ)⁻¹ • (((1 : Matrix Bool Bool ℂ) -
          (2 : ℂ)⁻¹ • ((s : ℂ) • (pauliX - pauliZ)))ᴴ *
          ((1 : Matrix Bool Bool ℂ) - (2 : ℂ)⁻¹ • ((s : ℂ) • (pauliX - pauliZ))))).PosSemidef := by
        have hs' := hquad_nn.smul (show (0 : ℝ) ≤ 2⁻¹ by positivity)
        have heq : (2⁻¹ : ℝ) • (((1 : Matrix Bool Bool ℂ) -
            (2 : ℂ)⁻¹ • ((s : ℂ) • (pauliX - pauliZ)))ᴴ *
            ((1 : Matrix Bool Bool ℂ) - (2 : ℂ)⁻¹ • ((s : ℂ) • (pauliX - pauliZ)))) =
            (2 : ℂ)⁻¹ • (((1 : Matrix Bool Bool ℂ) -
            (2 : ℂ)⁻¹ • ((s : ℂ) • (pauliX - pauliZ)))ᴴ *
            ((1 : Matrix Bool Bool ℂ) - (2 : ℂ)⁻¹ • ((s : ℂ) • (pauliX - pauliZ)))) := by
          ext i j; simp [Complex.real_smul]
        rwa [heq] at hs'
      have h2 : ((4 : ℂ)⁻¹ • (1 : Matrix Bool Bool ℂ)).PosSemidef := by
        have hs' := (Matrix.PosSemidef.one (n := Bool) (R := ℂ)).smul
          (show (0 : ℝ) ≤ 4⁻¹ by positivity)
        have heq : (4⁻¹ : ℝ) • (1 : Matrix Bool Bool ℂ) = (4 : ℂ)⁻¹ • (1 : Matrix Bool Bool ℂ) := by
          ext i j; simp [Complex.real_smul]
        rwa [heq] at hs'
      exact h1.add h2
    have hsmul_assoc : (2 : ℂ)⁻¹ • ((1 : Matrix Bool Bool ℂ) -
        (2 : ℂ)⁻¹ • ((s : ℂ) • (pauliX - pauliZ)))ᴴ *
        ((1 : Matrix Bool Bool ℂ) - (2 : ℂ)⁻¹ • ((s : ℂ) • (pauliX - pauliZ))) =
        (2 : ℂ)⁻¹ • (((1 : Matrix Bool Bool ℂ) -
        (2 : ℂ)⁻¹ • ((s : ℂ) • (pauliX - pauliZ)))ᴴ *
        ((1 : Matrix Bool Bool ℂ) - (2 : ℂ)⁻¹ • ((s : ℂ) • (pauliX - pauliZ)))) := by
      rw [Matrix.smul_mul]
    rw [hsmul_assoc] at hsq
    rw [hsq]
    exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hsum_psd).2 x
  have h1 : ((1 : Matrix Bool Bool ℂ) - (2 : ℂ)⁻¹ • (pauliX - pauliZ)).PosSemidef := by
    simpa using hpsd_diff 1 (by norm_num)
  have h2 : ((1 : Matrix Bool Bool ℂ) - (2 : ℂ)⁻¹ • (pauliZ - pauliX)).PosSemidef := by
    have h := hpsd_diff (-1) (by norm_num)
    have heq : ((1 : Matrix Bool Bool ℂ) - (2 : ℂ)⁻¹ • (((-1 : ℝ) : ℂ) • (pauliX - pauliZ))) =
        (1 : Matrix Bool Bool ℂ) - (2 : ℂ)⁻¹ • (pauliZ - pauliX) := by
      ext b c; simp
    rwa [heq] at h
  have hinv2 : ((1 : Matrix Bool Bool ℂ) + (1 : ℂ) • 1)⁻¹ = (2 : ℂ)⁻¹ • 1 := by
    refine Matrix.inv_eq_right_inv ?_
    ext b c
    simp only [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hnorm : ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
      (pauliX * ((1 : Matrix Bool Bool ℂ) + (1 : ℂ) • 1)⁻¹ * pauliZ)‖ ≤ (1 / 2 : ℝ) := by
    rw [hinv2, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, map_smul, norm_smul,
      show ‖(2 : ℂ)⁻¹‖ = (1 / 2 : ℝ) by norm_num]
    have hXZ_unit : pauliX * pauliZ ∈ Matrix.unitaryGroup Bool ℂ :=
      Submonoid.mul_mem _ pauliX_mem_unitaryGroup pauliZ_mem_unitaryGroup
    have hle1 : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (pauliX * pauliZ)‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
      rw [one_mul, (Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM _).mp hXZ_unit v]
    nlinarith
  have hsep := separator_bound pauliX_isHermitian pauliZ_isHermitian Matrix.isHermitian_one
    h1 h2 (δ := 1) (γ := 1 / 2) (by norm_num) hnorm
  exact ⟨hnc, pauliX_isHermitian, pauliZ_isHermitian, Matrix.isHermitian_one, h1, h2, hnorm, hsep⟩

/-! ### Concrete Haar-Scheme Witness on `U(4)` (Theorem 7.2) -/

/-- Joint non-vacuity witness for **Theorem 7.2 (`haar_unclonable_security`)** on the compact
non-abelian unitary group `U(4)` (`n = 2`, `G = ⊤`) equipped with its normalized Haar probability
measure and the baseline forwarding attack (Bob decrypts with `haarDecPOVM`, Charlie guesses
`0`). -/
theorem haar_witness_U4 :
    let G : Subgroup (Matrix.unitaryGroup (Fin 2 → Bool) ℂ) := ⊤
    let _ : MeasurableSpace G := borel G
    let _ : BorelSpace G := ⟨rfl⟩
    let _ : CompactSpace G := isCompact_iff_compactSpace.mp isCompact_univ
    let μ : Measure G := normalizedHaarMeasure G
    haarCloningWinProb (n := 2) (by decide) μ
      (forwardToBobChannel (Fin 2 → Bool))
      (fun U => haarDecPOVM (by decide) U.1)
      (fun _ => POVM.const false) = (1 : ℝ) / 2 ∧
    haarCloningWinProb (n := 2) (by decide) μ
      (forwardToBobChannel (Fin 2 → Bool))
      (fun U => haarDecPOVM (by decide) U.1)
      (fun _ => POVM.const false) ≤
      (1 : ℝ) / 2 + (1 / 2) * Real.sqrt ((2 : ℝ) ^ 2 / ((4 : ℝ) ^ 2 - 1)) := by
  let G : Subgroup (Matrix.unitaryGroup (Fin 2 → Bool) ℂ) := ⊤
  let _ : MeasurableSpace G := borel G
  let _ : BorelSpace G := ⟨rfl⟩
  let _ : CompactSpace G := isCompact_iff_compactSpace.mp isCompact_univ
  let μ : Measure G := normalizedHaarMeasure G
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_normalizedHaarMeasure G
  have _ : μ.IsHaarMeasure := isHaarMeasure_normalizedHaarMeasure G
  have hconst : ∀ U : G,
      haarCloningWinProbAt (n := 2) (by decide)
        (forwardToBobChannel (Fin 2 → Bool))
        (fun U => haarDecPOVM (by decide) U.1)
        (fun _ => POVM.const false) U = (1 : ℝ) / 2 := by
    intro U
    rw [haarCloningWinProbAt_eq_half_sum_densityProb, Fintype.sum_bool]
    have hfalse : (((haarDecPOVM (by decide) U.1).effect false ⊗ₖ
        (POVM.const (ι := Bool) false).effect false) *
        (forwardToBobChannel (Fin 2 → Bool)).toLinearMap
          (haarEncState (by decide) U.1 false)).trace.re = 1 := by
      rw [forwardToBobChannel_apply, ← mul_kronecker_mul, Matrix.trace_kronecker]
      have hC : ((POVM.const (ι := Bool) false).effect false *
          Matrix.single false false (1 : ℂ)).trace = 1 := by
        simp [POVM.const, Matrix.trace]
      rw [hC, mul_one]
      exact haarScheme_perfectlyCorrect (by decide) U.1 false
    have htrue : (((haarDecPOVM (by decide) U.1).effect true ⊗ₖ
        (POVM.const (ι := Bool) false).effect true) *
        (forwardToBobChannel (Fin 2 → Bool)).toLinearMap
          (haarEncState (by decide) U.1 true)).trace.re = 0 := by
      rw [forwardToBobChannel_apply, ← mul_kronecker_mul, Matrix.trace_kronecker]
      have hC : ((POVM.const (ι := Bool) false).effect true *
          Matrix.single false false (1 : ℂ)).trace = 0 := by
        simp [POVM.const, Matrix.trace]
      rw [hC, mul_zero, Complex.zero_re]
    change (2 : ℝ)⁻¹ * ((((haarDecPOVM (by decide) U.1).effect true ⊗ₖ
        (POVM.const (ι := Bool) false).effect true) *
        (forwardToBobChannel (Fin 2 → Bool)).toLinearMap
          (haarEncState (by decide) U.1 true)).trace.re +
      (((haarDecPOVM (by decide) U.1).effect false ⊗ₖ
        (POVM.const (ι := Bool) false).effect false) *
        (forwardToBobChannel (Fin 2 → Bool)).toLinearMap
          (haarEncState (by decide) U.1 false)).trace.re) = (1 : ℝ) / 2
    rw [htrue, hfalse]
    norm_num
  have hmeas : AEStronglyMeasurable
      (haarCloningWinProbAt (n := 2) (by decide)
        (forwardToBobChannel (Fin 2 → Bool))
        (fun U => haarDecPOVM (by decide) U.1)
        (fun _ => POVM.const false)) μ := by
    have hfn : haarCloningWinProbAt (n := 2) (by decide)
        (forwardToBobChannel (Fin 2 → Bool))
        (fun U => haarDecPOVM (by decide) U.1)
        (fun _ => POVM.const false) = fun _ => (1 : ℝ) / 2 := funext hconst
    rw [hfn]
    exact aestronglyMeasurable_const
  have heq_half : haarCloningWinProb (n := 2) (by decide) μ
      (forwardToBobChannel (Fin 2 → Bool))
      (fun U => haarDecPOVM (by decide) U.1)
      (fun _ => POVM.const false) = (1 : ℝ) / 2 :=
    haarCloningWinProb_eq_const (by decide) μ _ _ _ hconst
  exact ⟨heq_half, full_unitary_haar_unclonable_security (by decide) μ
    (forwardToBobChannel (Fin 2 → Bool))
    (fun U => haarDecPOVM (by decide) U.1)
    (fun _ => POVM.const false) hmeas⟩

end Papers.arxiv_2607_21811
