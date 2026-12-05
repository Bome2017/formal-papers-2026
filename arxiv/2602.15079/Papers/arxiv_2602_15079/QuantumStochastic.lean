module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nana Liu, "Fundamental questions on
   robustness and accuracy for classical and quantum learning algorithms", arXiv:2602.15079
   (v1), https://arxiv.org/abs/2602.15079. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.HolevoHelstrom
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2602_15079.Definitions
public import TauCeti.LinearAlgebra.Matrix.Pauli

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Module

/-!
# Quantum Stochastic Classifiers, Kraus Noise, Incompatible Noise, and Adversarial Perturbations

Complete formalization under standard Lean axioms of the binary quantum stochastic classification
theory, Kraus measurement/state perturbations, channel response curves, feature-correlated quantum
ensembles, incompatible noise, and quantum adversarial examples (`arXiv:2602.15079v1`):

## Source correspondence

- **Binary quantum stochastic classifier, class ensembles, Kraus duality, and trace-distance bound**
  (`main.tex` L436--462 & Appendix D L1277--1317, Lemma 1 `\label{eq:asdifference1}`, Eqs. 442,
  446, 451, 455, 1280--1316): `bornBinaryPmf`, `posEnsembleState`, `negEnsembleState`,
  `isDensityMatrix_posEnsembleState`, `isDensityMatrix_negEnsembleState`, `quantumBinaryStochAcc`,
  `stochasticAccuracy_bornBinaryPmf_eq`, `krausChannel_eq_adjointMap_krausChannel_conjTranspose`,
  `isEffect_krausChannel`, `isDensityMatrix_krausChannel_conjTranspose`,
  `quantumBinaryStochAcc_krausChannel`,
  `stochasticCiRobustAccuracy_bornBinaryPmf_krausChannel_eq`,
  `abs_stochasticCiRobustAccuracy_krausChannel_sub_le_traceDist`,
  `abs_quantumBinaryStochAcc_sub_eq`, `isDensityMatrix_half_add`,
  `abs_quantumBinaryStochAcc_sub_le_traceDist`,
  `abs_quantumBinaryStochAcc_helstromProjector_sub_eq_traceDist`,
  `traceDist_half_add_eq_zero_of_eq`.
- **Ensemble swap, single-qubit Pauli channel, and depolarization channel** (`main.tex` L466--500,
  Example 5, Eqs. 469, 475--499): `quantumBinaryStochAcc_eq_of_eq`,
  `quantumBinaryStochAcc_swap`, `abs_quantumBinaryStochAcc_swap_sub`, `qubitPauliChannel`,
  `isDensityMatrix_qubitPauliChannel`, `quantumBinaryStochAcc_qubitPauliChannel`,
  `qubitPauliChannel_slope_neg_iff`, `quantumBinaryStochAcc_qubitBitFlip`,
  `qubitBitFlip_slope_neg_iff`, `quantumBinaryStochAcc_qubitPhaseFlip`,
  `counterexample_pauli_literal_intercept`, `depolarizingChannel`,
  `isDensityMatrix_depolarizingChannel`, `quantumBinaryStochAcc_depolarizingChannel`,
  `depolarizingChannel_slope_pos`.
- **Adversarial quantum perturbations and pure-state overlap** (`main.tex` L501--511, Example 6,
  Eqs. 504--510): `traceDist_pureState_le_of_re_trace_mul_ge`,
  `quantumBinaryStochAcc_pureState_ensemble_swap`, `isRelevantPerturbation_of_swap_classes`,
  `counterexample_example6_literal_unsquared_eps`, `counterexample_example6_unequal_weights`.
- **Feature-correlated quantum ensemble trade-off and trace-distance bound** (`main.tex` L514--562
  & Appendix C L1218--1276, Example 7, Eqs. 516--560, 1258--1275): `featureCorrelatedAcc`,
  `featureCorrelatedAcc_eq_quantumBinaryStochAcc`, `featureCorrelatedAcc_intraClassSwap_le`,
  `featureCorrelatedAcc_intraClassSwap_le_of_featureOnly`,
  `isIrrelevantPerturbation_of_same_class`, `featureCorrelatedAcc_pureState_intraClassSwap`,
  `counterexample_example7_unconstrained_states`, `featureStateA`, `featureStateB`,
  `isDensityMatrix_featureStateA`, `isDensityMatrix_featureStateB`, `featureStateA_one`,
  `featureStateB_one`, `abs_featureCorrelatedAcc_sub_le_traceDist`,
  `counterexample_example7_literal_barSigma`.
- **Incompatible noise and quantum adversarial examples** (`main.tex` L630--669, Definition 17,
  Example 8, Eqs. 636, 645--652, 660--667): `IsIncompatibleNoise`, `depolAccCurve`,
  `bitFlipAccCurve`, `deriv_bitFlipAccCurve_div_depolAccCurve`,
  `isIncompatibleNoise_depol_bitFlip_iff`, `counterexample_example8_literal_bitFlip`,
  `IsQuantumAdversarialExample`, `pcAdvRobustness_le_of_isQuantumAdversarialExample`,
  `exists_qubit_quantumAdversarialExample`.

## Formalization Notes

1. **Single-qubit Pauli channel intercept and bit-flip parameter typo** (`main.tex` L475, Eq. 483,
   L485): Eq. 475 omits the Pauli conjugation written out in Eq. 479; Eq. 483 writes intercept
   `(3 / 2) (p₁ + p₂)` instead of `p₁ + p₂` (refuted by `counterexample_pauli_literal_intercept`,
   proved sharply in `quantumBinaryStochAcc_qubitPauliChannel`); L485 writes `p₂ > 1 / 2` for the
   bit-flip case `p₂ = p₃ = 0` where the active bit-flip rate is `p₁ > 1 / 2`.
2. **Pure-state overlap exponent and unequal weights in adversarial/swap conditions** (`main.tex`
   Example 6 Eq. 508 & Example 7 Eq. 551): for pure states `τ(σ⁺, σ⁻) = √(1 - Tr(σ⁺ σ⁻))`, so
   `τ ≤ ε_max` requires `Tr(σ⁺ σ⁻) ≥ 1 - ε_max²` rather than `1 - ε_max` (refuted by
   `counterexample_example6_literal_unsquared_eps`, proved sharply in
   `traceDist_pureState_le_of_re_trace_mul_ge` and
   `featureCorrelatedAcc_pureState_intraClassSwap`). Moreover, in Eq. 508 unequal weights
   `p_{+,i} ≠ p_{-,i}` break sufficiency even with `1 - ε_max²` via both ratio inflation
   `p_{-,i} / p_{+,i} > 1` (while `τ > ε_max`) and mismatched ensembles breaking `Ã_s = 1 - A_s`
   under `σ_i^+ ↔ σ_i^-` even at `τ = 0` (refuted by `counterexample_example6_unequal_weights`,
   repaired under matched weights `w` in `quantumBinaryStochAcc_pureState_ensemble_swap`).
3. **Class-conditional feature independence in feature-correlated swap bound** (`main.tex`
   Example 7, Eq. 539 & Appendix C Eq. 1275): the bound `Ã_s ≤ (f₀ / (1 - f₀)) (1 - A_s)` uses
   the class-conditional independence `P_s(h_s = 1 | f₀ = ±1)` from Eq. 1229 (more generally
   `a + b ≤ 1`) and fails on unconstrained class-feature states (refuted by
   `counterexample_example7_unconstrained_states`).
4. **Feature-correlated trace-distance operators** (`main.tex` Example 7, Eqs. 555--560): the
   displayed operators `Σ̄_A, Σ̄_B` have trace `16 f₀ + 4` rather than `1` and give `Σ̄_A = Σ̄_B` on
   nontrivial perturbations with `|Ã_s - A_s| > 0` at `f₀ = 3 / 5 > 1 / 2` (refuted by
   `counterexample_example7_literal_barSigma`, repaired via normalized density matrices
   `featureStateA` and `featureStateB` in `abs_featureCorrelatedAcc_sub_le_traceDist`).
5. **Single-qubit bit-flip accuracy curve scaling** (`main.tex` Example 8, Eqs. 646, 650): Eq. 646
   writes `(1 / 2 - p₂) A_s + (1 / 2 + p₂) / 2` instead of `(1 - 2 p₂) A_s + p₂` (giving `3 / 4`
   instead of `1` at `p₂ = 0, A_s = 1`, refuted by `counterexample_example8_literal_bitFlip`),
   though the incompatibility threshold `p₂ > 1 / 2` for `p₁ < 1` remains unchanged
   (`isIncompatibleNoise_depol_bitFlip_iff`).
-/

public section

open scoped BigOperators ENNReal Matrix ComplexOrder

namespace Papers.arxiv_2602_15079

/-! ### 1. Binary Quantum Stochastic Classifier, Kraus Noise, and Trace-Distance Bound -/

section BinaryQuantumStochastic

variable {Ω ι m : Type*}

private lemma posSemidef_sum (s : Finset Ω) (f : Ω → Matrix m m ℂ)
    (hf : ∀ ω ∈ s, (f ω).PosSemidef) : (∑ ω ∈ s, f ω).PosSemidef :=
  Finset.sum_induction f (fun M ↦ M.PosSemidef) (fun _ _ ha hb ↦ ha.add hb)
    Matrix.PosSemidef.zero hf

/-- Born-rule binary outcome distribution on `Bool` (`true` for `+1`, `false` for `-1`) induced by
quantum measurement effect `P₁` (`0 ≤ P₁ ≤ 1`) on density matrix `ρ`. -/
noncomputable def bornBinaryPmf [Fintype m] [DecidableEq m]
    (P₁ ρ : Matrix m m ℂ) (hP : P₁.IsEffect) (hρ : ρ.IsDensityMatrix) : PMF Bool :=
  PMF.ofFintype
    (fun b ↦ if b then ENNReal.ofReal (RCLike.re (P₁ * ρ).trace)
      else ENNReal.ofReal (RCLike.re ((1 - P₁) * ρ).trace))
    (by
      have h1 := (hP.re_trace_mul_mem_Icc hρ).1
      have h2 := (hP.one_sub.re_trace_mul_mem_Icc hρ).1
      rw [Fintype.sum_bool]; simp only [↓reduceIte, Bool.false_eq_true]
      rw [← ENNReal.ofReal_add h1 h2,
        show RCLike.re (P₁ * ρ).trace + RCLike.re ((1 - P₁) * ρ).trace = 1 by
          rw [sub_mul, one_mul, Matrix.trace_sub, map_sub, add_sub_cancel, hρ.re_trace],
        ENNReal.ofReal_one])

/-- Evaluation of `bornBinaryPmf` at outcome `true`. -/
@[simp, grind =]
lemma bornBinaryPmf_apply_true [Fintype m] [DecidableEq m]
    (P₁ ρ : Matrix m m ℂ) (hP : P₁.IsEffect) (hρ : ρ.IsDensityMatrix) :
    bornBinaryPmf P₁ ρ hP hρ true = ENNReal.ofReal (RCLike.re (P₁ * ρ).trace) := by
  simp [bornBinaryPmf]

/-- Evaluation of `bornBinaryPmf` at outcome `false`. -/
@[simp, grind =]
lemma bornBinaryPmf_apply_false [Fintype m] [DecidableEq m]
    (P₁ ρ : Matrix m m ℂ) (hP : P₁.IsEffect) (hρ : ρ.IsDensityMatrix) :
    bornBinaryPmf P₁ ρ hP hρ false = ENNReal.ofReal (RCLike.re ((1 - P₁) * ρ).trace) := by
  simp [bornBinaryPmf]

/-- Real probability assigned to `true` by `bornBinaryPmf`. -/
lemma toReal_bornBinaryPmf_true [Fintype m] [DecidableEq m]
    (P₁ ρ : Matrix m m ℂ) (hP : P₁.IsEffect) (hρ : ρ.IsDensityMatrix) :
    (bornBinaryPmf P₁ ρ hP hρ true).toReal = RCLike.re (P₁ * ρ).trace := by
  rw [bornBinaryPmf_apply_true, ENNReal.toReal_ofReal (hP.re_trace_mul_mem_Icc hρ).1]

/-- Real probability assigned to `false` by `bornBinaryPmf`. -/
lemma toReal_bornBinaryPmf_false [Fintype m] [DecidableEq m]
    (P₁ ρ : Matrix m m ℂ) (hP : P₁.IsEffect) (hρ : ρ.IsDensityMatrix) :
    (bornBinaryPmf P₁ ρ hP hρ false).toReal = RCLike.re ((1 - P₁) * ρ).trace := by
  rw [bornBinaryPmf_apply_false,
    ENNReal.toReal_ofReal (hP.one_sub.re_trace_mul_mem_Icc hρ).1]

/-- Normalized positive-class ensemble state
`Σ⁺ = (∑_{c(ω) = true} p(ω))⁻¹ • ∑_{c(ω) = true} p(ω) • σ(ω)`. -/
noncomputable def posEnsembleState [Fintype Ω] (p : PMF Ω) (σ : Ω → Matrix m m ℂ)
    (c : Ω → Bool) : Matrix m m ℂ :=
  (∑ ω with c ω = true, (p ω).toReal)⁻¹ • ∑ ω with c ω = true, (p ω).toReal • σ ω

/-- Definitional expansion of `posEnsembleState`. -/
lemma posEnsembleState_def [Fintype Ω] (p : PMF Ω) (σ : Ω → Matrix m m ℂ) (c : Ω → Bool) :
    posEnsembleState p σ c =
      (∑ ω with c ω = true, (p ω).toReal)⁻¹ • ∑ ω with c ω = true, (p ω).toReal • σ ω := by rfl

/-- Normalized negative-class ensemble state
`Σ⁻ = (∑_{c(ω) = false} p(ω))⁻¹ • ∑_{c(ω) = false} p(ω) • σ(ω)`. -/
noncomputable def negEnsembleState [Fintype Ω] (p : PMF Ω) (σ : Ω → Matrix m m ℂ)
    (c : Ω → Bool) : Matrix m m ℂ :=
  (∑ ω with c ω = false, (p ω).toReal)⁻¹ • ∑ ω with c ω = false, (p ω).toReal • σ ω

/-- Definitional expansion of `negEnsembleState`. -/
lemma negEnsembleState_def [Fintype Ω] (p : PMF Ω) (σ : Ω → Matrix m m ℂ) (c : Ω → Bool) :
    negEnsembleState p σ c =
      (∑ ω with c ω = false, (p ω).toReal)⁻¹ • ∑ ω with c ω = false, (p ω).toReal • σ ω := by rfl

private lemma isDensityMatrix_weighted_filter [Fintype m]
    (p : PMF Ω) (σ : Ω → Matrix m m ℂ) (s : Finset Ω)
    (hs : 0 < ∑ ω ∈ s, (p ω).toReal) (hσ : ∀ ω, (σ ω).IsDensityMatrix) :
    ((∑ ω ∈ s, (p ω).toReal)⁻¹ • ∑ ω ∈ s, (p ω).toReal • σ ω).IsDensityMatrix := by
  refine Matrix.isDensityMatrix_iff.mpr ⟨(posSemidef_sum s (fun ω ↦ (p ω).toReal • σ ω)
    fun ω _ ↦ (hσ ω).posSemidef.smul ENNReal.toReal_nonneg).smul (inv_nonneg.mpr hs.le), ?_⟩
  simpa [Matrix.trace_smul, Matrix.trace_sum, fun ω ↦ (hσ ω).trace, Complex.real_smul,
    ← Complex.ofReal_sum] using inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hs.ne')

/-- When the positive class has positive total probability and all input states are density
matrices, `posEnsembleState p σ c` is a density matrix. -/
theorem isDensityMatrix_posEnsembleState [Fintype Ω] [Fintype m]
    (p : PMF Ω) (σ : Ω → Matrix m m ℂ) (c : Ω → Bool)
    (hpos : 0 < ∑ ω with c ω = true, (p ω).toReal) (hσ : ∀ ω, (σ ω).IsDensityMatrix) :
    (posEnsembleState p σ c).IsDensityMatrix :=
  isDensityMatrix_weighted_filter p σ _ hpos hσ

/-- When the negative class has positive total probability and all input states are density
matrices, `negEnsembleState p σ c` is a density matrix. -/
theorem isDensityMatrix_negEnsembleState [Fintype Ω] [Fintype m]
    (p : PMF Ω) (σ : Ω → Matrix m m ℂ) (c : Ω → Bool)
    (hneg : 0 < ∑ ω with c ω = false, (p ω).toReal) (hσ : ∀ ω, (σ ω).IsDensityMatrix) :
    (negEnsembleState p σ c).IsDensityMatrix :=
  isDensityMatrix_weighted_filter p σ _ hneg hσ

/-- Expected accuracy `(1 / 2) * Re Tr(P₁ * (ρPos - ρNeg)) + 1 / 2` of a binary quantum stochastic
classifier on an unbiased binary ensemble `(ρPos, ρNeg)`. -/
noncomputable def quantumBinaryStochAcc [Fintype m] (P₁ ρPos ρNeg : Matrix m m ℂ) : ℝ :=
  (1 / 2) * RCLike.re (P₁ * (ρPos - ρNeg)).trace + 1 / 2

/-- Definitional expansion of `quantumBinaryStochAcc`. -/
lemma quantumBinaryStochAcc_def [Fintype m] (P₁ ρPos ρNeg : Matrix m m ℂ) :
    quantumBinaryStochAcc P₁ ρPos ρNeg =
      (1 / 2) * RCLike.re (P₁ * (ρPos - ρNeg)).trace + 1 / 2 := by rfl

private lemma re_trace_mul_weighted_sum [Fintype m] (s : Finset Ω) (w : Ω → ℝ)
    (P₁ : Matrix m m ℂ) (σ : Ω → Matrix m m ℂ) :
    ∑ ω ∈ s, w ω * RCLike.re (P₁ * σ ω).trace =
      RCLike.re (P₁ * ∑ ω ∈ s, w ω • σ ω).trace := by
  rw [Matrix.mul_sum, Matrix.trace_sum, map_sum RCLike.re]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [mul_smul_comm, Matrix.trace_smul, RCLike.smul_re]

/-- For an unbiased dataset (`∑_{c(ω) = true} p(ω) = 1 / 2` and `∑_{c(ω) = false} p(ω) = 1 / 2`),
the discrete stochastic accuracy of `bornBinaryPmf` equals `quantumBinaryStochAcc` evaluated on the
normalized class-conditional ensemble states `posEnsembleState` and `negEnsembleState`. -/
theorem stochasticAccuracy_bornBinaryPmf_eq [Fintype Ω] [Fintype m] [DecidableEq m]
    (p : PMF Ω) (σ : Ω → Matrix m m ℂ) (c : Ω → Bool) (P₁ : Matrix m m ℂ)
    (hP : P₁.IsEffect) (hσ : ∀ ω, (σ ω).IsDensityMatrix)
    (hpos : ∑ ω with c ω = true, (p ω).toReal = 1 / 2)
    (hneg : ∑ ω with c ω = false, (p ω).toReal = 1 / 2) :
    stochasticAccuracy p (fun ω ↦ bornBinaryPmf P₁ (σ ω) hP (hσ ω)) c =
      quantumBinaryStochAcc P₁ (posEnsembleState p σ c) (negEnsembleState p σ c) := by
  rw [stochasticAccuracy_def,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun ω ↦ c ω = true),
    show Finset.univ.filter (fun ω ↦ ¬c ω = true) =
      Finset.univ.filter (fun ω ↦ c ω = false) by ext ω; simp]
  have hsum_pos :
      (∑ ω with c ω = true, (p ω).toReal * (bornBinaryPmf P₁ (σ ω) hP (hσ ω) (c ω)).toReal) =
        (1 / 2) * RCLike.re (P₁ * posEnsembleState p σ c).trace := by
    rw [Finset.sum_congr rfl fun ω hω ↦ by
        rw [(Finset.mem_filter.mp hω).2, toReal_bornBinaryPmf_true],
      re_trace_mul_weighted_sum, posEnsembleState_def, hpos, mul_smul_comm,
      Matrix.trace_smul, RCLike.smul_re]; ring
  have hsum_neg :
      (∑ ω with c ω = false, (p ω).toReal * (bornBinaryPmf P₁ (σ ω) hP (hσ ω) (c ω)).toReal) =
        1 / 2 - (1 / 2) * RCLike.re (P₁ * negEnsembleState p σ c).trace := by
    rw [Finset.sum_congr rfl fun ω hω ↦ by
        rw [(Finset.mem_filter.mp hω).2, toReal_bornBinaryPmf_false, sub_mul, one_mul,
          Matrix.trace_sub, map_sub, (hσ ω).re_trace, mul_sub, mul_one],
      Finset.sum_sub_distrib, hneg, re_trace_mul_weighted_sum, negEnsembleState_def, hneg,
      mul_smul_comm, Matrix.trace_smul, RCLike.smul_re]; ring
  rw [hsum_pos, hsum_neg, quantumBinaryStochAcc_def, mul_sub, Matrix.trace_sub, map_sub]; ring

private lemma trace_mul_single [Fintype m] [DecidableEq m] (B : Matrix m m ℂ) (i j : m) :
    (B * Matrix.single j i (1 : ℂ)).trace = B i j := by
  rw [Matrix.trace]; simp only [Matrix.diag_apply, Matrix.mul_apply]
  rw [Finset.sum_eq_single i (fun k _ hk ↦ Finset.sum_eq_zero fun r _ ↦ by simp [Ne.symm hk])
      (by simp),
    Finset.sum_eq_single j (fun r _ hr ↦ by simp [Ne.symm hr]) (by simp)]
  simp

/-- Hilbert--Schmidt duality linking the Heisenberg Kraus measurement perturbation
`Matrix.krausChannel E` to the adjoint of the Schrödinger Kraus state channel
`Matrix.krausChannel (fun l ↦ (E l)ᴴ)`. -/
theorem krausChannel_eq_adjointMap_krausChannel_conjTranspose
    [Fintype ι] [Fintype m] [DecidableEq m]
    (E : ι → Matrix m m ℂ) (M : Matrix m m ℂ) :
    Matrix.krausChannel E M =
      Matrix.adjointMap (Matrix.krausChannel (fun l ↦ (E l)ᴴ)) M := by
  ext i j
  rw [Matrix.adjointMap_apply, Matrix.krausChannel_apply, Matrix.krausChannel_apply,
    Matrix.mul_sum, Matrix.trace_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Matrix.conjTranspose_conjTranspose, ← trace_mul_single (E l * M * (E l)ᴴ) i j]
  calc ((E l * M * (E l)ᴴ) * Matrix.single j i (1 : ℂ)).trace
      = (E l * (M * (E l)ᴴ * Matrix.single j i (1 : ℂ))).trace := by simp only [Matrix.mul_assoc]
    _ = (M * (E l)ᴴ * Matrix.single j i (1 : ℂ) * E l).trace := Matrix.trace_mul_comm _ _
    _ = (M * ((E l)ᴴ * Matrix.single j i (1 : ℂ) * E l)).trace := by simp only [Matrix.mul_assoc]

/-- Under completeness `∑_l E_l * E_lᴴ = 1`, `Matrix.krausChannel E` preserves quantum
effects. -/
theorem isEffect_krausChannel [Fintype ι] [Fintype m] [DecidableEq m]
    {E : ι → Matrix m m ℂ} {P₁ : Matrix m m ℂ}
    (hE : ∑ l, E l * (E l)ᴴ = 1) (hP : P₁.IsEffect) :
    (Matrix.krausChannel E P₁).IsEffect := by
  rw [krausChannel_eq_adjointMap_krausChannel_conjTranspose]
  have hK : ∑ l, ((E l)ᴴ)ᴴ * (E l)ᴴ = 1 := by
    simpa only [Matrix.conjTranspose_conjTranspose] using hE
  exact (Matrix.isQuantumChannel_krausChannel hK).adjointMap_isEffect hP

/-- Under completeness `∑_l E_l * E_lᴴ = 1`, the conjugate-transpose Schrödinger Kraus channel
`Matrix.krausChannel (fun l ↦ (E l)ᴴ)` preserves density matrices. -/
theorem isDensityMatrix_krausChannel_conjTranspose [Fintype ι] [Fintype m] [DecidableEq m]
    {E : ι → Matrix m m ℂ} {ρ : Matrix m m ℂ}
    (hE : ∑ l, E l * (E l)ᴴ = 1) (hρ : ρ.IsDensityMatrix) :
    (Matrix.krausChannel (fun l ↦ (E l)ᴴ) ρ).IsDensityMatrix := by
  have hK : ∑ l, ((E l)ᴴ)ᴴ * (E l)ᴴ = 1 := by
    simpa only [Matrix.conjTranspose_conjTranspose] using hE
  exact (Matrix.isQuantumChannel_krausChannel hK).isDensityMatrix hρ

/-- Equivalence between Kraus measurement perturbation and Kraus ensemble-state perturbation in
`quantumBinaryStochAcc`. -/
theorem quantumBinaryStochAcc_krausChannel [Fintype ι] [Fintype m]
    (E : ι → Matrix m m ℂ) (P₁ ρPos ρNeg : Matrix m m ℂ) :
    quantumBinaryStochAcc (Matrix.krausChannel E P₁) ρPos ρNeg =
      quantumBinaryStochAcc P₁
        (Matrix.krausChannel (fun l ↦ (E l)ᴴ) ρPos)
        (Matrix.krausChannel (fun l ↦ (E l)ᴴ) ρNeg) := by
  classical
  rw [quantumBinaryStochAcc_def, quantumBinaryStochAcc_def,
    krausChannel_eq_adjointMap_krausChannel_conjTranspose E P₁,
    Matrix.trace_mul_adjointMap_eq, map_sub]

/-- For an unbiased dataset and complete Kraus operators `∑_l E_l * E_lᴴ = 1`,
corrupted-instance stochastic accuracy under `Matrix.krausChannel E P₁` equals
`quantumBinaryStochAcc P₁` on the Kraus-perturbed class ensemble states. -/
theorem stochasticCiRobustAccuracy_bornBinaryPmf_krausChannel_eq
    [Fintype Ω] [Fintype ι] [Fintype m] [DecidableEq m]
    (p : PMF Ω) (σ : Ω → Matrix m m ℂ) (c : Ω → Bool)
    (E : ι → Matrix m m ℂ) (P₁ : Matrix m m ℂ)
    (hE : ∑ l, E l * (E l)ᴴ = 1) (hP : P₁.IsEffect) (hσ : ∀ ω, (σ ω).IsDensityMatrix)
    (hpos : ∑ ω with c ω = true, (p ω).toReal = 1 / 2)
    (hneg : ∑ ω with c ω = false, (p ω).toReal = 1 / 2) :
    stochasticCiRobustAccuracy p
        (fun ω ↦ bornBinaryPmf (Matrix.krausChannel E P₁) (σ ω)
          (isEffect_krausChannel hE hP) (hσ ω)) c =
      quantumBinaryStochAcc P₁
        (Matrix.krausChannel (fun l ↦ (E l)ᴴ) (posEnsembleState p σ c))
        (Matrix.krausChannel (fun l ↦ (E l)ᴴ) (negEnsembleState p σ c)) := by
  rw [stochasticCiRobustAccuracy_def, ← stochasticAccuracy_def,
    stochasticAccuracy_bornBinaryPmf_eq p σ c (Matrix.krausChannel E P₁)
      (isEffect_krausChannel hE hP) hσ hpos hneg,
    quantumBinaryStochAcc_krausChannel]

/-- Exact difference between perturbed and clean binary quantum stochastic accuracy:
`|Ã_s - A_s| = (1 / 2) * |Re Tr(P₁ * (ρPosPert - ρPos + ρNeg - ρNegPert))|`. -/
theorem abs_quantumBinaryStochAcc_sub_eq [Fintype m]
    (P₁ ρPosPert ρNegPert ρPos ρNeg : Matrix m m ℂ) :
    |quantumBinaryStochAcc P₁ ρPosPert ρNegPert - quantumBinaryStochAcc P₁ ρPos ρNeg| =
      (1 / 2) * |RCLike.re (P₁ * (ρPosPert - ρPos + ρNeg - ρNegPert)).trace| := by
  have hdiff : quantumBinaryStochAcc P₁ ρPosPert ρNegPert - quantumBinaryStochAcc P₁ ρPos ρNeg =
      (1 / 2 : ℝ) * RCLike.re (P₁ * (ρPosPert - ρPos + ρNeg - ρNegPert)).trace := by
    simp only [quantumBinaryStochAcc_def, mul_sub, mul_add, Matrix.trace_sub, Matrix.trace_add,
      map_sub, map_add]
    ring
  rw [hdiff, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]

/-- Equal-weight mixture `(1 / 2) • (ρ + σ)` of two density matrices is a density matrix. -/
theorem isDensityMatrix_half_add [Fintype m] {ρ σ : Matrix m m ℂ}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    ((1 / 2 : ℝ) • (ρ + σ)).IsDensityMatrix := by
  rw [smul_add]
  exact Matrix.convex_setOf_isDensityMatrix hρ hσ (by norm_num) (by norm_num) (by norm_num)

private lemma quantumBinaryStochAcc_sub_eq_re_trace_half_add [Fintype m]
    (P₁ ρPosPert ρNegPert ρPos ρNeg : Matrix m m ℂ) :
    quantumBinaryStochAcc P₁ ρPosPert ρNegPert - quantumBinaryStochAcc P₁ ρPos ρNeg =
      RCLike.re
        (P₁ * ((1 / 2 : ℝ) • (ρPosPert + ρNeg) - (1 / 2 : ℝ) • (ρPos + ρNegPert))).trace := by
  simp only [quantumBinaryStochAcc_def, mul_sub, mul_add, mul_smul_comm, Matrix.trace_sub,
    Matrix.trace_add, Matrix.trace_smul, map_sub, map_add, RCLike.smul_re]
  ring

/-- Trace-distance upper bound on the gap between perturbed and clean binary quantum stochastic
accuracy: `|Ã_s - A_s| ≤ D(ρ_A, ρ_B)` for `ρ_A = (1 / 2) • (ρPosPert + ρNeg)` and
`ρ_B = (1 / 2) • (ρPos + ρNegPert)`. -/
theorem abs_quantumBinaryStochAcc_sub_le_traceDist [Fintype m] [DecidableEq m]
    {P₁ ρPosPert ρNegPert ρPos ρNeg : Matrix m m ℂ}
    (hP : P₁.IsEffect) (hPosPert : ρPosPert.IsDensityMatrix)
    (hNegPert : ρNegPert.IsDensityMatrix) (hPos : ρPos.IsDensityMatrix)
    (hNeg : ρNeg.IsDensityMatrix) :
    |quantumBinaryStochAcc P₁ ρPosPert ρNegPert - quantumBinaryStochAcc P₁ ρPos ρNeg| ≤
      Matrix.traceDist ((1 / 2 : ℝ) • (ρPosPert + ρNeg))
        ((1 / 2 : ℝ) • (ρPos + ρNegPert)) := by
  rw [quantumBinaryStochAcc_sub_eq_re_trace_half_add]
  exact Matrix.IsDensityMatrix.abs_re_trace_mul_sub_le_traceDist
    (isDensityMatrix_half_add hPosPert hNeg) (isDensityMatrix_half_add hPos hNegPert) hP

/-- End-to-end Lemma 1 trace-distance bound for a Kraus measurement perturbation
`Matrix.krausChannel E P₁` on an unbiased dataset: `|Ã_s - A_s| ≤ D(Σ_A, Σ_B)`, using
`Matrix.IsQuantumChannel.isDensityMatrix` for the perturbed class ensemble states. -/
theorem abs_stochasticCiRobustAccuracy_krausChannel_sub_le_traceDist
    [Fintype Ω] [Fintype ι] [Fintype m] [DecidableEq m]
    (p : PMF Ω) (σ : Ω → Matrix m m ℂ) (c : Ω → Bool)
    (E : ι → Matrix m m ℂ) (P₁ : Matrix m m ℂ)
    (hE : ∑ l, E l * (E l)ᴴ = 1) (hP : P₁.IsEffect) (hσ : ∀ ω, (σ ω).IsDensityMatrix)
    (hpos : ∑ ω with c ω = true, (p ω).toReal = 1 / 2)
    (hneg : ∑ ω with c ω = false, (p ω).toReal = 1 / 2) :
    let ρPos := posEnsembleState p σ c
    let ρNeg := negEnsembleState p σ c
    let ρPosPert := Matrix.krausChannel (fun l ↦ (E l)ᴴ) ρPos
    let ρNegPert := Matrix.krausChannel (fun l ↦ (E l)ᴴ) ρNeg
    |stochasticCiRobustAccuracy p
          (fun ω ↦ bornBinaryPmf (Matrix.krausChannel E P₁) (σ ω)
            (isEffect_krausChannel hE hP) (hσ ω)) c -
        stochasticAccuracy p (fun ω ↦ bornBinaryPmf P₁ (σ ω) hP (hσ ω)) c| ≤
      Matrix.traceDist ((1 / 2 : ℝ) • (ρPosPert + ρNeg))
        ((1 / 2 : ℝ) • (ρPos + ρNegPert)) := by
  dsimp only
  rw [stochasticCiRobustAccuracy_bornBinaryPmf_krausChannel_eq p σ c E P₁ hE hP hσ hpos hneg,
    stochasticAccuracy_bornBinaryPmf_eq p σ c P₁ hP hσ hpos hneg]
  have hPos := isDensityMatrix_posEnsembleState p σ c (by rw [hpos]; norm_num) hσ
  have hNeg := isDensityMatrix_negEnsembleState p σ c (by rw [hneg]; norm_num) hσ
  have hK : ∑ l, ((E l)ᴴ)ᴴ * (E l)ᴴ = 1 := by
    simpa only [Matrix.conjTranspose_conjTranspose] using hE
  have hPhi := Matrix.isQuantumChannel_krausChannel hK
  exact abs_quantumBinaryStochAcc_sub_le_traceDist hP
    (hPhi.isDensityMatrix hPos) (hPhi.isDensityMatrix hNeg) hPos hNeg

/-- Helstrom saturation of the binary quantum stochastic accuracy bound: the spectral projector
`Matrix.helstromProjector ρ_A ρ_B` is an orthogonal projection and quantum effect achieving
`|Ã_s - A_s| = D(ρ_A, ρ_B)`. -/
theorem abs_quantumBinaryStochAcc_helstromProjector_sub_eq_traceDist [Fintype m] [DecidableEq m]
    {ρPosPert ρNegPert ρPos ρNeg : Matrix m m ℂ}
    (hPosPert : ρPosPert.IsDensityMatrix) (hNegPert : ρNegPert.IsDensityMatrix)
    (hPos : ρPos.IsDensityMatrix) (hNeg : ρNeg.IsDensityMatrix) :
    let ρA := (1 / 2 : ℝ) • (ρPosPert + ρNeg)
    let ρB := (1 / 2 : ℝ) • (ρPos + ρNegPert)
    IsStarProjection (Matrix.helstromProjector ρA ρB) ∧
      (Matrix.helstromProjector ρA ρB).IsEffect ∧
      |quantumBinaryStochAcc (Matrix.helstromProjector ρA ρB) ρPosPert ρNegPert -
        quantumBinaryStochAcc (Matrix.helstromProjector ρA ρB) ρPos ρNeg| =
        Matrix.traceDist ρA ρB := by
  dsimp only
  refine ⟨Matrix.isStarProjection_helstromProjector _ _,
    Matrix.isEffect_helstromProjector _ _, ?_⟩
  rw [quantumBinaryStochAcc_sub_eq_re_trace_half_add]
  exact Matrix.IsDensityMatrix.abs_re_trace_helstromProjector_mul_sub
    (isDensityMatrix_half_add hPosPert hNeg) (isDensityMatrix_half_add hPos hNegPert)

/-- Under identity noise (`ρPosPert = ρPos` and `ρNegPert = ρNeg`), the trace-distance upper bound
vanishes and is saturated at zero. -/
theorem traceDist_half_add_eq_zero_of_eq [Fintype m] [DecidableEq m]
    {ρPosPert ρNegPert ρPos ρNeg : Matrix m m ℂ}
    (hpos : ρPosPert = ρPos) (hneg : ρNegPert = ρNeg) :
    Matrix.traceDist ((1 / 2 : ℝ) • (ρPosPert + ρNeg))
      ((1 / 2 : ℝ) • (ρPos + ρNegPert)) = 0 := by
  rw [hpos, hneg, Matrix.traceDist_self]

end BinaryQuantumStochastic

/-! ### 2. Ensemble Swap, Single-Qubit Pauli Channel, and Depolarization Channel -/

section PauliAndDepolarizing

variable {m : Type*}

/-- Unchanged ensemble states (`ρPosPert = ρPos`, `ρNegPert = ρNeg`) leave stochastic accuracy
unchanged. -/
theorem quantumBinaryStochAcc_eq_of_eq [Fintype m]
    {P₁ ρPosPert ρNegPert ρPos ρNeg : Matrix m m ℂ}
    (hpos : ρPosPert = ρPos) (hneg : ρNegPert = ρNeg) :
    quantumBinaryStochAcc P₁ ρPosPert ρNegPert = quantumBinaryStochAcc P₁ ρPos ρNeg := by
  rw [hpos, hneg]

/-- Swapping positive and negative ensemble states (`ρPosPert = ρNeg`, `ρNegPert = ρPos`) yields
exact accuracy inversion `Ã_s = 1 - A_s`. -/
theorem quantumBinaryStochAcc_swap [Fintype m] (P₁ ρPos ρNeg : Matrix m m ℂ) :
    quantumBinaryStochAcc P₁ ρNeg ρPos = 1 - quantumBinaryStochAcc P₁ ρPos ρNeg := by
  simp only [quantumBinaryStochAcc_def, mul_sub, Matrix.trace_sub, map_sub]
  ring

/-- Under ensemble swap (`ρPosPert = ρNeg`, `ρNegPert = ρPos`), `|Ã_s - A_s| = |1 - 2 * A_s|`. -/
theorem abs_quantumBinaryStochAcc_swap_sub [Fintype m] (P₁ ρPos ρNeg : Matrix m m ℂ) :
    |quantumBinaryStochAcc P₁ ρNeg ρPos - quantumBinaryStochAcc P₁ ρPos ρNeg| =
      |1 - 2 * quantumBinaryStochAcc P₁ ρPos ρNeg| := by
  rw [quantumBinaryStochAcc_swap]
  ring_nf

/-- Single-qubit Pauli channel
`ρ ↦ p₀ • ρ + p₁ • (σ_x ρ σ_x) + p₂ • (σ_y ρ σ_y) + p₃ • (σ_z ρ σ_z)` on
`Matrix (Fin 2) (Fin 2) ℂ` built from `TauCeti.pauli`. -/
noncomputable def qubitPauliChannel (p₀ p₁ p₂ p₃ : ℝ)
    (ρ : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let σx := TauCeti.pauli ![1, 0, 0]
  let σy := TauCeti.pauli ![0, 1, 0]
  let σz := TauCeti.pauli ![0, 0, 1]
  p₀ • ρ + p₁ • (σx * ρ * σx) + p₂ • (σy * ρ * σy) + p₃ • (σz * ρ * σz)

/-- Definitional expansion of `qubitPauliChannel`. -/
lemma qubitPauliChannel_def (p₀ p₁ p₂ p₃ : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    qubitPauliChannel p₀ p₁ p₂ p₃ ρ =
      p₀ • ρ +
        p₁ • (TauCeti.pauli ![1, 0, 0] * ρ * TauCeti.pauli ![1, 0, 0]) +
        p₂ • (TauCeti.pauli ![0, 1, 0] * ρ * TauCeti.pauli ![0, 1, 0]) +
        p₃ • (TauCeti.pauli ![0, 0, 1] * ρ * TauCeti.pauli ![0, 0, 1]) := by rfl

private lemma isDensityMatrix_pauli_conj {x : Fin 3 → ℝ} (hx : x ⬝ᵥ x = 1)
    {ρ : Matrix (Fin 2) (Fin 2) ℂ} (hρ : ρ.IsDensityMatrix) :
    (TauCeti.pauli x * ρ * TauCeti.pauli x).IsDensityMatrix := by
  have hW : (TauCeti.pauli x)ᴴ * TauCeti.pauli x = 1 := by
    rw [(TauCeti.isHermitian_pauli x).eq, TauCeti.pauli_mul_self, hx, Complex.ofReal_one, one_smul]
  have h := hρ.conj_of_conjTranspose_mul_self hW
  rwa [(TauCeti.isHermitian_pauli x).eq] at h

/-- When `(p₀, p₁, p₂, p₃)` is a probability vector, `qubitPauliChannel` preserves density
matrices. -/
theorem isDensityMatrix_qubitPauliChannel {p₀ p₁ p₂ p₃ : ℝ} {ρ : Matrix (Fin 2) (Fin 2) ℂ}
    (hp₀ : 0 ≤ p₀) (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hp₃ : 0 ≤ p₃)
    (hsum : p₀ + p₁ + p₂ + p₃ = 1) (hρ : ρ.IsDensityMatrix) :
    (qubitPauliChannel p₀ p₁ p₂ p₃ ρ).IsDensityMatrix := by
  have hdx := isDensityMatrix_pauli_conj (x := ![1, 0, 0])
    (by simp [dotProduct, Fin.sum_univ_three]) hρ
  have hdy := isDensityMatrix_pauli_conj (x := ![0, 1, 0])
    (by simp [dotProduct, Fin.sum_univ_three]) hρ
  have hdz := isDensityMatrix_pauli_conj (x := ![0, 0, 1])
    (by simp [dotProduct, Fin.sum_univ_three]) hρ
  refine Matrix.isDensityMatrix_iff.mpr ⟨?_, ?_⟩
  · exact (((hρ.posSemidef.smul hp₀).add (hdx.posSemidef.smul hp₁)).add
      (hdy.posSemidef.smul hp₂)).add (hdz.posSemidef.smul hp₃)
  · simp only [qubitPauliChannel_def, Matrix.trace_add, Matrix.trace_smul,
      hρ.trace, hdx.trace, hdy.trace, hdz.trace, Complex.real_smul, mul_one]
    exact_mod_cast hsum

private lemma trace_pureVecDensity_ketZero_mul (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (Matrix.pureVecDensity (![1, 0] : Fin 2 → ℂ) * A).trace = A 0 0 := by
  rw [Matrix.trace_pureVecDensity_mul]
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]

private lemma pauli_conj_apply_zero_zero (p₀ p₁ p₂ p₃ : ℝ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (qubitPauliChannel p₀ p₁ p₂ p₃ A) 0 0 =
      ((p₀ + p₃ : ℝ) : ℂ) * A 0 0 + ((p₁ + p₂ : ℝ) : ℂ) * A 1 1 := by
  have hx : TauCeti.pauli ![1, 0, 0] = !![(0 : ℂ), 1; 1, 0] := by
    rw [TauCeti.pauli_apply]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hy : TauCeti.pauli ![0, 1, 0] = !![(0 : ℂ), -Complex.I; Complex.I, 0] := by
    rw [TauCeti.pauli_apply]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hz : TauCeti.pauli ![0, 0, 1] = !![(1 : ℂ), 0; 0, -1] := by
    rw [TauCeti.pauli_apply]; ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [qubitPauliChannel_def, hx, hy, hz]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Complex.real_smul, Complex.ofReal_add]
  have hI : (-Complex.I) * Complex.I = 1 := by rw [neg_mul, Complex.I_mul_I, neg_neg]
  linear_combination (p₂ : ℂ) * A 1 1 * hI

/-- Exact single-qubit Pauli-channel response for computational-basis projector `|0⟩⟨0|`: when
`p₀ + p₁ + p₂ + p₃ = 1` and `Tr(ρPos) = Tr(ρNeg) = 1`,
`Ã_s = (1 - 2 * (p₁ + p₂)) * A_s + (p₁ + p₂)`. -/
theorem quantumBinaryStochAcc_qubitPauliChannel {p₀ p₁ p₂ p₃ : ℝ}
    {ρPos ρNeg : Matrix (Fin 2) (Fin 2) ℂ}
    (hsum : p₀ + p₁ + p₂ + p₃ = 1) (hpos : ρPos.trace = 1) (hneg : ρNeg.trace = 1) :
    let P₀ := Matrix.pureVecDensity (![1, 0] : Fin 2 → ℂ)
    quantumBinaryStochAcc P₀ (qubitPauliChannel p₀ p₁ p₂ p₃ ρPos)
        (qubitPauliChannel p₀ p₁ p₂ p₃ ρNeg) =
      (1 - 2 * (p₁ + p₂)) * quantumBinaryStochAcc P₀ ρPos ρNeg + (p₁ + p₂) := by
  dsimp only
  set P₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.pureVecDensity (![1, 0] : Fin 2 → ℂ)
  have hsub : qubitPauliChannel p₀ p₁ p₂ p₃ ρPos - qubitPauliChannel p₀ p₁ p₂ p₃ ρNeg =
      qubitPauliChannel p₀ p₁ p₂ p₃ (ρPos - ρNeg) := by
    simp only [qubitPauliChannel_def, mul_sub, sub_mul, smul_sub]; abel
  have hdiag : (ρPos - ρNeg) 1 1 = -(ρPos - ρNeg) 0 0 := by
    have htr : (ρPos - ρNeg).trace = 0 := by rw [Matrix.trace_sub, hpos, hneg, sub_self]
    rw [Matrix.trace_fin_two] at htr; exact eq_neg_of_add_eq_zero_right htr
  have htr_pauli : (P₀ * (qubitPauliChannel p₀ p₁ p₂ p₃ ρPos -
        qubitPauliChannel p₀ p₁ p₂ p₃ ρNeg)).trace =
      ((1 - 2 * (p₁ + p₂) : ℝ) : ℂ) * (P₀ * (ρPos - ρNeg)).trace := by
    rw [hsub, trace_pureVecDensity_ketZero_mul, trace_pureVecDensity_ketZero_mul,
      pauli_conj_apply_zero_zero, hdiag, show p₀ + p₃ = 1 - (p₁ + p₂) by linarith]
    push_cast; ring
  rw [quantumBinaryStochAcc_def, quantumBinaryStochAcc_def, htr_pauli, ← Complex.real_smul,
    RCLike.smul_re]; ring

/-- Negative-slope trade-off criterion for `qubitPauliChannel`:
`1 - 2 * (p₁ + p₂) < 0 ↔ 1 / 2 < p₁ + p₂`. -/
theorem qubitPauliChannel_slope_neg_iff (p₁ p₂ : ℝ) :
    1 - 2 * (p₁ + p₂) < 0 ↔ 1 / 2 < p₁ + p₂ := by constructor <;> intro h <;> linarith

/-- Bit-flip specialization (`p₂ = 0, p₃ = 0, p₀ + p₁ = 1`):
`Ã_s = (1 - 2 * p₁) * A_s + p₁`. -/
theorem quantumBinaryStochAcc_qubitBitFlip {p₀ p₁ : ℝ}
    {ρPos ρNeg : Matrix (Fin 2) (Fin 2) ℂ}
    (hsum : p₀ + p₁ = 1) (hpos : ρPos.trace = 1) (hneg : ρNeg.trace = 1) :
    let P₀ := Matrix.pureVecDensity (![1, 0] : Fin 2 → ℂ)
    quantumBinaryStochAcc P₀ (qubitPauliChannel p₀ p₁ 0 0 ρPos)
        (qubitPauliChannel p₀ p₁ 0 0 ρNeg) =
      (1 - 2 * p₁) * quantumBinaryStochAcc P₀ ρPos ρNeg + p₁ := by
  simpa using quantumBinaryStochAcc_qubitPauliChannel (p₂ := 0) (p₃ := 0)
    (by linarith : p₀ + p₁ + 0 + 0 = 1) hpos hneg

/-- Bit-flip negative-slope criterion (`p₂ = 0, p₃ = 0`): `1 - 2 * p₁ < 0 ↔ 1 / 2 < p₁`. -/
theorem qubitBitFlip_slope_neg_iff (p₁ : ℝ) : 1 - 2 * p₁ < 0 ↔ 1 / 2 < p₁ := by
  constructor <;> intro h <;> linarith

/-- Phase-flip specialization (`p₁ = 0, p₂ = 0, p₀ + p₃ = 1`): computational-basis accuracy is
completely invariant (`Ã_s = A_s`). -/
theorem quantumBinaryStochAcc_qubitPhaseFlip {p₀ p₃ : ℝ}
    {ρPos ρNeg : Matrix (Fin 2) (Fin 2) ℂ}
    (hsum : p₀ + p₃ = 1) (hpos : ρPos.trace = 1) (hneg : ρNeg.trace = 1) :
    let P₀ := Matrix.pureVecDensity (![1, 0] : Fin 2 → ℂ)
    quantumBinaryStochAcc P₀ (qubitPauliChannel p₀ 0 0 p₃ ρPos)
        (qubitPauliChannel p₀ 0 0 p₃ ρNeg) =
      quantumBinaryStochAcc P₀ ρPos ρNeg := by
  simpa using quantumBinaryStochAcc_qubitPauliChannel (p₁ := 0) (p₂ := 0)
    (by linarith : p₀ + 0 + 0 + p₃ = 1) hpos hneg

private lemma isEffect_ketZero :
    (Matrix.pureVecDensity (![1, 0] : Fin 2 → ℂ)).IsEffect :=
  Matrix.IsEffect.of_isStarProjection
    ⟨Matrix.pureVecDensity_mul_self_of_norm_eq_one (by simp [Fin.sum_univ_two]),
      (Matrix.pureVecDensity_isHermitian _).isSelfAdjoint⟩

private lemma isDensityMatrix_ketZero :
    (Matrix.pureVecDensity (![1, 0] : Fin 2 → ℂ)).IsDensityMatrix :=
  Matrix.isDensityMatrix_pureVecDensity_of_star_dotProduct (by simp [dotProduct, Fin.sum_univ_two])

private lemma isDensityMatrix_ketOne :
    (Matrix.pureVecDensity (![0, 1] : Fin 2 → ℂ)).IsDensityMatrix :=
  Matrix.isDensityMatrix_pureVecDensity_of_star_dotProduct (by simp [dotProduct, Fin.sum_univ_two])

/-- Counterexample refuting the literal `(3 / 2) * (p₁ + p₂)` intercept in the single-qubit Pauli
accuracy display: under pure bit-flip `p₀ = 0, p₁ = 1, p₂ = 0, p₃ = 0` on computational basis
states `ρPos = |0⟩⟨0|, ρNeg = |1⟩⟨1|`, clean accuracy is `1` and true perturbed accuracy is `0`,
whereas `(1 - 2 * (p₁ + p₂)) * A_s + (3 / 2) * (p₁ + p₂)` evaluates to `1 / 2 ≠ 0` (and to
`3 / 2 > 1` on the swapped pair where `A_s = 0`). -/
theorem counterexample_pauli_literal_intercept :
    let P₁ := Matrix.pureVecDensity (![1, 0] : Fin 2 → ℂ)
    let ρPos := Matrix.pureVecDensity (![1, 0] : Fin 2 → ℂ)
    let ρNeg := Matrix.pureVecDensity (![0, 1] : Fin 2 → ℂ)
    P₁.IsEffect ∧ ρPos.IsDensityMatrix ∧ ρNeg.IsDensityMatrix ∧
      quantumBinaryStochAcc P₁ ρPos ρNeg = 1 ∧
      quantumBinaryStochAcc P₁ (qubitPauliChannel 0 1 0 0 ρPos)
        (qubitPauliChannel 0 1 0 0 ρNeg) = 0 ∧
      quantumBinaryStochAcc P₁ (qubitPauliChannel 0 1 0 0 ρPos)
        (qubitPauliChannel 0 1 0 0 ρNeg) ≠
        (1 - 2 * ((1 : ℝ) + 0)) * quantumBinaryStochAcc P₁ ρPos ρNeg +
          (3 / 2) * ((1 : ℝ) + 0) ∧
      1 < (1 - 2 * ((1 : ℝ) + 0)) * quantumBinaryStochAcc P₁ ρNeg ρPos +
          (3 / 2) * ((1 : ℝ) + 0) := by
  dsimp only
  set P₁ := Matrix.pureVecDensity (![1, 0] : Fin 2 → ℂ)
  set ρPos := Matrix.pureVecDensity (![1, 0] : Fin 2 → ℂ)
  set ρNeg := Matrix.pureVecDensity (![0, 1] : Fin 2 → ℂ)
  have hclean : quantumBinaryStochAcc P₁ ρPos ρNeg = 1 := by
    rw [quantumBinaryStochAcc_def, Matrix.mul_sub, Matrix.trace_sub,
      trace_pureVecDensity_ketZero_mul, trace_pureVecDensity_ketZero_mul]
    simp [ρPos, ρNeg, Matrix.pureVecDensity_apply]; norm_num
  have hpert : quantumBinaryStochAcc P₁ (qubitPauliChannel 0 1 0 0 ρPos)
      (qubitPauliChannel 0 1 0 0 ρNeg) = 0 := by
    rw [quantumBinaryStochAcc_qubitBitFlip (by norm_num : (0 : ℝ) + 1 = 1)
      isDensityMatrix_ketZero.trace isDensityMatrix_ketOne.trace, hclean]; norm_num
  refine ⟨isEffect_ketZero, isDensityMatrix_ketZero, isDensityMatrix_ketOne, hclean, hpert,
    by rw [hclean, hpert]; norm_num, by rw [quantumBinaryStochAcc_swap, hclean]; norm_num⟩

/-- Finite-dimensional quantum depolarizing channel
`ρ ↦ (1 - p) • ρ + (p / d) • 1` on `Matrix m m ℂ` with `d = Fintype.card m`. -/
noncomputable def depolarizingChannel [Fintype m] [DecidableEq m]
    (p : ℝ) (ρ : Matrix m m ℂ) : Matrix m m ℂ :=
  (1 - p) • ρ + (p / (Fintype.card m : ℝ)) • (1 : Matrix m m ℂ)

/-- Definitional expansion of `depolarizingChannel`. -/
lemma depolarizingChannel_def [Fintype m] [DecidableEq m] (p : ℝ) (ρ : Matrix m m ℂ) :
    depolarizingChannel p ρ =
      (1 - p) • ρ + (p / (Fintype.card m : ℝ)) • (1 : Matrix m m ℂ) := by rfl

/-- For `p ∈ [0, 1]`, `depolarizingChannel p` preserves density matrices. -/
theorem isDensityMatrix_depolarizingChannel [Fintype m] [DecidableEq m]
    {p : ℝ} {ρ : Matrix m m ℂ} (hp : p ∈ Set.Icc 0 1) (hρ : ρ.IsDensityMatrix) :
    (depolarizingChannel p ρ).IsDensityMatrix := by
  have _ : Nonempty m := hρ.nonempty
  rw [depolarizingChannel_def, div_eq_mul_inv, ← smul_smul]
  exact Matrix.convex_setOf_isDensityMatrix hρ Matrix.isDensityMatrix_inv_card_smul_one
    (sub_nonneg.mpr hp.2) hp.1 (sub_add_cancel 1 p)

/-- Exact depolarizing-channel accuracy response in any finite dimension and for any measurement
operator `P₁`: `Ã_s = (1 - p) * A_s + p / 2`. -/
theorem quantumBinaryStochAcc_depolarizingChannel [Fintype m] [DecidableEq m]
    (p : ℝ) (P₁ ρPos ρNeg : Matrix m m ℂ) :
    quantumBinaryStochAcc P₁ (depolarizingChannel p ρPos) (depolarizingChannel p ρNeg) =
      (1 - p) * quantumBinaryStochAcc P₁ ρPos ρNeg + p / 2 := by
  have hsub : depolarizingChannel p ρPos - depolarizingChannel p ρNeg =
      (1 - p) • (ρPos - ρNeg) := by
    rw [depolarizingChannel_def, depolarizingChannel_def, add_sub_add_right_eq_sub, ← smul_sub]
  rw [quantumBinaryStochAcc_def, quantumBinaryStochAcc_def, hsub, mul_smul_comm,
    Matrix.trace_smul, RCLike.smul_re]
  ring

/-- For `p < 1`, the depolarizing accuracy slope `1 - p` is strictly positive, precluding any
negative-slope trade-off. -/
theorem depolarizingChannel_slope_pos {p : ℝ} (hp : p < 1) : 0 < 1 - p :=
  sub_pos.mpr hp

end PauliAndDepolarizing

/-! ### 3. Adversarial Quantum Perturbations and Pure-State Overlap -/

section AdversarialOverlap

variable {ι m : Type*}

/-- Repaired pure-state overlap sufficient condition: for unit vectors `ψ, φ : m → ℂ` and
`0 ≤ εMax`, if `1 - εMax ^ 2 ≤ Re Tr(|ψ⟩⟨ψ| * |φ⟩⟨φ|)`, then
`D(|ψ⟩⟨ψ|, |φ⟩⟨φ|) ≤ εMax`. -/
theorem traceDist_pureState_le_of_re_trace_mul_ge [Fintype m] [DecidableEq m]
    {ψ φ : m → ℂ} {εMax : ℝ} (hψ : star ψ ⬝ᵥ ψ = 1) (hφ : star φ ⬝ᵥ φ = 1)
    (hε : 0 ≤ εMax)
    (hoverlap : 1 - εMax ^ 2 ≤
      RCLike.re (Matrix.pureVecDensity ψ * Matrix.pureVecDensity φ).trace) :
    Matrix.traceDist (Matrix.pureVecDensity ψ) (Matrix.pureVecDensity φ) ≤ εMax := by
  rw [Matrix.traceDist_pureVecDensity_eq
    ((Matrix.star_dotProduct_self_eq_one_iff ψ).mp hψ)
    ((Matrix.star_dotProduct_self_eq_one_iff φ).mp hφ)]
  rw [Matrix.re_trace_pureVecDensity_mul_pureVecDensity] at hoverlap
  exact Real.sqrt_le_iff.mpr ⟨hε, by linarith⟩

/-- Under matching class-conditional weights `w` and pairwise pure-state overlaps
`1 - εMax ^ 2 ≤ Re Tr(|ψ⁺_i⟩⟨ψ⁺_i| * |ψ⁻_i⟩⟨ψ⁻_i|)`, every pair `(|ψ⁺_i⟩⟨ψ⁺_i|, |ψ⁻_i⟩⟨ψ⁻_i|)`
has trace distance at most `εMax`, the ensemble trace distance `D(ρPos, ρNeg)` is at most `εMax`,
and swapping `|ψ⁺_i⟩⟨ψ⁺_i| ↔ |ψ⁻_i⟩⟨ψ⁻_i|` yields the maximal trade-off `Ã_s = 1 - A_s`. -/
theorem quantumBinaryStochAcc_pureState_ensemble_swap [Fintype ι] [Fintype m] [DecidableEq m]
    {ψpos ψneg : ι → m → ℂ} {w : ι → ℝ} {εMax : ℝ} (P₁ : Matrix m m ℂ)
    (hψpos : ∀ i, star (ψpos i) ⬝ᵥ ψpos i = 1)
    (hψneg : ∀ i, star (ψneg i) ⬝ᵥ ψneg i = 1)
    (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1) (hε : 0 ≤ εMax)
    (hoverlap : ∀ i,
      1 - εMax ^ 2 ≤
        RCLike.re (Matrix.pureVecDensity (ψpos i) * Matrix.pureVecDensity (ψneg i)).trace) :
    let ρPos := ∑ i, w i • Matrix.pureVecDensity (ψpos i)
    let ρNeg := ∑ i, w i • Matrix.pureVecDensity (ψneg i)
    (∀ i, Matrix.traceDist (Matrix.pureVecDensity (ψpos i))
        (Matrix.pureVecDensity (ψneg i)) ≤ εMax) ∧
      Matrix.traceDist ρPos ρNeg ≤ εMax ∧
      quantumBinaryStochAcc P₁ ρNeg ρPos = 1 - quantumBinaryStochAcc P₁ ρPos ρNeg := by
  dsimp only
  have hpt : ∀ i,
      Matrix.traceDist (Matrix.pureVecDensity (ψpos i)) (Matrix.pureVecDensity (ψneg i)) ≤
        εMax :=
    fun i ↦ traceDist_pureState_le_of_re_trace_mul_ge (hψpos i) (hψneg i) hε (hoverlap i)
  refine ⟨hpt, ?_, quantumBinaryStochAcc_swap P₁ _ _⟩
  rw [Matrix.traceDist_def, ← Finset.sum_sub_distrib]
  have hsmul :
      (∑ i, (w i • Matrix.pureVecDensity (ψpos i) - w i • Matrix.pureVecDensity (ψneg i))) =
      ∑ i, ((w i : ℝ) : ℂ) •
        (Matrix.pureVecDensity (ψpos i) - Matrix.pureVecDensity (ψneg i)) :=
    Finset.sum_congr rfl fun i _ ↦ by ext j k; simp [Complex.real_smul, mul_sub]
  have hsum_norm : Matrix.schattenNorm 1 (∑ i, ((w i : ℝ) : ℂ) •
      (Matrix.pureVecDensity (ψpos i) - Matrix.pureVecDensity (ψneg i))) ≤
      ∑ i, w i * (2 * εMax) := by
    classical
    calc Matrix.schattenNorm 1 (∑ i, ((w i : ℝ) : ℂ) •
            (Matrix.pureVecDensity (ψpos i) - Matrix.pureVecDensity (ψneg i)))
        ≤ ∑ i, Matrix.schattenNorm 1 (((w i : ℝ) : ℂ) •
            (Matrix.pureVecDensity (ψpos i) - Matrix.pureVecDensity (ψneg i))) := by
          induction (Finset.univ : Finset ι) using Finset.induction_on with
          | empty => simp [Matrix.schattenNorm_zero zero_lt_one]
          | insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha]
            exact (Matrix.schattenNorm_add_le le_rfl _ _).trans (by linarith)
      _ ≤ ∑ i, w i * (2 * εMax) := Finset.sum_le_sum fun i _ ↦ by
          rw [Matrix.schattenNorm_smul zero_lt_one, Complex.norm_real,
            Real.norm_of_nonneg (hw_nn i)]
          have hi := hpt i; rw [Matrix.traceDist_def] at hi
          exact mul_le_mul_of_nonneg_left (by linarith) (hw_nn i)
  rw [hsmul]
  have h1 : ∑ i, w i * (2 * εMax) = 2 * εMax := by rw [← Finset.sum_mul, hw_sum, one_mul]
  linarith

/-- Any perturbation `N` mapping a positive-class state `σpos` (`c(σpos) = true`) to a
negative-class state `σneg` (`c(σneg) = false`) is a relevant perturbation (`c(N(σpos)) ≠
c(σpos)`). -/
theorem isRelevantPerturbation_of_swap_classes {State : Type*}
    {c : State → Bool} {N : State → State} {σpos σneg : State}
    (hmap : N σpos = σneg) (hpos : c σpos = true) (hneg : c σneg = false) :
    IsRelevantPerturbation c N σpos := by
  rw [isRelevantPerturbation_iff, hmap, hpos, hneg]
  decide

/-- Counterexample refuting the literal unsquared `1 - ε_max` overlap condition: for `ε_max = 9/25`
and pure qubit states `σ⁺ = |0⟩⟨0|`, `σ⁻ = |(4/5)|0⟩ + (3/5)|1⟩⟩⟨...|`, the literal overlap
`Re Tr(σ⁺ σ⁻) = 16 / 25 ≥ 1 - ε_max` holds, yet under the Helstrom measurement `A_s = 4 / 5` and
every pair of perturbed density matrices `(ρ⁺, ρ⁻)` within trace distance `ε_max` of `(σ⁺, σ⁻)`
satisfies `Ã_s ≥ 11 / 25 > 1 / 5 = 1 - A_s` (so `Ã_s ≠ 1 - A_s`). -/
theorem counterexample_example6_literal_unsquared_eps :
    let εMax : ℝ := 9 / 25
    let σpos := Matrix.pureVecDensity (![1, 0] : Fin 2 → ℂ)
    let σneg := Matrix.pureVecDensity (![4 / 5, 3 / 5] : Fin 2 → ℂ)
    let P₁ := Matrix.helstromProjector σpos σneg
    σpos.IsDensityMatrix ∧ σneg.IsDensityMatrix ∧
      1 - εMax ≤ RCLike.re (σpos * σneg).trace ∧
      quantumBinaryStochAcc P₁ σpos σneg = 4 / 5 ∧
      ∀ ρpos ρneg : Matrix (Fin 2) (Fin 2) ℂ,
        ρpos.IsDensityMatrix → ρneg.IsDensityMatrix →
        Matrix.traceDist σpos ρpos ≤ εMax →
        Matrix.traceDist σneg ρneg ≤ εMax →
        11 / 25 ≤ quantumBinaryStochAcc P₁ ρpos ρneg ∧
          quantumBinaryStochAcc P₁ ρpos ρneg ≠ 1 - quantumBinaryStochAcc P₁ σpos σneg := by
  dsimp only
  set εMax : ℝ := 9 / 25
  set ψpos : Fin 2 → ℂ := ![1, 0]
  set ψneg : Fin 2 → ℂ := ![4 / 5, 3 / 5]
  set σpos := Matrix.pureVecDensity ψpos
  set σneg := Matrix.pureVecDensity ψneg
  set P₁ := Matrix.helstromProjector σpos σneg
  have hψpos : star ψpos ⬝ᵥ ψpos = 1 := by simp [ψpos, dotProduct, Fin.sum_univ_two]
  have hψneg : star ψneg ⬝ᵥ ψneg = 1 := by
    refine Complex.ext ?_ ?_ <;> simp [ψneg, dotProduct, Fin.sum_univ_two, map_ofNat]; norm_num
  have hσpos : σpos.IsDensityMatrix :=
    Matrix.isDensityMatrix_pureVecDensity_of_star_dotProduct hψpos
  have hσneg : σneg.IsDensityMatrix :=
    Matrix.isDensityMatrix_pureVecDensity_of_star_dotProduct hψneg
  have hdot : star ψpos ⬝ᵥ ψneg = ((4 / 5 : ℝ) : ℂ) := by
    simp [ψpos, ψneg, dotProduct, Fin.sum_univ_two]
  have hov : RCLike.re (σpos * σneg).trace = 16 / 25 := by
    rw [Matrix.re_trace_pureVecDensity_mul_pureVecDensity, hdot, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num)]
    norm_num
  have hdist : Matrix.traceDist σpos σneg = 3 / 5 := by
    rw [Matrix.traceDist_pureVecDensity_eq
        ((Matrix.star_dotProduct_self_eq_one_iff ψpos).mp hψpos)
        ((Matrix.star_dotProduct_self_eq_one_iff ψneg).mp hψneg),
      hdot, Complex.norm_real, Real.norm_of_nonneg (by norm_num),
      show (1 : ℝ) - (4 / 5) ^ 2 = (3 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hclean : quantumBinaryStochAcc P₁ σpos σneg = 4 / 5 := by
    rw [quantumBinaryStochAcc_def,
      Matrix.IsDensityMatrix.re_trace_helstromProjector_mul_sub hσpos hσneg, hdist]
    norm_num
  refine ⟨hσpos, hσneg, by rw [hov]; norm_num [εMax], hclean, ?_⟩
  intro ρpos ρneg hρpos hρneg hdpos hdneg
  have hP : P₁.IsEffect := Matrix.isEffect_helstromProjector σpos σneg
  have hb1 : |RCLike.re (P₁ * (ρpos - σpos)).trace| ≤ εMax :=
    (Matrix.IsDensityMatrix.abs_re_trace_mul_sub_le_traceDist hρpos hσpos hP).trans
      ((Matrix.traceDist_comm ρpos σpos).trans_le hdpos)
  have hb2 : |RCLike.re (P₁ * (ρneg - σneg)).trace| ≤ εMax :=
    (Matrix.IsDensityMatrix.abs_re_trace_mul_sub_le_traceDist hρneg hσneg hP).trans
      ((Matrix.traceDist_comm ρneg σneg).trans_le hdneg)
  have hdiff : quantumBinaryStochAcc P₁ ρpos ρneg - quantumBinaryStochAcc P₁ σpos σneg =
      (1 / 2) * (RCLike.re (P₁ * (ρpos - σpos)).trace -
        RCLike.re (P₁ * (ρneg - σneg)).trace) := by
    simp only [quantumBinaryStochAcc_def, mul_sub, Matrix.trace_sub, map_sub]; ring
  have hlow : 11 / 25 ≤ quantumBinaryStochAcc P₁ ρpos ρneg := by
    rw [show εMax = 9 / 25 from rfl] at hb1 hb2
    linarith [(abs_le.mp hb1).1, (abs_le.mp hb2).2, hclean, hdiff]
  exact ⟨hlow, by linarith [hclean]⟩

/-- Counterexample showing that unequal class-conditional weights `p_{+,i} ≠ p_{-,i}` break the
weighted overlap condition in Example 6 in two distinct ways:
(a) `p_{-,i} / p_{+,i} > 1` can inflate `|(p_{-,i} / p_{+,i}) Re Tr(σ⁺_i σ⁻_i)|` above both
`1 - εMax ^ 2` and `1 - εMax` even while `D(σ⁺_0, σ⁻_0) = 3 / 5 > 1 / 3 = εMax`;
(b) `p_+ ≠ p_-` breaks `Ã_s = 1 - A_s` under the sample-wise swap `σ⁺_i ↔ σ⁻_i` even when all
pairwise trace distances vanish (`D(σ⁺_i, σ⁻_i) = 0 ≤ εMax`) and the weighted overlap bound
holds. -/
theorem counterexample_example6_unequal_weights :
    (let εMax : ℝ := 1 / 3
     let pPos : Fin 2 → ℝ := ![1 / 10, 9 / 10]
     let pNeg : Fin 2 → ℝ := ![1 / 5, 4 / 5]
     let ψpos : Fin 2 → Fin 2 → ℂ := fun _ ↦ ![1, 0]
     let ψneg : Fin 2 → Fin 2 → ℂ := ![ ![4 / 5, 3 / 5], ![1, 0] ]
     let σpos := fun i ↦ Matrix.pureVecDensity (ψpos i)
     let σneg := fun i ↦ Matrix.pureVecDensity (ψneg i)
     (∀ i, (σpos i).IsDensityMatrix) ∧ (∀ i, (σneg i).IsDensityMatrix) ∧
       (∀ i, 0 < pPos i) ∧ (∀ i, 0 ≤ pNeg i) ∧
       ∑ i, pPos i = 1 ∧ ∑ i, pNeg i = 1 ∧
       (∀ i, 1 - εMax ^ 2 ≤ |(pNeg i / pPos i) * RCLike.re (σpos i * σneg i).trace|) ∧
       (∀ i, 1 - εMax ≤ |(pNeg i / pPos i) * RCLike.re (σpos i * σneg i).trace|) ∧
       εMax < Matrix.traceDist (σpos 0) (σneg 0)) ∧
    (let εMax : ℝ := 1 / 2
     let pPos : Fin 2 → ℝ := ![5 / 9, 4 / 9]
     let pNeg : Fin 2 → ℝ := ![4 / 9, 5 / 9]
     let ket0 := Matrix.pureVecDensity (![1, 0] : Fin 2 → ℂ)
     let ket1 := Matrix.pureVecDensity (![0, 1] : Fin 2 → ℂ)
     let σpos : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := ![ket0, ket1]
     let σneg : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := ![ket0, ket1]
     let P₁ := ket0
     let ρPos := ∑ i, pPos i • σpos i
     let ρNeg := ∑ i, pNeg i • σneg i
     let ρPosPert := ∑ i, pPos i • σneg i
     let ρNegPert := ∑ i, pNeg i • σpos i
     P₁.IsEffect ∧ (∀ i, (σpos i).IsDensityMatrix) ∧ (∀ i, (σneg i).IsDensityMatrix) ∧
       (∀ i, 0 < pPos i) ∧ (∀ i, 0 ≤ pNeg i) ∧
       ∑ i, pPos i = 1 ∧ ∑ i, pNeg i = 1 ∧
       (∀ i, 1 - εMax ^ 2 ≤ |(pNeg i / pPos i) * RCLike.re (σpos i * σneg i).trace|) ∧
       (∀ i, Matrix.traceDist (σpos i) (σneg i) ≤ εMax) ∧
       quantumBinaryStochAcc P₁ ρPosPert ρNegPert = 5 / 9 ∧
       1 - quantumBinaryStochAcc P₁ ρPos ρNeg = 4 / 9 ∧
       quantumBinaryStochAcc P₁ ρPosPert ρNegPert ≠ 1 - quantumBinaryStochAcc P₁ ρPos ρNeg) := by
  refine ⟨?_, ?_⟩
  · dsimp only
    set εMax : ℝ := 1 / 3
    set pPos : Fin 2 → ℝ := ![1 / 10, 9 / 10]
    set pNeg : Fin 2 → ℝ := ![1 / 5, 4 / 5]
    set ψpos : Fin 2 → Fin 2 → ℂ := fun _ ↦ ![1, 0]
    set ψneg : Fin 2 → Fin 2 → ℂ := ![ ![4 / 5, 3 / 5], ![1, 0] ]
    set σpos := fun i ↦ Matrix.pureVecDensity (ψpos i)
    set σneg := fun i ↦ Matrix.pureVecDensity (ψneg i)
    have hψpos : ∀ i, star (ψpos i) ⬝ᵥ ψpos i = 1 :=
      fun _ ↦ by simp [ψpos, dotProduct, Fin.sum_univ_two]
    have hψneg : ∀ i, star (ψneg i) ⬝ᵥ ψneg i = 1 := fun i ↦ by
      fin_cases i
      · refine Complex.ext ?_ ?_ <;>
          simp [ψneg, dotProduct, Fin.sum_univ_two, map_ofNat]; norm_num
      · simp [ψneg, dotProduct, Fin.sum_univ_two]
    have hdot0 : star (ψpos 0) ⬝ᵥ ψneg 0 = ((4 / 5 : ℝ) : ℂ) := by
      simp [ψpos, ψneg, dotProduct, Fin.sum_univ_two]
    have hov0 : RCLike.re (σpos 0 * σneg 0).trace = 16 / 25 := by
      rw [Matrix.re_trace_pureVecDensity_mul_pureVecDensity, hdot0, Complex.norm_real,
        Real.norm_of_nonneg (by norm_num)]; norm_num
    have hov1 : RCLike.re (σpos 1 * σneg 1).trace = 1 := by
      rw [Matrix.re_trace_pureVecDensity_mul_pureVecDensity]
      simp [ψpos, ψneg, dotProduct, Fin.sum_univ_two]
    have hdist0 : Matrix.traceDist (σpos 0) (σneg 0) = 3 / 5 := by
      rw [Matrix.traceDist_pureVecDensity_eq
          ((Matrix.star_dotProduct_self_eq_one_iff (ψpos 0)).mp (hψpos 0))
          ((Matrix.star_dotProduct_self_eq_one_iff (ψneg 0)).mp (hψneg 0)),
        hdot0, Complex.norm_real, Real.norm_of_nonneg (by norm_num),
        show (1 : ℝ) - (4 / 5) ^ 2 = (3 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hov : ∀ i, 1 - εMax ^ 2 ≤ |(pNeg i / pPos i) * RCLike.re (σpos i * σneg i).trace| :=
      Fin.forall_fin_two.mpr ⟨by rw [hov0]; simp [pPos, pNeg, εMax]; norm_num,
        by rw [hov1]; simp [pPos, pNeg, εMax]; norm_num⟩
    refine ⟨fun i ↦ Matrix.isDensityMatrix_pureVecDensity_of_star_dotProduct (hψpos i),
      fun i ↦ Matrix.isDensityMatrix_pureVecDensity_of_star_dotProduct (hψneg i),
      fun i ↦ by fin_cases i <;> norm_num [pPos], fun i ↦ by fin_cases i <;> norm_num [pNeg],
      by simp [pPos, Fin.sum_univ_two]; norm_num, by simp [pNeg, Fin.sum_univ_two]; norm_num,
      hov, fun i ↦ le_trans (by norm_num [εMax]) (hov i), by rw [hdist0]; norm_num [εMax]⟩
  · dsimp only
    set εMax : ℝ := 1 / 2
    set pPos : Fin 2 → ℝ := ![5 / 9, 4 / 9]
    set pNeg : Fin 2 → ℝ := ![4 / 9, 5 / 9]
    set ket0 := Matrix.pureVecDensity (![1, 0] : Fin 2 → ℂ)
    set ket1 := Matrix.pureVecDensity (![0, 1] : Fin 2 → ℂ)
    set σpos : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := ![ket0, ket1]
    set σneg : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := ![ket0, ket1]
    set P₁ := ket0
    set ρPos := ∑ i, pPos i • σpos i
    set ρNeg := ∑ i, pNeg i • σneg i
    have hk0 : RCLike.re (P₁ * ket0).trace = 1 := by
      rw [show P₁ = Matrix.pureVecDensity (![1, 0] : Fin 2 → ℂ) from rfl,
        trace_pureVecDensity_ketZero_mul]; simp [ket0, Matrix.pureVecDensity_apply]
    have hk1 : RCLike.re (P₁ * ket1).trace = 0 := by
      rw [show P₁ = Matrix.pureVecDensity (![1, 0] : Fin 2 → ℂ) from rfl,
        trace_pureVecDensity_ketZero_mul]; simp [ket1, Matrix.pureVecDensity_apply]
    have hdm : ∀ i, (σpos i).IsDensityMatrix :=
      fun i ↦ by fin_cases i <;> [exact isDensityMatrix_ketZero; exact isDensityMatrix_ketOne]
    have hov : ∀ i, 1 - εMax ^ 2 ≤ |(pNeg i / pPos i) * RCLike.re (σpos i * σneg i).trace| :=
      Fin.forall_fin_two.mpr ⟨by
        rw [show RCLike.re (σpos 0 * σneg 0).trace = 1 by simpa [σpos, σneg, P₁] using hk0]
        simp [pPos, pNeg, εMax]; norm_num, by
        rw [show RCLike.re (σpos 1 * σneg 1).trace = 1 by
          rw [show σpos 1 = ket1 from rfl, show σneg 1 = ket1 from rfl,
            Matrix.re_trace_pureVecDensity_mul_pureVecDensity]
          simp [dotProduct, Fin.sum_univ_two]]
        simp [pPos, pNeg, εMax]; norm_num⟩
    have hacc : quantumBinaryStochAcc P₁ ρPos ρNeg = 5 / 9 := by
      rw [quantumBinaryStochAcc_def,
        show ρPos = (5 / 9 : ℝ) • ket0 + (4 / 9 : ℝ) • ket1 by
          simp [ρPos, Fin.sum_univ_two, pPos, σpos],
        show ρNeg = (4 / 9 : ℝ) • ket0 + (5 / 9 : ℝ) • ket1 by
          simp [ρNeg, Fin.sum_univ_two, pNeg, σneg]]
      simp only [mul_sub, mul_add, mul_smul_comm, Matrix.trace_sub, Matrix.trace_add,
        Matrix.trace_smul, map_sub, map_add, RCLike.smul_re, hk0, hk1]; norm_num
    refine ⟨isEffect_ketZero, hdm, hdm,
      fun i ↦ by fin_cases i <;> norm_num [pPos], fun i ↦ by fin_cases i <;> norm_num [pNeg],
      by simp [pPos, Fin.sum_univ_two]; norm_num, by simp [pNeg, Fin.sum_univ_two]; norm_num,
      hov, fun i ↦ by rw [Matrix.traceDist_self]; norm_num [εMax],
      hacc, by rw [hacc]; norm_num, by rw [hacc]; norm_num⟩

end AdversarialOverlap

/-! ### 4. Feature-Correlated Quantum Ensemble Trade-Off and Trace-Distance Bound -/

section FeatureCorrelatedEnsemble

variable {m : Type*}

/-- Binary quantum stochastic accuracy on an unbiased ensemble stratified by a binary quantum
feature with correlation `f₀`:
`(1/2) f₀ Re Tr(P₁ ρpp) + (1/2)(1 - f₀) Re Tr(P₁ ρpm) + (1/2) f₀ (1 - Re Tr(P₁ ρmm)) +
(1/2)(1 - f₀)(1 - Re Tr(P₁ ρmp))`. -/
noncomputable def featureCorrelatedAcc [Fintype m] (f₀ : ℝ)
    (P₁ ρpp ρpm ρmp ρmm : Matrix m m ℂ) : ℝ :=
  (1 / 2) * f₀ * RCLike.re (P₁ * ρpp).trace +
    (1 / 2) * (1 - f₀) * RCLike.re (P₁ * ρpm).trace +
    (1 / 2) * f₀ * (1 - RCLike.re (P₁ * ρmm).trace) +
    (1 / 2) * (1 - f₀) * (1 - RCLike.re (P₁ * ρmp).trace)

/-- Definitional expansion of `featureCorrelatedAcc`. -/
lemma featureCorrelatedAcc_def [Fintype m] (f₀ : ℝ) (P₁ ρpp ρpm ρmp ρmm : Matrix m m ℂ) :
    featureCorrelatedAcc f₀ P₁ ρpp ρpm ρmp ρmm =
      (1 / 2) * f₀ * RCLike.re (P₁ * ρpp).trace +
        (1 / 2) * (1 - f₀) * RCLike.re (P₁ * ρpm).trace +
        (1 / 2) * f₀ * (1 - RCLike.re (P₁ * ρmm).trace) +
        (1 / 2) * (1 - f₀) * (1 - RCLike.re (P₁ * ρmp).trace) := by rfl

/-- Reduction of `featureCorrelatedAcc` to `quantumBinaryStochAcc` on the aggregated positive and
negative class states `f₀ • ρpp + (1 - f₀) • ρpm` and `(1 - f₀) • ρmp + f₀ • ρmm`. -/
theorem featureCorrelatedAcc_eq_quantumBinaryStochAcc [Fintype m] (f₀ : ℝ)
    (P₁ ρpp ρpm ρmp ρmm : Matrix m m ℂ) :
    featureCorrelatedAcc f₀ P₁ ρpp ρpm ρmp ρmm =
      quantumBinaryStochAcc P₁ (f₀ • ρpp + (1 - f₀) • ρpm) ((1 - f₀) • ρmp + f₀ • ρmm) := by
  simp only [featureCorrelatedAcc_def, quantumBinaryStochAcc_def, mul_sub, mul_add, mul_smul_comm,
    Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, map_sub, map_add, RCLike.smul_re]
  ring

/-- Under the intra-class feature swap (`ρppPert = ρpm, ρpmPert = ρpp, ρmmPert = ρmp,
ρmpPert = ρmm`), when `f₀ ∈ (1 / 2, 1)` and the sum of aligned and anti-aligned feature-branch
accuracies is at most `1`, perturbed accuracy obeys `Ã_s ≤ (f₀ / (1 - f₀)) * (1 - A_s)`. -/
theorem featureCorrelatedAcc_intraClassSwap_le [Fintype m] [DecidableEq m]
    {f₀ : ℝ} {P₁ ρpp ρpm ρmp ρmm : Matrix m m ℂ}
    (hf₀ : f₀ ∈ Set.Ioo (1 / 2) 1) (hP : P₁.IsEffect)
    (hpp : ρpp.IsDensityMatrix) (hpm : ρpm.IsDensityMatrix)
    (hmp : ρmp.IsDensityMatrix) (hmm : ρmm.IsDensityMatrix)
    (hbranch :
      (1 / 2) * (RCLike.re (P₁ * ρpp).trace + 1 - RCLike.re (P₁ * ρmm).trace) +
        (1 / 2) * (RCLike.re (P₁ * ρpm).trace + 1 - RCLike.re (P₁ * ρmp).trace) ≤ 1) :
    featureCorrelatedAcc f₀ P₁ ρpm ρpp ρmm ρmp ≤
      (f₀ / (1 - f₀)) * (1 - featureCorrelatedAcc f₀ P₁ ρpp ρpm ρmp ρmm) := by
  set a : ℝ := (1 / 2) * (RCLike.re (P₁ * ρpp).trace + 1 - RCLike.re (P₁ * ρmm).trace)
  set b : ℝ := (1 / 2) * (RCLike.re (P₁ * ρpm).trace + 1 - RCLike.re (P₁ * ρmp).trace)
  change a + b ≤ 1 at hbranch
  have ha : 0 ≤ a := by
    dsimp only [a]; linarith [(hP.re_trace_mul_mem_Icc hpp).1, (hP.re_trace_mul_mem_Icc hmm).2]
  have hb : 0 ≤ b := by
    dsimp only [b]; linarith [(hP.re_trace_mul_mem_Icc hpm).1, (hP.re_trace_mul_mem_Icc hmp).2]
  have hA : featureCorrelatedAcc f₀ P₁ ρpp ρpm ρmp ρmm = f₀ * a + (1 - f₀) * b := by
    simp only [featureCorrelatedAcc_def, a, b]; ring
  have hPert : featureCorrelatedAcc f₀ P₁ ρpm ρpp ρmm ρmp = f₀ * b + (1 - f₀) * a := by
    simp only [featureCorrelatedAcc_def, a, b]; ring
  have hpos1 : 0 < 1 - f₀ := sub_pos.mpr hf₀.2
  rw [hA, hPert, div_mul_eq_mul_div, le_div_iff₀ hpos1]
  have hid : f₀ * (1 - (f₀ * a + (1 - f₀) * b)) - (f₀ * b + (1 - f₀) * a) * (1 - f₀) =
      f₀ * (1 - a - b) + (1 - f₀) * (2 * f₀ - 1) * a + f₀ * (2 * f₀ - 1) * b := by ring
  have h1 : 0 ≤ f₀ * (1 - a - b) := mul_nonneg (by linarith [hf₀.1]) (by linarith [hbranch])
  have h2 : 0 ≤ (1 - f₀) * (2 * f₀ - 1) * a :=
    mul_nonneg (mul_nonneg hpos1.le (by linarith [hf₀.1])) ha
  have h3 : 0 ≤ f₀ * (2 * f₀ - 1) * b :=
    mul_nonneg (mul_nonneg (by linarith [hf₀.1]) (by linarith [hf₀.1])) hb
  linarith [hid, h1, h2, h3]

/-- Specialization of `featureCorrelatedAcc_intraClassSwap_le` when the feature-conditioned states
are class-independent (`ρpp = ρmp` and `ρpm = ρmm`, so the measurement depends only on the
correlated feature): `Ã_s ≤ (f₀ / (1 - f₀)) * (1 - A_s)` holds automatically for all
`f₀ ∈ (1 / 2, 1)`. -/
theorem featureCorrelatedAcc_intraClassSwap_le_of_featureOnly [Fintype m] [DecidableEq m]
    {f₀ : ℝ} {P₁ ρpp ρpm ρmp ρmm : Matrix m m ℂ}
    (hf₀ : f₀ ∈ Set.Ioo (1 / 2) 1) (hP : P₁.IsEffect)
    (hpp : ρpp.IsDensityMatrix) (hpm : ρpm.IsDensityMatrix)
    (hmp : ρmp.IsDensityMatrix) (hmm : ρmm.IsDensityMatrix)
    (hFpos : ρpp = ρmp) (hFneg : ρpm = ρmm) :
    featureCorrelatedAcc f₀ P₁ ρpm ρpp ρmm ρmp ≤
      (f₀ / (1 - f₀)) * (1 - featureCorrelatedAcc f₀ P₁ ρpp ρpm ρmp ρmm) :=
  featureCorrelatedAcc_intraClassSwap_le hf₀ hP hpp hpm hmp hmm (by rw [hFpos, hFneg]; linarith)

/-- Any intra-class feature-swap perturbation `N` mapping `σ₁` to `σ₂` within the same ground-truth
class (`c(σ₁) = c(σ₂)`) is an irrelevant perturbation (`c(N(σ₁)) = c(σ₁)`). -/
theorem isIrrelevantPerturbation_of_same_class {State C : Type*}
    {c : State → C} {N : State → State} {σ₁ σ₂ : State}
    (hmap : N σ₁ = σ₂) (hsame : c σ₁ = c σ₂) :
    IsIrrelevantPerturbation c N σ₁ := by
  rw [isIrrelevantPerturbation_iff, hmap, hsame]

private lemma isDensityMatrix_weighted_pureVecDensity {ι : Type*} [Fintype ι] [Fintype m]
    {ψ : ι → m → ℂ} {w : ι → ℝ} (hψ : ∀ i, star (ψ i) ⬝ᵥ ψ i = 1)
    (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1) :
    (∑ i, w i • Matrix.pureVecDensity (ψ i)).IsDensityMatrix := by
  refine Matrix.isDensityMatrix_iff.mpr ⟨posSemidef_sum Finset.univ
    (fun i ↦ w i • Matrix.pureVecDensity (ψ i))
    fun i _ ↦ (Matrix.pureVecDensity_posSemidef (ψ i)).smul (hw_nn i), ?_⟩
  simp [Matrix.trace_sum, Matrix.trace_smul,
    fun i ↦ (Matrix.isDensityMatrix_pureVecDensity_of_star_dotProduct (hψ i)).trace,
    Complex.real_smul, ← Complex.ofReal_sum, hw_sum]

/-- Intra-class pure-state feature-swap trade-off under repaired squared overlap (`1 - εMax ^ 2`):
when positive and negative pure-state feature branches satisfy
`1 - εMax ^ 2 ≤ Re Tr(|ψ^{±+}_i⟩⟨ψ^{±+}_i| * |ψ^{±-}_i⟩⟨ψ^{±-}_i|)` with branch sum `≤ 1` and
`f₀ ∈ (1 / 2, 1)`, all pairwise and sub-ensemble trace distances are at most `εMax` while
`Ã_s ≤ (f₀ / (1 - f₀)) * (1 - A_s)`. -/
theorem featureCorrelatedAcc_pureState_intraClassSwap {ι : Type*} [Fintype ι] [Fintype m]
    [DecidableEq m] {f₀ εMax : ℝ} {w : ι → ℝ} {ψpp ψpm ψmp ψmm : ι → m → ℂ}
    (P₁ : Matrix m m ℂ) (hf₀ : f₀ ∈ Set.Ioo (1 / 2) 1) (hP : P₁.IsEffect)
    (hψpp : ∀ i, star (ψpp i) ⬝ᵥ ψpp i = 1) (hψpm : ∀ i, star (ψpm i) ⬝ᵥ ψpm i = 1)
    (hψmp : ∀ i, star (ψmp i) ⬝ᵥ ψmp i = 1) (hψmm : ∀ i, star (ψmm i) ⬝ᵥ ψmm i = 1)
    (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1) (hε : 0 ≤ εMax)
    (hoverlap_pos : ∀ i,
      1 - εMax ^ 2 ≤
        RCLike.re (Matrix.pureVecDensity (ψpp i) * Matrix.pureVecDensity (ψpm i)).trace)
    (hoverlap_neg : ∀ i,
      1 - εMax ^ 2 ≤
        RCLike.re (Matrix.pureVecDensity (ψmp i) * Matrix.pureVecDensity (ψmm i)).trace)
    (hbranch :
      let ρpp := ∑ i, w i • Matrix.pureVecDensity (ψpp i)
      let ρpm := ∑ i, w i • Matrix.pureVecDensity (ψpm i)
      let ρmp := ∑ i, w i • Matrix.pureVecDensity (ψmp i)
      let ρmm := ∑ i, w i • Matrix.pureVecDensity (ψmm i)
      (1 / 2) * (RCLike.re (P₁ * ρpp).trace + 1 - RCLike.re (P₁ * ρmm).trace) +
        (1 / 2) * (RCLike.re (P₁ * ρpm).trace + 1 - RCLike.re (P₁ * ρmp).trace) ≤ 1) :
    let ρpp := ∑ i, w i • Matrix.pureVecDensity (ψpp i)
    let ρpm := ∑ i, w i • Matrix.pureVecDensity (ψpm i)
    let ρmp := ∑ i, w i • Matrix.pureVecDensity (ψmp i)
    let ρmm := ∑ i, w i • Matrix.pureVecDensity (ψmm i)
    (∀ i, Matrix.traceDist (Matrix.pureVecDensity (ψpp i))
        (Matrix.pureVecDensity (ψpm i)) ≤ εMax) ∧
      (∀ i, Matrix.traceDist (Matrix.pureVecDensity (ψmp i))
        (Matrix.pureVecDensity (ψmm i)) ≤ εMax) ∧
      Matrix.traceDist ρpp ρpm ≤ εMax ∧
      Matrix.traceDist ρmp ρmm ≤ εMax ∧
      featureCorrelatedAcc f₀ P₁ ρpm ρpp ρmm ρmp ≤
        (f₀ / (1 - f₀)) * (1 - featureCorrelatedAcc f₀ P₁ ρpp ρpm ρmp ρmm) := by
  dsimp only at hbranch ⊢
  obtain ⟨hpt_pos, hens_pos, -⟩ :=
    quantumBinaryStochAcc_pureState_ensemble_swap P₁ hψpp hψpm hw_nn hw_sum hε hoverlap_pos
  obtain ⟨hpt_neg, hens_neg, -⟩ :=
    quantumBinaryStochAcc_pureState_ensemble_swap P₁ hψmp hψmm hw_nn hw_sum hε hoverlap_neg
  refine ⟨hpt_pos, hpt_neg, hens_pos, hens_neg,
    featureCorrelatedAcc_intraClassSwap_le hf₀ hP
      (isDensityMatrix_weighted_pureVecDensity hψpp hw_nn hw_sum)
      (isDensityMatrix_weighted_pureVecDensity hψpm hw_nn hw_sum)
      (isDensityMatrix_weighted_pureVecDensity hψmp hw_nn hw_sum)
      (isDensityMatrix_weighted_pureVecDensity hψmm hw_nn hw_sum) hbranch⟩

/-- Counterexample showing that without the branch constraint `a + b ≤ 1`, unconstrained
class-feature states (`ρpp = ρpm = |0⟩⟨0|`, `ρmp = ρmm = |1⟩⟨1|`, `P₁ = |0⟩⟨0|`) at `f₀ = 3 / 4`
achieve `A_s = 1` and `Ã_s = 1`, violating `Ã_s ≤ (f₀ / (1 - f₀)) * (1 - A_s) = 0`. -/
theorem counterexample_example7_unconstrained_states :
    let f₀ : ℝ := 3 / 4
    let P₁ := Matrix.pureVecDensity (![1, 0] : Fin 2 → ℂ)
    let P₀ := Matrix.pureVecDensity (![1, 0] : Fin 2 → ℂ)
    let Q₁ := Matrix.pureVecDensity (![0, 1] : Fin 2 → ℂ)
    f₀ ∈ Set.Ioo (1 / 2) 1 ∧ P₁.IsEffect ∧ P₀.IsDensityMatrix ∧ Q₁.IsDensityMatrix ∧
      featureCorrelatedAcc f₀ P₁ P₀ P₀ Q₁ Q₁ = 1 ∧
      ¬ (featureCorrelatedAcc f₀ P₁ P₀ P₀ Q₁ Q₁ ≤
        (f₀ / (1 - f₀)) * (1 - featureCorrelatedAcc f₀ P₁ P₀ P₀ Q₁ Q₁)) := by
  dsimp only
  set P₀ := Matrix.pureVecDensity (![1, 0] : Fin 2 → ℂ)
  set Q₁ := Matrix.pureVecDensity (![0, 1] : Fin 2 → ℂ)
  have hacc : featureCorrelatedAcc (3 / 4) P₀ P₀ P₀ Q₁ Q₁ = 1 := by
    rw [featureCorrelatedAcc_def, trace_pureVecDensity_ketZero_mul,
      trace_pureVecDensity_ketZero_mul]
    simp [P₀, Q₁, Matrix.pureVecDensity_apply]
    norm_num
  refine ⟨⟨by norm_num, by norm_num⟩, isEffect_ketZero, isDensityMatrix_ketZero,
    isDensityMatrix_ketOne, hacc, ?_⟩
  rw [hacc]
  norm_num

/-- Normalized positive-mixture density matrix
`(1 / 2) • (f₀ • (ρppPert + ρmm) + (1 - f₀) • (ρpmPert + ρmp))` governing the feature-correlated
accuracy gap. -/
noncomputable def featureStateA (f₀ : ℝ) (ρppPert ρpmPert ρmp ρmm : Matrix m m ℂ) :
    Matrix m m ℂ :=
  (1 / 2 : ℝ) • (f₀ • (ρppPert + ρmm) + (1 - f₀) • (ρpmPert + ρmp))

/-- Definitional expansion of `featureStateA`. -/
lemma featureStateA_def (f₀ : ℝ) (ρppPert ρpmPert ρmp ρmm : Matrix m m ℂ) :
    featureStateA f₀ ρppPert ρpmPert ρmp ρmm =
      (1 / 2 : ℝ) • (f₀ • (ρppPert + ρmm) + (1 - f₀) • (ρpmPert + ρmp)) := by rfl

/-- Normalized negative-mixture density matrix
`(1 / 2) • (f₀ • (ρpp + ρmmPert) + (1 - f₀) • (ρpm + ρmpPert))` governing the feature-correlated
accuracy gap. -/
noncomputable def featureStateB (f₀ : ℝ) (ρpp ρpm ρmpPert ρmmPert : Matrix m m ℂ) :
    Matrix m m ℂ :=
  (1 / 2 : ℝ) • (f₀ • (ρpp + ρmmPert) + (1 - f₀) • (ρpm + ρmpPert))

/-- Definitional expansion of `featureStateB`. -/
lemma featureStateB_def (f₀ : ℝ) (ρpp ρpm ρmpPert ρmmPert : Matrix m m ℂ) :
    featureStateB f₀ ρpp ρpm ρmpPert ρmmPert =
      (1 / 2 : ℝ) • (f₀ • (ρpp + ρmmPert) + (1 - f₀) • (ρpm + ρmpPert)) := by rfl

/-- For `f₀ ∈ [0, 1]` and density matrices `ρppPert, ρpmPert, ρmp, ρmm`, `featureStateA` is a
density matrix. -/
theorem isDensityMatrix_featureStateA [Fintype m] {f₀ : ℝ}
    {ρppPert ρpmPert ρmp ρmm : Matrix m m ℂ} (hf₀ : f₀ ∈ Set.Icc 0 1)
    (hppPert : ρppPert.IsDensityMatrix) (hpmPert : ρpmPert.IsDensityMatrix)
    (hmp : ρmp.IsDensityMatrix) (hmm : ρmm.IsDensityMatrix) :
    (featureStateA f₀ ρppPert ρpmPert ρmp ρmm).IsDensityMatrix := by
  have heq : featureStateA f₀ ρppPert ρpmPert ρmp ρmm =
      (1 / 2 : ℝ) • ((f₀ • ρppPert + (1 - f₀) • ρpmPert) + (f₀ • ρmm + (1 - f₀) • ρmp)) := by
    rw [featureStateA_def]; module
  rw [heq]
  exact isDensityMatrix_half_add
    (Matrix.convex_setOf_isDensityMatrix hppPert hpmPert hf₀.1 (sub_nonneg.mpr hf₀.2)
      (add_sub_cancel f₀ 1))
    (Matrix.convex_setOf_isDensityMatrix hmm hmp hf₀.1 (sub_nonneg.mpr hf₀.2)
      (add_sub_cancel f₀ 1))

/-- For `f₀ ∈ [0, 1]` and density matrices `ρpp, ρpm, ρmpPert, ρmmPert`, `featureStateB` is a
density matrix. -/
theorem isDensityMatrix_featureStateB [Fintype m] {f₀ : ℝ}
    {ρpp ρpm ρmpPert ρmmPert : Matrix m m ℂ} (hf₀ : f₀ ∈ Set.Icc 0 1)
    (hpp : ρpp.IsDensityMatrix) (hpm : ρpm.IsDensityMatrix)
    (hmpPert : ρmpPert.IsDensityMatrix) (hmmPert : ρmmPert.IsDensityMatrix) :
    (featureStateB f₀ ρpp ρpm ρmpPert ρmmPert).IsDensityMatrix := by
  have heq : featureStateB f₀ ρpp ρpm ρmpPert ρmmPert =
      (1 / 2 : ℝ) • ((f₀ • ρpp + (1 - f₀) • ρpm) + (f₀ • ρmmPert + (1 - f₀) • ρmpPert)) := by
    rw [featureStateB_def]; module
  rw [heq]
  exact isDensityMatrix_half_add
    (Matrix.convex_setOf_isDensityMatrix hpp hpm hf₀.1 (sub_nonneg.mpr hf₀.2)
      (add_sub_cancel f₀ 1))
    (Matrix.convex_setOf_isDensityMatrix hmmPert hmpPert hf₀.1 (sub_nonneg.mpr hf₀.2)
      (add_sub_cancel f₀ 1))

/-- At perfect feature-label correlation `f₀ = 1`, `featureStateA` reduces to
`(1 / 2) • (ρppPert + ρmm)`. -/
@[simp, grind =]
lemma featureStateA_one (ρppPert ρpmPert ρmp ρmm : Matrix m m ℂ) :
    featureStateA 1 ρppPert ρpmPert ρmp ρmm = (1 / 2 : ℝ) • (ρppPert + ρmm) := by
  simp [featureStateA_def]

/-- At perfect feature-label correlation `f₀ = 1`, `featureStateB` reduces to
`(1 / 2) • (ρpp + ρmmPert)`. -/
@[simp, grind =]
lemma featureStateB_one (ρpp ρpm ρmpPert ρmmPert : Matrix m m ℂ) :
    featureStateB 1 ρpp ρpm ρmpPert ρmmPert = (1 / 2 : ℝ) • (ρpp + ρmmPert) := by
  simp [featureStateB_def]

/-- Repaired trace-distance upper bound for feature-correlated quantum ensembles: for
`f₀ ∈ [0, 1]`, `|Ã_s - A_s| ≤ D(featureStateA f₀ ..., featureStateB f₀ ...)`. -/
theorem abs_featureCorrelatedAcc_sub_le_traceDist [Fintype m] [DecidableEq m]
    {f₀ : ℝ} {P₁ ρppPert ρpmPert ρmpPert ρmmPert ρpp ρpm ρmp ρmm : Matrix m m ℂ}
    (hf₀ : f₀ ∈ Set.Icc 0 1) (hP : P₁.IsEffect)
    (hppPert : ρppPert.IsDensityMatrix) (hpmPert : ρpmPert.IsDensityMatrix)
    (hmpPert : ρmpPert.IsDensityMatrix) (hmmPert : ρmmPert.IsDensityMatrix)
    (hpp : ρpp.IsDensityMatrix) (hpm : ρpm.IsDensityMatrix)
    (hmp : ρmp.IsDensityMatrix) (hmm : ρmm.IsDensityMatrix) :
    |featureCorrelatedAcc f₀ P₁ ρppPert ρpmPert ρmpPert ρmmPert -
        featureCorrelatedAcc f₀ P₁ ρpp ρpm ρmp ρmm| ≤
      Matrix.traceDist (featureStateA f₀ ρppPert ρpmPert ρmp ρmm)
        (featureStateB f₀ ρpp ρpm ρmpPert ρmmPert) := by
  have hdiff : featureCorrelatedAcc f₀ P₁ ρppPert ρpmPert ρmpPert ρmmPert -
      featureCorrelatedAcc f₀ P₁ ρpp ρpm ρmp ρmm =
      RCLike.re (P₁ * (featureStateA f₀ ρppPert ρpmPert ρmp ρmm -
        featureStateB f₀ ρpp ρpm ρmpPert ρmmPert)).trace := by
    simp only [featureCorrelatedAcc_def, featureStateA_def, featureStateB_def, mul_sub, mul_add,
      mul_smul_comm, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, map_sub, map_add,
      RCLike.smul_re]; ring
  rw [hdiff]
  exact Matrix.IsDensityMatrix.abs_re_trace_mul_sub_le_traceDist
    (isDensityMatrix_featureStateA hf₀ hppPert hpmPert hmp hmm)
    (isDensityMatrix_featureStateB hf₀ hpp hpm hmpPert hmmPert) hP

/-- Counterexample refuting the literal unnormalized operators `Σ̄_A, Σ̄_B` in the
feature-correlated trace-distance display: at `f₀ = 3 / 5 > 1 / 2`, genuine qubit density matrices
yield `Σ̄_A = Σ̄_B` (so `(2 * f₀ + 1) * D(Σ̄_A, Σ̄_B) = 0`), whereas `|Ã_s - A_s| = 1 / 4 > 0`. -/
theorem counterexample_example7_literal_barSigma :
    let f₀ : ℝ := 3 / 5
    let P₀ := Matrix.pureVecDensity (![1, 0] : Fin 2 → ℂ)
    let P₁ := Matrix.pureVecDensity (![0, 1] : Fin 2 → ℂ)
    let ρppPert := (7 / 12 : ℝ) • P₀ + (5 / 12 : ℝ) • P₁
    let ρpp := (5 / 12 : ℝ) • P₀ + (7 / 12 : ℝ) • P₁
    let ρpmPert := P₀
    let ρpm := P₁
    let ρmpPert := P₁
    let ρmp := P₁
    let ρmmPert := P₁
    let ρmm := P₁
    let barSigmaA := (4 * f₀) • (ρppPert + ρmpPert + ρpm + ρmm) + (2 : ℝ) • (ρpmPert + ρmp)
    let barSigmaB := (4 * f₀) • (ρpmPert + ρmmPert + ρmp + ρpp) + (2 : ℝ) • (ρmpPert + ρpm)
    f₀ ∈ Set.Ioo (1 / 2) 1 ∧ P₀.IsEffect ∧
      ρppPert.IsDensityMatrix ∧ ρpp.IsDensityMatrix ∧
      ρpmPert.IsDensityMatrix ∧ ρpm.IsDensityMatrix ∧
      ρmpPert.IsDensityMatrix ∧ ρmp.IsDensityMatrix ∧
      ρmmPert.IsDensityMatrix ∧ ρmm.IsDensityMatrix ∧
      barSigmaA = barSigmaB ∧
      |featureCorrelatedAcc f₀ P₀ ρppPert ρpmPert ρmpPert ρmmPert -
        featureCorrelatedAcc f₀ P₀ ρpp ρpm ρmp ρmm| = 1 / 4 ∧
      ¬ (|featureCorrelatedAcc f₀ P₀ ρppPert ρpmPert ρmpPert ρmmPert -
          featureCorrelatedAcc f₀ P₀ ρpp ρpm ρmp ρmm| ≤
        (2 * f₀ + 1) * Matrix.traceDist barSigmaA barSigmaB) := by
  dsimp only
  set f₀ : ℝ := 3 / 5
  set P₀ := Matrix.pureVecDensity (![1, 0] : Fin 2 → ℂ)
  set P₁ := Matrix.pureVecDensity (![0, 1] : Fin 2 → ℂ)
  set ρppPert := (7 / 12 : ℝ) • P₀ + (5 / 12 : ℝ) • P₁
  set ρpp := (5 / 12 : ℝ) • P₀ + (7 / 12 : ℝ) • P₁
  have hppPert : ρppPert.IsDensityMatrix := Matrix.convex_setOf_isDensityMatrix
    isDensityMatrix_ketZero isDensityMatrix_ketOne (by norm_num) (by norm_num) (by norm_num)
  have hpp : ρpp.IsDensityMatrix := Matrix.convex_setOf_isDensityMatrix
    isDensityMatrix_ketZero isDensityMatrix_ketOne (by norm_num) (by norm_num) (by norm_num)
  have hbar : (4 * f₀) • (ρppPert + P₁ + P₁ + P₁) + (2 : ℝ) • (P₀ + P₁) =
      (4 * f₀) • (P₀ + P₁ + P₁ + ρpp) + (2 : ℝ) • (P₁ + P₁) := by
    simp only [ρppPert, ρpp, f₀]; module
  have hP0_tr : RCLike.re (P₀ * P₀).trace = 1 := by
    rw [trace_pureVecDensity_ketZero_mul]; simp [P₀, Matrix.pureVecDensity_apply]
  have hP1_tr : RCLike.re (P₀ * P₁).trace = 0 := by
    rw [trace_pureVecDensity_ketZero_mul]; simp [P₁, Matrix.pureVecDensity_apply]
  have hgap : |featureCorrelatedAcc f₀ P₀ ρppPert P₀ P₁ P₁ -
      featureCorrelatedAcc f₀ P₀ ρpp P₁ P₁ P₁| = 1 / 4 := by
    simp only [featureCorrelatedAcc_def, ρppPert, ρpp, mul_add, mul_smul_comm, Matrix.trace_add,
      Matrix.trace_smul, map_add, RCLike.smul_re, hP0_tr, hP1_tr]
    norm_num [f₀]
  refine ⟨⟨by norm_num [f₀], by norm_num [f₀]⟩, isEffect_ketZero, hppPert, hpp,
    isDensityMatrix_ketZero, isDensityMatrix_ketOne, isDensityMatrix_ketOne,
    isDensityMatrix_ketOne, isDensityMatrix_ketOne, isDensityMatrix_ketOne, hbar, hgap, ?_⟩
  rw [hgap, hbar, Matrix.traceDist_self, mul_zero]; norm_num

end FeatureCorrelatedEnsemble

/-! ### 5. Incompatible Noise and Quantum Adversarial Examples -/

section IncompatibleNoiseAndAdversarial

variable {C Δ m : Type*}

/-- Two noise accuracy response curves `f₁, f₂ : ℝ → ℝ` are *incompatible* at clean stochastic
accuracy `A_s` if both are differentiable at `A_s`, `deriv f₁ A_s ≠ 0`, and their relative
sensitivity `deriv f₂ A_s / deriv f₁ A_s` is strictly negative. -/
def IsIncompatibleNoise (f₁ f₂ : ℝ → ℝ) (A_s : ℝ) : Prop :=
  DifferentiableAt ℝ f₁ A_s ∧ DifferentiableAt ℝ f₂ A_s ∧
    deriv f₁ A_s ≠ 0 ∧ deriv f₂ A_s / deriv f₁ A_s < 0

/-- Characterization of `IsIncompatibleNoise`. -/
@[simp, grind =]
lemma isIncompatibleNoise_iff {f₁ f₂ : ℝ → ℝ} {A_s : ℝ} :
    IsIncompatibleNoise f₁ f₂ A_s ↔
      DifferentiableAt ℝ f₁ A_s ∧ DifferentiableAt ℝ f₂ A_s ∧
        deriv f₁ A_s ≠ 0 ∧ deriv f₂ A_s / deriv f₁ A_s < 0 := by rfl

/-- Depolarizing-noise stochastic accuracy response curve `A_s ↦ (1 - p₁) * A_s + p₁ / 2`. -/
noncomputable def depolAccCurve (p₁ A_s : ℝ) : ℝ := (1 - p₁) * A_s + p₁ / 2

/-- Evaluation of `depolAccCurve`. -/
@[simp, grind =]
lemma depolAccCurve_apply (p₁ A_s : ℝ) :
    depolAccCurve p₁ A_s = (1 - p₁) * A_s + p₁ / 2 := by rfl

/-- Single-qubit bit-flip stochastic accuracy response curve `A_s ↦ (1 - 2 * p₂) * A_s + p₂`. -/
noncomputable def bitFlipAccCurve (p₂ A_s : ℝ) : ℝ := (1 - 2 * p₂) * A_s + p₂

/-- Evaluation of `bitFlipAccCurve`. -/
@[simp, grind =]
lemma bitFlipAccCurve_apply (p₂ A_s : ℝ) :
    bitFlipAccCurve p₂ A_s = (1 - 2 * p₂) * A_s + p₂ := by rfl

private lemma hasDerivAt_affine_eq {f : ℝ → ℝ} (a b x : ℝ) (hf : ∀ y, f y = a * y + b) :
    HasDerivAt f a x := by
  rw [show f = fun y ↦ a * y + b from funext hf]
  simpa only [mul_one] using ((hasDerivAt_id' x).const_mul a).add_const b

/-- Derivative ratio `(dÃ_s^{(2)} / dA_s) / (dÃ_s^{(1)} / dA_s) = (1 - 2 * p₂) / (1 - p₁)` between
the bit-flip and depolarizing accuracy curves. -/
theorem deriv_bitFlipAccCurve_div_depolAccCurve (p₁ p₂ A_s : ℝ) :
    deriv (bitFlipAccCurve p₂) A_s / deriv (depolAccCurve p₁) A_s =
      (1 - 2 * p₂) / (1 - p₁) := by
  rw [(hasDerivAt_affine_eq (1 - p₁) (p₁ / 2) A_s (depolAccCurve_apply p₁)).deriv,
    (hasDerivAt_affine_eq (1 - 2 * p₂) p₂ A_s (bitFlipAccCurve_apply p₂)).deriv]

/-- For `p₁ < 1`, depolarizing noise (`p₁`) and single-qubit bit-flip noise (`p₂`) are incompatible
if and only if `1 / 2 < p₂`. -/
theorem isIncompatibleNoise_depol_bitFlip_iff {p₁ p₂ A_s : ℝ} (hp₁ : p₁ < 1) :
    IsIncompatibleNoise (depolAccCurve p₁) (bitFlipAccCurve p₂) A_s ↔ 1 / 2 < p₂ := by
  have hd1 := hasDerivAt_affine_eq (1 - p₁) (p₁ / 2) A_s (depolAccCurve_apply p₁)
  have hd2 := hasDerivAt_affine_eq (1 - 2 * p₂) p₂ A_s (bitFlipAccCurve_apply p₂)
  have hpos : 0 < 1 - p₁ := sub_pos.mpr hp₁
  rw [isIncompatibleNoise_iff, hd1.deriv, hd2.deriv]
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨hd1.differentiableAt, hd2.differentiableAt, hpos.ne', ?_⟩⟩
  · rcases div_neg_iff.mp h.2.2.2 with ⟨_, hbad⟩ | ⟨hok, _⟩ <;> linarith
  · exact div_neg_of_neg_of_pos (by linarith) hpos

/-- Counterexample refuting the literal `(1 / 2 - p₂) * A_s + (1 / 2 + p₂) / 2` bit-flip accuracy
formula at `p₂ = 0` (identity channel) on `ρPos = |0⟩⟨0|, ρNeg = |1⟩⟨1|`: clean and perturbed
stochastic accuracies both equal `1`, whereas the literal expression evaluates to `3 / 4 ≠ 1`. -/
theorem counterexample_example8_literal_bitFlip :
    let P₀ := Matrix.pureVecDensity (![1, 0] : Fin 2 → ℂ)
    let ρPos := Matrix.pureVecDensity (![1, 0] : Fin 2 → ℂ)
    let ρNeg := Matrix.pureVecDensity (![0, 1] : Fin 2 → ℂ)
    quantumBinaryStochAcc P₀ ρPos ρNeg = 1 ∧
      quantumBinaryStochAcc P₀ (qubitPauliChannel (1 - 0) 0 0 0 ρPos)
        (qubitPauliChannel (1 - 0) 0 0 0 ρNeg) = 1 ∧
      quantumBinaryStochAcc P₀ (qubitPauliChannel (1 - 0) 0 0 0 ρPos)
        (qubitPauliChannel (1 - 0) 0 0 0 ρNeg) ≠
        (1 / 2 - (0 : ℝ)) * quantumBinaryStochAcc P₀ ρPos ρNeg + (1 / 2 + 0) / 2 := by
  dsimp only
  set P₀ := Matrix.pureVecDensity (![1, 0] : Fin 2 → ℂ)
  set ρPos := Matrix.pureVecDensity (![1, 0] : Fin 2 → ℂ)
  set ρNeg := Matrix.pureVecDensity (![0, 1] : Fin 2 → ℂ)
  have hclean : quantumBinaryStochAcc P₀ ρPos ρNeg = 1 := by
    rw [quantumBinaryStochAcc_def, Matrix.mul_sub, Matrix.trace_sub,
      trace_pureVecDensity_ketZero_mul, trace_pureVecDensity_ketZero_mul]
    simp [ρPos, ρNeg, Matrix.pureVecDensity_apply]; norm_num
  have hpert : quantumBinaryStochAcc P₀ (qubitPauliChannel (1 - 0) 0 0 0 ρPos)
      (qubitPauliChannel (1 - 0) 0 0 0 ρNeg) = 1 := by
    rw [quantumBinaryStochAcc_qubitBitFlip (by norm_num : (1 - (0 : ℝ)) + 0 = 1)
      isDensityMatrix_ketZero.trace isDensityMatrix_ketOne.trace, hclean]; norm_num
  refine ⟨hclean, hpert, by rw [hclean, hpert]; norm_num⟩

/-- A perturbation `N` creates a *quantum adversarial example* at state `σ` within trace-distance
budget `εMax` if `D(σ, N(σ)) ≤ εMax`, `N` is an irrelevant perturbation (`c(N(σ)) = c(σ)`), and
the classifier prediction flips (`h(N(σ)) ≠ h(σ)`). -/
def IsQuantumAdversarialExample [Fintype m] [DecidableEq m] (εMax : ℝ)
    (c : Matrix m m ℂ → C) (h : Matrix m m ℂ → C)
    (N : Matrix m m ℂ → Matrix m m ℂ) (σ : Matrix m m ℂ) : Prop :=
  Matrix.traceDist σ (N σ) ≤ εMax ∧ IsIrrelevantPerturbation c N σ ∧ h (N σ) ≠ h σ

/-- Characterization of `IsQuantumAdversarialExample`. -/
@[simp, grind =]
lemma isQuantumAdversarialExample_iff [Fintype m] [DecidableEq m] {εMax : ℝ}
    {c h : Matrix m m ℂ → C} {N : Matrix m m ℂ → Matrix m m ℂ} {σ : Matrix m m ℂ} :
    IsQuantumAdversarialExample εMax c h N σ ↔
      Matrix.traceDist σ (N σ) ≤ εMax ∧ IsIrrelevantPerturbation c N σ ∧ h (N σ) ≠ h σ := by rfl

/-- Any quantum adversarial example `N δ` at `σ` upper-bounds the prediction-change adversarial
robustness radius `pcAdvRobustness` under `Matrix.traceDist` by `εMax`. -/
theorem pcAdvRobustness_le_of_isQuantumAdversarialExample [Fintype m] [DecidableEq m]
    {εMax : ℝ} {c h : Matrix m m ℂ → C} {N : Δ → Matrix m m ℂ → Matrix m m ℂ}
    {σ : Matrix m m ℂ} {δ : Δ} (hadv : IsQuantumAdversarialExample εMax c h (N δ) σ) :
    pcAdvRobustness Matrix.traceDist N h σ ≤ εMax := by
  rw [pcAdvRobustness_def]
  have hbdd : BddBelow {r : ℝ | ∃ δ', Matrix.traceDist σ (N δ' σ) = r ∧ h (N δ' σ) ≠ h σ} :=
    ⟨0, by rintro r ⟨δ', rfl, _⟩; exact Matrix.traceDist_nonneg _ _⟩
  exact (csInf_le hbdd ⟨δ, rfl, hadv.2.2⟩).trans hadv.1

/-- Concrete single-qubit quantum adversarial example: on pure state
`σ = |(4/5)|0⟩ + (3/5)|1⟩⟩⟨...|` with Pauli-X feature ground truth `c(ρ) = (Re Tr(σ_x ρ) ≥ 0)` and
computational-basis threshold classifier `h(ρ) = (Re Tr(|0⟩⟨0| ρ) ≥ 1 / 2)`, bit-flip
`N = qubitPauliChannel 0 1 0 0` preserves density-matrix structure and true class (`c(N(σ)) = c(σ)
= true`), achieves clean accuracy (`h(σ) = c(σ)`), flips the prediction (`h(N(σ)) = false`), and
has small trace distance `D(σ, N(σ)) = 7 / 25`. -/
theorem exists_qubit_quantumAdversarialExample :
    ∃ (σ : Matrix (Fin 2) (Fin 2) ℂ) (c h : Matrix (Fin 2) (Fin 2) ℂ → Bool)
      (N : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ),
      σ.IsDensityMatrix ∧ (N σ).IsDensityMatrix ∧
      h σ = c σ ∧ Matrix.traceDist σ (N σ) = 7 / 25 ∧
      IsQuantumAdversarialExample (7 / 25) c h N σ := by
  let ψ₁ : Fin 2 → ℂ := ![((4 / 5 : ℝ) : ℂ), ((3 / 5 : ℝ) : ℂ)]
  let ψ₂ : Fin 2 → ℂ := ![((3 / 5 : ℝ) : ℂ), ((4 / 5 : ℝ) : ℂ)]
  let σ := Matrix.pureVecDensity ψ₁
  let σx := TauCeti.pauli ![1, 0, 0]
  let P₀ := Matrix.pureVecDensity (![1, 0] : Fin 2 → ℂ)
  let c : Matrix (Fin 2) (Fin 2) ℂ → Bool := fun ρ ↦ decide (0 ≤ RCLike.re (σx * ρ).trace)
  let h : Matrix (Fin 2) (Fin 2) ℂ → Bool :=
    fun ρ ↦ decide ((1 / 2 : ℝ) ≤ RCLike.re (P₀ * ρ).trace)
  let N : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ := qubitPauliChannel 0 1 0 0
  have hψ₁ : star ψ₁ ⬝ᵥ ψ₁ = 1 := by
    refine Complex.ext ?_ ?_ <;> simp [ψ₁, dotProduct, Fin.sum_univ_two, map_ofNat]; norm_num
  have hψ₂ : star ψ₂ ⬝ᵥ ψ₂ = 1 := by
    refine Complex.ext ?_ ?_ <;> simp [ψ₂, dotProduct, Fin.sum_univ_two, map_ofNat]; norm_num
  have hσ : σ.IsDensityMatrix := Matrix.isDensityMatrix_pureVecDensity_of_star_dotProduct hψ₁
  have hx_mat : σx = !![(0 : ℂ), 1; 1, 0] := by
    rw [show σx = TauCeti.pauli ![1, 0, 0] from rfl, TauCeti.pauli_apply]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hNσ_eq : N σ = Matrix.pureVecDensity ψ₂ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      · simp only [N, qubitPauliChannel_def, show TauCeti.pauli ![1, 0, 0] = σx from rfl, hx_mat,
          σ, ψ₁, ψ₂, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
          Matrix.pureVecDensity_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        norm_num
  have hNσ : (N σ).IsDensityMatrix :=
    hNσ_eq ▸ Matrix.isDensityMatrix_pureVecDensity_of_star_dotProduct hψ₂
  have hdist : Matrix.traceDist σ (N σ) = 7 / 25 := by
    rw [hNσ_eq, Matrix.traceDist_pureVecDensity_eq
      ((Matrix.star_dotProduct_self_eq_one_iff ψ₁).mp hψ₁)
      ((Matrix.star_dotProduct_self_eq_one_iff ψ₂).mp hψ₂)]
    have hdot : star ψ₁ ⬝ᵥ ψ₂ = ((24 / 25 : ℝ) : ℂ) := by
      refine Complex.ext ?_ ?_ <;>
        simp [ψ₁, ψ₂, dotProduct, Fin.sum_univ_two, map_ofNat]; norm_num
    rw [hdot, Complex.norm_real, Real.norm_of_nonneg (by norm_num),
      show (1 : ℝ) - (24 / 25) ^ 2 = (7 / 25) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hc_σ : c σ = true := decide_eq_true_eq.mpr <| by
    rw [show RCLike.re (σx * σ).trace = 24 / 25 by
      rw [show σ = Matrix.pureVecDensity ψ₁ from rfl, Matrix.trace_mul_pureVecDensity, hx_mat]
      simp [ψ₁, dotProduct, Matrix.mulVec, Fin.sum_univ_two, map_ofNat]; norm_num]
    norm_num
  have hc_Nσ : c (N σ) = true := decide_eq_true_eq.mpr <| by
    rw [show RCLike.re (σx * N σ).trace = 24 / 25 by
      rw [hNσ_eq, Matrix.trace_mul_pureVecDensity, hx_mat]
      simp [ψ₂, dotProduct, Matrix.mulVec, Fin.sum_univ_two, map_ofNat]; norm_num]
    norm_num
  have hh_σ : h σ = true := decide_eq_true_eq.mpr <| by
    rw [show RCLike.re (P₀ * σ).trace = 16 / 25 by
      rw [trace_pureVecDensity_ketZero_mul]; simp [σ, ψ₁, Matrix.pureVecDensity_apply]; norm_num]
    norm_num
  have hh_Nσ : h (N σ) = false := decide_eq_false_iff_not.mpr <| by
    rw [show RCLike.re (P₀ * N σ).trace = 9 / 25 by
      rw [hNσ_eq, trace_pureVecDensity_ketZero_mul]
      simp [ψ₂, Matrix.pureVecDensity_apply]; norm_num]
    norm_num
  refine ⟨σ, c, h, N, hσ, hNσ, hh_σ.trans hc_σ.symm, hdist,
    hdist.le, isIrrelevantPerturbation_iff.mpr (hc_Nσ.trans hc_σ.symm), ?_⟩
  rw [hh_Nσ, hh_σ]; decide

end IncompatibleNoiseAndAdversarial

end Papers.arxiv_2602_15079
