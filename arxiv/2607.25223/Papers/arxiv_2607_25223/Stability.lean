module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Hugo Pereira Rodrigues, Tiago Roux
   Oliveira, Miroslav Krstić, Frank Allgöwer, "Event-Triggered Discrete-Time Multivariable
   Extremum Seeking Systems", arXiv:2607.25223, https://arxiv.org/abs/2607.25223. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2607_25223.EventTrigger

import Mathlib.Tactic.FinCases
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Lyapunov Stability and Inter-Event Dwell Time for Event-Triggered Extremum Seeking

Formalizes the Lyapunov stability analysis and inter-event dwell-time bound for discrete-time
event-triggered multivariable extremum seeking (`TAC2026ROKA_v1.tex`, `arXiv:2607.25223v1`).

## Main declarations
- Schur similarity (`TAC2026ROKA_v1.tex:375`): `inv_mul_sub_smul_mul`, `isSchurStable_conj_iff`,
  `isSchurStable_sub_smul_mul_iff`, `isSchurStable_sub_smul_mul_iff_of_posDef`,
  `isSchurStable_sub_smul_mul_iff_of_neg_posDef`.
- Repaired Lyapunov equation and threshold (`assumption_lyapunovEq`, `eq:LyapEq_1` repaired,
  `eq:alpha`): `alphaLowerBound`, `exists_repairedLyapunov_pair`,
  `minEigenvalue_Q_le_maxEigenvalue_P`, `decayFactor`, `decayFactor_mem_Ioo`,
  `source_lyapEq1_counterexample`.
- Average closed-loop exponential stability (`thm:NETESC_2`, Part A): `avgLyapVal`,
  `avgLyapVal_step_eq`, `avgLyapVal_step_le`, `avgGradEst_interEvent_exp_decay`,
  `avgGradEst_norm_exp_decay`, `avgThetaTilde_norm_exp_decay`, `signedHessian`,
  `abs_quadMap_sub_eq_signedHessian`, `avgQuadMap_sub_exp_decay`.
- Average inter-event dwell time (`thm:NETESC_2`, Part B, `eq:kstar_final`):
  `avg_no_consecutive_trigger`, `avgNextTrigger?_ge_add_two`.

## Source correspondence
- Section III-E (`TAC2026ROKA_v1.tex:375`, `assumption_lyapunovEq`, `eq:LyapEq_1` repaired,
  `eq:alpha`): Sections 1–2.
- Section IV-A (`thm:NETESC_2`, `eq:lyapfunc`–`eq:lyapfunc_9`, `eq:beta`): Section 3.
- Section IV-B (`eq:lyapfunc_10`–`eq:lyapfunc_11`, `eq:kstar_final`): Section 4.

## Formalization Notes
`eq:LyapEq_1` (`TAC2026ROKA_v1.tex:381`) prints `(I_n - h K H^*)^T P (I_n - h K H^*) - P = -Q`,
whereas `eq:lyapfunc_1` (`line 452`) and `eq:alpha` (`line 387`) require the swapped product
`(I_n - h H^* K)^T P (I_n - h H^* K) - P = -Q` (`source_lyapEq1_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2607_25223

open scoped Matrix.Norms.L2Operator InnerProductSpace Matrix

/-! ### 1. Schur Similarity (`I_n - h H^* K` vs `I_n - h K H^*`) -/

section SchurSimilarity

variable {n : ℕ}

/-- Algebraic conjugation identity `H*⁻¹ (I_n - h H* K) H* = I_n - h K H*` for invertible `H*`. -/
theorem inv_mul_sub_smul_mul {HStar : Matrix (Fin n) (Fin n) ℝ} (hH : IsUnit HStar)
    (K : Matrix (Fin n) (Fin n) ℝ) (h : ℝ) :
    HStar⁻¹ * (1 - h • (HStar * K)) * HStar = 1 - h • (K * HStar) := by
  have hinv : HStar⁻¹ * HStar = 1 :=
    Matrix.nonsing_inv_mul HStar ((Matrix.isUnit_iff_isUnit_det _).mp hH)
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hinv, Matrix.mul_smul, Matrix.smul_mul,
    ← Matrix.mul_assoc HStar⁻¹ HStar K, hinv, Matrix.one_mul]

/-- Similarity preserves Schur stability: `U⁻¹ A U` is Schur stable iff `A` is Schur stable. -/
theorem isSchurStable_conj_iff {U : Matrix (Fin n) (Fin n) ℝ} (hU : IsUnit U)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    (U⁻¹ * A * U).IsSchurStable ↔ A.IsSchurStable := by
  have hL : U⁻¹ * U = 1 := Matrix.nonsing_inv_mul U ((Matrix.isUnit_iff_isUnit_det _).mp hU)
  have hR : U * U⁻¹ = 1 := Matrix.mul_nonsing_inv U ((Matrix.isUnit_iff_isUnit_det _).mp hU)
  have hpow : ∀ k : ℕ, (U⁻¹ * A * U) ^ k = U⁻¹ * A ^ k * U := fun k ↦ by
    induction k with
    | zero => simpa using hL.symm
    | succ k ih =>
      rw [pow_succ, ih, pow_succ]
      calc (U⁻¹ * A ^ k * U) * (U⁻¹ * A * U)
          = U⁻¹ * A ^ k * (U * U⁻¹) * A * U := by simp only [Matrix.mul_assoc]
        _ = U⁻¹ * (A ^ k * A) * U := by rw [hR, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [Matrix.isSchurStable_iff, Matrix.isSchurStable_iff]
  constructor
  · intro hconj
    have hcont : Continuous (fun M : Matrix (Fin n) (Fin n) ℝ ↦ U * M * U⁻¹) :=
      (continuous_const.mul continuous_id).mul continuous_const
    have hlim := (hcont.tendsto 0).comp hconj
    simp only [Function.comp_def, Matrix.mul_zero, Matrix.zero_mul] at hlim
    refine hlim.congr fun k ↦ ?_
    rw [hpow k]
    calc U * (U⁻¹ * A ^ k * U) * U⁻¹
        = (U * U⁻¹) * A ^ k * (U * U⁻¹) := by simp only [Matrix.mul_assoc]
      _ = A ^ k := by rw [hR, Matrix.one_mul, Matrix.mul_one]
  · intro hA
    have hcont : Continuous (fun M : Matrix (Fin n) (Fin n) ℝ ↦ U⁻¹ * M * U) :=
      (continuous_const.mul continuous_id).mul continuous_const
    have hlim := (hcont.tendsto 0).comp hA
    simp only [Function.comp_def, Matrix.mul_zero, Matrix.zero_mul] at hlim
    exact hlim.congr fun k ↦ (hpow k).symm

/-- Schur stability equivalence between `I_n - h H* K` and `I_n - h K H*` for invertible `H*`. -/
theorem isSchurStable_sub_smul_mul_iff {HStar : Matrix (Fin n) (Fin n) ℝ} (hH : IsUnit HStar)
    (K : Matrix (Fin n) (Fin n) ℝ) (h : ℝ) :
    (1 - h • (HStar * K)).IsSchurStable ↔ (1 - h • (K * HStar)).IsSchurStable := by
  rw [← inv_mul_sub_smul_mul hH K h]
  exact (isSchurStable_conj_iff hH (1 - h • (HStar * K))).symm

/-- Schur stability equivalence when `H*` is positive definite. -/
theorem isSchurStable_sub_smul_mul_iff_of_posDef {HStar : Matrix (Fin n) (Fin n) ℝ}
    (hH : HStar.PosDef) (K : Matrix (Fin n) (Fin n) ℝ) (h : ℝ) :
    (1 - h • (HStar * K)).IsSchurStable ↔ (1 - h • (K * HStar)).IsSchurStable :=
  isSchurStable_sub_smul_mul_iff hH.isUnit K h

/-- Schur stability equivalence when `-H*` is positive definite. -/
theorem isSchurStable_sub_smul_mul_iff_of_neg_posDef {HStar : Matrix (Fin n) (Fin n) ℝ}
    (hH : (-HStar).PosDef) (K : Matrix (Fin n) (Fin n) ℝ) (h : ℝ) :
    (1 - h • (HStar * K)).IsSchurStable ↔ (1 - h • (K * HStar)).IsSchurStable :=
  isSchurStable_sub_smul_mul_iff (neg_neg HStar ▸ hH.isUnit.neg) K h

end SchurSimilarity

/-! ### 2. Repaired Lyapunov Assumption and Decay Factor -/

section RepairedLyapunov

/-- Repaired lower bound on the event-triggering parameter `α` from the Stein pair `(P, Q)`. -/
noncomputable def alphaLowerBound {n : ℕ} [NeZero n]
    (HStar K P Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.PosDef) (h : ℝ) : ℝ :=
  (h / hQ.isHermitian.minEigenvalue) * Real.sqrt (
    4 * ‖(1 - h • (HStar * K))ᵀ * P * (HStar * K)‖ ^ 2 +
      2 * hQ.isHermitian.minEigenvalue * ‖Kᵀ * HStarᵀ * P * (HStar * K)‖)

/-- Definitional unfolding of `alphaLowerBound`. -/
theorem alphaLowerBound_def {n : ℕ} [NeZero n]
    (HStar K P Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.PosDef) (h : ℝ) :
    alphaLowerBound HStar K P Q hQ h =
      (h / hQ.isHermitian.minEigenvalue) * Real.sqrt (
        4 * ‖(1 - h • (HStar * K))ᵀ * P * (HStar * K)‖ ^ 2 +
          2 * hQ.isHermitian.minEigenvalue * ‖Kᵀ * HStarᵀ * P * (HStar * K)‖) := rfl

/-- Nonnegativity of `alphaLowerBound` for `0 ≤ h`. -/
theorem alphaLowerBound_nonneg {n : ℕ} [NeZero n]
    (HStar K P Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.PosDef) {h : ℝ} (hh : 0 ≤ h) :
    0 ≤ alphaLowerBound HStar K P Q hQ h := by
  have hq : 0 < hQ.isHermitian.minEigenvalue := hQ.minEigenvalue_pos
  unfold alphaLowerBound
  positivity

/-- Existence of a positive definite Stein solution `P = steinSeries (1 - h H* K) Q` and a
strictly admissible threshold `α > alphaLowerBound` when `1 - h H* K` is Schur stable. -/
theorem exists_repairedLyapunov_pair {n : ℕ} [NeZero n]
    {HStar K Q : Matrix (Fin n) (Fin n) ℝ} {h : ℝ}
    (hSchur : (1 - h • (HStar * K)).IsSchurStable) (hQ : Q.PosDef) :
    let P := Matrix.steinSeries (1 - h • (HStar * K)) Q
    P.PosDef ∧ Matrix.steinLinearMap (1 - h • (HStar * K)) P = Q ∧
      ∃ α > 0, alphaLowerBound HStar K P Q hQ h < α := by
  let P := Matrix.steinSeries (1 - h • (HStar * K)) Q
  refine ⟨hSchur.posDef_steinSeries hQ, hSchur.steinLinearMap_steinSeries Q,
    max 0 (alphaLowerBound HStar K P Q hQ h) + 1, by positivity, ?_⟩
  exact lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)

/-- Loewner eigenvalue monotonicity from `steinLinearMap A P = Q`: `λ_min(Q) ≤ λ_max(P)`. -/
theorem minEigenvalue_Q_le_maxEigenvalue_P {n : ℕ} [NeZero n] {A P Q : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) (hQ : Q.PosDef) (hPQ : Matrix.steinLinearMap A P = Q) :
    hQ.isHermitian.minEigenvalue ≤ hP.isHermitian.maxEigenvalue := by
  have hsub : P - Q = Aᵀ * P * A := by
    rw [← hPQ, Matrix.steinLinearMap_apply]; abel
  have hpsd : (P - Q).PosSemidef := by
    rw [hsub]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hP.posSemidef.conjTranspose_mul_mul_same A
  have hquad : ∀ x : EuclideanSpace ℝ (Fin n),
      RCLike.re ⟪Matrix.toEuclideanLin Q x, x⟫_ℝ ≤
        RCLike.re ⟪Matrix.toEuclideanLin P x, x⟫_ℝ := fun x ↦ by
    have hnn : 0 ≤ WithLp.ofLp x ⬝ᵥ (P - Q) *ᵥ WithLp.ofLp x := by
      simpa using hpsd.dotProduct_mulVec_nonneg x.ofLp
    rw [Matrix.sub_mulVec, dotProduct_sub] at hnn
    have hre : ∀ M : Matrix (Fin n) (Fin n) ℝ,
        RCLike.re ⟪Matrix.toEuclideanLin M x, x⟫_ℝ =
          WithLp.ofLp x ⬝ᵥ M *ᵥ WithLp.ofLp x := fun M ↦ by
      rw [RCLike.re_to_real, real_inner_comm, ← Matrix.toEuclideanCLM_apply,
        Matrix.inner_toEuclideanCLM]
    rw [hre Q, hre P]
    linarith
  have hmono := LinearMap.IsSymmetric.eigenvalue_mono
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hQ.isHermitian)
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hP.isHermitian)
    finrank_euclideanSpace hquad ⟨0, Fintype.card_pos⟩
  have hmax : hQ.isHermitian.maxEigenvalue ≤ hP.isHermitian.maxEigenvalue := by
    simpa only [Matrix.IsHermitian.maxEigenvalue_def, Matrix.IsHermitian.eigenvalues₀] using hmono
  exact hQ.isHermitian.minEigenvalue_le_maxEigenvalue.trans hmax

/-- Strict positivity of `λ_min(Q) / λ_max(P)`. -/
theorem minEigenvalue_div_maxEigenvalue_pos {n : ℕ} [NeZero n] {P Q : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) (hQ : Q.PosDef) :
    0 < hQ.isHermitian.minEigenvalue / hP.isHermitian.maxEigenvalue :=
  div_pos hQ.minEigenvalue_pos
    (hP.minEigenvalue_pos.trans_le hP.isHermitian.minEigenvalue_le_maxEigenvalue)

/-- Upper bound `λ_min(Q) / λ_max(P) ≤ 1` for any positive definite Stein pair. -/
theorem minEigenvalue_div_maxEigenvalue_le_one {n : ℕ} [NeZero n]
    {A P Q : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) (hQ : Q.PosDef)
    (hPQ : Matrix.steinLinearMap A P = Q) :
    hQ.isHermitian.minEigenvalue / hP.isHermitian.maxEigenvalue ≤ 1 :=
  (div_le_one (hP.minEigenvalue_pos.trans_le hP.isHermitian.minEigenvalue_le_maxEigenvalue)).mpr
    (minEigenvalue_Q_le_maxEigenvalue_P hP hQ hPQ)

/-- Per-step Lyapunov contraction factor `1 - (λ_min(Q) / λ_max(P)) * ((1 - σ) / 2)`. -/
noncomputable def decayFactor {n : ℕ} [NeZero n] {P Q : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) (hQ : Q.PosDef) (σ : ℝ) : ℝ :=
  1 - (hQ.isHermitian.minEigenvalue / hP.isHermitian.maxEigenvalue) * ((1 - σ) / 2)

/-- Definitional unfolding of `decayFactor`. -/
theorem decayFactor_def {n : ℕ} [NeZero n] {P Q : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) (hQ : Q.PosDef) (σ : ℝ) :
    decayFactor hP hQ σ =
      1 - (hQ.isHermitian.minEigenvalue / hP.isHermitian.maxEigenvalue) * ((1 - σ) / 2) := rfl

/-- For `σ ∈ (0, 1)` and a positive definite Stein pair, `decayFactor ∈ (0, 1)`. -/
theorem decayFactor_mem_Ioo {n : ℕ} [NeZero n] {A P Q : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) (hQ : Q.PosDef) (hPQ : Matrix.steinLinearMap A P = Q)
    {σ : ℝ} (hσ : σ ∈ Set.Ioo (0 : ℝ) 1) :
    decayFactor hP hQ σ ∈ Set.Ioo (0 : ℝ) 1 := by
  have hpos := minEigenvalue_div_maxEigenvalue_pos hP hQ
  have hle := minEigenvalue_div_maxEigenvalue_le_one hP hQ hPQ
  have h1 : 0 < (1 - σ) / 2 := by linarith [hσ.2]
  have h2 : (1 - σ) / 2 < 1 / 2 := by linarith [hσ.1]
  have hmul_pos : 0 < (hQ.isHermitian.minEigenvalue / hP.isHermitian.maxEigenvalue) *
      ((1 - σ) / 2) := mul_pos hpos h1
  have hmul_lt : (hQ.isHermitian.minEigenvalue / hP.isHermitian.maxEigenvalue) *
      ((1 - σ) / 2) < 1 := by nlinarith
  exact ⟨by dsimp only [decayFactor]; linarith, by dsimp only [decayFactor]; linarith⟩

/-- Counterexample showing that using `1 - h • (K * H*)` in the Stein equation (when `H* K ≠ K H*`)
disagrees with the Lyapunov equation required by `V[Ĝ_av] = Ĝ_avᵀ P Ĝ_av`. -/
theorem source_lyapEq1_counterexample :
    let HStar : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]
    let K : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 2]
    let h : ℝ := 0.1
    let Q : Matrix (Fin 2) (Fin 2) ℝ := !![0.35, 0.22; 0.22, 0.60]
    let P : Matrix (Fin 2) (Fin 2) ℝ := 1
    HStar.PosDef ∧ Q.PosDef ∧ P.PosDef ∧
      Matrix.steinLinearMap (1 - h • (HStar * K)) P = Q ∧
      Matrix.steinLinearMap (1 - h • (K * HStar)) P ≠ Q := by
  dsimp only
  have hH : (!![(2 : ℝ), 1; 1, 2] : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.isHermitian_iff_isSymm.mpr (by ext i j; fin_cases i <;> fin_cases j <;> rfl))
      fun x hx ↦ ?_
    have hx' : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h0; push Not at h0
      exact hx (funext fun i ↦ by fin_cases i <;> [exact h0.1; exact h0.2])
    have hq : star x ⬝ᵥ !![(2 : ℝ), 1; 1, 2] *ᵥ x =
        (x 0 + x 1) ^ 2 + x 0 ^ 2 + x 1 ^ 2 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.isValue,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val']
      ring
    rw [hq]
    rcases hx' with h0 | h1
    · have : 0 < x 0 ^ 2 := sq_pos_of_ne_zero h0
      positivity
    · have : 0 < x 1 ^ 2 := sq_pos_of_ne_zero h1
      positivity
  have hQ : (!![(0.35 : ℝ), 0.22; 0.22, 0.60] : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.isHermitian_iff_isSymm.mpr (by ext i j; fin_cases i <;> fin_cases j <;> rfl))
      fun x hx ↦ ?_
    have hx' : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h0; push Not at h0
      exact hx (funext fun i ↦ by fin_cases i <;> [exact h0.1; exact h0.2])
    have hq : star x ⬝ᵥ !![(0.35 : ℝ), 0.22; 0.22, 0.60] *ᵥ x =
        0.35 * (x 0 + (22 / 35 : ℝ) * x 1) ^ 2 + (1616 / 3500 : ℝ) * x 1 ^ 2 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.isValue,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val']
      norm_num; ring
    rw [hq]
    rcases hx' with h0 | h1
    · by_cases h1' : x 1 = 0
      · have : 0 < x 0 ^ 2 := sq_pos_of_ne_zero h0
        simp only [h1', mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow]
        positivity
      · have : 0 < x 1 ^ 2 := sq_pos_of_ne_zero h1'
        positivity
    · have : 0 < x 1 ^ 2 := sq_pos_of_ne_zero h1
      positivity
  refine ⟨hH, hQ, Matrix.PosDef.one, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.steinLinearMap_apply, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  · intro heq
    have h00 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) heq
    simp [Matrix.steinLinearMap_apply, Matrix.mul_apply, Fin.sum_univ_two] at h00
    norm_num at h00

end RepairedLyapunov

/-! ### 3. Average Closed-Loop Exponential Stability -/

section AverageExponentialStability

/-- Quadratic Lyapunov value `V_P(v) = ⟪v, P v⟫` on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def avgLyapVal {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) P v⟫_ℝ

/-- Definitional unfolding of `avgLyapVal`. -/
theorem avgLyapVal_def {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) :
    avgLyapVal P = fun v ↦ ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) P v⟫_ℝ := rfl

/-- Evaluation formula for `avgLyapVal`. -/
@[simp, grind =]
theorem avgLyapVal_apply {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    avgLyapVal P v = ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) P v⟫_ℝ := rfl

/-- Dot-product expression `v ⬝ᵥ P *ᵥ v` for `avgLyapVal`. -/
theorem avgLyapVal_eq_dotProduct {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    avgLyapVal P v = WithLp.ofLp v ⬝ᵥ P *ᵥ WithLp.ofLp v :=
  Matrix.inner_toEuclideanCLM P v v

/-- Nonnegativity of `avgLyapVal P v` when `P` is positive semidefinite. -/
theorem avgLyapVal_nonneg {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosSemidef)
    (v : EuclideanSpace ℝ (Fin n)) : 0 ≤ avgLyapVal P v := by
  rw [avgLyapVal_eq_dotProduct]
  simpa using hP.dotProduct_mulVec_nonneg v.ofLp

/-- Lower Rayleigh bound for `avgLyapVal`. -/
theorem minEigenvalue_mul_norm_sq_le_avgLyapVal {n : ℕ} [NeZero n] {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.IsHermitian) (v : EuclideanSpace ℝ (Fin n)) :
    hP.minEigenvalue * ‖v‖ ^ 2 ≤ avgLyapVal P v := by
  simpa only [avgLyapVal_apply, Matrix.toEuclideanCLM_apply, RCLike.re_to_real] using
    hP.minEigenvalue_mul_norm_sq_le_re_inner v

/-- Upper Rayleigh bound for `avgLyapVal`. -/
theorem avgLyapVal_le_maxEigenvalue_mul_norm_sq {n : ℕ} [NeZero n] {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.IsHermitian) (v : EuclideanSpace ℝ (Fin n)) :
    avgLyapVal P v ≤ hP.maxEigenvalue * ‖v‖ ^ 2 := by
  simpa only [avgLyapVal_apply, Matrix.toEuclideanCLM_apply, RCLike.re_to_real] using
    hP.re_inner_le_maxEigenvalue_mul_norm_sq v

/-- Single-step Lyapunov increment identity along the average closed-loop gradient dynamics. -/
theorem avgLyapVal_step_eq {n : ℕ} {HStar K P Q : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.IsSymm) (h σ α : ℝ) (thetaTilde0 : EuclideanSpace ℝ (Fin n))
    (hPQ : Matrix.steinLinearMap (1 - h • (HStar * K)) P = Q) (k : ℕ) :
    let g := avgGradEst HStar K h σ α thetaTilde0
    let e := avgError HStar K h σ α thetaTilde0
    avgLyapVal P (g (k + 1)) - avgLyapVal P (g k) =
      -avgLyapVal Q (g k) - 2 * h * ⟪g k, Matrix.toEuclideanCLM (𝕜 := ℝ)
        ((1 - h • (HStar * K))ᵀ * P * (HStar * K)) (e k)⟫_ℝ +
        h ^ 2 * avgLyapVal (Kᵀ * HStarᵀ * P * (HStar * K)) (e k) := by
  dsimp only
  set g := avgGradEst HStar K h σ α thetaTilde0 k
  set e := avgError HStar K h σ α thetaTilde0 k
  set A : Matrix (Fin n) (Fin n) ℝ := 1 - h • (HStar * K)
  set B : Matrix (Fin n) (Fin n) ℝ := HStar * K
  have hstep : avgGradEst HStar K h σ α thetaTilde0 (k + 1) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) A g - h • Matrix.toEuclideanCLM (𝕜 := ℝ) B e :=
    avgGradEst_succ_eq_closedLoop HStar K h σ α thetaTilde0 k
  have hsym_cross : ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) B e,
      Matrix.toEuclideanCLM (𝕜 := ℝ) P (Matrix.toEuclideanCLM (𝕜 := ℝ) A g)⟫_ℝ =
      ⟪g, Matrix.toEuclideanCLM (𝕜 := ℝ) (Aᵀ * P * B) e⟫_ℝ := by
    calc ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) B e,
          Matrix.toEuclideanCLM (𝕜 := ℝ) P (Matrix.toEuclideanCLM (𝕜 := ℝ) A g)⟫_ℝ
        = ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) P (Matrix.toEuclideanCLM (𝕜 := ℝ) A g),
            Matrix.toEuclideanCLM (𝕜 := ℝ) B e⟫_ℝ := real_inner_comm _ _
      _ = ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (P * A) g,
            Matrix.toEuclideanCLM (𝕜 := ℝ) B e⟫_ℝ := by
          rw [← mul_apply_eq_comp, ← map_mul]
      _ = ⟪g, Matrix.toEuclideanCLM (𝕜 := ℝ) (Aᵀ * P)
            (Matrix.toEuclideanCLM (𝕜 := ℝ) B e)⟫_ℝ := by
          rw [← ContinuousLinearMap.adjoint_inner_right, Matrix.adjoint_toEuclideanCLM,
            Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, hP.eq]
      _ = ⟪g, Matrix.toEuclideanCLM (𝕜 := ℝ) (Aᵀ * P * B) e⟫_ℝ := by
          rw [← mul_apply_eq_comp, ← map_mul]
  have hcross1 : ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) A g,
      Matrix.toEuclideanCLM (𝕜 := ℝ) P (Matrix.toEuclideanCLM (𝕜 := ℝ) B e)⟫_ℝ =
      ⟪g, Matrix.toEuclideanCLM (𝕜 := ℝ) (Aᵀ * P * B) e⟫_ℝ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, Matrix.adjoint_toEuclideanCLM,
      Matrix.conjTranspose_eq_transpose_of_trivial, ← mul_apply_eq_comp, ← map_mul,
      ← mul_apply_eq_comp, ← map_mul, Matrix.mul_assoc]
  have hquadA : ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) A g,
      Matrix.toEuclideanCLM (𝕜 := ℝ) P (Matrix.toEuclideanCLM (𝕜 := ℝ) A g)⟫_ℝ -
      ⟪g, Matrix.toEuclideanCLM (𝕜 := ℝ) P g⟫_ℝ =
      -⟪g, Matrix.toEuclideanCLM (𝕜 := ℝ) Q g⟫_ℝ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, Matrix.adjoint_toEuclideanCLM,
      Matrix.conjTranspose_eq_transpose_of_trivial, ← mul_apply_eq_comp, ← map_mul,
      ← mul_apply_eq_comp, ← map_mul, ← inner_sub_right, ← sub_apply, ← map_sub]
    have hsub : Aᵀ * P * A - P = -Q := by
      rw [← hPQ, Matrix.steinLinearMap_apply]; abel
    rw [hsub, map_neg, neg_apply, inner_neg_right]
  have hquadB : ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) B e,
      Matrix.toEuclideanCLM (𝕜 := ℝ) P (Matrix.toEuclideanCLM (𝕜 := ℝ) B e)⟫_ℝ =
      avgLyapVal (Kᵀ * HStarᵀ * P * B) e := by
    rw [avgLyapVal_apply, ← ContinuousLinearMap.adjoint_inner_right, Matrix.adjoint_toEuclideanCLM,
      Matrix.conjTranspose_eq_transpose_of_trivial, ← mul_apply_eq_comp, ← map_mul,
      ← mul_apply_eq_comp, ← map_mul]
    have hB : Bᵀ = Kᵀ * HStarᵀ := Matrix.transpose_mul HStar K
    rw [hB, Matrix.mul_assoc]
  rw [avgLyapVal_apply, avgLyapVal_apply, avgLyapVal_apply Q g, hstep]
  simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_smul_left,
    inner_smul_right, starRingEnd_apply, star_trivial, hsym_cross, hcross1, hquadB]
  linear_combination hquadA

/-- One-step exponential decay inequality `V_P(Ĝ_av[k + 1]) ≤ decayFactor * V_P(Ĝ_av[k])` under
the repaired Lyapunov equation and triggering threshold. -/
theorem avgLyapVal_step_le {n : ℕ} [NeZero n] {HStar K P Q : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) (hQ : Q.PosDef) {h σ α : ℝ}
    (hh : 0 < h) (hσ : σ ∈ Set.Ioo (0 : ℝ) 1) (hα : 0 < α)
    (hPQ : Matrix.steinLinearMap (1 - h • (HStar * K)) P = Q)
    (hα_lb : alphaLowerBound HStar K P Q hQ h ≤ α)
    (thetaTilde0 : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    avgLyapVal P (avgGradEst HStar K h σ α thetaTilde0 (k + 1)) ≤
      decayFactor hP hQ σ * avgLyapVal P (avgGradEst HStar K h σ α thetaTilde0 k) := by
  set g := avgGradEst HStar K h σ α thetaTilde0 k
  set e := avgError HStar K h σ α thetaTilde0 k
  set M₁ : Matrix (Fin n) (Fin n) ℝ := (1 - h • (HStar * K))ᵀ * P * (HStar * K)
  set M₂ : Matrix (Fin n) (Fin n) ℝ := Kᵀ * HStarᵀ * P * (HStar * K)
  set lamQ := hQ.isHermitian.minEigenvalue
  set lamP := hP.isHermitian.maxEigenvalue
  have hlamQ : 0 < lamQ := hQ.minEigenvalue_pos
  have hlamP : 0 < lamP :=
    hP.minEigenvalue_pos.trans_le hP.isHermitian.minEigenvalue_le_maxEigenvalue
  have hstep := avgLyapVal_step_eq hP.isHermitian.isSymm h σ α thetaTilde0 hPQ k
  dsimp only at hstep
  change avgLyapVal P (avgGradEst HStar K h σ α thetaTilde0 (k + 1)) - avgLyapVal P g =
    -avgLyapVal Q g - 2 * h * ⟪g, Matrix.toEuclideanCLM (𝕜 := ℝ) M₁ e⟫_ℝ +
      h ^ 2 * avgLyapVal M₂ e at hstep
  have hQ_low : lamQ * ‖g‖ ^ 2 ≤ avgLyapVal Q g :=
    minEigenvalue_mul_norm_sq_le_avgLyapVal hQ.isHermitian g
  have hcross_bd :
      -⟪g, Matrix.toEuclideanCLM (𝕜 := ℝ) M₁ e⟫_ℝ ≤ ‖g‖ * ‖M₁‖ * ‖e‖ := by
    have hcs : |⟪g, Matrix.toEuclideanCLM (𝕜 := ℝ) M₁ e⟫_ℝ| ≤
        ‖g‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M₁ e‖ :=
      (Real.norm_eq_abs _).symm.trans_le (norm_inner_le_norm _ _)
    have hle : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M₁ e‖ ≤ ‖M₁‖ * ‖e‖ := by
      simpa only [Matrix.l2_opNorm_toEuclideanCLM] using
        (Matrix.toEuclideanCLM (𝕜 := ℝ) M₁).le_opNorm e
    calc -⟪g, Matrix.toEuclideanCLM (𝕜 := ℝ) M₁ e⟫_ℝ
        ≤ |⟪g, Matrix.toEuclideanCLM (𝕜 := ℝ) M₁ e⟫_ℝ| := neg_le_abs _
      _ ≤ ‖g‖ * (‖M₁‖ * ‖e‖) := hcs.trans (mul_le_mul_of_nonneg_left hle (norm_nonneg _))
      _ = ‖g‖ * ‖M₁‖ * ‖e‖ := by ring
  have hM₂_bd : avgLyapVal M₂ e ≤ ‖M₂‖ * ‖e‖ ^ 2 := by
    have hcs : ⟪e, Matrix.toEuclideanCLM (𝕜 := ℝ) M₂ e⟫_ℝ ≤
        ‖e‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M₂ e‖ :=
      (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le (norm_inner_le_norm _ _))
    have hle : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M₂ e‖ ≤ ‖M₂‖ * ‖e‖ := by
      simpa only [Matrix.l2_opNorm_toEuclideanCLM] using
        (Matrix.toEuclideanCLM (𝕜 := ℝ) M₂).le_opNorm e
    calc avgLyapVal M₂ e = ⟪e, Matrix.toEuclideanCLM (𝕜 := ℝ) M₂ e⟫_ℝ := rfl
      _ ≤ ‖e‖ * (‖M₂‖ * ‖e‖) := hcs.trans (mul_le_mul_of_nonneg_left hle (norm_nonneg _))
      _ = ‖M₂‖ * ‖e‖ ^ 2 := by ring
  have hpp : 2 * h * (‖g‖ * ‖M₁‖ * ‖e‖) ≤
      (lamQ / 2) * ‖g‖ ^ 2 + (2 * h ^ 2 * ‖M₁‖ ^ 2 / lamQ) * ‖e‖ ^ 2 := by
    have hsq : 0 ≤ (Real.sqrt (lamQ / 2) * ‖g‖ -
        Real.sqrt (2 / lamQ) * (h * ‖M₁‖ * ‖e‖)) ^ 2 := sq_nonneg _
    have hs1 : Real.sqrt (lamQ / 2) ^ 2 = lamQ / 2 := Real.sq_sqrt (by positivity)
    have hs2 : Real.sqrt (2 / lamQ) ^ 2 = 2 / lamQ := Real.sq_sqrt (by positivity)
    have hs3 : Real.sqrt (lamQ / 2) * Real.sqrt (2 / lamQ) = 1 := by
      rw [← Real.sqrt_mul (by positivity),
        show (lamQ / 2) * (2 / lamQ) = 1 by field_simp [hlamQ.ne'], Real.sqrt_one]
    have hexp : (Real.sqrt (lamQ / 2) * ‖g‖ - Real.sqrt (2 / lamQ) * (h * ‖M₁‖ * ‖e‖)) ^ 2 =
        (lamQ / 2) * ‖g‖ ^ 2 - 2 * h * (‖g‖ * ‖M₁‖ * ‖e‖) +
          (2 * h ^ 2 * ‖M₁‖ ^ 2 / lamQ) * ‖e‖ ^ 2 := by
      calc (Real.sqrt (lamQ / 2) * ‖g‖ - Real.sqrt (2 / lamQ) * (h * ‖M₁‖ * ‖e‖)) ^ 2
          = Real.sqrt (lamQ / 2) ^ 2 * ‖g‖ ^ 2 -
              2 * (Real.sqrt (lamQ / 2) * Real.sqrt (2 / lamQ)) * (h * ‖g‖ * ‖M₁‖ * ‖e‖) +
              Real.sqrt (2 / lamQ) ^ 2 * (h * ‖M₁‖ * ‖e‖) ^ 2 := by ring
        _ = (lamQ / 2) * ‖g‖ ^ 2 - 2 * h * (‖g‖ * ‖M₁‖ * ‖e‖) +
              (2 * h ^ 2 * ‖M₁‖ ^ 2 / lamQ) * ‖e‖ ^ 2 := by
            rw [hs1, hs2, hs3]; field_simp [hlamQ.ne']
    linarith
  have h_alpha_sq :
      (2 * h ^ 2 * ‖M₁‖ ^ 2 / lamQ + h ^ 2 * ‖M₂‖) ≤ (lamQ / 2) * α ^ 2 := by
    have ha_nn : 0 ≤ alphaLowerBound HStar K P Q hQ h :=
      alphaLowerBound_nonneg HStar K P Q hQ hh.le
    have ha_sq : alphaLowerBound HStar K P Q hQ h ^ 2 ≤ α ^ 2 :=
      pow_le_pow_left₀ ha_nn hα_lb 2
    have hrad : 0 ≤ 4 * ‖M₁‖ ^ 2 + 2 * lamQ * ‖M₂‖ := by positivity
    have ha_eq : alphaLowerBound HStar K P Q hQ h ^ 2 =
        (h ^ 2 / lamQ ^ 2) * (4 * ‖M₁‖ ^ 2 + 2 * lamQ * ‖M₂‖) := by
      rw [alphaLowerBound_def]
      change ((h / lamQ) * Real.sqrt (4 * ‖M₁‖ ^ 2 + 2 * lamQ * ‖M₂‖)) ^ 2 = _
      rw [mul_pow, div_pow, Real.sq_sqrt hrad]
    have hmul := mul_le_mul_of_nonneg_left (ha_eq ▸ ha_sq) (by positivity : 0 ≤ lamQ / 2)
    have hid : (lamQ / 2) * ((h ^ 2 / lamQ ^ 2) * (4 * ‖M₁‖ ^ 2 + 2 * lamQ * ‖M₂‖)) =
        2 * h ^ 2 * ‖M₁‖ ^ 2 / lamQ + h ^ 2 * ‖M₂‖ := by
      field_simp [hlamQ.ne']; ring
    linarith
  have herr_sq : α ^ 2 * ‖e‖ ^ 2 ≤ σ * ‖g‖ ^ 2 := by
    have herr := norm_avgError_le HStar K h σ α thetaTilde0 k
    have hsq := pow_le_pow_left₀ (mul_nonneg hα.le (norm_nonneg e)) herr 2
    rw [mul_pow, mul_pow, Real.sq_sqrt hσ.1.le] at hsq
    exact hsq
  have hdV_le_norm :
      avgLyapVal P (avgGradEst HStar K h σ α thetaTilde0 (k + 1)) - avgLyapVal P g ≤
        -((lamQ / 2) * (1 - σ)) * ‖g‖ ^ 2 := by
    have h1 : 2 * h * (-⟪g, Matrix.toEuclideanCLM (𝕜 := ℝ) M₁ e⟫_ℝ) ≤
        2 * h * (‖g‖ * ‖M₁‖ * ‖e‖) := mul_le_mul_of_nonneg_left hcross_bd (by positivity)
    have h2 : h ^ 2 * avgLyapVal M₂ e ≤ h ^ 2 * (‖M₂‖ * ‖e‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hM₂_bd (sq_nonneg h)
    have h3 : (2 * h ^ 2 * ‖M₁‖ ^ 2 / lamQ + h ^ 2 * ‖M₂‖) * ‖e‖ ^ 2 ≤
        ((lamQ / 2) * α ^ 2) * ‖e‖ ^ 2 :=
      mul_le_mul_of_nonneg_right h_alpha_sq (sq_nonneg ‖e‖)
    have h4 : (lamQ / 2) * (α ^ 2 * ‖e‖ ^ 2) ≤ (lamQ / 2) * (σ * ‖g‖ ^ 2) :=
      mul_le_mul_of_nonneg_left herr_sq (by positivity)
    linarith
  have hP_up : avgLyapVal P g ≤ lamP * ‖g‖ ^ 2 :=
    avgLyapVal_le_maxEigenvalue_mul_norm_sq hP.isHermitian g
  have hcoeff_nn : 0 ≤ (lamQ / lamP) * ((1 - σ) / 2) := by
    have : 0 ≤ 1 - σ := by linarith [hσ.2]
    positivity
  have hmul_P : (lamQ / lamP) * ((1 - σ) / 2) * avgLyapVal P g ≤
      ((lamQ / 2) * (1 - σ)) * ‖g‖ ^ 2 := by
    calc (lamQ / lamP) * ((1 - σ) / 2) * avgLyapVal P g
        ≤ (lamQ / lamP) * ((1 - σ) / 2) * (lamP * ‖g‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hP_up hcoeff_nn
      _ = ((lamQ / 2) * (1 - σ)) * ‖g‖ ^ 2 := by field_simp [hlamP.ne']
  rw [decayFactor_def]
  change avgLyapVal P (avgGradEst HStar K h σ α thetaTilde0 (k + 1)) ≤
    (1 - (lamQ / lamP) * ((1 - σ) / 2)) * avgLyapVal P g
  linarith

private lemma rpow_div_two_eq_sqrt_pow {d : ℝ} (hd : 0 ≤ d) (j : ℕ) :
    d ^ ((j : ℝ) / 2) = Real.sqrt (d ^ j) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast d j, ← Real.rpow_mul hd]
  congr 1; ring

/-- Inter-event exponential decay bound for `avgGradEst` for all `k_l ≤ k`. -/
theorem avgGradEst_interEvent_exp_decay {n : ℕ} [NeZero n]
    {HStar K P Q : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) (hQ : Q.PosDef) {h σ α : ℝ}
    (hh : 0 < h) (hσ : σ ∈ Set.Ioo (0 : ℝ) 1) (hα : 0 < α)
    (hPQ : Matrix.steinLinearMap (1 - h • (HStar * K)) P = Q)
    (hα_lb : alphaLowerBound HStar K P Q hQ h ≤ α)
    (thetaTilde0 : EuclideanSpace ℝ (Fin n)) {k_l k : ℕ} (hk : k_l ≤ k) :
    ‖avgGradEst HStar K h σ α thetaTilde0 k‖ ≤
      Real.sqrt (hP.isHermitian.maxEigenvalue / hP.isHermitian.minEigenvalue) *
        (decayFactor hP hQ σ) ^ (((k - k_l : ℕ) : ℝ) / 2) *
        ‖avgGradEst HStar K h σ α thetaTilde0 k_l‖ := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_sub_cancel_left]
  set ρ := decayFactor hP hQ σ
  have hρ_mem : ρ ∈ Set.Ioo (0 : ℝ) 1 := decayFactor_mem_Ioo hP hQ hPQ hσ
  have hρ_nn : 0 ≤ ρ := hρ_mem.1.le
  have hV_iter : ∀ m : ℕ,
      avgLyapVal P (avgGradEst HStar K h σ α thetaTilde0 (k_l + m)) ≤
        ρ ^ m * avgLyapVal P (avgGradEst HStar K h σ α thetaTilde0 k_l) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [← Nat.add_assoc]
      calc avgLyapVal P (avgGradEst HStar K h σ α thetaTilde0 (k_l + m + 1))
          ≤ ρ * avgLyapVal P (avgGradEst HStar K h σ α thetaTilde0 (k_l + m)) :=
            avgLyapVal_step_le hP hQ hh hσ hα hPQ hα_lb thetaTilde0 (k_l + m)
        _ ≤ ρ * (ρ ^ m * avgLyapVal P (avgGradEst HStar K h σ α thetaTilde0 k_l)) :=
            mul_le_mul_of_nonneg_left ih hρ_nn
        _ = ρ ^ (m + 1) * avgLyapVal P (avgGradEst HStar K h σ α thetaTilde0 k_l) := by
            rw [pow_succ']; ring
  have hminP : 0 < hP.isHermitian.minEigenvalue := hP.minEigenvalue_pos
  have hmaxP : 0 < hP.isHermitian.maxEigenvalue :=
    hP.minEigenvalue_pos.trans_le hP.isHermitian.minEigenvalue_le_maxEigenvalue
  have hlow := minEigenvalue_mul_norm_sq_le_avgLyapVal hP.isHermitian
    (avgGradEst HStar K h σ α thetaTilde0 (k_l + j))
  have hup := avgLyapVal_le_maxEigenvalue_mul_norm_sq hP.isHermitian
    (avgGradEst HStar K h σ α thetaTilde0 k_l)
  have hsq : ‖avgGradEst HStar K h σ α thetaTilde0 (k_l + j)‖ ^ 2 ≤
      (Real.sqrt (hP.isHermitian.maxEigenvalue / hP.isHermitian.minEigenvalue) *
        ρ ^ ((j : ℝ) / 2) * ‖avgGradEst HStar K h σ α thetaTilde0 k_l‖) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), rpow_div_two_eq_sqrt_pow hρ_nn j,
      Real.sq_sqrt (pow_nonneg hρ_nn j)]
    have hV : avgLyapVal P (avgGradEst HStar K h σ α thetaTilde0 (k_l + j)) ≤
        ρ ^ j * (hP.isHermitian.maxEigenvalue *
          ‖avgGradEst HStar K h σ α thetaTilde0 k_l‖ ^ 2) :=
      (hV_iter j).trans (mul_le_mul_of_nonneg_left hup (pow_nonneg hρ_nn j))
    have hdiv := div_le_div_of_nonneg_right (hlow.trans hV) hminP.le
    rw [mul_div_cancel_left₀ _ hminP.ne'] at hdiv
    exact hdiv.trans_eq (by ring)
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq

/-- Global exponential decay of `‖Ĝ_av[k]‖` from `k = 0`. -/
theorem avgGradEst_norm_exp_decay {n : ℕ} [NeZero n]
    {HStar K P Q : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) (hQ : Q.PosDef) {h σ α : ℝ}
    (hh : 0 < h) (hσ : σ ∈ Set.Ioo (0 : ℝ) 1) (hα : 0 < α)
    (hPQ : Matrix.steinLinearMap (1 - h • (HStar * K)) P = Q)
    (hα_lb : alphaLowerBound HStar K P Q hQ h ≤ α)
    (thetaTilde0 : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ‖avgGradEst HStar K h σ α thetaTilde0 k‖ ≤
      Real.sqrt (hP.isHermitian.maxEigenvalue / hP.isHermitian.minEigenvalue) *
        (decayFactor hP hQ σ) ^ ((k : ℝ) / 2) *
        ‖avgGradEst HStar K h σ α thetaTilde0 0‖ := by
  simpa using avgGradEst_interEvent_exp_decay hP hQ hh hσ hα hPQ hα_lb thetaTilde0
    (Nat.zero_le k)

/-- Global exponential decay of `‖θ̃_av[k]‖` when `H*` is invertible. -/
theorem avgThetaTilde_norm_exp_decay {n : ℕ} [NeZero n]
    {HStar K P Q : Matrix (Fin n) (Fin n) ℝ}
    (hH : IsUnit HStar) (hP : P.PosDef) (hQ : Q.PosDef) {h σ α : ℝ}
    (hh : 0 < h) (hσ : σ ∈ Set.Ioo (0 : ℝ) 1) (hα : 0 < α)
    (hPQ : Matrix.steinLinearMap (1 - h • (HStar * K)) P = Q)
    (hα_lb : alphaLowerBound HStar K P Q hQ h ≤ α)
    (thetaTilde0 : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ‖avgThetaTilde HStar K h σ α thetaTilde0 k‖ ≤
      Real.sqrt (hP.isHermitian.maxEigenvalue / hP.isHermitian.minEigenvalue) *
        ‖HStar‖ * ‖HStar⁻¹‖ * (decayFactor hP hQ σ) ^ ((k : ℝ) / 2) * ‖thetaTilde0‖ := by
  have hinv_mul : HStar⁻¹ * HStar = 1 :=
    Matrix.nonsing_inv_mul HStar ((Matrix.isUnit_iff_isUnit_det _).mp hH)
  have hθ_eq : avgThetaTilde HStar K h σ α thetaTilde0 k =
      Matrix.toEuclideanCLM (𝕜 := ℝ) HStar⁻¹ (avgGradEst HStar K h σ α thetaTilde0 k) := by
    rw [avgGradEst_eq_H_mul_avgThetaTilde, ← mul_apply_eq_comp, ← map_mul, hinv_mul,
      map_one, one_apply_eq_self]
  have hθ_bd : ‖avgThetaTilde HStar K h σ α thetaTilde0 k‖ ≤
      ‖HStar⁻¹‖ * ‖avgGradEst HStar K h σ α thetaTilde0 k‖ := by
    rw [hθ_eq, ← Matrix.l2_opNorm_toEuclideanCLM]
    exact (Matrix.toEuclideanCLM (𝕜 := ℝ) HStar⁻¹).le_opNorm _
  have hg0_bd : ‖avgGradEst HStar K h σ α thetaTilde0 0‖ ≤ ‖HStar‖ * ‖thetaTilde0‖ := by
    rw [avgGradEst_zero, ← Matrix.l2_opNorm_toEuclideanCLM]
    exact (Matrix.toEuclideanCLM (𝕜 := ℝ) HStar).le_opNorm thetaTilde0
  have hg_decay := avgGradEst_norm_exp_decay hP hQ hh hσ hα hPQ hα_lb thetaTilde0 k
  have hdecay_nn : 0 ≤ (decayFactor hP hQ σ) ^ ((k : ℝ) / 2) :=
    Real.rpow_nonneg (decayFactor_mem_Ioo hP hQ hPQ hσ).1.le _
  calc ‖avgThetaTilde HStar K h σ α thetaTilde0 k‖
      ≤ ‖HStar⁻¹‖ * ‖avgGradEst HStar K h σ α thetaTilde0 k‖ := hθ_bd
    _ ≤ ‖HStar⁻¹‖ * (Real.sqrt (hP.isHermitian.maxEigenvalue / hP.isHermitian.minEigenvalue) *
          (decayFactor hP hQ σ) ^ ((k : ℝ) / 2) * ‖avgGradEst HStar K h σ α thetaTilde0 0‖) :=
        mul_le_mul_of_nonneg_left hg_decay (norm_nonneg _)
    _ ≤ ‖HStar⁻¹‖ * (Real.sqrt (hP.isHermitian.maxEigenvalue / hP.isHermitian.minEigenvalue) *
          (decayFactor hP hQ σ) ^ ((k : ℝ) / 2) * (‖HStar‖ * ‖thetaTilde0‖)) := by
        gcongr
    _ = Real.sqrt (hP.isHermitian.maxEigenvalue / hP.isHermitian.minEigenvalue) *
          ‖HStar‖ * ‖HStar⁻¹‖ * (decayFactor hP hQ σ) ^ ((k : ℝ) / 2) * ‖thetaTilde0‖ := by ring

/-- Sign-adjusted Hessian `(-1)^β H*` equal to `H*` when `H*.PosDef` and `-H*` otherwise. -/
noncomputable def signedHessian {n : ℕ} (HStar : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ := by
  classical
  exact if HStar.PosDef then HStar else -HStar

/-- Definitional unfolding of `signedHessian`. -/
theorem signedHessian_def {n : ℕ} (HStar : Matrix (Fin n) (Fin n) ℝ) :
    signedHessian HStar =
      by classical exact if HStar.PosDef then HStar else -HStar := rfl

/-- When `H*` is definite (`H*.PosDef ∨ (-H*).PosDef`), `signedHessian H*` is positive definite. -/
theorem signedHessian_posDef {n : ℕ} {HStar : Matrix (Fin n) (Fin n) ℝ}
    (hH : HStar.PosDef ∨ (-HStar).PosDef) : (signedHessian HStar).PosDef := by
  classical
  unfold signedHessian
  split_ifs with hp
  · exact hp
  · exact hH.resolve_left hp

private lemma isSymm_of_posDef_or_neg {n : ℕ} {HStar : Matrix (Fin n) (Fin n) ℝ}
    (hH : HStar.PosDef ∨ (-HStar).PosDef) : HStar.IsSymm := by
  rcases hH with hp | hn
  · exact hp.isHermitian.isSymm
  · have := hn.isHermitian.isSymm
    simpa [Matrix.IsSymm] using congrArg Neg.neg this

private lemma isUnit_of_posDef_or_neg {n : ℕ} {HStar : Matrix (Fin n) (Fin n) ℝ}
    (hH : HStar.PosDef ∨ (-HStar).PosDef) : IsUnit HStar :=
  hH.elim (fun hp ↦ hp.isUnit) (fun hn ↦ neg_neg HStar ▸ hn.isUnit.neg)

/-- Absolute value of quadratic suboptimality equals
`(1 / 2) * avgLyapVal (signedHessian H*) (θ - θ*)`. -/
theorem abs_quadMap_sub_eq_signedHessian {n : ℕ} (QStar : ℝ)
    {HStar : Matrix (Fin n) (Fin n) ℝ} (hH : HStar.PosDef ∨ (-HStar).PosDef)
    (thetaStar theta : EuclideanSpace ℝ (Fin n)) :
    |quadMap QStar HStar thetaStar theta - QStar| =
      (1 / 2 : ℝ) * avgLyapVal (signedHessian HStar) (theta - thetaStar) := by
  classical
  have hHpos : (signedHessian HStar).PosDef := signedHessian_posDef hH
  have hnn : 0 ≤ avgLyapVal (signedHessian HStar) (theta - thetaStar) :=
    avgLyapVal_nonneg hHpos.posSemidef _
  have heq : |WithLp.ofLp (theta - thetaStar) ⬝ᵥ HStar *ᵥ WithLp.ofLp (theta - thetaStar)| =
      avgLyapVal (signedHessian HStar) (theta - thetaStar) := by
    rw [avgLyapVal_eq_dotProduct]
    unfold signedHessian
    split_ifs with hp
    · rw [abs_of_nonneg]
      simpa using hp.posSemidef.dotProduct_mulVec_nonneg (theta - thetaStar).ofLp
    · have hneg : WithLp.ofLp (theta - thetaStar) ⬝ᵥ (-HStar) *ᵥ
          WithLp.ofLp (theta - thetaStar) =
          -(WithLp.ofLp (theta - thetaStar) ⬝ᵥ HStar *ᵥ WithLp.ofLp (theta - thetaStar)) := by
        simp [Matrix.neg_mulVec, dotProduct_neg]
      have hneg_nn : 0 ≤ WithLp.ofLp (theta - thetaStar) ⬝ᵥ (-HStar) *ᵥ
          WithLp.ofLp (theta - thetaStar) := by
        rw [← avgLyapVal_eq_dotProduct]
        exact avgLyapVal_nonneg (hH.resolve_left hp).posSemidef (theta - thetaStar)
      rw [abs_of_nonpos (by linarith), ← hneg]
  rw [quadMap_apply, add_sub_cancel_left, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), heq]

/-- Exponential decay of the quadratic objective suboptimality `|Q(θ_av[k]) - Q*|` along the
average closed-loop trajectory when `H*` is definite. -/
theorem avgQuadMap_sub_exp_decay {n : ℕ} [NeZero n]
    (QStar : ℝ) {HStar K P Q : Matrix (Fin n) (Fin n) ℝ}
    (hH : HStar.PosDef ∨ (-HStar).PosDef) (hP : P.PosDef) (hQ : Q.PosDef) {h σ α : ℝ}
    (hh : 0 < h) (hσ : σ ∈ Set.Ioo (0 : ℝ) 1) (hα : 0 < α)
    (hPQ : Matrix.steinLinearMap (1 - h • (HStar * K)) P = Q)
    (hα_lb : alphaLowerBound HStar K P Q hQ h ≤ α)
    (thetaStar thetaTilde0 : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    |quadMap QStar HStar thetaStar (thetaStar + avgThetaTilde HStar K h σ α thetaTilde0 k) -
        QStar| ≤
      ((signedHessian_posDef hH).isHermitian.maxEigenvalue /
          (signedHessian_posDef hH).isHermitian.minEigenvalue) *
        (hP.isHermitian.maxEigenvalue / hP.isHermitian.minEigenvalue) *
        ‖HStar‖ ^ 2 * ‖HStar⁻¹‖ ^ 2 * (decayFactor hP hQ σ) ^ k *
        |quadMap QStar HStar thetaStar (thetaStar + thetaTilde0) - QStar| := by
  have hHpos : (signedHessian HStar).PosDef := signedHessian_posDef hH
  have hH_unit : IsUnit HStar := isUnit_of_posDef_or_neg hH
  have hminH : 0 < hHpos.isHermitian.minEigenvalue := hHpos.minEigenvalue_pos
  have hmaxH : 0 < hHpos.isHermitian.maxEigenvalue :=
    hHpos.minEigenvalue_pos.trans_le hHpos.isHermitian.minEigenvalue_le_maxEigenvalue
  have hminP : 0 < hP.isHermitian.minEigenvalue := hP.minEigenvalue_pos
  have hmaxP : 0 < hP.isHermitian.maxEigenvalue :=
    hP.minEigenvalue_pos.trans_le hP.isHermitian.minEigenvalue_le_maxEigenvalue
  have hdecay_mem : decayFactor hP hQ σ ∈ Set.Ioo (0 : ℝ) 1 :=
    decayFactor_mem_Ioo hP hQ hPQ hσ
  have hdecay_nn : 0 ≤ decayFactor hP hQ σ := hdecay_mem.1.le
  have hθ_decay := avgThetaTilde_norm_exp_decay hH_unit hP hQ hh hσ hα hPQ hα_lb thetaTilde0 k
  have hθ_sq : ‖avgThetaTilde HStar K h σ α thetaTilde0 k‖ ^ 2 ≤
      (hP.isHermitian.maxEigenvalue / hP.isHermitian.minEigenvalue) *
        ‖HStar‖ ^ 2 * ‖HStar⁻¹‖ ^ 2 * (decayFactor hP hQ σ) ^ k * ‖thetaTilde0‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hθ_decay 2
    rw [mul_pow, mul_pow, mul_pow, mul_pow,
      Real.sq_sqrt (by positivity), rpow_div_two_eq_sqrt_pow hdecay_nn k,
      Real.sq_sqrt (pow_nonneg hdecay_nn k)] at hsq
    exact hsq.trans_eq (by ring)
  have hlow0 : (1 / 2 : ℝ) * hHpos.isHermitian.minEigenvalue * ‖thetaTilde0‖ ^ 2 ≤
      |quadMap QStar HStar thetaStar (thetaStar + thetaTilde0) - QStar| := by
    rw [abs_quadMap_sub_eq_signedHessian QStar hH, add_sub_cancel_left]
    have := minEigenvalue_mul_norm_sq_le_avgLyapVal hHpos.isHermitian thetaTilde0
    linarith
  have hθ0_sq : ‖thetaTilde0‖ ^ 2 ≤ (2 / hHpos.isHermitian.minEigenvalue) *
      |quadMap QStar HStar thetaStar (thetaStar + thetaTilde0) - QStar| := by
    have hmul := mul_le_mul_of_nonneg_left hlow0
      (by positivity : 0 ≤ 2 / hHpos.isHermitian.minEigenvalue)
    have hid : (2 / hHpos.isHermitian.minEigenvalue) *
        (1 / 2 * hHpos.isHermitian.minEigenvalue * ‖thetaTilde0‖ ^ 2) = ‖thetaTilde0‖ ^ 2 := by
      field_simp [hminH.ne']
    linarith
  have hupk : |quadMap QStar HStar thetaStar
      (thetaStar + avgThetaTilde HStar K h σ α thetaTilde0 k) - QStar| ≤
      (1 / 2 : ℝ) * hHpos.isHermitian.maxEigenvalue *
        ‖avgThetaTilde HStar K h σ α thetaTilde0 k‖ ^ 2 := by
    rw [abs_quadMap_sub_eq_signedHessian QStar hH, add_sub_cancel_left]
    have := avgLyapVal_le_maxEigenvalue_mul_norm_sq hHpos.isHermitian
      (avgThetaTilde HStar K h σ α thetaTilde0 k)
    linarith
  calc |quadMap QStar HStar thetaStar
        (thetaStar + avgThetaTilde HStar K h σ α thetaTilde0 k) - QStar|
      ≤ (1 / 2 : ℝ) * hHpos.isHermitian.maxEigenvalue *
          ‖avgThetaTilde HStar K h σ α thetaTilde0 k‖ ^ 2 := hupk
    _ ≤ (1 / 2 : ℝ) * hHpos.isHermitian.maxEigenvalue *
          ((hP.isHermitian.maxEigenvalue / hP.isHermitian.minEigenvalue) *
            ‖HStar‖ ^ 2 * ‖HStar⁻¹‖ ^ 2 * (decayFactor hP hQ σ) ^ k * ‖thetaTilde0‖ ^ 2) := by
        gcongr
    _ ≤ (1 / 2 : ℝ) * hHpos.isHermitian.maxEigenvalue *
          ((hP.isHermitian.maxEigenvalue / hP.isHermitian.minEigenvalue) *
            ‖HStar‖ ^ 2 * ‖HStar⁻¹‖ ^ 2 * (decayFactor hP hQ σ) ^ k *
            ((2 / hHpos.isHermitian.minEigenvalue) *
              |quadMap QStar HStar thetaStar (thetaStar + thetaTilde0) - QStar|)) := by gcongr
    _ = (hHpos.isHermitian.maxEigenvalue / hHpos.isHermitian.minEigenvalue) *
          (hP.isHermitian.maxEigenvalue / hP.isHermitian.minEigenvalue) *
          ‖HStar‖ ^ 2 * ‖HStar⁻¹‖ ^ 2 * (decayFactor hP hQ σ) ^ k *
          |quadMap QStar HStar thetaStar (thetaStar + thetaTilde0) - QStar| := by
        field_simp [hminH.ne']

end AverageExponentialStability

/-! ### 4. Average Inter-Event Dwell Time (`k_{l+1} - k_l ≥ 2`) -/

section DwellTime

/-- Non-consecutive triggering for the average system under small step size: when
`(α + √σ) h ‖H* K‖ < √σ` and `Ĝ_av[k_l] ≠ 0`, no event fires at `k_l + 1`. -/
theorem avg_no_consecutive_trigger {n : ℕ} (HStar K : Matrix (Fin n) (Fin n) ℝ)
    {h σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α) (hh : 0 < h)
    (hsmall : (α + Real.sqrt σ) * h * ‖HStar * K‖ < Real.sqrt σ)
    (thetaTilde0 : EuclideanSpace ℝ (Fin n)) {k_l : ℕ}
    (hkl : avgHeldGrad HStar K h σ α thetaTilde0 k_l =
      avgGradEst HStar K h σ α thetaTilde0 k_l)
    (hne : avgGradEst HStar K h σ α thetaTilde0 k_l ≠ 0) :
    avgTriggered HStar K h σ α thetaTilde0 (k_l + 1) = false := by
  rw [avgTriggered_succ_false_iff, hkl, not_lt, sub_nonneg]
  set g := avgGradEst HStar K h σ α thetaTilde0 k_l
  have hg_succ : avgGradEst HStar K h σ α thetaTilde0 (k_l + 1) =
      g - h • Matrix.toEuclideanCLM (𝕜 := ℝ) (HStar * K) g := by
    rw [avgGradEst_succ, hkl]
  have hdiff : g - avgGradEst HStar K h σ α thetaTilde0 (k_l + 1) =
      h • Matrix.toEuclideanCLM (𝕜 := ℝ) (HStar * K) g := by
    rw [hg_succ, sub_sub_cancel]
  have hstep_bd : ‖h • Matrix.toEuclideanCLM (𝕜 := ℝ) (HStar * K) g‖ ≤
      h * ‖HStar * K‖ * ‖g‖ := by
    rw [norm_smul, Real.norm_of_nonneg hh.le, ← Matrix.l2_opNorm_toEuclideanCLM]
    calc h * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (HStar * K) g‖
        ≤ h * (‖Matrix.toEuclideanCLM (𝕜 := ℝ) (HStar * K)‖ * ‖g‖) :=
          mul_le_mul_of_nonneg_left ((Matrix.toEuclideanCLM (𝕜 := ℝ) (HStar * K)).le_opNorm g) hh.le
      _ = h * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (HStar * K)‖ * ‖g‖ := by ring
  have hg_low : (1 - h * ‖HStar * K‖) * ‖g‖ ≤
      ‖avgGradEst HStar K h σ α thetaTilde0 (k_l + 1)‖ := by
    have htri := norm_sub_norm_le g (h • Matrix.toEuclideanCLM (𝕜 := ℝ) (HStar * K) g)
    have hlow : ‖g‖ - ‖h • Matrix.toEuclideanCLM (𝕜 := ℝ) (HStar * K) g‖ ≤
        ‖avgGradEst HStar K h σ α thetaTilde0 (k_l + 1)‖ := by
      rw [hg_succ]; exact htri
    linarith
  have hsqrt_nn : 0 ≤ Real.sqrt σ := (Real.sqrt_pos.mpr hσ).le
  have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hne
  have hmargin : α * (h * ‖HStar * K‖ * ‖g‖) ≤ Real.sqrt σ * ((1 - h * ‖HStar * K‖) * ‖g‖) := by
    have hmul := mul_le_mul_of_nonneg_right hsmall.le hg_pos.le
    linarith
  rw [hdiff]
  calc α * ‖h • Matrix.toEuclideanCLM (𝕜 := ℝ) (HStar * K) g‖
      ≤ α * (h * ‖HStar * K‖ * ‖g‖) := mul_le_mul_of_nonneg_left hstep_bd hα.le
    _ ≤ Real.sqrt σ * ((1 - h * ‖HStar * K‖) * ‖g‖) := hmargin
    _ ≤ Real.sqrt σ * ‖avgGradEst HStar K h σ α thetaTilde0 (k_l + 1)‖ :=
        mul_le_mul_of_nonneg_left hg_low hsqrt_nn

/-- Average inter-event dwell-time lower bound `k_l + 2 ≤ k_{l + 1}` under small step size. -/
theorem avgNextTrigger?_ge_add_two {n : ℕ} (HStar K : Matrix (Fin n) (Fin n) ℝ)
    {h σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α) (hh : 0 < h)
    (hsmall : (α + Real.sqrt σ) * h * ‖HStar * K‖ < Real.sqrt σ)
    (thetaTilde0 : EuclideanSpace ℝ (Fin n)) {k_l kNext : ℕ}
    (hkl : avgHeldGrad HStar K h σ α thetaTilde0 k_l =
      avgGradEst HStar K h σ α thetaTilde0 k_l)
    (hne : avgGradEst HStar K h σ α thetaTilde0 k_l ≠ 0)
    (hs : avgNextTrigger? HStar K h σ α thetaTilde0 k_l = some kNext) :
    k_l + 2 ≤ kNext := by
  obtain ⟨hlt, htrig, _⟩ := avgNextTrigger?_some_spec HStar K h σ α thetaTilde0 hs
  have hfalse := avg_no_consecutive_trigger HStar K hσ hα hh hsmall thetaTilde0 hkl hne
  have hne_succ : kNext ≠ k_l + 1 := fun heq ↦ by
    rw [heq, hfalse] at htrig; exact Bool.noConfusion htrig
  omega

end DwellTime

end Papers.arxiv_2607_25223
