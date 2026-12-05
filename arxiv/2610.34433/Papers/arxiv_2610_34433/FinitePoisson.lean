module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunus Alp Biyikoglu, R. Srikant,
   "Non-Ergodic Markovian Mirror Descent with Unbounded Noise", arXiv:2610.34433,
   https://arxiv.org/abs/2610.34433. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_34433.Defs
public import PaperLib.Probability.MarkovChain.Unichain
public import PaperLib.Probability.MarkovChain.FundamentalMatrix
public import PaperLib.Probability.MarkovChain.FiniteMixing
public import TauCeti.Probability.Kernel.PMF
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Normed.Module.Seminorm.Norm

import Papers.arxiv_2610_34433.Convergence

/-!
# Finite-State Poisson Equations, Regularity Bounds, and Two-State Example

Formalizes Section 5.1, Appendix B (Lemma 5.1.1, Corollary 5.1.2, Theorem 5.1.3), the Section 5.3
aperiodic bound, and Example 5.3.1 of `arXiv:2610.34433`.
-/

public section

open MeasureTheory ProbabilityTheory Filter TauCeti.Probability
open scoped BigOperators Matrix Matrix.Norms.Operator InnerProductSpace ENNReal NNReal Topology

namespace Papers.arxiv_2610_34433

/-! ### Matrix infinity norm helpers and finite unichain Markov chain bridge -/

section MatrixNormHelpers
variable {S T : Type*} [Fintype S] [Fintype T]

private lemma sum_abs_le_matrix_norm (A : Matrix S T ℝ) (x : S) :
    ∑ x' : T, |A x x'| ≤ ‖A‖ := by
  rw [Matrix.linfty_opNorm_def]
  simpa [NNReal.coe_sum, coe_nnNorm', Real.norm_eq_abs] using NNReal.coe_le_coe.mpr
    (Finset.le_sup (f := fun y : S ↦ ∑ x' : T, ‖A y x'‖₊) (Finset.mem_univ x))

private lemma matrix_norm_le_iff {A : Matrix S T ℝ} {c : ℝ} (hc : 0 ≤ c) :
    ‖A‖ ≤ c ↔ ∀ x : S, ∑ x' : T, |A x x'| ≤ c := by
  refine ⟨fun h x ↦ (sum_abs_le_matrix_norm A x).trans h, fun h ↦ ?_⟩
  rw [Matrix.linfty_opNorm_def]
  change ((Finset.univ.sup fun x : S ↦ ∑ x' : T, ‖A x x'‖₊ : ℝ≥0) : ℝ) ≤
    ((⟨c, hc⟩ : ℝ≥0) : ℝ)
  refine NNReal.coe_le_coe.mpr (Finset.sup_le fun x _ ↦ (NNReal.coe_le_coe
    (r₁ := ∑ x' : T, ‖A x x'‖₊) (r₂ := ⟨c, hc⟩)).mp ?_)
  rw [NNReal.coe_sum]; change ∑ x' : T, (‖A x x'‖₊ : ℝ) ≤ c
  simpa [coe_nnNorm', Real.norm_eq_abs] using h x

private lemma matrix_norm_eq_sup' [Nonempty S] (A : Matrix S T ℝ) :
    ‖A‖ = Finset.univ.sup' Finset.univ_nonempty (fun x : S ↦ ∑ x' : T, |A x x'|) := by
  obtain ⟨x₀⟩ := ‹Nonempty S›
  exact le_antisymm ((matrix_norm_le_iff ((Finset.sum_nonneg fun _ _ ↦
    abs_nonneg (A x₀ _)).trans (Finset.le_sup' (fun y : S ↦ ∑ x' : T, |A y x'|)
      (Finset.mem_univ x₀)))).mpr fun x ↦ Finset.le_sup' (fun y : S ↦ ∑ x' : T, |A y x'|)
        (Finset.mem_univ x)) (Finset.sup'_le _ _ fun x _ ↦ sum_abs_le_matrix_norm A x)
end MatrixNormHelpers

section UnichainBridge
variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S]

/-- Unique stationary probability measure on `S` induced by `hP.stationary`. -/
noncomputable def unichainStationaryMeasure {P : Matrix S S ℝ} (hP : P.IsUnichain) : Measure S :=
  hP.isProbDist_stationary.toPMF.toMeasure

theorem unichainStationaryMeasure_def {P : Matrix S S ℝ} (hP : P.IsUnichain) :
    unichainStationaryMeasure hP = hP.isProbDist_stationary.toPMF.toMeasure := by rfl

instance instIsProbabilityMeasureUnichainStationaryMeasure {P : Matrix S S ℝ}
    (hP : P.IsUnichain) : IsProbabilityMeasure (unichainStationaryMeasure hP) := by
  rw [unichainStationaryMeasure_def]; infer_instance

variable [MeasurableSingletonClass S]

/-- Markov transition kernel on `S` induced by a finite unichain stochastic matrix `P`. -/
noncomputable def unichainKernel {P : Matrix S S ℝ} (hP : P.IsUnichain) : Kernel S S :=
  Matrix.rowStochastic.toKernel (IsStochasticMatrix.toRowStochastic hP.isStochasticMatrix)

theorem unichainKernel_def {P : Matrix S S ℝ} (hP : P.IsUnichain) : unichainKernel hP =
    Matrix.rowStochastic.toKernel (IsStochasticMatrix.toRowStochastic hP.isStochasticMatrix) := by
  rfl

instance instIsMarkovKernelUnichainKernel {P : Matrix S S ℝ} (hP : P.IsUnichain) :
    IsMarkovKernel (unichainKernel hP) := by rw [unichainKernel_def]; infer_instance

@[simp] theorem unichainKernel_apply_singleton {P : Matrix S S ℝ} (hP : P.IsUnichain) (x y : S) :
    unichainKernel hP x {y} = ENNReal.ofReal (P x y) := by
  rw [unichainKernel_def, Matrix.rowStochastic.toKernel_apply_singleton,
    ← ENNReal.ofReal_coe_nnreal, IsStochasticMatrix.coe_toRowStochastic_apply]

@[simp] theorem unichainKernel_real_singleton {P : Matrix S S ℝ} (hP : P.IsUnichain) (x y : S) :
    (unichainKernel hP x).real {y} = P x y := by
  rw [Measure.real_def, unichainKernel_apply_singleton,
    ENNReal.toReal_ofReal (hP.isStochasticMatrix.nonneg x y)]

theorem unichainKernel_pow_apply_singleton {P : Matrix S S ℝ} (hP : P.IsUnichain) (t : ℕ)
    (x y : S) : ((unichainKernel hP) ^ t) x {y} = ENNReal.ofReal ((P ^ t) x y) := by
  rw [unichainKernel_def, ← Matrix.rowStochastic.toKernel_pow,
    Matrix.rowStochastic.toKernel_apply_singleton, SubmonoidClass.coe_pow,
    ← ENNReal.ofReal_coe_nnreal, IsStochasticMatrix.coe_toRowStochastic_pow_apply]

theorem unichainKernel_integral {P : Matrix S S ℝ} (hP : P.IsUnichain) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (x : S) (φ : S → E) :
    ∫ y : S, φ y ∂(unichainKernel hP x) = ∑ y : S, P x y • φ y := by
  rw [MeasureTheory.integral_fintype Integrable.of_finite]
  exact Finset.sum_congr rfl fun y _ ↦ by rw [unichainKernel_real_singleton]

@[simp] theorem unichainStationaryMeasure_apply_singleton {P : Matrix S S ℝ} (hP : P.IsUnichain)
    (x : S) : unichainStationaryMeasure hP {x} = ENNReal.ofReal (hP.stationary x) := by
  rw [unichainStationaryMeasure_def, PMF.toMeasure_apply_singleton _ _
    (measurableSet_singleton x), IsProbDist.toPMF_apply]

@[simp] theorem unichainStationaryMeasure_real_singleton {P : Matrix S S ℝ} (hP : P.IsUnichain)
    (x : S) : (unichainStationaryMeasure hP).real {x} = hP.stationary x := by
  rw [Measure.real_def, unichainStationaryMeasure_apply_singleton,
    ENNReal.toReal_ofReal (hP.isProbDist_stationary.nonneg x)]

theorem unichainStationaryMeasure_integral {P : Matrix S S ℝ} (hP : P.IsUnichain) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (φ : S → E) :
    ∫ x : S, φ x ∂(unichainStationaryMeasure hP) = ∑ x : S, hP.stationary x • φ x := by
  rw [MeasureTheory.integral_fintype Integrable.of_finite]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [unichainStationaryMeasure_real_singleton]

/-- Assumption 3.1 (`IsUniqueStationary`) for `(unichainKernel hP, unichainStationaryMeasure hP)`.
-/
theorem isUniqueStationary_unichainKernel {P : Matrix S S ℝ} (hP : P.IsUnichain) :
    IsUniqueStationary (unichainKernel hP) (unichainStationaryMeasure hP) := by
  let hκ := (Matrix.isUnichain_iff_isUnichain_toKernel_of_isStochasticMatrix
    hP.isStochasticMatrix).mp hP
  have hprob : IsProbabilityMeasure hκ.stationary := hκ.isProbabilityMeasure_stationary
  have hmeas_eq : unichainStationaryMeasure hP = hκ.stationary := Measure.ext_iff_singleton.mpr
    fun j ↦ (ENNReal.toReal_eq_toReal_iff' (measure_ne_top (unichainStationaryMeasure hP) {j})
      (measure_ne_top hκ.stationary {j})).mp (by rw [← Measure.real_def, ← Measure.real_def,
        unichainStationaryMeasure_real_singleton, hP.stationary_eq_toKernel_stationary j])
  refine ⟨inferInstance, ?_, fun μ _ hinv ↦ ?_⟩
  · rw [unichainKernel_def, hmeas_eq]; exact hκ.invariant_stationary
  · rw [hmeas_eq]; rw [unichainKernel_def] at hinv; exact hκ.eq_stationary hinv

theorem eq_unichainStationaryMeasure_of_invariant {P : Matrix S S ℝ} (hP : P.IsUnichain)
    {μ : Measure S} [IsProbabilityMeasure μ] (hinv : (unichainKernel hP).Invariant μ) :
    μ = unichainStationaryMeasure hP := (isUniqueStationary_unichainKernel hP).unique ‹_› hinv
end UnichainBridge

/-! ### Section 5.1 & Appendix B: Lemma 5.1.1, Corollary 5.1.2, Theorem 5.1.3 -/

/-- Constant `C₂(x₀) = A₁̃ ^ 2` for Assumption 3.5. -/
noncomputable def finiteCrossBoundC₂ {S : Type*} [Fintype S] [Nonempty S] (A₁ : S → ℝ)
    (_ : S) : ℝ := Finset.univ.sup' Finset.univ_nonempty A₁ ^ 2
@[simp] theorem finiteCrossBoundC₂_apply {S : Type*} [Fintype S] [Nonempty S] (A₁ : S → ℝ)
    (x₀ : S) : finiteCrossBoundC₂ A₁ x₀ = Finset.univ.sup' Finset.univ_nonempty A₁ ^ 2 := by rfl

section Section5_1
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- **Lemma 5.1.1 (invertibility of `I - P + 1π`)**: direct nullspace proof (lines 765–767). -/
theorem isUnit_one_sub_add_stationaryMatrix_of_isIrreducible [Nonempty S]
    {P : Matrix S S ℝ} (hStoch : IsStochasticMatrix P) (hIrr : P.IsIrreducible) :
    IsUnit (1 - P + (hIrr.isUnichain hStoch).stationaryMatrix) := by
  let hP := hIrr.isUnichain hStoch
  rw [← Matrix.mulVec_injective_iff_isUnit]; intro c₁ c₂ hEq; rw [← sub_eq_zero]
  set c : S → ℝ := c₁ - c₂
  have h1s : hP.stationary ⬝ᵥ (1 : S → ℝ) = 1 := by
    simp [dotProduct, hP.isProbDist_stationary.sum_eq_one]
  have hstat_mv : hP.stationaryMatrix *ᵥ c = (hP.stationary ⬝ᵥ c) • (1 : S → ℝ) := by
    ext i; simp [Matrix.mulVec, dotProduct]
  have h1Pc : (1 - P) *ᵥ c = -(hP.stationaryMatrix *ᵥ c) := eq_neg_of_add_eq_zero_left
    (by rw [← Matrix.add_mulVec, Matrix.mulVec_sub, hEq, sub_self])
  have hπc : hP.stationary ⬝ᵥ c = 0 := by
    have hlhs : hP.stationary ⬝ᵥ ((1 - P) *ᵥ c) = 0 := by
      rw [Matrix.dotProduct_mulVec, show hP.stationary ᵥ* (1 - P) = 0 from by
        ext j; simp [Matrix.vecMul_sub, Matrix.vecMul_one,
          sub_eq_zero.mpr (congrFun hP.isStationaryMeasure_stationary j).symm], zero_dotProduct]
    have hrhs : hP.stationary ⬝ᵥ (-(hP.stationaryMatrix *ᵥ c)) = -(hP.stationary ⬝ᵥ c) := by
      rw [dotProduct_neg, hstat_mv, dotProduct_smul, smul_eq_mul, h1s, mul_one]
    linarith [hlhs.symm.trans ((congrArg (hP.stationary ⬝ᵥ ·) h1Pc).trans hrhs)]
  have hPc : P *ᵥ c = (1 : ℝ) • c := by
    rw [hstat_mv, hπc, zero_smul, neg_zero, Matrix.sub_mulVec, Matrix.one_mulVec,
      sub_eq_zero] at h1Pc; rw [one_smul, ← h1Pc]
  obtain ⟨α, hα⟩ := hIrr.exists_eq_smul_of_mulVec_eq_smul (fun _ ↦ zero_lt_one)
    (by ext i; simp [Matrix.mulVec, dotProduct, hStoch.row_sum i]) hPc
  rw [hα] at hπc ⊢
  rw [dotProduct_smul, smul_eq_mul, show hP.stationary ⬝ᵥ (fun _ : S ↦ (1 : ℝ)) = 1 from h1s,
    mul_one] at hπc; simp [hπc]

/-- **Lemma 5.1.1**: if `π U = 0`, then `(I - P) W = U ∧ π W = 0 ↔ W = Z U`. -/
theorem poissonMatrix_eq_iff_fundamentalMatrix_mul {P : Matrix S S ℝ} (hP : P.IsUnichain) {d : ℕ}
    {W U : Matrix S (Fin d) ℝ} (hU : ∀ j : Fin d, ∑ x : S, hP.stationary x * U x j = 0) :
    ((1 - P) * W = U ∧ ∀ j : Fin d, ∑ x : S, hP.stationary x * W x j = 0) ↔
      W = hP.fundamentalMatrix * U := by
  have hPi (M : Matrix S (Fin d) ℝ) : hP.stationaryMatrix * M = 0 ↔
      ∀ j : Fin d, ∑ x : S, hP.stationary x * M x j = 0 := by
    refine ⟨fun hM j ↦ ?_, fun hM ↦ ?_⟩
    · obtain ⟨i₀⟩ := hP.nonempty; simpa [Matrix.mul_apply,
        Matrix.IsUnichain.stationaryMatrix_apply] using congrFun (congrFun hM i₀) j
    · ext i j; rw [Matrix.mul_apply]; simpa [Matrix.IsUnichain.stationaryMatrix_apply] using hM j
  refine ⟨fun ⟨hW, hπW⟩ ↦ ?_, fun hW ↦ ?_⟩
  · rw [← Matrix.one_mul W, ← hP.fundamentalMatrix_mul_one_sub_add_stationaryMatrix,
      Matrix.mul_assoc, Matrix.add_mul, hW, (hPi W).mpr hπW, add_zero]
  · subst hW; have hPiU : hP.stationaryMatrix * U = 0 := (hPi U).mpr hU
    exact ⟨by rw [← Matrix.mul_assoc, hP.one_sub_mul_fundamentalMatrix, Matrix.sub_mul,
      Matrix.one_mul, hPiU, sub_zero],
      (hPi _).mp (by rw [← Matrix.mul_assoc, hP.stationaryMatrix_mul_fundamentalMatrix, hPiU])⟩

/-- **Corollary 5.1.2**: `(I - P) W = (I - 1π) H ∧ π W = 0 ↔ W = Y H`. -/
theorem poissonMatrix_eq_iff_deviationMatrix_mul {P : Matrix S S ℝ} (hP : P.IsUnichain) {d : ℕ}
    (W H : Matrix S (Fin d) ℝ) : ((1 - P) * W = (1 - hP.stationaryMatrix) * H ∧
      ∀ j : Fin d, ∑ x : S, hP.stationary x * W x j = 0) ↔ W = hP.deviationMatrix * H := by
  let U := (1 - hP.stationaryMatrix) * H
  have hPiU : hP.stationaryMatrix * U = 0 := by simp only [U, ← Matrix.mul_assoc, Matrix.mul_sub,
    Matrix.mul_one, hP.stationaryMatrix_mul_self, sub_self, Matrix.zero_mul]
  have hZY : hP.fundamentalMatrix * U = hP.deviationMatrix * H := by simp only [U,
    ← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one, hP.fundamentalMatrix_mul_stationaryMatrix,
    Matrix.IsUnichain.deviationMatrix_def]
  simpa [U, hZY] using poissonMatrix_eq_iff_fundamentalMatrix_mul hP (W := W) (U := U) fun j ↦ by
    obtain ⟨i₀⟩ := hP.nonempty; simpa [Matrix.mul_apply,
      Matrix.IsUnichain.stationaryMatrix_apply] using congrFun (congrFun hPiU i₀) j

/-- Poisson potential `V θ x = ∑ x', Y x x' • g θ x'` constructed from `hP.deviationMatrix`. -/
noncomputable def finitePoissonPotential {n : ℕ} {P : Matrix S S ℝ} (hP : P.IsUnichain)
    (g : EuclideanSpace ℝ (Fin n) → S → EuclideanSpace ℝ (Fin n))
    (θ : EuclideanSpace ℝ (Fin n)) (x : S) : EuclideanSpace ℝ (Fin n) :=
  ∑ x' : S, hP.deviationMatrix x x' • g θ x'
theorem finitePoissonPotential_def {n : ℕ} {P : Matrix S S ℝ} (hP : P.IsUnichain)
    (g : EuclideanSpace ℝ (Fin n) → S → EuclideanSpace ℝ (Fin n)) :
    finitePoissonPotential hP g = fun θ x ↦ ∑ x' : S, hP.deviationMatrix x x' • g θ x' := by rfl
@[simp] theorem finitePoissonPotential_apply {n : ℕ} {P : Matrix S S ℝ} (hP : P.IsUnichain)
    (g : EuclideanSpace ℝ (Fin n) → S → EuclideanSpace ℝ (Fin n))
    (θ : EuclideanSpace ℝ (Fin n)) (x : S) :
    finitePoissonPotential hP g θ x = ∑ x' : S, hP.deviationMatrix x x' • g θ x' := by rfl

/-- State-dependent bound `B x = ∑ x', |Y x x'| * A x'` constructed from `hP.deviationMatrix`. -/
noncomputable def finitePoissonBound {P : Matrix S S ℝ} (hP : P.IsUnichain) (A : S → ℝ) (x : S) :
    ℝ := ∑ x' : S, |hP.deviationMatrix x x'| * A x'
theorem finitePoissonBound_def {P : Matrix S S ℝ} (hP : P.IsUnichain) (A : S → ℝ) :
    finitePoissonBound hP A = fun x ↦ ∑ x' : S, |hP.deviationMatrix x x'| * A x' := by rfl
@[simp] theorem finitePoissonBound_apply {P : Matrix S S ℝ} (hP : P.IsUnichain) (A : S → ℝ)
    (x : S) : finitePoissonBound hP A x = ∑ x' : S, |hP.deviationMatrix x x'| * A x' := by rfl

theorem finitePoissonBound_nonneg {P : Matrix S S ℝ} (hP : P.IsUnichain)
    {A : S → ℝ} (hA : ∀ x : S, 0 ≤ A x) (x : S) : 0 ≤ finitePoissonBound hP A x :=
  Finset.sum_nonneg fun x' _ ↦ mul_nonneg (abs_nonneg _) (hA x')

theorem finitePoissonBound_le [Nonempty S] {P : Matrix S S ℝ} (hP : P.IsUnichain)
    {A : S → ℝ} (hA : ∀ x : S, 0 ≤ A x) (x : S) : finitePoissonBound hP A x ≤
    Finset.univ.sup' Finset.univ_nonempty A * ‖hP.deviationMatrix‖ := by
  obtain ⟨x₀⟩ := ‹Nonempty S›
  have h1 : finitePoissonBound hP A x ≤ Finset.univ.sup' Finset.univ_nonempty A *
      ∑ x' : S, |hP.deviationMatrix x x'| := by
    rw [finitePoissonBound_apply, mul_comm, Finset.sum_mul]
    exact Finset.sum_le_sum fun x' _ ↦ mul_le_mul_of_nonneg_left
      (Finset.le_sup' A (Finset.mem_univ x')) (abs_nonneg _)
  exact h1.trans (mul_le_mul_of_nonneg_left (sum_abs_le_matrix_norm hP.deviationMatrix x)
    ((hA x₀).trans (Finset.le_sup' A (Finset.mem_univ x₀))))

/-- Constant `C₁(x₀) = A₁̃ * ‖Y‖_∞` for Assumption 3.5. -/
noncomputable def finiteCrossBoundC₁ [Nonempty S] {P : Matrix S S ℝ} (hP : P.IsUnichain)
    (A₁ : S → ℝ) (_ : S) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty A₁ * ‖hP.deviationMatrix‖
/-- Constant `C₃(x₀) = A₁̃ ^ 2 * ‖Y‖_∞` for Assumption 3.5. -/
noncomputable def finiteCrossBoundC₃ [Nonempty S] {P : Matrix S S ℝ} (hP : P.IsUnichain)
    (A₁ : S → ℝ) (_ : S) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty A₁ ^ 2 * ‖hP.deviationMatrix‖
/-- Constant `C₄(x₀) = A₁̃ * A₂̃ * ‖Y‖_∞` for Assumption 3.5. -/
noncomputable def finiteCrossBoundC₄ [Nonempty S] {P : Matrix S S ℝ} (hP : P.IsUnichain)
    (A₁ A₂ : S → ℝ) (_ : S) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty A₁ * Finset.univ.sup' Finset.univ_nonempty A₂ *
    ‖hP.deviationMatrix‖
@[simp] theorem finiteCrossBoundC₁_apply [Nonempty S] {P : Matrix S S ℝ} (hP : P.IsUnichain)
    (A₁ : S → ℝ) (x₀ : S) : finiteCrossBoundC₁ hP A₁ x₀ =
      Finset.univ.sup' Finset.univ_nonempty A₁ * ‖hP.deviationMatrix‖ := by rfl
@[simp] theorem finiteCrossBoundC₃_apply [Nonempty S] {P : Matrix S S ℝ} (hP : P.IsUnichain)
    (A₁ : S → ℝ) (x₀ : S) : finiteCrossBoundC₃ hP A₁ x₀ =
      Finset.univ.sup' Finset.univ_nonempty A₁ ^ 2 * ‖hP.deviationMatrix‖ := by rfl
@[simp] theorem finiteCrossBoundC₄_apply [Nonempty S] {P : Matrix S S ℝ} (hP : P.IsUnichain)
    (A₁ A₂ : S → ℝ) (x₀ : S) : finiteCrossBoundC₄ hP A₁ A₂ x₀ =
      Finset.univ.sup' Finset.univ_nonempty A₁ * Finset.univ.sup' Finset.univ_nonempty A₂ *
        ‖hP.deviationMatrix‖ := by rfl

private lemma subadditive_sum_le {E ι : Type*} [AddCommMonoid E] (φ : E → ℝ) (h0 : φ 0 = 0)
    (hadd : ∀ a b, φ (a + b) ≤ φ a + φ b) (s : Finset ι) (v : ι → E) :
    φ (∑ i ∈ s, v i) ≤ ∑ i ∈ s, φ (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h0]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]; exact (hadd _ _).trans (add_le_add le_rfl ih)

private lemma integrable_and_integral_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (φ : Ω → ℝ) (C : ℝ) (hm : Measurable φ) (hnn : ∀ ω, 0 ≤ φ ω)
    (hle : ∀ ω, φ ω ≤ C) : Integrable φ μ ∧ ∫ ω, φ ω ∂μ ≤ C :=
  have hint : Integrable φ μ := Integrable.of_bound hm.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hnn ω)]; exact hle ω)
  ⟨hint, (integral_mono_ae hint (integrable_const C) (Filter.Eventually.of_forall hle)).trans_eq
    (by simp)⟩

/-- **Theorem 5.1.3 (Assumption 3.4)**: `V θ x = ∑ x', Y x x' • g θ x'` satisfies
`IsPoissonRegular` with bounds `B₁, B₂`. -/
theorem isPoissonRegular_finiteUnichain {n : ℕ} [MeasurableSpace S] [MeasurableSingletonClass S]
    {P : Matrix S S ℝ} (hP : P.IsUnichain) {Θ θTilde : Set (EuclideanSpace ℝ (Fin n))}
    {p : Seminorm ℝ (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → S → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → S → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {μ R RStar M : ℝ}
    {θ₀ θStar : EuclideanSpace ℝ (Fin n)} {A₁ A₂ : S → ℝ}
    (hr : IsMirrorDescentRegular Θ θTilde p f g h (unichainStationaryMeasure hP) μ R RStar M θ₀
      θStar) (hs : IsSubgradDecomposableBounded θTilde p g A₁ A₂) :
    IsPoissonRegular (unichainKernel hP) (unichainStationaryMeasure hP) θTilde p g
      (finitePoissonPotential hP g) (finitePoissonBound hP A₁) (finitePoissonBound hP A₂) := by
  refine ⟨?_, fun _ _ _ ↦ Integrable.of_finite, ?_, finitePoissonBound_nonneg hP hs.nonneg_A₁,
      finitePoissonBound_nonneg hP hs.nonneg_A₂, ?_, ?_⟩
  · change Measurable fun q : EuclideanSpace ℝ (Fin n) × S ↦
      ∑ x' : S, hP.deviationMatrix q.2 x' • g q.1 x'
    exact Finset.measurable_sum Finset.univ fun x' _ ↦
      ((measurable_of_finite fun x : S ↦ hP.deviationMatrix x x').comp measurable_snd).smul
        (hr.measurable_g.comp (measurable_fst.prodMk measurable_const))
  · intro θ _ x; rw [stationarySubgrad_apply, unichainStationaryMeasure_integral hP,
      unichainKernel_integral hP x]
    let 𝒢 : Matrix S (Fin n) ℝ := Matrix.of fun i j ↦ (g θ i).ofLp j
    let 𝒱 : Matrix S (Fin n) ℝ := Matrix.of fun i j ↦ (finitePoissonPotential hP g θ i).ofLp j
    have hmat := ((poissonMatrix_eq_iff_deviationMatrix_mul hP 𝒱 𝒢).mpr (by
      ext i j; simp [𝒱, 𝒢, Matrix.mul_apply, Finset.sum_apply, smul_eq_mul])).1
    ext j; have hj := congrFun (congrFun hmat x) j
    simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply,
      Matrix.IsUnichain.stationaryMatrix_apply, sub_mul, Finset.sum_sub_distrib, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, 𝒱, 𝒢,
      Matrix.of_apply] at hj
    simpa [PiLp.sub_apply, Finset.sum_apply, smul_eq_mul] using hj.symm
  · intro θ hθ x; exact (subadditive_sum_le (dualNorm p) (dualNorm_zero p)
      (dualNorm_add_le hr.norm_p) _ _).trans ((Finset.sum_congr rfl fun x' _ ↦
      dualNorm_smul hr.norm_p _ _).trans_le (Finset.sum_le_sum fun x' _ ↦
      mul_le_mul_of_nonneg_left (hs.dualNorm_le hθ x') (abs_nonneg _)))
  · intro θ hθ θ' hθ' x; obtain ⟨r, hr_lip⟩ := hs.exists_decomp
    have hdiff : finitePoissonPotential hP g θ' x - finitePoissonPotential hP g θ x =
        ∑ x' : S, hP.deviationMatrix x x' • ((g θ' x' - r θ') - (g θ x' - r θ)) := by
      have h0 : ∑ x' : S, hP.deviationMatrix x x' • (r θ' - r θ) = 0 := by
        rw [← Finset.sum_smul, hP.sum_deviationMatrix_row x, zero_smul]
      simp only [finitePoissonPotential_apply, ← Finset.sum_sub_distrib, ← smul_sub]
      rw [← sub_zero (∑ x' : S, _), ← h0, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x' _ ↦ by rw [← smul_sub]; congr 1; abel
    rw [hdiff]; exact (subadditive_sum_le p (map_zero p) (map_add_le_add p) _ _).trans
      ((Finset.sum_congr rfl fun x' _ ↦ by rw [map_smul_eq_mul, Real.norm_eq_abs]).trans_le
        ((Finset.sum_le_sum fun x' _ ↦ mul_le_mul_of_nonneg_left (hr_lip hθ hθ' x')
          (abs_nonneg _)).trans_eq (by simp_rw [← mul_assoc, ← Finset.sum_mul]; rfl)))

/-- **Theorem 5.1.3 (Assumption 3.5)**: uniform bounds `C₁, C₂, C₃, C₄` imply
`HasCrossMomentBounds` along the finite unichain Markov chain. -/
theorem hasCrossMomentBounds_finiteUnichain [Nonempty S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {P : Matrix S S ℝ} (hP : P.IsUnichain)
    {A₁ A₂ : S → ℝ} (hA₁ : ∀ x : S, 0 ≤ A₁ x) (hA₂ : ∀ x : S, 0 ≤ A₂ x) :
    HasCrossMomentBounds (unichainKernel hP) A₁ (finitePoissonBound hP A₁)
      (finitePoissonBound hP A₂) (finiteCrossBoundC₁ hP A₁) (finiteCrossBoundC₂ A₁)
      (finiteCrossBoundC₃ hP A₁) (finiteCrossBoundC₄ hP A₁ A₂) := by
  rw [hasCrossMomentBounds_iff]; intro x₀; obtain ⟨x_any⟩ := ‹Nonempty S›
  let A₁T := Finset.univ.sup' Finset.univ_nonempty A₁
  let A₂T := Finset.univ.sup' Finset.univ_nonempty A₂
  let μ := markovChainLaw (Measure.dirac x₀) (unichainKernel hP)
  have hA₁T : 0 ≤ A₁T := (hA₁ x_any).trans (Finset.le_sup' A₁ (Finset.mem_univ x_any))
  have hA₂T : 0 ≤ A₂T := (hA₂ x_any).trans (Finset.le_sup' A₂ (Finset.mem_univ x_any))
  have hm (f : S → ℝ) (k : ℕ) : Measurable (fun ω : ℕ → S ↦ f (ω k)) :=
    (measurable_of_finite f).comp (measurable_pi_apply k)
  have h₁ (t : ℕ) := integrable_and_integral_le (μ := μ) _ (finiteCrossBoundC₁ hP A₁ x₀)
    (hm (finitePoissonBound hP A₁) t) (fun ω ↦ finitePoissonBound_nonneg hP hA₁ (ω t))
    (fun ω ↦ finitePoissonBound_le hP hA₁ (ω t))
  have h₂ (t : ℕ) := integrable_and_integral_le (μ := μ) (fun ω : ℕ → S ↦ A₁ (ω t) ^ 2)
    (finiteCrossBoundC₂ A₁ x₀) ((hm A₁ t).pow_const 2) (fun _ ↦ sq_nonneg _)
    (fun ω ↦ pow_le_pow_left₀ (hA₁ (ω t)) (Finset.le_sup' A₁ (Finset.mem_univ (ω t))) 2)
  have hcross (A : S → ℝ) (hA : ∀ x, 0 ≤ A x) (t : ℕ) := integrable_and_integral_le (μ := μ) _
    (A₁T * Finset.univ.sup' Finset.univ_nonempty A * ‖hP.deviationMatrix‖)
    ((hm A₁ t).mul (hm (finitePoissonBound hP A) (t + 1)))
    (fun ω ↦ mul_nonneg (hA₁ (ω t)) (finitePoissonBound_nonneg hP hA (ω (t + 1))))
    (fun ω ↦ (mul_le_mul (Finset.le_sup' A₁ (Finset.mem_univ (ω t)))
      (finitePoissonBound_le hP hA (ω (t + 1)))
      (finitePoissonBound_nonneg hP hA (ω (t + 1))) hA₁T).trans_eq (by ring))
  exact ⟨mul_nonneg hA₁T (norm_nonneg _), sq_nonneg _,
    mul_nonneg (sq_nonneg _) (norm_nonneg _),
    mul_nonneg (mul_nonneg hA₁T hA₂T) (norm_nonneg _), fun t ↦ (h₁ t).1,
    fun t ↦ (h₂ t).1, fun t ↦ (hcross A₁ hA₁ t).1, fun t ↦ (hcross A₂ hA₂ t).1,
    fun t ↦ (h₁ t).2, fun t ↦ (h₂ t).2,
    fun t ↦ (hcross A₁ hA₁ t).2.trans_eq (by rw [finiteCrossBoundC₃_apply, sq]),
    fun t ↦ (hcross A₂ hA₂ t).2.trans_eq rfl⟩

/-- Combined **Theorem 5.1.3** for finite irreducible Markov chains. -/
theorem finiteIrreducible_assumptions_3_4_3_5 {n : ℕ} [Nonempty S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {P : Matrix S S ℝ} (hStoch : IsStochasticMatrix P)
    (hIrr : P.IsIrreducible) {Θ θTilde : Set (EuclideanSpace ℝ (Fin n))}
    {p : Seminorm ℝ (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → S → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → S → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {μ R RStar M : ℝ}
    {θ₀ θStar : EuclideanSpace ℝ (Fin n)} {A₁ A₂ : S → ℝ}
    (hr : IsMirrorDescentRegular Θ θTilde p f g h
      (unichainStationaryMeasure (hIrr.isUnichain hStoch)) μ R RStar M θ₀ θStar)
    (hs : IsSubgradDecomposableBounded θTilde p g A₁ A₂) :
    let hP := hIrr.isUnichain hStoch
    IsPoissonRegular (unichainKernel hP) (unichainStationaryMeasure hP) θTilde p g
      (finitePoissonPotential hP g) (finitePoissonBound hP A₁) (finitePoissonBound hP A₂) ∧
    HasCrossMomentBounds (unichainKernel hP) A₁ (finitePoissonBound hP A₁)
      (finitePoissonBound hP A₂) (finiteCrossBoundC₁ hP A₁) (finiteCrossBoundC₂ A₁)
      (finiteCrossBoundC₃ hP A₁) (finiteCrossBoundC₄ hP A₁ A₂) :=
  ⟨isPoissonRegular_finiteUnichain (hIrr.isUnichain hStoch) hr hs,
    hasCrossMomentBounds_finiteUnichain (hIrr.isUnichain hStoch) hs.nonneg_A₁ hs.nonneg_A₂⟩
end Section5_1

/-! ### Section 5.3: Aperiodic Geometric-Ergodicity Bound on `‖Y‖_∞` -/

section Section5_3_Aperiodic
variable {S : Type*} [Fintype S] [DecidableEq S]

private lemma geometricErgodicity_bounds {P : Matrix S S ℝ} (hP : P.IsUnichain) {C ρ : ℝ}
    (hC : 0 < C) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hGeo : ∀ (t : ℕ) (x₀ : S), ∑ x : S, |(P ^ t) x₀ x - hP.stationary x| ≤ C * ρ ^ t)
    (hlim : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (P ^ k - hP.stationaryMatrix))
      atTop (𝓝 hP.deviationMatrix)) :
    (∀ x y : S, hP.deviationMatrix x y = ∑' k : ℕ, ((P ^ k) x y - hP.stationary y)) ∧
      Summable (fun k : ℕ ↦ ‖P ^ k - hP.stationaryMatrix‖) ∧
      ‖hP.deviationMatrix‖ ≤ ∑' k : ℕ, ‖P ^ k - hP.stationaryMatrix‖ ∧
      ‖hP.deviationMatrix‖ ≤ C / (1 - ρ) := by
  have hGeom := (summable_geometric_of_lt_one hρ0 hρ1).mul_left C
  have hEntry (k : ℕ) (x y : S) : |(P ^ k) x y - hP.stationary y| ≤ C * ρ ^ k :=
    (Finset.single_le_sum (fun z _ ↦ abs_nonneg _) (Finset.mem_univ y)).trans (hGeo k x)
  have hAbs (x y : S) :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun k ↦ hEntry k x y) hGeom
  have hNrm (k : ℕ) : ‖P ^ k - hP.stationaryMatrix‖ ≤ C * ρ ^ k :=
    (matrix_norm_le_iff (mul_nonneg hC.le (pow_nonneg hρ0 k))).mpr fun x ↦ by
      simpa [Matrix.sub_apply, Matrix.IsUnichain.stationaryMatrix_apply] using hGeo k x
  have hSummN := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hNrm hGeom
  have hY (x y : S) : hP.deviationMatrix x y = ∑' k : ℕ, ((P ^ k) x y - hP.stationary y) :=
    ((Summable.hasSum_iff_tendsto_nat (Summable.of_norm_bounded hGeom fun k ↦ by
      simpa [Real.norm_eq_abs] using hEntry k x y)).mpr (by
      simpa [Matrix.sum_apply, Matrix.sub_apply, Matrix.IsUnichain.stationaryMatrix_apply] using
        tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hlim x) y)).tsum_eq.symm
  have hle : ‖hP.deviationMatrix‖ ≤ ∑' k : ℕ, ‖P ^ k - hP.stationaryMatrix‖ := by
    rw [matrix_norm_le_iff (tsum_nonneg fun _ ↦ norm_nonneg _)]; intro x
    calc ∑ y : S, |hP.deviationMatrix x y|
        = ∑ y : S, |∑' k : ℕ, ((P ^ k) x y - hP.stationary y)| := by simp_rw [hY]
      _ ≤ ∑ y : S, ∑' k : ℕ, |(P ^ k) x y - hP.stationary y| := Finset.sum_le_sum fun y _ ↦ by
          simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (show Summable fun k ↦
            ‖(P ^ k) x y - hP.stationary y‖ from by simpa only [Real.norm_eq_abs] using hAbs x y)
      _ = ∑' k : ℕ, ∑ y : S, |(P ^ k) x y - hP.stationary y| :=
          (Summable.tsum_finsetSum (s := Finset.univ) fun y _ ↦ hAbs x y).symm
      _ ≤ ∑' k : ℕ, ‖P ^ k - hP.stationaryMatrix‖ :=
          (Summable.of_nonneg_of_le (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
            (fun k ↦ hGeo k x) hGeom).tsum_le_tsum (fun k ↦ by
              simpa [Matrix.sub_apply, Matrix.IsUnichain.stationaryMatrix_apply] using
                sum_abs_le_matrix_norm (P ^ k - hP.stationaryMatrix) x) hSummN
  exact ⟨hY, hSummN, hle, hle.trans ((hSummN.tsum_le_tsum hNrm hGeom).trans_eq
    (by rw [tsum_mul_left, tsum_geometric_of_lt_one hρ0 hρ1, div_eq_mul_inv]))⟩

/-- Under geometric ergodicity (`∑ x', |(P ^ t) x x' - π x'| ≤ C * ρ ^ t`),
`Y = ∑' k, (P ^ k - Π)` entrywise and `‖Y‖_∞ ≤ C / (1 - ρ)`. -/
theorem norm_deviationMatrix_le_of_geometricErgodicity
    {P : Matrix S S ℝ} (hP : P.IsUnichain) {C ρ : ℝ} (hC : 0 < C) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hGeo : ∀ (t : ℕ) (x₀ : S), ∑ x : S, |(P ^ t) x₀ x - hP.stationary x| ≤ C * ρ ^ t) :
    (∀ x y : S, hP.deviationMatrix x y = ∑' k : ℕ, ((P ^ k) x y - hP.stationary y)) ∧
      ‖hP.deviationMatrix‖ ≤ C / (1 - ρ) := by
  have hPow (x y : S) : Tendsto (fun k : ℕ ↦ (P ^ k) x y) atTop (𝓝 (hP.stationary y)) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ by
      simpa [Real.norm_eq_abs] using (Finset.single_le_sum (fun z _ ↦
        abs_nonneg ((P ^ k) x z - hP.stationary z)) (Finset.mem_univ y)).trans (hGeo k x))
      (by simpa using (tendsto_const_nhds (x := C)).mul
            (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1)))
  have hlim' : Tendsto (fun N : ℕ ↦ hP.deviationMatrix * (1 - P ^ N)) atTop
      (𝓝 (hP.deviationMatrix * (1 - hP.stationaryMatrix))) :=
    tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ by
      simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply,
        Matrix.IsUnichain.stationaryMatrix_apply]
      exact tendsto_finsetSum Finset.univ fun k _ ↦
        (tendsto_const_nhds (x := hP.deviationMatrix i k)).mul
          ((tendsto_const_nhds (x := if k = j then (1 : ℝ) else 0)).sub (hPow k j))
  have h := geometricErgodicity_bounds hP hC hρ0 hρ1 hGeo (by
    simp_rw [← hP.deviationMatrix_mul_one_sub_pow]
    simpa [Matrix.mul_sub, Matrix.mul_one, hP.deviationMatrix_mul_stationaryMatrix] using hlim')
  exact ⟨h.1, h.2.2.2⟩

/-- **Section 5.3 aperiodic bound (`\label{Y inf bound aperiodic}`, eqs. 531–537)**. -/
theorem aperiodic_deviationMatrix_bound_of_geometricErgodicity [Nonempty S]
    {P : Matrix S S ℝ} (hStoch : IsStochasticMatrix P) (hIrr : P.IsIrreducible)
    (hAp : P.IsAperiodic) {C ρ : ℝ} (hC : 0 < C) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hGeo : ∀ (t : ℕ) (x₀ : S),
      ∑ x : S, |(P ^ t) x₀ x - (hIrr.isUnichain hStoch).stationary x| ≤ C * ρ ^ t) :
    let hP := hIrr.isUnichain hStoch
    (∀ x y : S, hP.deviationMatrix x y = ∑' k : ℕ, ((P ^ k) x y - hP.stationary y)) ∧
      Summable (fun k : ℕ ↦ ‖P ^ k - hP.stationaryMatrix‖) ∧
      ‖hP.deviationMatrix‖ ≤ ∑' k : ℕ, ‖P ^ k - hP.stationaryMatrix‖ ∧
      ‖hP.deviationMatrix‖ ≤ C / (1 - ρ) :=
  geometricErgodicity_bounds (hIrr.isUnichain hStoch) hC hρ0 hρ1 hGeo
    ((hIrr.isUnichain hStoch).tendsto_sum_pow_sub_stationaryMatrix_of_isAperiodic_on_closedClass
      fun x _ ↦ (Matrix.isAperiodic_iff P).mp hAp x)
end Section5_3_Aperiodic

/-! ### Example 5.3.1: Two-State Parametric Chain -/

section Example5_3_1

/-- Two-state symmetric Markov transition matrix `[[1 - p, p], [p, 1 - p]]` on `Fin 2`. -/
def twoStateMatrix (p : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ if i = j then 1 - p else p
theorem twoStateMatrix_def (p : ℝ) :
    twoStateMatrix p = Matrix.of fun i j : Fin 2 ↦ if i = j then 1 - p else p := by rfl
@[simp] theorem twoStateMatrix_apply (p : ℝ) (i j : Fin 2) :
    twoStateMatrix p i j = if i = j then 1 - p else p := by rfl

/-- Rank-one difference matrix `[[1, -1], [-1, 1]]` on `Fin 2`. -/
def twoStateDiffMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ if i = j then (1 : ℝ) else -1
theorem twoStateDiffMatrix_def :
    twoStateDiffMatrix = Matrix.of fun i j : Fin 2 ↦ if i = j then (1 : ℝ) else -1 := by rfl
@[simp] theorem twoStateDiffMatrix_apply (i j : Fin 2) :
    twoStateDiffMatrix i j = if i = j then (1 : ℝ) else -1 := by rfl

theorem isStochasticMatrix_twoStateMatrix {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) 1) :
    IsStochasticMatrix (twoStateMatrix p) :=
  ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp <;> linarith [hp.1, hp.2],
   fun i ↦ by fin_cases i <;> simp [Fin.sum_univ_two]⟩

theorem isIrreducible_twoStateMatrix {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) 1) :
    (twoStateMatrix p).IsIrreducible := by
  rw [Matrix.isIrreducible_iff_exists_pow_pos (isStochasticMatrix_twoStateMatrix hp).nonneg]
  intro i j; by_cases h : i = j
  · subst h; refine ⟨2, by decide, ?_⟩
    fin_cases i <;> simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith [hp.1]
  · exact ⟨1, by decide, by simp [pow_one, h, hp.1]⟩

theorem isUnichain_twoStateMatrix {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) 1) :
    (twoStateMatrix p).IsUnichain :=
  (isIrreducible_twoStateMatrix hp).isUnichain (isStochasticMatrix_twoStateMatrix hp)

theorem stationary_twoStateMatrix {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) 1) :
    (isUnichain_twoStateMatrix hp).stationary = fun _ : Fin 2 ↦ (1 / 2 : ℝ) := by
  symm; refine (isUnichain_twoStateMatrix hp).eq_stationary
    (isProbDist_iff.mpr ⟨fun _ ↦ by norm_num, by norm_num [Fin.sum_univ_two]⟩) ?_
  ext j; fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;> ring

theorem stationaryMatrix_twoStateMatrix {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) 1) :
    (isUnichain_twoStateMatrix hp).stationaryMatrix =
      Matrix.of fun _ _ : Fin 2 ↦ (1 / 2 : ℝ) := by
  ext i j; simp [Matrix.IsUnichain.stationaryMatrix_apply, stationary_twoStateMatrix hp]

theorem deviationMatrix_twoStateMatrix {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) 1) :
    (isUnichain_twoStateMatrix hp).deviationMatrix = (1 / (4 * p)) • twoStateDiffMatrix := by
  let hP := isUnichain_twoStateMatrix hp
  let Z₀ : Matrix (Fin 2) (Fin 2) ℝ := hP.stationaryMatrix + (1 / (4 * p)) • twoStateDiffMatrix
  have hmul : (1 - twoStateMatrix p + hP.stationaryMatrix) * Z₀ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Z₀, stationaryMatrix_twoStateMatrix hp,
      Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp [hp.1.ne'] <;> ring
  rw [Matrix.IsUnichain.deviationMatrix_def, show hP.fundamentalMatrix = Z₀ from by
    rw [← Matrix.mul_one hP.fundamentalMatrix, ← hmul, ← Matrix.mul_assoc,
      hP.fundamentalMatrix_mul_one_sub_add_stationaryMatrix, Matrix.one_mul], add_sub_cancel_left]

private lemma norm_twoStateDiffMatrix : ‖twoStateDiffMatrix‖ = 2 := by
  rw [matrix_norm_eq_sup']
  simp_rw [show ∀ x : Fin 2, ∑ x' : Fin 2, |twoStateDiffMatrix x x'| = 2 from
    fun x ↦ by fin_cases x <;> norm_num [Fin.sum_univ_two]]
  exact Finset.sup'_const _ 2

theorem norm_deviationMatrix_twoStateMatrix {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) 1) :
    ‖(isUnichain_twoStateMatrix hp).deviationMatrix‖ = 1 / (2 * p) := by
  rw [deviationMatrix_twoStateMatrix hp, norm_smul, Real.norm_eq_abs, norm_twoStateDiffMatrix,
    abs_of_pos (by positivity [hp.1] : 0 < 1 / (4 * p))]; field_simp [hp.1.ne']; ring

theorem pow_sub_stationaryMatrix_twoStateMatrix {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) 1) (k : ℕ) :
    (twoStateMatrix p) ^ k - (isUnichain_twoStateMatrix hp).stationaryMatrix =
      ((1 - 2 * p) ^ k / 2) • twoStateDiffMatrix := by
  let hP := isUnichain_twoStateMatrix hp
  have hDiff : twoStateDiffMatrix * twoStateMatrix p = (1 - 2 * p) • twoStateDiffMatrix := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  induction k with
  | zero => ext i j; fin_cases i <;> fin_cases j <;>
      simp [stationaryMatrix_twoStateMatrix hp] <;> norm_num
  | succ k ih =>
    calc (twoStateMatrix p) ^ (k + 1) - hP.stationaryMatrix
        = ((twoStateMatrix p) ^ k - hP.stationaryMatrix) * twoStateMatrix p := by
          rw [pow_succ, Matrix.sub_mul, hP.stationaryMatrix_mul]
      _ = ((1 - 2 * p) ^ (k + 1) / 2) • twoStateDiffMatrix := by
          rw [ih, Matrix.smul_mul, hDiff, smul_smul, pow_succ]; ring_nf

theorem max_tv_twoStateMatrix {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) 1) (k : ℕ) :
    Finset.univ.sup' Finset.univ_nonempty (fun x : Fin 2 ↦ ∑ y : Fin 2,
      |((twoStateMatrix p) ^ k) x y - (isUnichain_twoStateMatrix hp).stationary y|) =
      |1 - 2 * p| ^ k := by
  have hn : ‖(twoStateMatrix p) ^ k - (isUnichain_twoStateMatrix hp).stationaryMatrix‖ =
      |1 - 2 * p| ^ k := by
    rw [pow_sub_stationaryMatrix_twoStateMatrix hp k, norm_smul, Real.norm_eq_abs,
      norm_twoStateDiffMatrix, abs_div, abs_two, abs_pow]; ring
  rw [← hn, matrix_norm_eq_sup']
  simp [Matrix.sub_apply, Matrix.IsUnichain.stationaryMatrix_apply]

theorem geometricErgodic_twoStateMatrix {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) 1) (k : ℕ)
    (x₀ : Fin 2) : ∑ x : Fin 2,
      |((twoStateMatrix p) ^ k) x₀ x - (isUnichain_twoStateMatrix hp).stationary x| ≤
      1 * |1 - 2 * p| ^ k := by
  rw [one_mul, ← max_tv_twoStateMatrix hp k]; exact Finset.le_sup' (fun x : Fin 2 ↦
    ∑ y : Fin 2, |((twoStateMatrix p) ^ k) x y - (isUnichain_twoStateMatrix hp).stationary y|)
    (Finset.mem_univ x₀)

theorem tendsto_norm_twoStateMatrix_nhdsLT_one :
    Tendsto (fun p : ℝ ↦ (1 : ℝ) / (2 * p)) (𝓝[<] 1) (𝓝 (1 / 2)) := by
  have hc : ContinuousAt (fun p : ℝ ↦ (1 : ℝ) / (2 * p)) 1 :=
    ContinuousAt.div continuousAt_const (continuousAt_const.mul continuousAt_id) (by norm_num)
  simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))

theorem tendsto_inv_log_inv_abs_twoStateMatrix_nhdsLT_one :
    Tendsto (fun p : ℝ ↦ (Real.log |1 - 2 * p|⁻¹)⁻¹) (𝓝[<] 1) atTop := by
  have htend : Tendsto (fun p : ℝ ↦ |1 - 2 * p|⁻¹) (𝓝[<] 1) (𝓝 1) := by
    have h : Tendsto (fun p : ℝ ↦ |1 - 2 * p|⁻¹) (𝓝[<] 1) (𝓝 |1 - 2 * (1 : ℝ)|⁻¹) :=
      (ContinuousAt.inv₀ ((continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).abs)
        (by norm_num)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
    rwa [show |1 - 2 * (1 : ℝ)|⁻¹ = 1 by norm_num] at h
  have hpos : ∀ᶠ p in 𝓝[<] (1 : ℝ), 0 < Real.log |1 - 2 * p|⁻¹ := by
    filter_upwards [Ioo_mem_nhdsLT (show (1 / 2 : ℝ) < 1 by norm_num)] with p hp
    rw [show |1 - 2 * p| = 2 * p - 1 by rw [abs_of_neg (by linarith [hp.1])]; ring]
    exact Real.log_pos ((one_lt_inv₀ (by linarith [hp.1])).mpr (by linarith [hp.2]))
  exact tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (by simpa only [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp htend) hpos)

theorem twoStateMatrix_one_periodic_and_norm :
    twoStateMatrix 1 = ProbabilityTheory.swapMatrixFinTwo ∧ ¬ (twoStateMatrix 1).IsAperiodic ∧
      (∀ x : Fin 2, (unichainKernel (isUnichain_twoStateMatrix
        (show (1 : ℝ) ∈ Set.Ioc 0 1 by norm_num))).period x = 2) ∧
      ‖(isUnichain_twoStateMatrix
        (show (1 : ℝ) ∈ Set.Ioc 0 1 by norm_num)).deviationMatrix‖ = 1 / 2 := by
  let hp1 : (1 : ℝ) ∈ Set.Ioc 0 1 := by norm_num
  have heq : twoStateMatrix 1 = ProbabilityTheory.swapMatrixFinTwo := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [ProbabilityTheory.swapMatrixFinTwo_apply]
  have hsq : twoStateMatrix 1 ^ 2 = 1 := by ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  have hper : ∀ x : Fin 2, (unichainKernel (isUnichain_twoStateMatrix hp1)).period x = 2 := by
    intro x; let κ := unichainKernel (isUnichain_twoStateMatrix hp1)
    have hpos (n : ℕ) : (0 : ℝ≥0∞) < (κ ^ n) x {x} ↔ 0 < (twoStateMatrix 1 ^ n) x x := by
      rw [unichainKernel_pow_apply_singleton, ENNReal.ofReal_pos]
    refine Nat.dvd_antisymm (Kernel.period_dvd_of_mem_returnLengths (by
      rw [Kernel.mem_returnLengths, hpos, hsq, Matrix.one_apply_eq]
      exact ⟨by decide, by norm_num⟩)) (Kernel.dvd_period_iff.mpr fun n hn ↦ ?_)
    rw [Kernel.mem_returnLengths, hpos] at hn; by_contra hodd
    have hmod : n % 2 = 1 := Nat.mod_two_ne_zero.mp fun h ↦ hodd (Nat.dvd_of_mod_eq_zero h)
    have hpow : twoStateMatrix 1 ^ n = twoStateMatrix 1 := by
      rw [show n = 2 * (n / 2) + 1 by omega, pow_add, pow_mul, hsq, one_pow, one_mul, pow_one]
    linarith [hn.2, show (twoStateMatrix 1 ^ n) x x = 0 by simp [hpow]]
  exact ⟨heq, heq ▸ Matrix.not_isAperiodic_swapMatrixFinTwo, hper, by
    rw [norm_deviationMatrix_twoStateMatrix hp1]; norm_num⟩

theorem tendsto_norm_twoStateMatrix_nhdsGT_zero :
    Tendsto (fun p : ℝ ↦ (1 : ℝ) / (2 * p)) (𝓝[>] 0) atTop ∧
      twoStateMatrix 0 = 1 ∧ ¬ (twoStateMatrix 0).IsUnichain := by
  have h2p : Tendsto (fun p : ℝ ↦ 2 * p) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (by
      simpa using ((continuousAt_id : ContinuousAt (fun p : ℝ ↦ p) 0).const_mul
        (2 : ℝ)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
      (by filter_upwards [self_mem_nhdsWithin] with p hp; exact mul_pos two_pos hp)
  have h0 : twoStateMatrix 0 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp
  exact ⟨by simpa only [Function.comp_def, ← one_div] using tendsto_inv_nhdsGT_zero.comp h2p,
    h0, h0 ▸ Matrix.not_isUnichain_one_fin_two.2⟩

/-- For `p ∈ (0, 1)`, `twoStateMatrix p` is aperiodic. -/
theorem isAperiodic_twoStateMatrix {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    (twoStateMatrix p).IsAperiodic := by
  have hp' : p ∈ Set.Ioc (0 : ℝ) 1 := ⟨hp.1, hp.2.le⟩
  have hlt : |1 - 2 * p| < 1 := abs_lt.mpr ⟨by linarith [hp.2], by linarith [hp.1]⟩
  rw [Matrix.isAperiodic_iff]; intro x; refine ⟨1, fun k hk ↦ ?_⟩
  have hpow := congrFun (congrFun (pow_sub_stationaryMatrix_twoStateMatrix hp' k) x) x
  simp only [Matrix.sub_apply, stationaryMatrix_twoStateMatrix hp', Matrix.of_apply,
    Matrix.smul_apply, smul_eq_mul, twoStateDiffMatrix_apply, ↓reduceIte, mul_one] at hpow
  have hpow_le : |1 - 2 * p| ^ k ≤ |1 - 2 * p| := by
    simpa using pow_le_pow_of_le_one (abs_nonneg _) hlt.le hk
  have habs : |(1 - 2 * p) ^ k| < 1 := by rw [abs_pow]; linarith
  linarith [(abs_lt.mp habs).1, sub_eq_iff_eq_add.mp hpow]

/-- Reusable MMD regularity and Assumptions 3.1–3.5 for `twoStateMatrix p_chain` with
`p_chain ∈ (0, 1]`, quadratic objective `((x : ℕ) + 1) * (θ 0)^2` on `[-1, 1]`, and `θ₀ ≠ 0`. -/
theorem twoStateMatrix_mmd_regular_and_assumptions {p_chain : ℝ}
    (hp : p_chain ∈ Set.Ioc (0 : ℝ) 1) :
    let hP := isUnichain_twoStateMatrix hp
    let κ := unichainKernel hP
    let π := unichainStationaryMeasure hP
    let Θ : Set (EuclideanSpace ℝ (Fin 1)) :=
      {θ : EuclideanSpace ℝ (Fin 1) | θ 0 ∈ Set.Icc (-1 : ℝ) 1}
    let p : Seminorm ℝ (EuclideanSpace ℝ (Fin 1)) := normSeminorm ℝ (EuclideanSpace ℝ (Fin 1))
    let f : EuclideanSpace ℝ (Fin 1) → Fin 2 → ℝ := fun θ x ↦ ((x : ℕ) + 1 : ℝ) * (θ 0) ^ 2
    let g : EuclideanSpace ℝ (Fin 1) → Fin 2 → EuclideanSpace ℝ (Fin 1) :=
      fun θ x ↦ (2 * ((x : ℕ) + 1 : ℝ) * θ 0) • EuclideanSpace.single 0 1
    let h : EuclideanSpace ℝ (Fin 1) → ℝ := fun θ ↦ (1 / 2 : ℝ) * ‖θ‖ ^ 2
    let A₁ : Fin 2 → ℝ := fun x ↦ 2 * ((x : ℕ) + 1 : ℝ)
    let θ₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 / 2 : ℝ)
    IsUniqueStationary κ π ∧
      IsMirrorDescentRegular Θ Θ p f g h π 1 2 2 2 θ₀ 0 ∧
      IsSubgradDecomposableBounded Θ p g A₁ A₁ ∧
      IsPoissonRegular κ π Θ p g (finitePoissonPotential hP g) (finitePoissonBound hP A₁)
        (finitePoissonBound hP A₁) ∧
      HasCrossMomentBounds κ A₁ (finitePoissonBound hP A₁) (finitePoissonBound hP A₁)
        (finiteCrossBoundC₁ hP A₁) (finiteCrossBoundC₂ A₁) (finiteCrossBoundC₃ hP A₁)
        (finiteCrossBoundC₄ hP A₁ A₁) ∧
      θ₀ ∈ intrinsicInterior ℝ Θ ∧
      θ₀ ≠ 0 ∧
      0 < stationaryObj π f θ₀ - stationaryObj π f 0 := by
  dsimp only
  set hP := isUnichain_twoStateMatrix hp
  set κ := unichainKernel hP
  set π := unichainStationaryMeasure hP
  set Θ : Set (EuclideanSpace ℝ (Fin 1)) :=
    {θ : EuclideanSpace ℝ (Fin 1) | θ 0 ∈ Set.Icc (-1 : ℝ) 1}
  set p : Seminorm ℝ (EuclideanSpace ℝ (Fin 1)) := normSeminorm ℝ (EuclideanSpace ℝ (Fin 1))
  set f : EuclideanSpace ℝ (Fin 1) → Fin 2 → ℝ := fun θ x ↦ ((x : ℕ) + 1 : ℝ) * (θ 0) ^ 2
  set g : EuclideanSpace ℝ (Fin 1) → Fin 2 → EuclideanSpace ℝ (Fin 1) :=
    fun θ x ↦ (2 * ((x : ℕ) + 1 : ℝ) * θ 0) • EuclideanSpace.single 0 1
  set h : EuclideanSpace ℝ (Fin 1) → ℝ := fun θ ↦ (1 / 2 : ℝ) * ‖θ‖ ^ 2
  set A₁ : Fin 2 → ℝ := fun x ↦ 2 * ((x : ℕ) + 1 : ℝ)
  set θ₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 / 2 : ℝ)
  have hnorm_sq (z : EuclideanSpace ℝ (Fin 1)) : ‖z‖ ^ 2 = (z 0) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
  have hnorm (z : EuclideanSpace ℝ (Fin 1)) : ‖z‖ = |z 0| := by
    rw [← Real.sqrt_sq (norm_nonneg z), hnorm_sq, Real.sqrt_sq_eq_abs]
  have hinner (y z : EuclideanSpace ℝ (Fin 1)) : ⟪y, z⟫_ℝ = y 0 * z 0 := by
    simp [PiLp.inner_apply, mul_comm]
  have he1_0 : (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = 1 := by
    simp [EuclideanSpace.single]
  have he1 : ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = 1 := by
    rw [hnorm, he1_0, abs_one]
  have hΘ_conv : Convex ℝ Θ := fun θ₁ h₁ θ₂ h₂ a b ha hb hab ↦
    convex_Icc (-1 : ℝ) 1 h₁ h₂ ha hb hab
  have hΘ_ball : Θ = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
    ext θ; simp [Θ, Metric.mem_closedBall, dist_zero_right, hnorm, abs_le]
  have hΘ_comp : IsCompact Θ := hΘ_ball ▸ isCompact_closedBall _ _
  have hp_norm : IsNormSeminorm p := fun x hx ↦ norm_eq_zero.mp (by simpa [p] using hx)
  have hdual_le (y : EuclideanSpace ℝ (Fin 1)) : dualNorm p y ≤ ‖y‖ := by
    rw [dualNorm_def]; refine csSup_le ⟨0, ⟨0, by simp, by simp⟩⟩ ?_
    rintro _ ⟨z, hz, rfl⟩; change p z ≤ 1 at hz
    rw [coe_normSeminorm] at hz
    exact (real_inner_le_norm y z).trans ((mul_le_mul_of_nonneg_left hz (norm_nonneg y)).trans_eq
      (mul_one _))
  have hgrad_h (z : EuclideanSpace ℝ (Fin 1)) : HasGradientAt h z z := by
    have hg0 := (TauCeti.hasGradientAt_norm_sq_sub (0 : EuclideanSpace ℝ (Fin 1)) z).hasFDerivAt
    have hg1 : HasFDerivAt h (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) z) z := by
      simpa [h] using hg0.const_mul (1 / 2 : ℝ)
    exact hasGradientAt_iff_hasFDerivAt.mpr hg1
  have hbreg (z w : EuclideanSpace ℝ (Fin 1)) :
      bregmanDivergence h z w = (1 / 2 : ℝ) * ‖z - w‖ ^ 2 := by
    rw [Optimization.bregmanDivergence_eq_of_hasGradientAt h (hgrad_h w) z]
    have hs : ‖z - w‖ ^ 2 = ‖z‖ ^ 2 - 2 * ⟪w, z⟫_ℝ + ‖w‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_comm]
    simp only [h, inner_sub_right, real_inner_self_eq_norm_sq, hs]; ring
  have hfBar (z : EuclideanSpace ℝ (Fin 1)) :
      stationaryObj π f z = (3 / 2 : ℝ) * (z 0) ^ 2 := by
    rw [stationaryObj_apply, unichainStationaryMeasure_integral hP]
    simp only [stationary_twoStateMatrix hp, f, smul_eq_mul, Fin.sum_univ_two, Fin.val_zero,
      Fin.val_one]
    norm_num; ring
  have hgBar (z : EuclideanSpace ℝ (Fin 1)) :
      stationarySubgrad π g z = (3 * z 0) • EuclideanSpace.single (0 : Fin 1) 1 := by
    rw [stationarySubgrad_apply, unichainStationaryMeasure_integral hP]
    simp only [stationary_twoStateMatrix hp, g, smul_smul, Fin.sum_univ_two, Fin.val_zero,
      Fin.val_one, ← add_smul]
    congr 1; norm_num; ring
  have hr : IsMirrorDescentRegular Θ Θ p f g h π 1 2 2 2 θ₀ 0 := by
    refine ⟨hΘ_conv, hΘ_comp, hp_norm, by norm_num, by norm_num, ?_, ?_, ?_, ?_, by norm_num, ?_,
      intrinsicInterior_subset, Set.Subset.rfl, fun θ _ ↦ (hgrad_h θ).differentiableAt,
      fun _ _ ↦ Integrable.of_finite, fun _ _ ↦ Integrable.of_finite, ?_, ?_, ?_, ?_, ?_, ?_,
      by norm_num, ?_⟩
    · intro θ₁ h₁ θ₂ h₂; rw [coe_normSeminorm, hnorm]
      have h1 : |θ₁ 0| ≤ 1 := abs_le.mpr h₁
      have h2 : |θ₂ 0| ≤ 1 := abs_le.mpr h₂
      simpa [PiLp.sub_apply] using (abs_sub (θ₂ 0) (θ₁ 0)).trans (by linarith)
    · intro θ₁ h₁ θ₂ h₂; refine (hdual_le (θ₂ - θ₁)).trans ?_
      rw [hnorm]; have h1 : |θ₁ 0| ≤ 1 := abs_le.mpr h₁; have h2 : |θ₂ 0| ≤ 1 := abs_le.mpr h₂
      simpa [PiLp.sub_apply] using (abs_sub (θ₂ 0) (θ₁ 0)).trans (by linarith)
    · change Measurable fun q : EuclideanSpace ℝ (Fin 1) × Fin 2 ↦
        ((q.2 : ℕ) + 1 : ℝ) * (q.1 0) ^ 2
      have h1 : Measurable fun q : EuclideanSpace ℝ (Fin 1) × Fin 2 ↦ ((q.2 : ℕ) + 1 : ℝ) :=
        (measurable_of_finite fun x : Fin 2 ↦ ((x : ℕ) + 1 : ℝ)).comp measurable_snd
      have h2 : Measurable fun q : EuclideanSpace ℝ (Fin 1) × Fin 2 ↦ q.1 0 :=
        (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable.comp measurable_fst
      exact h1.mul (h2.pow_const 2)
    · change Measurable fun q : EuclideanSpace ℝ (Fin 1) × Fin 2 ↦
        (2 * ((q.2 : ℕ) + 1 : ℝ) * q.1 0) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
      have h1 : Measurable fun q : EuclideanSpace ℝ (Fin 1) × Fin 2 ↦
          2 * ((q.2 : ℕ) + 1 : ℝ) :=
        (measurable_of_finite fun x : Fin 2 ↦ 2 * ((x : ℕ) + 1 : ℝ)).comp measurable_snd
      have h2 : Measurable fun q : EuclideanSpace ℝ (Fin 1) × Fin 2 ↦ q.1 0 :=
        (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable.comp measurable_fst
      exact (h1.mul h2).smul_const _
    · rw [TauCeti.isStronglyConvexWrt_iff]; refine ⟨hΘ_conv, fun x _ y _ a b ha hb hab ↦ ?_⟩
      simp only [h, p, coe_normSeminorm]
      have hsq_id : ‖a • x + b • y‖ ^ 2 = a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - a * b * ‖x - y‖ ^ 2 := by
        have h1 : ‖a • x + b • y‖ ^ 2 =
            a ^ 2 * ‖x‖ ^ 2 + 2 * a * b * ⟪x, y⟫_ℝ + b ^ 2 * ‖y‖ ^ 2 := by
          rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]; ring
        have h2 : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + ‖y‖ ^ 2 := norm_sub_sq_real x y
        rw [h1, h2]
        have ha' : a * (1 - b) = a ^ 2 := by rw [show 1 - b = a by linarith]; ring
        have hb' : b * (1 - a) = b ^ 2 := by rw [show 1 - a = b by linarith]; ring
        linear_combination -‖x‖ ^ 2 * ha' - ‖y‖ ^ 2 * hb'
      rw [hsq_id]; exact le_of_eq (by ring)
    · refine ⟨hΘ_conv, fun θ₁ _ θ₂ _ a b ha hb hab ↦ ?_⟩
      simp only [hfBar, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply]
      nlinarith [sq_nonneg (θ₁ 0 - θ₂ 0), mul_nonneg ha hb,
        show (a * θ₁ 0 + b * θ₂ 0) ^ 2 = a * (θ₁ 0) ^ 2 + b * (θ₂ 0) ^ 2 -
          a * b * (θ₁ 0 - θ₂ 0) ^ 2 by
          have ha' : a * (1 - b) = a ^ 2 := by rw [show 1 - b = a by linarith]; ring
          have hb' : b * (1 - a) = b ^ 2 := by rw [show 1 - a = b by linarith]; ring
          linear_combination -(θ₁ 0) ^ 2 * ha' - (θ₂ 0) ^ 2 * hb']
    · intro θ hθ; rw [mem_subdifferentialOn_iff hθ]; intro θ' _
      rw [hfBar, hfBar, hgBar, hinner]
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, he1_0, mul_one]
      nlinarith [sq_nonneg (θ' 0 - θ 0)]
    · simp [Θ]
    · intro θ _; change stationaryObj π f 0 ≤ stationaryObj π f θ
      rw [hfBar, hfBar, PiLp.zero_apply]; norm_num; positivity
    · intro θCurr _ x ε hε
      let c : ℝ := θCurr 0 - ε * (g θCurr x 0)
      let tNext : ℝ := max (-1 : ℝ) (min 1 c)
      let θNext : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 tNext
      have ht_mem : tNext ∈ Set.Icc (-1 : ℝ) 1 :=
        ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
      have ht_le (t : ℝ) (ht : t ∈ Set.Icc (-1 : ℝ) 1) : (tNext - c) ^ 2 ≤ (t - c) ^ 2 := by
        rcases le_total c (-1) with hc1 | hc1
        · have h1 : tNext = -1 := by
            simp only [tNext, min_eq_right (by linarith : c ≤ 1), max_eq_left hc1]
          rw [h1]; nlinarith [ht.1, ht.2, hc1]
        · rcases le_total c 1 with hc2 | hc2
          · have h2 : tNext = c := by simp only [tNext, min_eq_right hc2, max_eq_right hc1]
            rw [h2]; simp [sq_nonneg]
          · have h3 : tNext = 1 := by
              simp only [tNext, min_eq_left hc2, max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]
            rw [h3]; nlinarith [ht.1, ht.2, hc2]
      refine ⟨θNext, by simpa [Θ, θNext, EuclideanSpace.single] using ht_mem, fun θ hθ ↦ ?_⟩
      have hθNext0 : θNext 0 = tNext := by simp [θNext, EuclideanSpace.single]
      have hsub : mmdStepObj (g θCurr x) h ε θCurr θ - mmdStepObj (g θCurr x) h ε θCurr θNext =
          (1 / (2 * ε)) * ((θ 0 - c) ^ 2 - (tNext - c) ^ 2) := by
        simp only [mmdStepObj_apply, hbreg, hnorm_sq, hinner, PiLp.sub_apply, hθNext0, c]
        field_simp [hε.ne']; ring
      have hnonneg : 0 ≤ (1 / (2 * ε)) * ((θ 0 - c) ^ 2 - (tNext - c) ^ 2) :=
        mul_nonneg (by positivity) (sub_nonneg.mpr (ht_le (θ 0) hθ))
      exact sub_nonneg.mp (hsub ▸ hnonneg)
    · simp [Θ, θ₀, EuclideanSpace.single]; norm_num
    · intro θ hθ; rw [hbreg, hnorm_sq, PiLp.sub_apply]
      have h1 : θ 0 ∈ Set.Icc (-1 : ℝ) 1 := hθ
      have h0 : θ₀ 0 = 1 / 2 := by simp [θ₀, EuclideanSpace.single]
      rw [h0]; nlinarith [h1.1, h1.2]
  have hs : IsSubgradDecomposableBounded Θ p g A₁ A₁ := by
    refine ⟨fun x ↦ by positivity, fun x ↦ by positivity, fun θ hθ x ↦ ?_, ⟨0, fun θ _ θ' _ x ↦ ?_⟩⟩
    · refine (hdual_le (g θ x)).trans ?_
      simp only [g, norm_smul, Real.norm_eq_abs, he1, mul_one, A₁]
      have hθ1 : |θ 0| ≤ 1 := abs_le.mpr hθ
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * ((x : ℕ) + 1 : ℝ))]
      nlinarith
    · simp only [Pi.zero_apply, sub_zero, p, coe_normSeminorm]
      have hdiff : g θ' x - g θ x =
          (2 * ((x : ℕ) + 1 : ℝ) * (θ' 0 - θ 0)) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
        ext i; fin_cases i; simp [g]; ring
      rw [hdiff, norm_smul, Real.norm_eq_abs, he1, mul_one, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ 2 * ((x : ℕ) + 1 : ℝ)), hnorm, PiLp.sub_apply]
  have hrelint : θ₀ ∈ intrinsicInterior ℝ Θ := by
    have hball_sub : Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 ⊆ Θ := fun z hz ↦ by
      rw [Metric.mem_ball, dist_zero_right, hnorm] at hz; exact abs_le.mp hz.le
    have hθ₀_ball : θ₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
      rw [Metric.mem_ball, dist_zero_right, hnorm]; simp [θ₀, EuclideanSpace.single]; norm_num
    exact interior_subset_intrinsicInterior (interior_maximal hball_sub Metric.isOpen_ball hθ₀_ball)
  have hne : θ₀ ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) h
    simp [θ₀, EuclideanSpace.single] at h0
  have hgap : 0 < stationaryObj π f θ₀ - stationaryObj π f 0 := by
    simp only [hfBar, θ₀, EuclideanSpace.single, PiLp.zero_apply]
    norm_num
  exact ⟨isUniqueStationary_unichainKernel hP, hr, hs, isPoissonRegular_finiteUnichain hP hr hs,
    hasCrossMomentBounds_finiteUnichain hP hs.nonneg_A₁ hs.nonneg_A₁, hrelint, hne, hgap⟩

/-- Concrete non-social-network aperiodic finite-state MMD witness on `twoStateMatrix (1 / 4)`
with `θ₀ ≠ θStar`, achieving the full `O(T⁻¹/²)` known-horizon rate via
`aperiodic_deviationMatrix_bound_of_geometricErgodicity` and `mmd_knownHorizon_isBigO`. -/
theorem twoStateMatrix_aperiodic_mmd_witness :
    let hp : (1 / 4 : ℝ) ∈ Set.Ioc 0 1 := by norm_num
    let P := twoStateMatrix (1 / 4)
    let hP := isUnichain_twoStateMatrix hp
    let κ := unichainKernel hP
    let π := unichainStationaryMeasure hP
    let Θ : Set (EuclideanSpace ℝ (Fin 1)) :=
      {θ : EuclideanSpace ℝ (Fin 1) | θ 0 ∈ Set.Icc (-1 : ℝ) 1}
    let p : Seminorm ℝ (EuclideanSpace ℝ (Fin 1)) := normSeminorm ℝ (EuclideanSpace ℝ (Fin 1))
    let f : EuclideanSpace ℝ (Fin 1) → Fin 2 → ℝ := fun θ x ↦ ((x : ℕ) + 1 : ℝ) * (θ 0) ^ 2
    let g : EuclideanSpace ℝ (Fin 1) → Fin 2 → EuclideanSpace ℝ (Fin 1) :=
      fun θ x ↦ (2 * ((x : ℕ) + 1 : ℝ) * θ 0) • EuclideanSpace.single 0 1
    let h : EuclideanSpace ℝ (Fin 1) → ℝ := fun θ ↦ (1 / 2 : ℝ) * ‖θ‖ ^ 2
    let A₁ : Fin 2 → ℝ := fun x ↦ 2 * ((x : ℕ) + 1 : ℝ)
    let θ₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 / 2 : ℝ)
    P.IsAperiodic ∧
      ((∀ x y : Fin 2, hP.deviationMatrix x y = ∑' k : ℕ, ((P ^ k) x y - hP.stationary y)) ∧
        ‖hP.deviationMatrix‖ ≤ (1 : ℝ) / (1 - 1 / 2)) ∧
      IsUniqueStationary κ π ∧
      IsMirrorDescentRegular Θ Θ p f g h π 1 2 2 2 θ₀ 0 ∧
      IsSubgradDecomposableBounded Θ p g A₁ A₁ ∧
      IsPoissonRegular κ π Θ p g (finitePoissonPotential hP g) (finitePoissonBound hP A₁)
        (finitePoissonBound hP A₁) ∧
      HasCrossMomentBounds κ A₁ (finitePoissonBound hP A₁) (finitePoissonBound hP A₁)
        (finiteCrossBoundC₁ hP A₁) (finiteCrossBoundC₂ A₁) (finiteCrossBoundC₃ hP A₁)
        (finiteCrossBoundC₄ hP A₁ A₁) ∧
      (∀ (x₀ : Fin 2) {α : ℝ}, 0 < α → ∀ T : ℕ,
        0 ≤ ∫ ω, stationaryObj π f (ergodicAvgIterate Θ g h (fun _ ↦ α / Real.sqrt (T + 1)) θ₀ T ω)
              ∂(markovChainLaw (Measure.dirac x₀) κ) - stationaryObj π f 0 ∧
          ∫ ω, stationaryObj π f (ergodicAvgIterate Θ g h (fun _ ↦ α / Real.sqrt (T + 1)) θ₀ T ω)
              ∂(markovChainLaw (Measure.dirac x₀) κ) - stationaryObj π f 0 ≤
            2 / (α * Real.sqrt ((T : ℝ) + 1)) +
              2 * finiteCrossBoundC₁ hP A₁ x₀ * 2 / ((T : ℝ) + 1) +
              α * (finiteCrossBoundC₂ A₁ x₀ / 2 + finiteCrossBoundC₃ hP A₁ x₀ +
                2 * finiteCrossBoundC₄ hP A₁ A₁ x₀) / (1 * Real.sqrt ((T : ℝ) + 1))) ∧
      (∀ (x₀ : Fin 2) {α : ℝ}, 0 < α →
        (fun T : ℕ ↦
          ∫ ω, stationaryObj π f (ergodicAvgIterate Θ g h (fun _ ↦ α / Real.sqrt (T + 1)) θ₀ T ω)
            ∂(markovChainLaw (Measure.dirac x₀) κ) - stationaryObj π f 0) =O[atTop]
          (fun T : ℕ ↦ (Real.sqrt T)⁻¹)) ∧
      θ₀ ∈ intrinsicInterior ℝ Θ ∧
      θ₀ ≠ 0 ∧
      0 < stationaryObj π f θ₀ - stationaryObj π f 0 := by
  dsimp only
  have hp : (1 / 4 : ℝ) ∈ Set.Ioc 0 1 := by norm_num
  have hAp : (twoStateMatrix (1 / 4)).IsAperiodic :=
    isAperiodic_twoStateMatrix (by norm_num : (1 / 4 : ℝ) ∈ Set.Ioo 0 1)
  have hgeo : ∀ (t : ℕ) (x₀ : Fin 2), ∑ x : Fin 2,
      |((twoStateMatrix (1 / 4)) ^ t) x₀ x - (isUnichain_twoStateMatrix hp).stationary x| ≤
      (1 : ℝ) * (1 / 2 : ℝ) ^ t := by
    intro t x₀
    have h := geometricErgodic_twoStateMatrix hp t x₀
    rwa [show |1 - 2 * (1 / 4 : ℝ)| = 1 / 2 by norm_num] at h
  have hdev := aperiodic_deviationMatrix_bound_of_geometricErgodicity
    (isStochasticMatrix_twoStateMatrix hp) (isIrreducible_twoStateMatrix hp) hAp
    zero_lt_one (by norm_num) (by norm_num) hgeo
  obtain ⟨hus, hr, hs, hpoiss, hcm, hrelint, hne, hgap⟩ :=
    twoStateMatrix_mmd_regular_and_assumptions hp
  exact ⟨hAp, ⟨hdev.1, hdev.2.2.2⟩, hus, hr, hs, hpoiss, hcm,
    fun x₀ {_} hα T ↦ mmd_knownHorizon_bound hus hr hs hpoiss (hcm x₀) hα T,
    fun x₀ {_} hα ↦ mmd_knownHorizon_isBigO hus hr hs hpoiss (hcm x₀) hα, hrelint, hne, hgap⟩

end Example5_3_1

end Papers.arxiv_2610_34433
