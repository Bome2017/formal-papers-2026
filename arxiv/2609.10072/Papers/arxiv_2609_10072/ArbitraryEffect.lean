module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masahito Hayashi, Ayanava Dasgupta, Naqueeb
   Ahmad Warsi, "Haar-Bayesian Pure-State Prediction under Relative-Entropy Loss:
   Arbitrary-Effect Reduction and Global Optimality", arXiv:2609.10072 (v1),
   https://arxiv.org/abs/2609.10072v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.Majorization
public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2609_10072.POVMRadonNikodym
public import Papers.arxiv_2609_10072.PartialTraceReduction
public import Papers.arxiv_2609_10072.PosteriorBayes

import PaperLib.Analysis.Matrix.SkewHermitianSpectral
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Arbitrary-Effect Posterior Reduction, Equality Effects, and Pointwise Majorization

Formalizes the arbitrary-effect posterior identity (`lem:global_arbitrary_effect_posterior`),
Radon–Nikodym bridge `μ_M(x) = μ_{E_x}` a.e., equality-effect characterization `ρ_E ∈ Pure` iff
`E = c ρ_ψ^{⊗ n}` (`lem:global_pure_marginal_coherent_effect`), and pointwise spectral
majorization `λ(μ_E) ≺ λ(μ_hw(ψ))` / entropy bound `S(μ_E) ≥ S(μ_hw(ψ))`
(`lem:global_pointwise_entropy_lower_bound`) for `arXiv:2609.10072v1` (Subsections 4.2 and 4.3,
`main.tex` L1368-1554 and L1287-1290, L1700-1706), under standard Lean axioms.

## Formalization Notes

None.
-/

public section

noncomputable section

open Function Matrix MeasureTheory ProbabilityTheory Topology Filter
open scoped ENNReal Kronecker ComplexOrder InnerProductSpace LinearAlgebra.Projectivization

namespace Papers.arxiv_2609_10072

private lemma hermitian_trace_re_eq {m : Type*} [Fintype m] {A : Matrix m m ℂ}
    (hA : A.IsHermitian) : (RCLike.re A.trace : ℂ) = A.trace :=
  Complex.conj_eq_iff_re.mp
    (by simpa [RCLike.star_def, Matrix.trace_conjTranspose] using congrArg Matrix.trace hA.eq)

private lemma trace_mul_hermitian_re {m : Type*} [Fintype m] {A B : Matrix m m ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) : ((A * B).trace.re : ℂ) = (A * B).trace :=
  Complex.conj_eq_iff_re.mp (by
    change star (A * B).trace = (A * B).trace
    rw [← Matrix.trace_conjTranspose, conjTranspose_mul, hA.eq, hB.eq, Matrix.trace_mul_comm])

private lemma real_smul_matrix {m : Type*} (r : ℝ) (A : Matrix m m ℂ) : (r : ℂ) • A = r • A := by
  ext i j; simp [Complex.real_smul]

private lemma star_dotProduct_self_ne_zero {ι : Type*} [Fintype ι] {x : ι → ℂ} (hx : x ≠ 0) :
    star x ⬝ᵥ x ≠ 0 := fun h0 ↦ hx <| funext fun k ↦ Complex.normSq_eq_zero.mp <|
  (Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦ Complex.normSq_nonneg (x l)).mp
    (by simpa [dotProduct, Complex.normSq_apply, map_sum] using congrArg Complex.re h0)
    k (Finset.mem_univ k)

/-- Every affine posterior state `(n + d)⁻¹ (I + n ρ)` built from a density matrix `ρ` is a
density matrix on `ι`. -/
theorem isDensityMatrix_posteriorAffine (n : ℕ) {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] {ρ : Matrix ι ι ℂ} (hρ : ρ.IsDensityMatrix) :
    (((n + (Fintype.card ι : ℝ))⁻¹ : ℝ) •
      ((1 : Matrix ι ι ℂ) + (n : ℝ) • ρ)).IsDensityMatrix := by
  have _ : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  refine Matrix.isDensityMatrix_iff.mpr ⟨(Matrix.PosSemidef.one.add
    (hρ.posSemidef.smul (Nat.cast_nonneg n))).smul (by positivity), ?_⟩
  simp only [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one, hρ.trace, Complex.real_smul,
    mul_one]
  simpa [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_natCast, add_comm] using
    congrArg Complex.ofReal (inv_mul_cancel₀ (a := (Fintype.card ι : ℝ) + n) (by positivity))

/-! ### 1. Arbitrary-effect posterior definitions (Subsection 4.2, L1373-1420) -/

section ArbitraryEffectDefs

/-- Prior-predictive probability density `p_E = D_n⁻¹ Re(Tr E)` (`main.tex` L1396-1402). -/
def effectPriorProb (n : ℕ) {ι : Type*} [Fintype ι] (E : Matrix (Fin n → ι) (Fin n → ι) ℂ) : ℝ :=
  (symSubspaceDim n (Fintype.card ι) : ℝ)⁻¹ * RCLike.re E.trace

theorem effectPriorProb_def (n : ℕ) {ι : Type*} [Fintype ι]
    (E : Matrix (Fin n → ι) (Fin n → ι) ℂ) : effectPriorProb n E =
      (symSubspaceDim n (Fintype.card ι) : ℝ)⁻¹ * RCLike.re E.trace := by rfl

/-- Unnormalized posterior operator `A_E = ∫ ρ_φ Tr[E ρ_φ^{⊗ n}] ν(dφ)` (`main.tex` L1408). -/
def effectUnnormalizedPosterior (n : ℕ) {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (E : Matrix (Fin n → ι) (Fin n → ι) ℂ) : Matrix ι ι ℂ :=
  matrixExpectation (haarPureStateMeasure (ι := ι))
    fun φ ↦ (RCLike.re (E * nCopyPureState n φ).trace : ℂ) • pureState φ

theorem effectUnnormalizedPosterior_def (n : ℕ) {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] (E : Matrix (Fin n → ι) (Fin n → ι) ℂ) :
    effectUnnormalizedPosterior n E = matrixExpectation (haarPureStateMeasure (ι := ι))
      fun φ ↦ (RCLike.re (E * nCopyPureState n φ).trace : ℂ) • pureState φ := by rfl

@[simp]
theorem effectUnnormalizedPosterior_apply (n : ℕ) {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] (E : Matrix (Fin n → ι) (Fin n → ι) ℂ) (i j : ι) :
    effectUnnormalizedPosterior n E i j = ∫ φ, ((E * nCopyPureState n φ).trace.re : ℂ) *
      pureState φ i j ∂haarPureStateMeasure (ι := ι) := by
  simp [effectUnnormalizedPosterior_def, matrixExpectation_apply, Complex.real_smul]

/-- Normalized one-particle marginal `ρ_E = (Tr E)⁻¹ Tr_{2,...,n}(E)` (`0` when `n = 0`). -/
def effectMarginal {n : ℕ} {ι : Type*} [Fintype ι]
    (E : Matrix (Fin n → ι) (Fin n → ι) ℂ) : Matrix ι ι ℂ :=
  (RCLike.re E.trace)⁻¹ • oneParticleMarginal E

theorem effectMarginal_def {n : ℕ} {ι : Type*} [Fintype ι]
    (E : Matrix (Fin n → ι) (Fin n → ι) ℂ) :
    effectMarginal E = (RCLike.re E.trace)⁻¹ • oneParticleMarginal E := by rfl

@[simp]
theorem effectMarginal_apply {n : ℕ} {ι : Type*} [Fintype ι]
    (E : Matrix (Fin n → ι) (Fin n → ι) ℂ) (i j : ι) :
    effectMarginal E i j = (E.trace.re : ℂ)⁻¹ * oneParticleMarginal E i j := by
  simp [effectMarginal_def, Complex.real_smul]

@[simp]
theorem effectMarginal_zero {ι : Type*} [Fintype ι]
    (E : Matrix (Fin 0 → ι) (Fin 0 → ι) ℂ) : effectMarginal E = 0 := by simp [effectMarginal_def]

theorem effectMarginal_posSemidef {n : ℕ} {ι : Type*} [Fintype ι]
    {E : Matrix (Fin n → ι) (Fin n → ι) ℂ} (hEp : E.PosSemidef) :
    (effectMarginal E).PosSemidef :=
  effectMarginal_def E ▸ (oneParticleMarginal_posSemidef hEp).smul
    (inv_nonneg.mpr (RCLike.nonneg_iff.mp hEp.trace_nonneg).1)

theorem effectMarginal_isHermitian {n : ℕ} {ι : Type*} [Fintype ι]
    {E : Matrix (Fin n → ι) (Fin n → ι) ℂ} (hEp : E.PosSemidef) :
    (effectMarginal E).IsHermitian := (effectMarginal_posSemidef hEp).isHermitian

theorem effectMarginal_trace {n : ℕ} (hn : 1 ≤ n) {ι : Type*} [Fintype ι]
    {E : Matrix (Fin n → ι) (Fin n → ι) ℂ} (hEp : E.PosSemidef) (hE0 : E ≠ 0) :
    (effectMarginal E).trace = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [effectMarginal_def, Matrix.trace_smul, oneParticleMarginal_succ, Matrix.trace_marginal,
    Complex.real_smul, Complex.ofReal_inv, hermitian_trace_re_eq hEp.isHermitian]
  exact inv_mul_cancel₀ (hermitian_trace_re_eq hEp.isHermitian ▸
    Complex.ofReal_ne_zero.mpr (hEp.re_trace_pos_of_ne_zero hE0).ne')

theorem effectMarginal_isDensityMatrix {n : ℕ} (hn : 1 ≤ n) {ι : Type*} [Fintype ι]
    {E : Matrix (Fin n → ι) (Fin n → ι) ℂ} (hEp : E.PosSemidef) (hE0 : E ≠ 0) :
    (effectMarginal E).IsDensityMatrix :=
  Matrix.isDensityMatrix_iff.mpr ⟨effectMarginal_posSemidef hEp, effectMarginal_trace hn hEp hE0⟩

theorem measurable_effectMarginal (n : ℕ) {ι : Type*} [Fintype ι] :
    Measurable (effectMarginal (n := n) (ι := ι)) := by
  refine Measurable.of_eval_matrix _ fun i j ↦ ?_; simp_rw [effectMarginal_apply]
  refine (Complex.continuous_ofReal.comp
    (Complex.continuous_re.comp (Continuous.matrix_trace continuous_id))).measurable.inv.mul ?_
  cases n with
  | zero => simp [measurable_const]
  | succ m =>
    simp_rw [oneParticleMarginal_succ]
    exact ((continuous_apply j).comp ((continuous_apply i).comp
      (Matrix.continuous_marginal (R := ℂ) (α := fun _ : Fin (m + 1) ↦ ι) 0))).measurable

/-- Posterior predictive state `μ_E = (n + d)⁻¹ (I + n ρ_E)` (`main.tex` L1381-1384). -/
def effectPosteriorMean (n : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : Matrix (Fin n → ι) (Fin n → ι) ℂ) : Matrix ι ι ℂ :=
  ((n + (Fintype.card ι : ℝ))⁻¹ : ℝ) • ((1 : Matrix ι ι ℂ) + (n : ℝ) • effectMarginal E)

theorem effectPosteriorMean_def (n : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : Matrix (Fin n → ι) (Fin n → ι) ℂ) : effectPosteriorMean n E = ((n + (Fintype.card ι :
      ℝ))⁻¹ : ℝ) • ((1 : Matrix ι ι ℂ) + (n : ℝ) • effectMarginal E) := by rfl

theorem effectPosteriorMean_apply (n : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : Matrix (Fin n → ι) (Fin n → ι) ℂ) (i j : ι) :
    effectPosteriorMean n E i j = ((n : ℂ) + (Fintype.card ι : ℂ))⁻¹ *
      ((if i = j then (1 : ℂ) else 0) + (n : ℂ) * effectMarginal E i j) := by
  simp only [effectPosteriorMean_def, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
    Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_natCast]

@[simp]
theorem effectPosteriorMean_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : Matrix (Fin 0 → ι) (Fin 0 → ι) ℂ) :
    effectPosteriorMean 0 E = (Fintype.card ι : ℝ)⁻¹ • (1 : Matrix ι ι ℂ) := by
  simp [effectPosteriorMean_def]

theorem effectPosteriorMean_isDensityMatrix {n : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] {E : Matrix (Fin n → ι) (Fin n → ι) ℂ} (hEp : E.PosSemidef) (hE0 : E ≠ 0) :
    (effectPosteriorMean n E).IsDensityMatrix := by
  cases n with
  | zero => rw [effectPosteriorMean_zero]; exact Matrix.isDensityMatrix_inv_card_smul_one
  | succ m =>
    rw [effectPosteriorMean_def]
    exact isDensityMatrix_posteriorAffine (m + 1)
      (effectMarginal_isDensityMatrix (Nat.succ_pos m) hEp hE0)

theorem effectPosteriorMean_sub_posSemidef {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : Matrix (Fin n → ι) (Fin n → ι) ℂ} (hEp : E.PosSemidef) :
    (effectPosteriorMean n E -
      ((n + (Fintype.card ι : ℝ))⁻¹ : ℝ) • (1 : Matrix ι ι ℂ)).PosSemidef := by
  rw [effectPosteriorMean_def, smul_add, add_sub_cancel_left]
  exact ((effectMarginal_posSemidef hEp).smul (Nat.cast_nonneg n)).smul (by positivity)

theorem measurable_effectPosteriorMean (n : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Measurable (effectPosteriorMean n (ι := ι)) := by
  refine Measurable.of_eval_matrix _ fun i j ↦ ?_; simp only [effectPosteriorMean_apply]
  exact (measurable_const.add (measurable_const.mul
    ((measurable_effectMarginal n).eval_matrix (i := i) (j := j)))).const_mul _

end ArbitraryEffectDefs

/-! ### 2. Arbitrary-effect posterior lemma (`lem:global_arbitrary_effect_posterior`) -/

section ArbitraryEffectPosterior

private lemma integrable_nCopyPureState_entry {t : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] (a b : Fin t → ι) :
    Integrable (fun φ : ℙ ℂ (ι → ℂ) ↦ nCopyPureState t φ a b) (haarPureStateMeasure (ι := ι)) :=
  (((continuous_apply b).comp (continuous_apply a)).comp
    (continuous_nCopyPureState t)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Prior-predictive probability formula `p_E = ∫ Tr[E ρ_φ^{⊗ n}] ν(dφ) = D_n⁻¹ Re(Tr E)`
(`main.tex` L1396-1403). -/
theorem effectPriorProb_eq_integral {n : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (E : Matrix (Fin n → ι) (Fin n → ι) ℂ) (hEsym : IsSupportedOnSym E) :
    effectPriorProb n E = ∫ φ : ℙ ℂ (ι → ℂ), RCLike.re (E * nCopyPureState n φ).trace
      ∂haarPureStateMeasure (ι := ι) := by
  have hmat : matrixExpectation (haarPureStateMeasure (ι := ι)) (nCopyPureState n) =
      (symSubspaceDim n (Fintype.card ι) : ℂ)⁻¹ • symProjector n ι := by
    ext a b; exact (matrixExpectation_apply _ _ a b).trans (integral_nCopyPureState_apply n a b)
  simp_rw [Matrix.trace_mul_comm E]
  rw [← re_trace_matrixExpectation_mul (integrable_nCopyPureState_entry (t := n)) E, hmat,
    Matrix.smul_mul, Matrix.trace_smul, (isSupportedOnSym_iff.mp hEsym).1]
  simp [effectPriorProb_def]

/-- Exact partial-trace formula for `A_E` (`main.tex` L1408-1420). -/
theorem effectUnnormalizedPosterior_eq {n : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] {E : Matrix (Fin n → ι) (Fin n → ι) ℂ} (hE : E.IsHermitian) :
    effectUnnormalizedPosterior n E = (symSubspaceDim (n + 1) (Fintype.card ι) : ℂ)⁻¹ •
      Matrix.marginal (Fin.last n) (extendLast E * symProjector (n + 1) ι) := by
  let eDom : (∀ _ : {k : Fin (n + 1) // k ≠ Fin.last n}, ι) ≃ (Fin n → ι) :=
    Equiv.piCongrLeft' (fun _ ↦ ι) ⟨fun k ↦ ⟨k.1.val, Fin.val_lt_last k.2⟩,
      fun i ↦ ⟨i.castSucc, Fin.castSucc_ne_last i⟩, fun _ ↦ by ext1; rfl, fun _ ↦ by ext1; rfl⟩
  have hsnoc (τ : ∀ _ : {k : Fin (n + 1) // k ≠ Fin.last n}, ι) (x : ι) :
      (Matrix.piSplitRight (Fin.last n) (fun _ ↦ ι)).symm (τ, x) = Fin.snoc (eDom τ) x := by
    ext k; induction k using Fin.lastCases <;>
      simp [eDom, Matrix.piSplitRight_symm_apply_ne (Fin.castSucc_ne_last _)]
  ext a b; rw [effectUnnormalizedPosterior_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.marginal_apply]
  have hint (u v : Fin n → ι) : Integrable (fun φ : ℙ ℂ (ι → ℂ) ↦ E u v *
      nCopyPureState (n + 1) φ (Fin.snoc v a) (Fin.snoc u b)) (haarPureStateMeasure (ι := ι)) :=
    (integrable_nCopyPureState_entry (t := n + 1) _ _).const_mul _
  rw [show (fun φ : ℙ ℂ (ι → ℂ) ↦ ((E * nCopyPureState n φ).trace.re : ℂ) * pureState φ a b) =
      fun φ ↦ ∑ u : Fin n → ι, ∑ v : Fin n → ι, E u v *
        nCopyPureState (n + 1) φ (Fin.snoc v a) (Fin.snoc u b) by
    ext φ; rw [trace_mul_hermitian_re hE (nCopyPureState_isHermitian n φ)]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul, mul_assoc]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ congrArg (E u v * ·) ?_
    simp [nCopyPureState_apply, Fin.prod_univ_castSucc, mul_comm]]
  rw [integral_finsetSum Finset.univ fun u _ ↦ integrable_finsetSum _ fun v _ ↦ hint u v]
  simp_rw [integral_finsetSum Finset.univ fun v _ ↦ hint _ v, integral_const_mul,
    integral_nCopyPureState_apply (n + 1), mul_left_comm (E _ _), ← Finset.mul_sum]
  congr 1; rw [← Equiv.sum_comp eDom]; refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [hsnoc, hsnoc, Matrix.mul_apply, ← Equiv.sum_comp (appendLastEquiv n ι).symm,
    Fintype.sum_prod_type]; simp_rw [appendLastEquiv_symm_apply, extendLast_apply, Fin.snoc_last]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Finset.sum_eq_single a (fun x _ hx ↦ by simp [Ne.symm hx]) (by simp)]
  simp [Fin.snoc_castSucc]

/-- **Lemma (Posterior predictive state associated with an arbitrary effect)**
(`lem:global_arbitrary_effect_posterior`, `main.tex` L1368-1443): for nonzero positive `E`
supported on `Sym^n(ℋ)`, `A_E = p_E μ_E`, `μ_E` is a density matrix with `μ_E ≥ (n + d)⁻¹ I`,
and for `1 ≤ n`, `ρ_E` is a density matrix. -/
theorem lem_global_arbitrary_effect_posterior {n : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] {E : Matrix (Fin n → ι) (Fin n → ι) ℂ} (hEp : E.PosSemidef) (hE0 : E ≠ 0)
    (hEsym : IsSupportedOnSym E) :
    effectUnnormalizedPosterior n E = (effectPriorProb n E : ℂ) • effectPosteriorMean n E ∧
      (effectPosteriorMean n E).IsDensityMatrix ∧ (effectPosteriorMean n E -
        ((n + (Fintype.card ι : ℝ))⁻¹ : ℝ) • (1 : Matrix ι ι ℂ)).PosSemidef ∧
      (1 ≤ n → (effectMarginal E).IsDensityMatrix) := by
  refine ⟨?_, effectPosteriorMean_isDensityMatrix hEp hE0, effectPosteriorMean_sub_posSemidef hEp,
    fun hn ↦ effectMarginal_isDensityMatrix hn hEp hE0⟩
  have hmarg : oneParticleMarginal E = (RCLike.re E.trace : ℝ) • effectMarginal E := by
    rw [effectMarginal_def, smul_smul, mul_inv_cancel₀ (hEp.re_trace_pos_of_ne_zero hE0).ne',
      one_smul]
  have hsc : (symSubspaceDim (n + 1) (Fintype.card ι) : ℂ)⁻¹ * (n + 1 : ℂ)⁻¹ =
      (symSubspaceDim n (Fintype.card ι) : ℂ)⁻¹ * ((n : ℂ) + Fintype.card ι)⁻¹ := by
    have hDn1 : (symSubspaceDim (n + 1) (Fintype.card ι) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (symSubspaceDim_pos Fintype.card_pos (n + 1)).ne'
    have hDn : (symSubspaceDim n (Fintype.card ι) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (symSubspaceDim_pos Fintype.card_pos n).ne'
    have hnd : (n : ℂ) + Fintype.card ι ≠ 0 := by
      exact_mod_cast (by positivity : (n : ℝ) + Fintype.card ι ≠ 0)
    have hnp1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast (by positivity : (n : ℝ) + 1 ≠ 0)
    have hr : (symSubspaceDim n (Fintype.card ι) : ℂ) / symSubspaceDim (n + 1) (Fintype.card ι) =
        ((n : ℂ) + 1) / ((n : ℂ) + Fintype.card ι) := by
      simpa using congrArg Complex.ofReal (symSubspaceDim_ratio n (Fintype.card_pos (α := ι)))
    rw [div_eq_div_iff hDn1 hnd] at hr; field_simp [hDn1, hDn, hnd, hnp1]; linear_combination hr
  rw [effectUnnormalizedPosterior_eq hEp.isHermitian,
    lem_global_symmetric_projector_partial_trace hEsym, ← hermitian_trace_re_eq hEp.isHermitian,
    hmarg]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul,
    Complex.real_smul, effectPriorProb_def, effectPosteriorMean_def, Complex.ofReal_mul,
    Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_natCast, RCLike.re_to_complex]
  linear_combination (E.trace.re * (if i = j then (1 : ℂ) else 0) +
    (n : ℂ) * (E.trace.re * effectMarginal E i j)) * hsc

end ArbitraryEffectPosterior

/-! ### 3. Consistency checks and Radon–Nikodym bridge -/

section ConsistencyAndBridge

/-- Haar expectation of the single-copy pure state is the maximally mixed state `d⁻¹ I`. -/
theorem integral_pureState_eq_inv_card_smul_one {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] : matrixExpectation (haarPureStateMeasure (ι := ι)) pureState =
      (Fintype.card ι : ℂ)⁻¹ • (1 : Matrix ι ι ℂ) := by
  ext a b
  have hsym1 : symProjector 1 ι = 1 := by
    rw [symProjector_def, Nat.factorial_one, Nat.cast_one, inv_one, one_smul, Finset.sum_eq_single
      (1 : Equiv.Perm (Fin 1)) (fun π _ hπ ↦ absurd (Subsingleton.elim π 1) hπ) (by simp),
      permTensorMatrix_one]
  have hdim1 : symSubspaceDim 1 (Fintype.card ι) = Fintype.card ι := by
    have := Fintype.card_pos (α := ι); simp [symSubspaceDim_def]
  rw [matrixExpectation_apply, show (fun φ : ℙ ℂ (ι → ℂ) ↦ pureState φ a b) = fun φ ↦
      nCopyPureState 1 φ (fun _ ↦ a) (fun _ ↦ b) from funext fun φ ↦ by
        simp [nCopyPureState_apply], integral_nCopyPureState_apply (ι := ι) 1, hsym1, hdim1]
  simp [Matrix.one_apply, funext_iff]

/-- Consistency check (`main.tex` Remark L1454): `ρ_{Π_sym^{(n)}} = I / d` for `1 ≤ n`. -/
theorem effectMarginal_symProjector {n : ℕ} (hn : 1 ≤ n) {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] :
    effectMarginal (symProjector n ι) = (Fintype.card ι : ℝ)⁻¹ • (1 : Matrix ι ι ℂ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hmarg : (symSubspaceDim (m + 1) (Fintype.card ι) : ℂ)⁻¹ •
      oneParticleMarginal (symProjector (m + 1) ι) = (Fintype.card ι : ℂ)⁻¹ • 1 := by
    rw [← integral_pureState_eq_inv_card_smul_one]; ext a b
    rw [oneParticleMarginal_succ, Matrix.smul_apply, smul_eq_mul, Matrix.marginal_apply,
      Finset.mul_sum, matrixExpectation_apply]
    simp_rw [← integral_nCopyPureState_apply (m + 1)]
    rw [← integral_finsetSum Finset.univ fun τ _ ↦ integrable_nCopyPureState_entry _ _]
    refine integral_congr_ae (Filter.Eventually.of_forall fun φ ↦ ?_)
    simpa [Matrix.marginal_apply, nCopyPureState_def] using congr_fun₂
      (Matrix.marginal_piKronecker_of_trace_one (i := (0 : Fin (m + 1))) _
        fun _ _ ↦ pureState_trace φ) a b
  rw [effectMarginal_def, show m.succ = m + 1 from rfl,
    show RCLike.re (symProjector (m + 1) ι).trace = symSubspaceDim (m + 1) (Fintype.card ι) by
      rw [trace_symProjector]; simp]
  simpa only [← real_smul_matrix, Complex.ofReal_inv, Complex.ofReal_natCast] using hmarg

/-- Consistency check (`main.tex` Remark L1454): `μ_{Π_sym^{(n)}} = I / d` for all `n : ℕ`. -/
theorem effectPosteriorMean_symProjector (n : ℕ) {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] :
    effectPosteriorMean n (symProjector n ι) = (Fintype.card ι : ℝ)⁻¹ • (1 : Matrix ι ι ℂ) := by
  cases n with
  | zero => exact effectPosteriorMean_zero _
  | succ m =>
    have hd : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    have hnd : (m + 1 : ℝ) + Fintype.card ι ≠ 0 := by positivity
    rw [effectPosteriorMean_def, effectMarginal_symProjector (Nat.succ_pos m), smul_add,
      smul_smul, smul_smul, ← add_smul]; congr 1; field_simp [hd, hnd]; ring

/-- Consistency check (`main.tex` Remark L1454): `ρ_{ρ_ψ^{⊗ n}} = ρ_ψ` for `1 ≤ n`. -/
theorem effectMarginal_nCopyPureState {n : ℕ} (hn : 1 ≤ n) {ι : Type*} [Fintype ι]
    (ψ : ℙ ℂ (ι → ℂ)) : effectMarginal (nCopyPureState n ψ) = pureState ψ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [effectMarginal_def, nCopyPureState_trace, RCLike.one_re, inv_one, one_smul,
    oneParticleMarginal_succ, nCopyPureState_def]
  exact Matrix.marginal_piKronecker_of_trace_one _ fun _ _ ↦ pureState_trace ψ

/-- Consistency check (`main.tex` Remark L1454): `μ_{ρ_ψ^{⊗ n}} = (n + d)⁻¹ (I + n ρ_ψ)` for all
`n : ℕ`. -/
theorem effectPosteriorMean_nCopyPureState (n : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : ℙ ℂ (ι → ℂ)) : effectPosteriorMean n (nCopyPureState n ψ) =
      ((n + (Fintype.card ι : ℝ))⁻¹ : ℝ) • ((1 : Matrix ι ι ℂ) + (n : ℝ) • pureState ψ) := by
  cases n with
  | zero => simp [effectPosteriorMean_zero]
  | succ m => rw [effectPosteriorMean_def, effectMarginal_nCopyPureState (Nat.succ_pos m)]

/-- Consistency check (`main.tex` Remark L1454): at `n = 1`, `μ_{ρ_ψ} = (1 + d)⁻¹ (I + ρ_ψ)`. -/
theorem effectPosteriorMean_one_pureState {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : ℙ ℂ (ι → ℂ)) : effectPosteriorMean 1 (nCopyPureState 1 ψ) =
      ((1 + (Fintype.card ι : ℝ))⁻¹ : ℝ) • ((1 : Matrix ι ι ℂ) + pureState ψ) := by
  simpa using effectPosteriorMean_nCopyPureState 1 ψ

private lemma integrable_pureState_comp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {ι : Type*} [Fintype ι] {f : α → ℙ ℂ (ι → ℂ)} (hf : Measurable f)
    (i j : ι) : Integrable (fun a ↦ pureState (f a) i j) μ := by
  classical
  exact Integrable.of_bound ((measurable_pureState.eval_matrix.comp hf).aestronglyMeasurable) 2
    (Filter.Eventually.of_forall fun a ↦
      densityMatrix_entry_norm_le_two (pureState_isDensityMatrix (f a)) i j)

private lemma setIntegral_posteriorPredictiveMatrix_entry (n : ℕ) {ι 𝓧 : Type*} [Fintype ι]
    [Nonempty ι] [DecidableEq ι] [MeasurableSpace 𝓧] (M : POVM 𝓧 (Fin n → ι)) {B : Set 𝓧}
    (hB : MeasurableSet B) (i j : ι) :
    ∫ x in B, posteriorPredictiveMatrix n M x i j ∂priorOutcomeMeasure n M =
      ∫ φ, (outcomeKernel n M φ).real B • pureState φ i j ∂haarPureStateMeasure (ι := ι) := by
  let e : ℙ ℂ (ι → ℂ) × 𝓧 ≃ᵐ 𝓧 × ℙ ℂ (ι → ℂ) := MeasurableEquiv.prodComm
  rw [show ∫ x in B, posteriorPredictiveMatrix n M x i j ∂priorOutcomeMeasure n M =
      ∫ w in B ×ˢ Set.univ, pureState w.2 i j ∂(priorOutcomeMeasure n M ⊗ₘ posteriorKernel n M)
      by rw [Measure.setIntegral_compProd hB MeasurableSet.univ
          (integrable_pureState_comp measurable_snd i j).integrableOn]
         exact setIntegral_congr_fun hB fun x _ ↦ by
           simp [posteriorPredictiveMatrix_def, matrixExpectation_apply, Measure.restrict_univ],
    compProd_priorOutcomeMeasure_posteriorKernel, show (jointLaw n M).map Prod.swap =
      Measure.map e (jointLaw n M) from rfl, setIntegral_map_equiv,
    show e ⁻¹' (B ×ˢ Set.univ) = Set.univ ×ˢ B from by
      ext ⟨_, _⟩; simp [e, MeasurableEquiv.prodComm],
    show (fun z ↦ pureState (e z).2 i j) = fun z ↦ pureState z.1 i j from rfl,
    jointLaw_def, Measure.setIntegral_compProd MeasurableSet.univ hB
      (integrable_pureState_comp measurable_fst i j).integrableOn, Measure.restrict_univ]
  exact integral_congr_ae (Filter.Eventually.of_forall fun φ ↦ by simp)

/-- **Radon–Nikodym arbitrary-effect bridge** (`main.tex` L1287-1290, L1700-1706):
for any collective POVM `M` on `𝓧`, `μ_M(x) = μ_{E_x}` for `p_M`-almost every outcome `x`. -/
theorem posteriorPredictiveMatrix_ae_eq_effectPosteriorMean (n : ℕ) {ι 𝓧 : Type*} [Fintype ι]
    [Nonempty ι] [DecidableEq ι] [MeasurableSpace 𝓧] (M : POVM 𝓧 (Fin n → ι)) :
    ∀ᵐ x ∂priorOutcomeMeasure n M,
      posteriorPredictiveMatrix n M x = effectPosteriorMean n (povmDensity n M x) := by
  let p := priorOutcomeMeasure n M; let lam := povmTraceMeasure n M
  let Dn : ℝ := symSubspaceDim n (Fintype.card ι)
  have hp_eq := priorOutcomeMeasure_eq_inv_dim_smul_povmTraceMeasure n M
  have hae_p : ∀ᵐ x ∂p, (povmDensity n M x).IsDensityMatrix := by
    rw [show p = _ from hp_eq, ae_iff, smul_apply, smul_eq_mul,
      ae_iff.mp (povmDensity_isDensityMatrix_ae n M), mul_zero]
  have hentry (i j : ι) : (fun x ↦ posteriorPredictiveMatrix n M x i j) =ᵐ[p]
      fun x ↦ effectPosteriorMean n (povmDensity n M x) i j := by
    have hint1 : Integrable (fun x ↦ posteriorPredictiveMatrix n M x i j) p := Integrable.of_bound
      (by simp_rw [posteriorPredictiveMatrix_def]; exact ((measurable_kernel_matrixExpectation
        (posteriorKernel n M) measurable_pureState).eval_matrix).aestronglyMeasurable) 2
      (Filter.Eventually.of_forall fun x ↦
        densityMatrix_entry_norm_le_two (posteriorPredictiveMatrix_isDensityMatrix n M x) i j)
    have hint2 : Integrable (fun x ↦ effectPosteriorMean n (povmDensity n M x) i j) p :=
      Integrable.of_bound (((measurable_effectPosteriorMean n).comp
        (measurable_povmDensity n M)).eval_matrix).aestronglyMeasurable 2 (by
          filter_upwards [hae_p] with x hx; exact densityMatrix_entry_norm_le_two
            (effectPosteriorMean_isDensityMatrix hx.posSemidef
              fun h0 ↦ by have htr := hx.trace; simp [h0] at htr) i j)
    refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ hint1 hint2 fun B hB _ ↦ ?_
    have hB_swap (φ : ℙ ℂ (ι → ℂ)) : (outcomeKernel n M φ).real B • pureState φ i j =
        ∫ x in B, ((RCLike.re (povmDensity n M x * nCopyPureState n φ).trace : ℝ) : ℂ) *
          pureState φ i j ∂lam := by
      rw [Measure.real_def, outcomeKernel_apply_eq_lintegral_povmDensity n M φ hB,
        Complex.real_smul, ← RCLike.ofReal_eq_complex_ofReal, ← integral_ofReal,
        ← integral_mul_const]
      simp_rw [RCLike.ofReal_eq_complex_ofReal, Matrix.trace_mul_comm (nCopyPureState n φ)]; rfl
    have hjoint_int : Integrable (fun z : ℙ ℂ (ι → ℂ) × 𝓧 ↦
        ((RCLike.re (povmDensity n M z.2 * nCopyPureState n z.1).trace : ℝ) : ℂ) *
          pureState z.1 i j) ((haarPureStateMeasure (ι := ι)).prod (lam.restrict B)) := by
      refine (((integrable_finsetSum Finset.univ fun a _ ↦ integrable_finsetSum Finset.univ
        fun b _ ↦ (integrable_povmDensity_entry n M a b).norm).integrableOn.const_mul
        4).comp_snd _).mono' (((Complex.continuous_ofReal.measurable.comp
          (Complex.continuous_re.measurable.comp ((Continuous.matrix_trace
            continuous_id).measurable.comp (((measurable_povmDensity n M).comp measurable_snd
              ).mul ((measurable_nCopyPureState n).comp measurable_fst))))).mul
          (measurable_pureState.eval_matrix.comp measurable_fst)).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun ⟨φ, x⟩ ↦ ?_)
      have hre : |(povmDensity n M x * nCopyPureState n φ).trace.re| ≤
          2 * ∑ a, ∑ b, ‖povmDensity n M x a b‖ := (Complex.abs_re_le_norm _).trans <| by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun b _ ↦ ?_))
        rw [norm_mul, mul_comm (2 : ℝ)]; exact mul_le_mul_of_nonneg_left
          (densityMatrix_entry_norm_le_two (nCopyPureState_isDensityMatrix n φ) b a)
          (norm_nonneg _)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, RCLike.re_to_complex]
      exact (mul_le_mul hre (densityMatrix_entry_norm_le_two (pureState_isDensityMatrix φ) i j)
        (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have hlhs : ∫ x in B, posteriorPredictiveMatrix n M x i j ∂p =
        ∫ x in B, effectUnnormalizedPosterior n (povmDensity n M x) i j ∂lam := by
      rw [setIntegral_posteriorPredictiveMatrix_entry n M hB i j]; simp_rw [hB_swap]
      rw [integral_integral_swap hjoint_int]
      exact setIntegral_congr_fun hB fun x _ ↦ by rw [effectUnnormalizedPosterior_apply]; rfl
    have hae_unnorm : (fun x ↦ effectUnnormalizedPosterior n (povmDensity n M x) i j) =ᵐ[lam]
        fun x ↦ (Dn⁻¹ : ℂ) * effectPosteriorMean n (povmDensity n M x) i j := by
      filter_upwards [povmDensity_isDensityMatrix_ae n M, povmDensity_symSupport_ae n M]
        with x hx hxsym
      simpa [show effectPriorProb n (povmDensity n M x) = Dn⁻¹ by
          rw [effectPriorProb_def, hx.re_trace, mul_one], Matrix.smul_apply, Complex.real_smul]
        using congr_fun₂ (lem_global_arbitrary_effect_posterior hx.posSemidef
          (fun h0 ↦ by have htr := hx.trace; simp [h0] at htr)
          (isSupportedOnSym_iff.mpr hxsym)).1 i j
    have hrhs : ∫ x in B, effectPosteriorMean n (povmDensity n M x) i j ∂p =
        (Dn⁻¹ : ℂ) * ∫ x in B, effectPosteriorMean n (povmDensity n M x) i j ∂lam := by
      rw [show p = ((symSubspaceDim n (Fintype.card ι) : ℝ≥0∞)⁻¹) • lam from hp_eq,
        Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        Complex.real_smul]; simp [Dn]
    rw [hlhs, integral_congr_ae (ae_restrict_of_ae hae_unnorm), integral_const_mul, ← hrhs]
  filter_upwards [ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hentry i j] with x hx
  ext i j; exact hx i j

/-- For `1 ≤ n`, `ρ_{E_x}` of the Radon–Nikodym density `E_x` is a density matrix `λ_M`-a.e. -/
theorem effectMarginal_povmDensity_isDensityMatrix_ae {n : ℕ} (hn : 1 ≤ n) {ι 𝓧 : Type*}
    [Fintype ι] [DecidableEq ι] [MeasurableSpace 𝓧] (M : POVM 𝓧 (Fin n → ι)) :
    ∀ᵐ x ∂povmTraceMeasure n M, (effectMarginal (povmDensity n M x)).IsDensityMatrix := by
  filter_upwards [povmDensity_isDensityMatrix_ae n M] with x hx
  exact effectMarginal_isDensityMatrix hn hx.posSemidef
    fun h0 ↦ by have htr := hx.trace; simp [h0] at htr

end ConsistencyAndBridge

/-! ### 4. Characterization of equality effects (`lem:global_pure_marginal_coherent_effect`) -/

section EqualityEffects

private lemma sub_rankOne_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → ℂ) :
    ((1 : Matrix ι ι ℂ) - TauCeti.rankOneHermitianProjector x).PosSemidef := by
  let Q := (1 : Matrix ι ι ℂ) - TauCeti.rankOneHermitianProjector x
  have hid : Q * Q = Q := by
    simp only [Q, sub_mul, mul_sub, one_mul, mul_one,
      (TauCeti.isIdempotentElem_rankOneHermitianProjector x).eq]; abel
  have hherm : Q.IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_sub, conjTranspose_one]
    exact congrArg (1 - ·) (TauCeti.isSelfAdjoint_rankOneHermitianProjector x).star_eq
  change Q.PosSemidef
  exact (show Q = Qᴴ * Q by rw [hherm.eq, hid]) ▸ Matrix.posSemidef_conjTranspose_mul_self Q

private lemma mulVec_subsystemLift_eq_zero {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℂ} (hQ_herm : Q.IsHermitian) (hQ_idem : Q * Q = Q) (v : (Fin n → ι) → ℂ)
    (hv : (∑ j : Fin n, Matrix.subsystemLift j Q) *ᵥ v = 0) (j : Fin n) :
    Matrix.subsystemLift j Q *ᵥ v = 0 := by
  have hQ_psd : Q.PosSemidef := (show Q = Qᴴ * Q by rw [hQ_herm.eq, hQ_idem]) ▸
    Matrix.posSemidef_conjTranspose_mul_self Q
  have hsum_re : (∑ k : Fin n, (star v ⬝ᵥ (Matrix.subsystemLift k Q *ᵥ v)).re) = 0 := by
    simpa [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum] using
      congrArg (fun u ↦ (star v ⬝ᵥ u).re) hv
  let S := Matrix.subsystemLift (α := fun _ : Fin n ↦ ι) j Q
  have hj_re : (star v ⬝ᵥ (S *ᵥ v)).re = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
    (Complex.le_def.mp ((hQ_psd.subsystemLift (α := fun _ ↦ ι) k).dotProduct_mulVec_nonneg v)).1
      ).mp hsum_re j (Finset.mem_univ j)
  have hw : star (S *ᵥ v) ⬝ᵥ (S *ᵥ v) = star v ⬝ᵥ (S *ᵥ v) := by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      ← Matrix.subsystemLift_conjTranspose (α := fun _ : Fin n ↦ ι) j Q, hQ_herm.eq,
      ← Matrix.subsystemLift_mul (α := fun _ : Fin n ↦ ι) j Q Q, hQ_idem]
  have hw_re : (∑ a : Fin n → ι, Complex.normSq ((S *ᵥ v) a)) = 0 := by
    simpa [dotProduct, Complex.normSq_apply, Complex.re_sum, Complex.mul_re, Complex.star_def,
      Complex.conj_re, Complex.conj_im, ← sq] using (congrArg Complex.re hw).trans hj_re
  ext a; exact Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
    fun b _ ↦ Complex.normSq_nonneg ((S *ᵥ v) b)).mp hw_re a (Finset.mem_univ a))

private lemma subsystemLift_mulVec_update {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℂ) (j : Fin n) (v : (Fin n → ι) → ℂ) (a : Fin n → ι) :
    (Matrix.subsystemLift j Q *ᵥ v) a = (Q *ᵥ fun y ↦ v (Function.update a j y)) (a j) := by
  let splitJ := Matrix.piSplitRight j (fun _ : Fin n ↦ ι); let τ₀ := (splitJ a).1
  rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp splitJ.symm, Fintype.sum_prod_type]
  have hterm (τ) (y : ι) :
      Matrix.subsystemLift j Q a (splitJ.symm (τ, y)) * v (splitJ.symm (τ, y)) =
        if τ = τ₀ then Q (a j) y * v (Function.update a j y) else 0 := by
    rw [Matrix.subsystemLift_apply, Matrix.piSplitRight_symm_apply_self]
    by_cases hτ : τ = τ₀
    · subst hτ
      rw [show splitJ.symm (τ₀, y) = Function.update a j y from by
        ext k; by_cases hkj : k = j <;> simp [splitJ, τ₀, hkj]]
      split_ifs with h1 h2 <;> [rfl; exact absurd rfl h2;
        exact absurd (fun k hk ↦ (Function.update_of_ne hk y a).symm) h1; exact zero_mul _]
    · have hne : ¬∀ k, k ≠ j → a k = splitJ.symm (τ, y) k := fun h ↦ hτ <| by
        ext ⟨k, hk⟩; simpa [splitJ, τ₀, hk] using (h k hk).symm
      simp [hne, hτ]
  simp_rw [hterm]; rw [Finset.sum_comm]; simp; rfl

private lemma ker_sum_subsystemLift_eq_span {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {x : ι → ℂ} {i₀ : ι} (hi₀ : x i₀ ≠ 0) (v : (Fin n → ι) → ℂ)
    (hv : (∑ j : Fin n, Matrix.subsystemLift j
      ((1 : Matrix ι ι ℂ) - TauCeti.rankOneHermitianProjector x)) *ᵥ v = 0)
    (a : Fin n → ι) : v a = (v (fun _ ↦ i₀) / x i₀ ^ n) * ∏ j : Fin n, x (a j) := by
  let Q := (1 : Matrix ι ι ℂ) - TauCeti.rankOneHermitianProjector x
  have hQ_psd := sub_rankOne_posSemidef x
  have hQ_idem : Q * Q = Q := by
    simp only [Q, sub_mul, mul_sub, one_mul, mul_one,
      (TauCeti.isIdempotentElem_rankOneHermitianProjector x).eq]; abel
  have hstep (j : Fin n) (c : Fin n → ι) :
      v c = (x (c j) / x i₀) * v (Function.update c j i₀) := by
    have hQw (z : ι) : (Q *ᵥ fun y ↦ v (Function.update c j y)) z = 0 := by
      have h := congrFun (mulVec_subsystemLift_eq_zero hQ_psd.isHermitian hQ_idem v hv j)
        (Function.update c j z)
      rwa [subsystemLift_mulVec_update, Function.update_self,
        show (fun y ↦ v (Function.update (Function.update c j z) j y)) =
          fun y ↦ v (Function.update c j y) from funext fun y ↦ by simp] at h
    have hrel (z : ι) : v (Function.update c j z) =
        ((star x ⬝ᵥ fun y ↦ v (Function.update c j y)) / (star x ⬝ᵥ x)) * x z := by
      simpa [Q, Matrix.sub_mulVec, Matrix.one_mulVec, TauCeti.rankOneHermitianProjector_mulVec,
        sub_eq_zero] using hQw z
    rw [show v c = v (Function.update c j (c j)) by simp, hrel (c j),
      show (star x ⬝ᵥ fun y ↦ v (Function.update c j y)) / (star x ⬝ᵥ x) =
        v (Function.update c j i₀) / x i₀ by rw [hrel i₀, mul_div_cancel_right₀ _ hi₀]]
    ring
  have hind : ∀ S : Finset (Fin n),
      v (fun j ↦ if j ∈ S then a j else i₀) = (∏ j ∈ S, (x (a j) / x i₀)) * v (fun _ ↦ i₀) := by
    intro S; induction S using Finset.induction with
    | empty => simp
    | @insert j₀ S hj₀ ih =>
      rw [hstep j₀ _, show Function.update (fun j ↦ if j ∈ insert j₀ S then a j else i₀) j₀ i₀ =
        fun j ↦ if j ∈ S then a j else i₀ from by ext j; by_cases hj : j = j₀ <;> simp [hj, hj₀],
        ih, Finset.prod_insert hj₀]
      simp only [Finset.mem_insert_self, ↓reduceIte]; ring
  have hfin := hind Finset.univ
  simp only [Finset.mem_univ, ↓reduceIte, Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin] at hfin
  rw [hfin]; ring

/-- **Lemma (Characterization of equality effects)** (`lem:global_pure_marginal_coherent_effect`,
`main.tex` L1466-1497): for `1 ≤ n` and nonzero positive `E` supported on `Sym^n(ℋ)`,
`ρ_E` is pure iff `E = c ρ_ψ^{⊗ n}` for some ray `ψ` and `c > 0`. -/
theorem lem_global_pure_marginal_coherent_effect {n : ℕ} (hn : 1 ≤ n) {ι : Type*} [Fintype ι]
    [DecidableEq ι] {E : Matrix (Fin n → ι) (Fin n → ι) ℂ} (hEp : E.PosSemidef) (hE0 : E ≠ 0)
    (hEsym : IsSupportedOnSym E) :
    IsPureState (effectMarginal E) ↔
      ∃ (ψ : ℙ ℂ (ι → ℂ)) (c : ℝ), 0 < c ∧ E = c • nCopyPureState n ψ := by
  constructor
  · intro hpure; obtain ⟨ψ, hψ⟩ := (isPureState_def _).mp hpure
    induction ψ using Projectivization.ind with | _ x hx =>
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : ι, x i₀ ≠ 0 := Function.ne_iff.mp hx
    let Q := (1 : Matrix ι ι ℂ) - TauCeti.rankOneHermitianProjector x
    let A := ∑ j : Fin n, Matrix.subsystemLift j Q
    have hA_psd : A.PosSemidef := Matrix.posSemidef_sum Finset.univ fun j _ ↦
      (sub_rankOne_posSemidef x).subsystemLift (α := fun _ ↦ ι) j
    have hE_tr_pos : 0 < RCLike.re E.trace := hEp.re_trace_pos_of_ne_zero hE0
    have hmarg_eq : oneParticleMarginal E =
        (RCLike.re E.trace : ℂ) • pureState (Projectivization.mk ℂ x hx) := by
      rw [← hψ, effectMarginal_def, real_smul_matrix, smul_smul, mul_inv_cancel₀ hE_tr_pos.ne',
        one_smul]
    have hEA_tr : RCLike.re (E * A).trace = 0 := by
      have hterm (j : Fin n) : Matrix.marginal j E * Q = 0 := by
        rw [hEsym.marginal_eq_oneParticleMarginal j, hmarg_eq, Matrix.smul_mul]
        simp only [Q, ← pureState_mk x hx, mul_sub, mul_one, pureState_mul_self, sub_self,
          smul_zero]
      rw [show (E * A).trace = ∑ j : Fin n, (Matrix.marginal j E * Q).trace from by
        rw [Matrix.mul_sum, Matrix.trace_sum]
        exact Finset.sum_congr rfl fun j _ ↦ (Matrix.trace_marginal_mul j E Q).symm]
      simp [hterm]
    have hAE0 : A * E = 0 := by
      have h := congrArg conjTranspose ((hEp.re_trace_mul_eq_zero_iff hA_psd).mp hEA_tr)
      rwa [conjTranspose_mul, hA_psd.isHermitian.eq, hEp.isHermitian.eq, conjTranspose_zero] at h
    let b₀ : Fin n → ι := fun _ ↦ i₀; let uT : (Fin n → ι) → ℂ := fun a ↦ ∏ j : Fin n, x (a j)
    have hker_col (b a : Fin n → ι) : E a b = (E b₀ b / x i₀ ^ n) * uT a :=
      ker_sum_subsystemLift_eq_span hi₀ (fun r ↦ E r b) (by
        ext r; change (A *ᵥ fun r ↦ E r b) r = 0
        simpa only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.zero_apply] using
          congr_fun₂ hAE0 r b) a
    have hb₀_col (b : Fin n → ι) : E b₀ b = (E b₀ b₀ / star (x i₀ ^ n)) * star (uT b) := by
      rw [show E b₀ b = star (E b b₀) by simpa using (hEp.isHermitian.apply b₀ b).symm,
        hker_col b₀ b, star_mul, mul_comm, star_div₀,
        show star (E b₀ b₀) = E b₀ b₀ by simpa using hEp.isHermitian.apply b₀ b₀]
    let α : ℂ := E b₀ b₀ / (x i₀ ^ n * star (x i₀ ^ n))
    have hE_rankOne (a b : Fin n → ι) : E a b = α * (uT a * star (uT b)) := by
      rw [hker_col b a, hb₀_col b]; simp only [α]; field_simp [hi₀, star_ne_zero.mpr hi₀]
    have hE_tr_eq : E.trace = α * (star x ⬝ᵥ x) ^ n := by
      simp only [Matrix.trace, Matrix.diag_apply]; simp_rw [hE_rankOne, ← Finset.mul_sum]; congr 1
      rw [show ∑ a : Fin n → ι, uT a * star (uT a) = ∑ a : Fin n → ι, ∏ j : Fin n,
          (star (x (a j)) * x (a j)) from Finset.sum_congr rfl fun a _ ↦ by
        simp only [uT, star_prod, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun j _ ↦ mul_comm _ _]
      simpa [dotProduct] using (Fintype.prod_sum fun (_ : Fin n) (k : ι) ↦ star (x k) * x k).symm
    have hα_eq : α = E.trace / (star x ⬝ᵥ x) ^ n := by
      rw [hE_tr_eq, mul_div_cancel_right₀ _ (pow_ne_zero n (star_dotProduct_self_ne_zero hx))]
    refine ⟨Projectivization.mk ℂ x hx, RCLike.re E.trace, hE_tr_pos, ?_⟩
    ext a b; rw [Matrix.smul_apply, Complex.real_smul, hermitian_trace_re_eq hEp.isHermitian,
      show nCopyPureState n (Projectivization.mk ℂ x hx) a b =
        (uT a * star (uT b)) / (star x ⬝ᵥ x) ^ n by
        simp [nCopyPureState_apply, pureState_mk, TauCeti.rankOneHermitianProjector_apply,
          Finset.prod_div_distrib, Finset.prod_mul_distrib, uT, star_prod],
      hE_rankOne, hα_eq]
    simp only [div_eq_mul_inv]; ring
  · rintro ⟨ψ, c, hc, rfl⟩; obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [show effectMarginal (c • nCopyPureState (m + 1) ψ) = pureState ψ by
      rw [effectMarginal_def, Matrix.trace_smul, nCopyPureState_trace,
        RCLike.real_smul_eq_coe_mul, mul_one, RCLike.ofReal_re, oneParticleMarginal_succ,
        Matrix.marginal_smul, nCopyPureState_def, Matrix.marginal_piKronecker_of_trace_one _
          fun _ _ ↦ pureState_trace ψ, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]]
    exact pureState_isPureState ψ

end EqualityEffects

/-! ### 5. Pointwise majorization and entropy (`lem:global_pointwise_entropy_lower_bound`) -/

section PointwiseMajorization

private lemma eigenvalues₀_congr {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (h : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    hA.eigenvalues₀ = hB.eigenvalues₀ := by subst h; rfl

private lemma sum_eigenvalues₀_eq_one_of_isDensityMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.IsDensityMatrix) :
    ∑ k : Fin (Fintype.card ι), hM.isHermitian.eigenvalues₀ k = 1 := by
  have htr := congrArg RCLike.re hM.isHermitian.trace_eq_sum_eigenvalues
  rw [hM.re_trace, map_sum] at htr; simp only [RCLike.ofReal_re] at htr
  rw [← Equiv.sum_comp (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι)))] at htr
  simp_rw [hM.isHermitian.eigenvalues_apply_equivOfCardEq] at htr; exact htr.symm

/-- Highest-weight posterior reference state `μ_hw(ψ) = (n + d)⁻¹ (I + n ρ_ψ)` (`main.tex`
L1507-1510). -/
def muHW (n : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι] (ψ : ℙ ℂ (ι → ℂ)) : Matrix ι ι ℂ :=
  ((n + (Fintype.card ι : ℝ))⁻¹ : ℝ) • ((1 : Matrix ι ι ℂ) + (n : ℝ) • pureState ψ)

theorem muHW_def (n : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι] (ψ : ℙ ℂ (ι → ℂ)) :
    muHW n ψ = ((n + (Fintype.card ι : ℝ))⁻¹ : ℝ) •
      ((1 : Matrix ι ι ℂ) + (n : ℝ) • pureState ψ) := by rfl

@[simp]
theorem muHW_apply (n : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι] (ψ : ℙ ℂ (ι → ℂ)) (i j : ι) :
    muHW n ψ i j = (if i = j then ((n : ℂ) + (Fintype.card ι : ℂ))⁻¹ else 0) +
      ((n : ℂ) + (Fintype.card ι : ℂ))⁻¹ * ((n : ℂ) * pureState ψ i j) := by
  simp [muHW_def, Complex.real_smul, Matrix.one_apply]

@[simp]
theorem muHW_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (ψ : ℙ ℂ (ι → ℂ)) :
    muHW 0 ψ = (Fintype.card ι : ℝ)⁻¹ • (1 : Matrix ι ι ℂ) := by simp [muHW_def]

theorem muHW_isDensityMatrix (n : ℕ) {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (ψ : ℙ ℂ (ι → ℂ)) : (muHW n ψ).IsDensityMatrix := by
  rw [muHW_def]; exact isDensityMatrix_posteriorAffine n (pureState_isDensityMatrix ψ)

/-- The von Neumann entropy `S(μ_hw(ψ))` is independent of the ray `ψ` (`main.tex` L1520). -/
theorem vonNeumannEntropy_muHW_independent (n : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ ψ : ℙ ℂ (ι → ℂ)) : (muHW n φ).vonNeumannEntropy = (muHW n ψ).vonNeumannEntropy := by
  obtain ⟨g, hg⟩ := exists_unitaryRaySmul_eq φ ψ; let U : Matrix ι ι ℂ := g
  have hU : U * Uᴴ = 1 := Unitary.coe_mul_star_self g
  rw [← show U * muHW n φ * Uᴴ = muHW n ψ by
    rw [muHW_def, muHW_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_one, hU, Matrix.mul_smul, Matrix.smul_mul, ← pureState_unitaryRaySmul, hg]]
  exact (Matrix.vonNeumannEntropy_conj_of_conjTranspose_mul_self
    (Unitary.coe_star_mul_self g : Uᴴ * U = 1) (muHW n φ)).symm

/-- Exact sorted eigenvalues `λ_k(a I + b ρ) = a + b λ_k(ρ)` when `0 ≤ b` (`main.tex`
eq. `eq:global_arbitrary_effect_spectrum_affine`). -/
theorem eigenvalues₀_smul_one_add_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hρ : ρ.IsHermitian) {a b : ℝ} (hb : 0 ≤ b)
    (hB : (a • (1 : Matrix ι ι ℂ) + b • ρ).IsHermitian) :
    hB.eigenvalues₀ = fun k ↦ a + b * hρ.eigenvalues₀ k := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  let w := hρ.eigenvectorBasis.reindex e.symm
  refine LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis
    (isSymmetric_toEuclideanLin_iff.mpr hB) finrank_euclideanSpace w (fun _ _ hij ↦
      add_le_add_right (mul_le_mul_of_nonneg_left (hρ.eigenvalues₀_antitone hij) hb) a) fun k ↦ ?_
  have hρv := hρ.mulVec_eigenvectorBasis (e k)
  rw [hρ.eigenvalues_apply_equivOfCardEq k] at hρv
  ext i; simp only [toLpLin_apply, Matrix.add_mulVec, ← real_smul_matrix, Matrix.smul_mulVec,
    Matrix.one_mulVec, w, OrthonormalBasis.reindex_apply, Equiv.symm_symm, hρv, Pi.add_apply,
    Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, Complex.real_smul, RCLike.ofReal_add,
    RCLike.ofReal_mul, RCLike.ofReal_eq_complex_ofReal]; ring

private lemma eigenvalues₀_posteriorAffine (n : ℕ) {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] {ρ : Matrix ι ι ℂ} (hρ : ρ.IsDensityMatrix) :
    (isDensityMatrix_posteriorAffine n hρ).isHermitian.eigenvalues₀ =
      fun k ↦ (n + (Fintype.card ι : ℝ))⁻¹ +
        (n * (n + (Fintype.card ι : ℝ))⁻¹) * hρ.isHermitian.eigenvalues₀ k := by
  have heq : (((n + (Fintype.card ι : ℝ))⁻¹ : ℝ) • ((1 : Matrix ι ι ℂ) + (n : ℝ) • ρ)) =
      ((n + (Fintype.card ι : ℝ))⁻¹ : ℝ) • (1 : Matrix ι ι ℂ) +
        ((n * (n + (Fintype.card ι : ℝ))⁻¹ : ℝ)) • ρ := by
    simp only [smul_add, smul_smul]; ring_nf
  exact (eigenvalues₀_congr heq _
    (heq ▸ (isDensityMatrix_posteriorAffine n hρ).isHermitian)).trans
    (eigenvalues₀_smul_one_add_smul hρ.isHermitian (by positivity) _)

/-- Exact sorted eigenvalues `(1, 0, ..., 0)` of any pure state `pureState ψ`. -/
theorem eigenvalues₀_pureState {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (ψ : ℙ ℂ (ι → ℂ)) :
    (pureState_isHermitian ψ).eigenvalues₀ = fun k ↦ if k = 0 then (1 : ℝ) else 0 := by
  have hH := pureState_isHermitian ψ
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  have h01 (k : Fin (Fintype.card ι)) : hH.eigenvalues₀ k = 0 ∨ hH.eigenvalues₀ k = 1 :=
    hH.eigenvalues_apply_equivOfCardEq k ▸ pureState_eigenvalue_zero_or_one ψ (e k)
  have hsum : ∑ k : Fin (Fintype.card ι), hH.eigenvalues₀ k = 1 :=
    sum_eigenvalues₀_eq_one_of_isDensityMatrix (pureState_isDensityMatrix ψ)
  have hzero : hH.eigenvalues₀ 0 = 1 := (h01 0).resolve_left fun h0 ↦ by
    have hall (k) : hH.eigenvalues₀ k = 0 := le_antisymm
      (h0 ▸ hH.eigenvalues₀_antitone (Fin.zero_le k))
      ((pureState_posSemidef ψ).eigenvalues₀_nonneg k)
    simp [hall] at hsum
  ext k; by_cases hk : k = 0
  · subst hk; exact hzero
  · simp only [hk, ↓reduceIte]; refine (h01 k).resolve_right fun hk1 ↦ ?_
    have hle : hH.eigenvalues₀ 0 + hH.eigenvalues₀ k ≤ ∑ j, hH.eigenvalues₀ j := by
      simpa [Finset.sum_pair (Ne.symm hk)] using Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ ({0, k} : Finset (Fin (Fintype.card ι))))
        fun j _ _ ↦ (pureState_posSemidef ψ).eigenvalues₀_nonneg j
    linarith

/-- Majorization `λ((n + d)⁻¹ (I + n ρ)) ≺ λ(μ_hw(ψ))` for any density matrix `ρ` on `ι`. -/
theorem majorizedBy_eigenvalues_muHW_of_isDensityMatrix (n : ℕ) {ι : Type*} [Fintype ι]
    [Nonempty ι] [DecidableEq ι] {ρ : Matrix ι ι ℂ} (hρ : ρ.IsDensityMatrix) (ψ : ℙ ℂ (ι → ℂ)) :
    TauCeti.MajorizedBy (isDensityMatrix_posteriorAffine n hρ).isHermitian.eigenvalues₀
      (muHW_isDensityMatrix n ψ).isHermitian.eigenvalues₀ := by
  let a : ℝ := (n + (Fintype.card ι : ℝ))⁻¹; let b : ℝ := n * (n + (Fintype.card ι : ℝ))⁻¹
  let r := hρ.isHermitian.eigenvalues₀; let e₁ := (pureState_isHermitian ψ).eigenvalues₀
  have hr_sum : ∑ k : Fin (Fintype.card ι), r k = 1 :=
    sum_eigenvalues₀_eq_one_of_isDensityMatrix hρ
  have he₁_eq : e₁ = fun k ↦ if k = 0 then (1 : ℝ) else 0 := eigenvalues₀_pureState ψ
  have hre₁ : TauCeti.MajorizedBy r e₁ := by
    rw [TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq]
    refine ⟨TauCeti.weaklySubmajorizedBy_def.mpr fun k ↦ ?_, hr_sum.trans (by simp [he₁_eq])⟩
    rw [TauCeti.decSort_eq_self_of_antitone hρ.isHermitian.eigenvalues₀_antitone,
      TauCeti.decSort_eq_self_of_antitone (pureState_isHermitian ψ).eigenvalues₀_antitone]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have hps_e₁ : TauCeti.prefixSum k e₁ = 1 := by
        rw [TauCeti.prefixSum_def, he₁_eq, Finset.sum_eq_single (0 : Fin (Fintype.card ι))
          (fun i _ hi ↦ by simp [hi]) (fun h ↦ absurd (by simp [hk]) h)]; simp
      have hps_r : TauCeti.prefixSum k r ≤ 1 := TauCeti.prefixSum_def k r ▸ hr_sum ▸
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun i _ _ ↦ hρ.posSemidef.eigenvalues₀_nonneg i
      linarith
  rw [eigenvalues₀_posteriorAffine n hρ, eigenvalues₀_congr (muHW_def n ψ) _
    (isDensityMatrix_posteriorAffine n (pureState_isDensityMatrix ψ)).isHermitian,
    eigenvalues₀_posteriorAffine n (pureState_isDensityMatrix ψ)]
  exact (TauCeti.MajorizedBy.refl (fun _ ↦ a)).add_of_antitone antitone_const (fun _ _ hij ↦
    mul_le_mul_of_nonneg_left ((pureState_isHermitian ψ).eigenvalues₀_antitone hij)
      (by positivity)) (hre₁.smul b)

/-- Pointwise spectral majorization `λ(μ_E) ≺ λ(μ_hw(ψ))` (`main.tex` L1538-1551). -/
theorem majorizedBy_eigenvalues_muHW {n : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {E : Matrix (Fin n → ι) (Fin n → ι) ℂ} (hEp : E.PosSemidef) (hE0 : E ≠ 0)
    (ψ : ℙ ℂ (ι → ℂ)) :
    TauCeti.MajorizedBy (effectPosteriorMean_isDensityMatrix hEp hE0).isHermitian.eigenvalues₀
      (muHW_isDensityMatrix n ψ).isHermitian.eigenvalues₀ := by
  cases n with
  | zero =>
    rw [eigenvalues₀_congr (by simp) _ (muHW_isDensityMatrix 0 ψ).isHermitian]
    exact TauCeti.MajorizedBy.refl _
  | succ m =>
    have hm := effectMarginal_isDensityMatrix (Nat.succ_pos m) hEp hE0
    rw [eigenvalues₀_congr (by rw [effectPosteriorMean_def]) _
      (isDensityMatrix_posteriorAffine (m + 1) hm).isHermitian]
    exact majorizedBy_eigenvalues_muHW_of_isDensityMatrix (m + 1) hm ψ

/-- Pointwise entropy lower bound `S((n + d)⁻¹ (I + n ρ)) ≥ S(μ_hw(ψ))` (`main.tex` L1514). -/
theorem vonNeumannEntropy_muHW_le_of_isDensityMatrix (n : ℕ) {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] {ρ : Matrix ι ι ℂ} (hρ : ρ.IsDensityMatrix) (ψ : ℙ ℂ (ι → ℂ)) :
    (muHW n ψ).vonNeumannEntropy ≤ (((n + (Fintype.card ι : ℝ))⁻¹ : ℝ) •
      ((1 : Matrix ι ι ℂ) + (n : ℝ) • ρ)).vonNeumannEntropy := by
  have hMρ := isDensityMatrix_posteriorAffine n hρ; have hhw := muHW_isDensityMatrix n ψ
  have hkar := (majorizedBy_eigenvalues_muHW_of_isDensityMatrix n hρ ψ).sum_comp_ge_of_concaveOn
    Real.concaveOn_negMulLog fun k ↦ Set.mem_Ici.mpr (hhw.posSemidef.eigenvalues₀_nonneg k)
  have hS {M : Matrix ι ι ℂ} (hM : M.IsHermitian) : M.vonNeumannEntropy = ∑ k : Fin
      (Fintype.card ι), Real.negMulLog (hM.eigenvalues₀ k) := by
    rw [hM.vonNeumannEntropy_eq_sum_negMulLog,
      ← Equiv.sum_comp (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι)))]
    simp_rw [hM.eigenvalues_apply_equivOfCardEq]
  rwa [← hS hhw.isHermitian, ← hS hMρ.isHermitian] at hkar

/-- Pointwise entropy lower bound `S(μ_E) ≥ S(μ_hw(ψ))` (`main.tex` L1514-1519). -/
theorem vonNeumannEntropy_muHW_le_effectPosteriorMean {n : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] {E : Matrix (Fin n → ι) (Fin n → ι) ℂ} (hEp : E.PosSemidef) (hE0 : E ≠ 0)
    (ψ : ℙ ℂ (ι → ℂ)) :
    (muHW n ψ).vonNeumannEntropy ≤ (effectPosteriorMean n E).vonNeumannEntropy := by
  cases n with
  | zero => simp
  | succ m =>
    simpa only [effectPosteriorMean_def] using vonNeumannEntropy_muHW_le_of_isDensityMatrix
      (m + 1) (effectMarginal_isDensityMatrix (Nat.succ_pos m) hEp hE0) ψ

/-- **Lemma (Pointwise entropy lower bound for arbitrary effects)**
(`lem:global_pointwise_entropy_lower_bound`, `main.tex` L1502-1554): for any nonzero positive
effect `E` and any projective ray `ψ`, `λ(μ_E) ≺ λ(μ_hw(ψ))`, `S(μ_E) ≥ S(μ_hw(ψ))`, and
`S(μ_hw(ψ))` is independent of `ψ`. -/
theorem lem_global_pointwise_entropy_lower_bound {n : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] {E : Matrix (Fin n → ι) (Fin n → ι) ℂ} (hEp : E.PosSemidef) (hE0 : E ≠ 0)
    (ψ : ℙ ℂ (ι → ℂ)) :
    TauCeti.MajorizedBy (effectPosteriorMean_isDensityMatrix hEp hE0).isHermitian.eigenvalues₀
        (muHW_isDensityMatrix n ψ).isHermitian.eigenvalues₀ ∧
      (muHW n ψ).vonNeumannEntropy ≤ (effectPosteriorMean n E).vonNeumannEntropy ∧
      ∀ φ : ℙ ℂ (ι → ℂ), (muHW n φ).vonNeumannEntropy = (muHW n ψ).vonNeumannEntropy :=
  ⟨majorizedBy_eigenvalues_muHW hEp hE0 ψ,
    vonNeumannEntropy_muHW_le_effectPosteriorMean hEp hE0 ψ,
    fun φ ↦ vonNeumannEntropy_muHW_independent n φ ψ⟩

end PointwiseMajorization

end Papers.arxiv_2609_10072
