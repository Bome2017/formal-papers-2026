module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayanava Dasgupta, Naqueeb Ahmad Warsi,
   Premanshu Chatterjee, "Uniqueness, Cramér-Rao Efficiency and Concentration Bounds for Quantum
   U-Statistics", arXiv:2609.08745 (v1), https://arxiv.org/abs/2609.08745. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.FrankRouthHurwitz.Matrix
public import PaperLib.Analysis.Matrix.ContinuousLyapunov
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2609_08745.PolyExamples
public import TauCeti.Analysis.Matrix.Entropy
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Analysis.Normed.Algebra.MatrixExponential

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Relative Varentropy, Bures `χ²`-Divergence, Purity, and Hilbert-Schmidt Distance

This module formalizes Sections IV-D, IV-E, IV-F, IV-G, and Appendix D of `arXiv:2609.08745v1`
under standard Lean axioms:
1. **Relative Varentropy** (Section IV-D, lines 1174–1194): `relEntropyGrad`,
   `relativeVarentropy`, and `relativeVarentropy_eq_qVar_sub_relativeEntropy`.
2. **Continuous-Time Lyapunov Integral** (`\label{prop:lyapunov}`, lines 1210–1216):
   `exists_exp_norm_decay_of_isComplexHurwitzStable` and `lyapunov_integral_solution`.
3. **Bures `χ²`-Divergence & Inverse SLD Super-Operator** (`\label{def:bures}`, Appendix D):
   `buresOmega`, `buresChi2`, `buresChi2_eq_diff`, self-adjointness `trace_mul_buresOmega_comm`,
   gradient derivative `hasDerivAt_buresChi2_trace`, integral representations
   `buresOmega_eq_integral` and `integral_measured_chi2`, spectral coincidences
   `buresOmega_eq_buresOmegaSpectral` and `buresChi2_eq_evalPoly_buresChi2SpectralPoly`, and
   nonnegativity `buresChi2_nonneg`.
4. **Sufficiency & Non-Necessity of Spectral Bounds** (`\label{thm:variance_spectral_bound}`,
   lines 1274–1294): operator-norm, variance, and divergence upper bounds under
   `λ_min(σ) ≥ δ > 0`, and the repaired `n ≥ 3` `2 × 2` counterexample family
   (`buresExRho`, `buresExSigma`, `buresExOmega`) proving `bures_spectral_bound_not_necessary`.
5. **Purity & Hilbert-Schmidt Distance** (Sections IV-F and IV-G):
   `purity`, `hsDist`, polynomial coincidences, and gradient-variance identities.

## Source correspondence & errata

Source: `main.tex` (`arXiv:2609.08745v1`, Sections IV-D–IV-G,
lines 1174–1335, and Appendix D, lines 2196–2252). The `2 × 2` counterexample family in
`thm:variance_spectral_bound` is positive semidefinite for `n ≥ 3` (not `n = 2`), has
off-diagonal `(Ω_{σ_n}(ρ_n))_{01} = 2 / n` (not `1 / n`), and satisfies `χ²_B(ρ_n ‖ σ_n) → 0`
while `Var_{ρ_n}(Ω_{σ_n}(ρ_n)) → 1`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Topology
open scoped ComplexOrder Matrix MatrixOrder

namespace Papers.arxiv_2609_08745

section ExpDerivHelpers

open scoped Matrix.Norms.Operator

private lemma continuous_exp_smul_matrix_complex {d : Type*} [Fintype d] [DecidableEq d]
    (A : Matrix d d ℂ) :
    Continuous fun τ : ℝ ↦ NormedSpace.exp ((τ : ℂ) • A) := by
  let +nondep : NormedAlgebra ℚ (Matrix d d ℂ) := .restrictScalars ℚ ℝ _
  exact NormedSpace.exp_continuous.comp (Complex.continuous_ofReal.smul continuous_const)

private lemma hasDerivAt_exp_smul_matrix_complex {d : Type*} [Fintype d] [DecidableEq d]
    (A : Matrix d d ℂ) (τ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((s : ℂ) • A))
      (NormedSpace.exp ((τ : ℂ) • A) * A) τ := by
  change HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A)) (NormedSpace.exp (τ • A) * A) τ
  exact hasDerivAt_exp_smul_const (𝕂 := ℝ) A τ

private lemma hasDerivAt_exp_smul_matrix_complex' {d : Type*} [Fintype d] [DecidableEq d]
    (A : Matrix d d ℂ) (τ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((s : ℂ) • A))
      (A * NormedSpace.exp ((τ : ℂ) • A)) τ := by
  change HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A)) (A * NormedSpace.exp (τ • A)) τ
  exact hasDerivAt_exp_smul_const' (𝕂 := ℝ) A τ

private lemma exp_smul_conjTranspose {d : Type*} [Fintype d] [DecidableEq d]
    (A : Matrix d d ℂ) (τ : ℝ) :
    NormedSpace.exp ((τ : ℂ) • Aᴴ) = (NormedSpace.exp ((τ : ℂ) • A))ᴴ := by
  rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]

end ExpDerivHelpers

open scoped Matrix.Norms.L2Operator

section RelativeVarentropy

/-! ### Section IV-D: Relative Varentropy (lines 1174–1194) -/

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Analytical gradient `∇ D(ρ ‖ σ) = log ρ - log σ + 1` of quantum relative entropy
(Section IV-D, line 1181). -/
def relEntropyGrad (ρ σ : Matrix d d ℂ) : Matrix d d ℂ :=
  cfc Real.log ρ - cfc Real.log σ + 1

theorem relEntropyGrad_def (ρ σ : Matrix d d ℂ) :
    relEntropyGrad ρ σ = cfc Real.log ρ - cfc Real.log σ + 1 := rfl

theorem isHermitian_relEntropyGrad (ρ σ : Matrix d d ℂ) : (relEntropyGrad ρ σ).IsHermitian := by
  have h1 : (cfc Real.log ρ).IsHermitian :=
    Matrix.isHermitian_iff_isSelfAdjoint.mpr IsSelfAdjoint.cfc
  have h2 : (cfc Real.log σ).IsHermitian :=
    Matrix.isHermitian_iff_isSelfAdjoint.mpr IsSelfAdjoint.cfc
  exact (h1.sub h2).add Matrix.isHermitian_one

/-- Relative varentropy `V(ρ ‖ σ) = Var_ρ(∇ D(ρ ‖ σ))` (Section IV-D, line 1190). -/
def relativeVarentropy (ρ σ : Matrix d d ℂ) : ℝ :=
  qVar ρ (relEntropyGrad ρ σ)

theorem relativeVarentropy_def (ρ σ : Matrix d d ℂ) :
    relativeVarentropy ρ σ = qVar ρ (relEntropyGrad ρ σ) := rfl

theorem relativeVarentropy_nonneg {ρ : Matrix d d ℂ} (hρ : ρ.IsDensityMatrix) (σ : Matrix d d ℂ) :
    0 ≤ relativeVarentropy ρ σ :=
  qVar_nonneg hρ (isHermitian_relEntropyGrad ρ σ)

theorem relativeVarentropy_eq_qVar_sub {ρ : Matrix d d ℂ} (hρ : ρ.IsDensityMatrix)
    (σ : Matrix d d ℂ) :
    relativeVarentropy ρ σ = qVar ρ (cfc Real.log ρ - cfc Real.log σ) := by
  rw [relativeVarentropy_def, relEntropyGrad_def]
  have h1 : (1 : Matrix d d ℂ) = (1 : ℝ) • (1 : Matrix d d ℂ) := by simp
  rw [h1]
  exact qVar_add_smul_one hρ.trace (cfc Real.log ρ - cfc Real.log σ) 1

/-- Relative varentropy equals the centered trace variance
`Tr[ρ (log ρ - log σ - D(ρ ‖ σ) I)²]` under the support condition `ker σ ≤ ker ρ`
(Section IV-D, lines 1188–1191). -/
theorem relativeVarentropy_eq_qVar_sub_relativeEntropy {ρ σ : Matrix d d ℂ}
    (hρ : ρ.IsDensityMatrix) (hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin) :
    let dval : ℝ := RCLike.re (ρ * (cfc Real.log ρ - cfc Real.log σ)).trace
    Matrix.relativeEntropy ρ σ = (dval : EReal) ∧
      relativeVarentropy ρ σ = qVar ρ (cfc Real.log ρ - cfc Real.log σ) ∧
      relativeVarentropy ρ σ =
        RCLike.re (ρ * (cfc Real.log ρ - cfc Real.log σ - (dval : ℂ) • 1) ^ 2).trace := by
  intro dval
  have hrel : Matrix.relativeEntropy ρ σ = (dval : EReal) :=
    Matrix.relativeEntropy_of_ker_le hker
  have hqvar : relativeVarentropy ρ σ = qVar ρ (cfc Real.log ρ - cfc Real.log σ) :=
    relativeVarentropy_eq_qVar_sub hρ σ
  have hdval : qExpect ρ (cfc Real.log ρ - cfc Real.log σ) = dval := by
    rw [qExpect_def, Matrix.trace_mul_comm]
  have hcent : relativeVarentropy ρ σ =
      RCLike.re (ρ * (cfc Real.log ρ - cfc Real.log σ - (dval : ℂ) • 1) ^ 2).trace := by
    rw [hqvar, qVar_eq_qExpect_sub_sq hρ, hdval, qExpect_def, Matrix.trace_mul_comm]
    rfl
  exact ⟨hrel, hqvar, hcent⟩

theorem relativeVarentropy_eq_re_trace_sub_toReal_relativeEntropy {ρ σ : Matrix d d ℂ}
    (hρ : ρ.IsDensityMatrix) (hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin) :
    relativeVarentropy ρ σ =
      RCLike.re (ρ * (cfc Real.log ρ - cfc Real.log σ -
        ((Matrix.relativeEntropy ρ σ).toReal : ℂ) • 1) ^ 2).trace := by
  obtain ⟨hrel, _, hcent⟩ := relativeVarentropy_eq_qVar_sub_relativeEntropy hρ hker
  rw [hrel, EReal.toReal_coe]
  exact hcent

end RelativeVarentropy

section ContinuousLyapunovIntegral

/-! ### Continuous-Time Lyapunov Integral (`\label{prop:lyapunov}`, lines 1210–1216) -/

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Exponential `ℓ²`-operator norm decay of `exp (τ • A)` for a complex Hurwitz-stable matrix
`A : Matrix d d ℂ`. -/
theorem exists_exp_norm_decay_of_isComplexHurwitzStable {A : Matrix d d ℂ}
    (hA : A.IsComplexHurwitzStable) :
    ∃ K α : ℝ, 0 < K ∧ 0 < α ∧
      ∀ τ : ℝ, 0 ≤ τ → ‖NormedSpace.exp ((τ : ℂ) • A)‖ ≤ K * Real.exp (-α * τ) := by
  obtain ⟨K₀, α, hK₀, hα, hdecay⟩ := hA.exists_exp_decay
  let C : ℝ := (Real.sqrt (Fintype.card d : ℝ) + 1) * K₀
  have hC : 0 < C := mul_pos (by positivity) hK₀
  refine ⟨C, α, hC, hα, fun t ht ↦ ?_⟩
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  let e : ℝ → d → ℂ := fun s ↦ NormedSpace.exp ((s : ℂ) • A) *ᵥ v.ofLp
  have he : ∀ s : ℝ, HasDerivAt e (A *ᵥ e s) s := fun s ↦ by
    let L : Matrix d d ℂ →L[ℝ] (d → ℂ) :=
      { toFun := fun M ↦ M *ᵥ v.ofLp
        map_add' := fun M N ↦ Matrix.add_mulVec M N v.ofLp
        map_smul' := fun c M ↦ by
          change (c • M) *ᵥ v.ofLp = c • (M *ᵥ v.ofLp)
          rw [Matrix.smul_mulVec]
        cont := continuous_id.matrix_mulVec continuous_const }
    have hAexp := hasDerivAt_exp_smul_matrix_complex' A s
    have hM := (L.hasFDerivAt.comp_hasDerivAt s hAexp)
    refine hM.congr_deriv ?_
    simp [L, e, Matrix.mulVec_mulVec]
  have hbound : ‖e t‖ ≤ K₀ * Real.exp (-α * t) * ‖e 0‖ := hdecay t ht e he
  have he0 : ‖e 0‖ ≤ ‖v‖ := by
    have hv0 : e 0 = v.ofLp := by simp [e]
    rw [hv0, pi_norm_le_iff_of_nonneg (norm_nonneg v)]
    intro i
    exact PiLp.norm_apply_le v i
  have hnorm_sq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (NormedSpace.exp ((t : ℂ) • A)) v‖ ^ 2 ≤
      (Fintype.card d : ℝ) * ‖e t‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ i : d, ‖(Matrix.toEuclideanCLM (𝕜 := ℂ)
        (NormedSpace.exp ((t : ℂ) • A)) v) i‖ ^ 2 ≤ ‖e t‖ ^ 2 := fun i ↦ by
      have hi : (Matrix.toEuclideanCLM (𝕜 := ℂ) (NormedSpace.exp ((t : ℂ) • A)) v) i = e t i := by
        rw [Matrix.ofLp_toEuclideanCLM]
      rw [hi]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (e t) i) 2
    calc ∑ i : d, ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (NormedSpace.exp ((t : ℂ) • A)) v) i‖ ^ 2
        ≤ ∑ _i : d, ‖e t‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (Fintype.card d : ℝ) * ‖e t‖ ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
  have hnorm_le : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (NormedSpace.exp ((t : ℂ) • A)) v‖ ≤
      Real.sqrt (Fintype.card d : ℝ) * ‖e t‖ := by
    have hsq := Real.sqrt_le_sqrt hnorm_sq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (Nat.cast_nonneg _),
      Real.sqrt_sq (norm_nonneg _)] at hsq
  calc ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (NormedSpace.exp ((t : ℂ) • A)) v‖
      ≤ Real.sqrt (Fintype.card d : ℝ) * ‖e t‖ := hnorm_le
    _ ≤ (Real.sqrt (Fintype.card d : ℝ) + 1) * ‖e t‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ ≤ (Real.sqrt (Fintype.card d : ℝ) + 1) * (K₀ * Real.exp (-α * t) * ‖e 0‖) :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
    _ ≤ (Real.sqrt (Fintype.card d : ℝ) + 1) * (K₀ * Real.exp (-α * t) * ‖v‖) := by
        gcongr
    _ = C * Real.exp (-α * t) * ‖v‖ := by dsimp [C]; ring

/-- **Continuous-Time Lyapunov Solution (`\label{prop:lyapunov}`, lines 1210–1216)**:
for any complex Hurwitz-stable matrix `A` and matrix `Q`, the improper integral
`X = ∫ τ in Set.Ioi 0, exp (τ A) Q exp (τ Aᴴ)` converges, uniquely solves `A * X + X * Aᴴ + Q = 0`,
and preserves Hermiticity of `Q`. -/
theorem lyapunov_integral_solution {A : Matrix d d ℂ} (hA : A.IsComplexHurwitzStable)
    (Q : Matrix d d ℂ) :
    let f : ℝ → Matrix d d ℂ :=
      fun τ ↦ NormedSpace.exp ((τ : ℂ) • A) * Q * NormedSpace.exp ((τ : ℂ) • Aᴴ)
    let X : Matrix d d ℂ := ∫ τ in Set.Ioi (0 : ℝ), f τ
    IntegrableOn f (Set.Ioi 0) ∧
      A * X + X * Aᴴ + Q = 0 ∧
      (∀ Y : Matrix d d ℂ, A * Y + Y * Aᴴ + Q = 0 → Y = X) ∧
      (Q.IsHermitian → X.IsHermitian) := by
  intro f X
  obtain ⟨K, α, hK, hα, hdecay⟩ := exists_exp_norm_decay_of_isComplexHurwitzStable hA
  have hf_cont : Continuous f :=
    ((continuous_exp_smul_matrix_complex A).mul continuous_const).mul
      (continuous_exp_smul_matrix_complex Aᴴ)
  have hnorm_bound : ∀ τ : ℝ, 0 ≤ τ → ‖f τ‖ ≤ (K ^ 2 * ‖Q‖) * Real.exp (-(2 * α) * τ) := by
    intro τ hτ
    have hL : ‖NormedSpace.exp ((τ : ℂ) • A)‖ ≤ K * Real.exp (-α * τ) := hdecay τ hτ
    have hR : ‖NormedSpace.exp ((τ : ℂ) • Aᴴ)‖ ≤ K * Real.exp (-α * τ) := by
      rw [exp_smul_conjTranspose, Matrix.l2_opNorm_conjTranspose]; exact hL
    have hexp : Real.exp (-α * τ) * Real.exp (-α * τ) = Real.exp (-(2 * α) * τ) := by
      rw [← Real.exp_add]; congr 1; ring
    calc ‖f τ‖
        ≤ ‖NormedSpace.exp ((τ : ℂ) • A) * Q‖ * ‖NormedSpace.exp ((τ : ℂ) • Aᴴ)‖ :=
            Matrix.l2_opNorm_mul _ _
      _ ≤ (‖NormedSpace.exp ((τ : ℂ) • A)‖ * ‖Q‖) * ‖NormedSpace.exp ((τ : ℂ) • Aᴴ)‖ :=
            mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ ((K * Real.exp (-α * τ)) * ‖Q‖) * (K * Real.exp (-α * τ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hL (norm_nonneg _)) hR (norm_nonneg _)
              (by positivity)
      _ = (K ^ 2 * ‖Q‖) * Real.exp (-(2 * α) * τ) := by rw [← hexp]; ring
  have hf_int : IntegrableOn f (Set.Ioi 0) := by
    have hdom : IntegrableOn (fun τ : ℝ ↦ (K ^ 2 * ‖Q‖) * Real.exp (-(2 * α) * τ)) (Set.Ioi 0) :=
      (integrableOn_exp_mul_Ioi (a := -(2 * α)) (by linarith) 0).const_mul (K ^ 2 * ‖Q‖)
    refine hdom.mono' hf_cont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    exact hnorm_bound τ (le_of_lt hτ)
  let gCLM : Matrix d d ℂ →L[ℝ] Matrix d d ℂ :=
    { toFun := fun M ↦ A * M + M * Aᴴ
      map_add' := fun M N ↦ by rw [Matrix.mul_add, Matrix.add_mul]; abel
      map_smul' := fun c M ↦ by
        simp only [RingHom.id_apply]
        rw [Matrix.mul_smul, Matrix.smul_mul, smul_add]
      cont := (continuous_const.mul continuous_id).add (continuous_id.mul continuous_const) }
  have hf_deriv : ∀ τ : ℝ, HasDerivAt f (gCLM (f τ)) τ := fun τ ↦ by
    have h := ((hasDerivAt_exp_smul_matrix_complex' A τ).mul_const Q).mul
      (hasDerivAt_exp_smul_matrix_complex Aᴴ τ)
    refine h.congr_deriv ?_
    simp only [gCLM, f, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.mul_assoc]
  have hftc : ∀ b : ℝ, gCLM (∫ τ in (0 : ℝ)..b, f τ) = f b - Q := fun b ↦ by
    have hcomm := gCLM.intervalIntegral_comp_comm (hf_cont.intervalIntegrable (μ := volume) 0 b)
    have hderiv_int : IntervalIntegrable (fun τ ↦ gCLM (f τ)) volume 0 b :=
      (gCLM.continuous.comp hf_cont).intervalIntegrable 0 b
    have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hf_deriv τ) hderiv_int
    have hf0 : f 0 = Q := by simp [f]
    rw [← hcomm, hval, hf0]
  have hf_tendsto_zero : Tendsto f atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun τ : ℝ ↦ (K ^ 2 * ‖Q‖) * Real.exp (-(2 * α) * τ)) ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with τ hτ
      exact hnorm_bound τ hτ
    · have harg : Tendsto (fun τ : ℝ ↦ -(2 * α) * τ) atTop atBot :=
        tendsto_id.const_mul_atTop_of_neg (by linarith)
      simpa [mul_zero] using (Real.tendsto_exp_atBot.comp harg).const_mul (K ^ 2 * ‖Q‖)
  have hlhs : Tendsto (fun b : ℝ ↦ gCLM (∫ τ in (0 : ℝ)..b, f τ)) atTop (𝓝 (gCLM X)) :=
    gCLM.continuous.continuousAt.tendsto.comp
      (intervalIntegral_tendsto_integral_Ioi (0 : ℝ) hf_int tendsto_id)
  have hrhs : Tendsto (fun b : ℝ ↦ f b - Q) atTop (𝓝 (-Q)) := by
    simpa [zero_sub] using hf_tendsto_zero.sub tendsto_const_nhds
  have hlhs_eq : (fun b : ℝ ↦ gCLM (∫ τ in (0 : ℝ)..b, f τ)) = fun b : ℝ ↦ f b - Q :=
    funext hftc
  rw [hlhs_eq] at hlhs
  have hsol : A * X + X * Aᴴ + Q = 0 := by
    have h := tendsto_nhds_unique hlhs hrhs
    change A * X + X * Aᴴ = -Q at h
    rw [h, neg_add_cancel]
  have huniq : ∀ Y : Matrix d d ℂ, A * Y + Y * Aᴴ + Q = 0 → Y = X := by
    intro Y hY
    let Z : Matrix d d ℂ := Y - X
    have hZ : A * Z + Z * Aᴴ = 0 := by
      have hsub : (A * Y + Y * Aᴴ + Q) - (A * X + X * Aᴴ + Q) = 0 := by rw [hY, hsol, sub_self]
      have hid : A * Z + Z * Aᴴ = (A * Y + Y * Aᴴ + Q) - (A * X + X * Aᴴ + Q) := by
        dsimp only [Z]; rw [Matrix.mul_sub, Matrix.sub_mul]; abel
      rw [hid, hsub]
    let h : ℝ → Matrix d d ℂ :=
      fun τ ↦ NormedSpace.exp ((τ : ℂ) • A) * Z * NormedSpace.exp ((τ : ℂ) • Aᴴ)
    have hh_deriv : ∀ τ : ℝ, HasDerivAt h 0 τ := fun τ ↦ by
      have hd := ((hasDerivAt_exp_smul_matrix_complex A τ).mul_const Z).mul
        (hasDerivAt_exp_smul_matrix_complex' Aᴴ τ)
      refine hd.congr_deriv ?_
      have hid : (NormedSpace.exp ((τ : ℂ) • A) * A * Z) * NormedSpace.exp ((τ : ℂ) • Aᴴ) +
          NormedSpace.exp ((τ : ℂ) • A) * Z * (Aᴴ * NormedSpace.exp ((τ : ℂ) • Aᴴ)) =
          NormedSpace.exp ((τ : ℂ) • A) * (A * Z + Z * Aᴴ) * NormedSpace.exp ((τ : ℂ) • Aᴴ) := by
        rw [Matrix.mul_add, Matrix.add_mul]; simp only [Matrix.mul_assoc]
      rw [hid, hZ, Matrix.mul_zero, Matrix.zero_mul]
    have hh_const : ∀ τ : ℝ, h τ = h 0 := fun τ ↦
      is_const_of_deriv_eq_zero (fun s ↦ (hh_deriv s).differentiableAt)
        (fun s ↦ (hh_deriv s).deriv) τ 0
    have hh_lim : Tendsto h atTop (𝓝 0) := by
      refine squeeze_zero_norm'
        (a := fun τ : ℝ ↦ (K ^ 2 * ‖Z‖) * Real.exp (-(2 * α) * τ)) ?_ ?_
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with τ hτ
        have hL : ‖NormedSpace.exp ((τ : ℂ) • A)‖ ≤ K * Real.exp (-α * τ) := hdecay τ hτ
        have hR : ‖NormedSpace.exp ((τ : ℂ) • Aᴴ)‖ ≤ K * Real.exp (-α * τ) := by
          rw [exp_smul_conjTranspose, Matrix.l2_opNorm_conjTranspose]; exact hL
        have hexp : Real.exp (-α * τ) * Real.exp (-α * τ) = Real.exp (-(2 * α) * τ) := by
          rw [← Real.exp_add]; congr 1; ring
        calc ‖h τ‖
            ≤ ‖NormedSpace.exp ((τ : ℂ) • A) * Z‖ * ‖NormedSpace.exp ((τ : ℂ) • Aᴴ)‖ :=
                Matrix.l2_opNorm_mul _ _
          _ ≤ (‖NormedSpace.exp ((τ : ℂ) • A)‖ * ‖Z‖) * ‖NormedSpace.exp ((τ : ℂ) • Aᴴ)‖ :=
                mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
          _ ≤ ((K * Real.exp (-α * τ)) * ‖Z‖) * (K * Real.exp (-α * τ)) :=
                mul_le_mul (mul_le_mul_of_nonneg_right hL (norm_nonneg _)) hR (norm_nonneg _)
                  (by positivity)
          _ = (K ^ 2 * ‖Z‖) * Real.exp (-(2 * α) * τ) := by rw [← hexp]; ring
      · have harg : Tendsto (fun τ : ℝ ↦ -(2 * α) * τ) atTop atBot :=
          tendsto_id.const_mul_atTop_of_neg (by linarith)
        simpa [mul_zero] using (Real.tendsto_exp_atBot.comp harg).const_mul (K ^ 2 * ‖Z‖)
    have hh0 : h 0 = Z := by simp [h]
    have hZ0 : Z = 0 := tendsto_const_nhds_iff.mp (hh_lim.congr fun τ ↦ by rw [hh_const τ, hh0])
    exact sub_eq_zero.mp hZ0
  have hherm : Q.IsHermitian → X.IsHermitian := fun hQ ↦ by
    have hdag : A * Xᴴ + Xᴴ * Aᴴ + Q = 0 := by
      have h0 := congrArg Matrix.conjTranspose hsol
      simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_zero, hQ.eq] at h0
      rwa [add_comm (Xᴴ * Aᴴ) (A * Xᴴ)] at h0
    exact huniq Xᴴ hdag
  exact ⟨hf_int, hsol, huniq, hherm⟩

end ContinuousLyapunovIntegral

section BuresChi2

/-! ### Section IV-E & Appendix D: Bures `χ²`-Divergence and Inverse SLD Operator -/

variable {d : Type*} [Fintype d]

/-- Inverse symmetric logarithmic derivative (SLD) super-operator `Ω_σ(X)` solving
`(1 / 2) * (σ * Ω_σ(X) + Ω_σ(X) * σ) = X` (`\label{def:bures}`, line 1205). -/
def buresOmega (σ X : Matrix d d ℂ) : Matrix d d ℂ := (2 : ℂ) • Matrix.lyapunovSolve σ X

theorem buresOmega_def (σ X : Matrix d d ℂ) :
    buresOmega σ X = (2 : ℂ) • Matrix.lyapunovSolve σ X := rfl

@[simp, grind =] theorem buresOmega_zero_right (σ : Matrix d d ℂ) : buresOmega σ 0 = 0 := by
  simp [buresOmega_def]

theorem buresOmega_add (σ X Y : Matrix d d ℂ) :
    buresOmega σ (X + Y) = buresOmega σ X + buresOmega σ Y := by
  rw [buresOmega_def, Matrix.lyapunovSolve_add_right, smul_add]; rfl

theorem buresOmega_sub (σ X Y : Matrix d d ℂ) :
    buresOmega σ (X - Y) = buresOmega σ X - buresOmega σ Y := by
  rw [buresOmega_def, sub_eq_add_neg, Matrix.lyapunovSolve_add_right,
    Matrix.lyapunovSolve_neg_right, smul_add, smul_neg, ← sub_eq_add_neg]; rfl

theorem buresOmega_smul (σ : Matrix d d ℂ) (c : ℂ) (X : Matrix d d ℂ) :
    buresOmega σ (c • X) = c • buresOmega σ X := by
  rw [buresOmega_def, Matrix.lyapunovSolve_smul_right, smul_comm]; rfl

theorem buresOmega_lyapunov_eq {σ : Matrix d d ℂ} (hσ : σ.PosDef) (X : Matrix d d ℂ) :
    (1 / 2 : ℂ) • (σ * buresOmega σ X + buresOmega σ X * σ) = X := by
  rw [buresOmega_def, Matrix.mul_smul, Matrix.smul_mul, ← smul_add, smul_smul,
    hσ.mul_lyapunovSolve_add X]; norm_num

theorem buresOmega_eq_of_eq {σ X Y : Matrix d d ℂ} (hσ : σ.PosDef)
    (h : (1 / 2 : ℂ) • (σ * Y + Y * σ) = X) : buresOmega σ X = Y := by
  have h2 : σ * ((2 : ℂ)⁻¹ • Y) + ((2 : ℂ)⁻¹ • Y) * σ = X := by
    have h' := congrArg ((2 : ℂ) • ·) h
    rw [smul_smul, show (2 : ℂ) * (1 / 2 : ℂ) = 1 by norm_num, one_smul] at h'
    have hmul := congrArg ((2 : ℂ)⁻¹ • ·) h'
    rw [smul_add, ← Matrix.mul_smul, ← Matrix.smul_mul] at hmul
    rw [hmul, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]
  rw [buresOmega_def, hσ.lyapunovSolve_eq_of_eq h2, smul_smul, mul_inv_cancel₀ (by norm_num),
    one_smul]

theorem buresOmega_self [DecidableEq d] {σ : Matrix d d ℂ} (hσ : σ.PosDef) :
    buresOmega σ σ = 1 :=
  buresOmega_eq_of_eq hσ (by rw [Matrix.mul_one, Matrix.one_mul, ← two_smul ℂ, smul_smul]; norm_num)

theorem isHermitian_buresOmega {σ X : Matrix d d ℂ} (hσ : σ.PosDef) (hX : X.IsHermitian) :
    (buresOmega σ X).IsHermitian := by
  rw [Matrix.IsHermitian, buresOmega_def, Matrix.conjTranspose_smul,
    (hσ.isHermitian_lyapunovSolve_of_isHermitian hX).eq]; simp

/-- Bures `χ²`-divergence `χ²_B(ρ ‖ σ) = Re Tr[ρ Ω_σ(ρ)] - 1` (`\label{def:bures}`,
line 1203). -/
def buresChi2 (ρ σ : Matrix d d ℂ) : ℝ := RCLike.re (ρ * buresOmega σ ρ).trace - 1

theorem buresChi2_def (ρ σ : Matrix d d ℂ) :
    buresChi2 ρ σ = RCLike.re (ρ * buresOmega σ ρ).trace - 1 := rfl

/-- Equivalent centered form `χ²_B(ρ ‖ σ) = Re Tr[(ρ - σ) Ω_σ(ρ - σ)]` (`\label{def:bures}`,
line 1203). -/
theorem buresChi2_eq_diff {ρ σ : Matrix d d ℂ} (hσ : σ.PosDef)
    (hρtr : ρ.trace = 1) (hσtr : σ.trace = 1) :
    buresChi2 ρ σ = RCLike.re ((ρ - σ) * buresOmega σ (ρ - σ)).trace := by
  classical
  have htr_sig : (σ * buresOmega σ ρ).trace = 1 := by
    have hlyap : (σ * buresOmega σ ρ + buresOmega σ ρ * σ).trace = (2 : ℂ) * ρ.trace := by
      have h := congrArg (fun M : Matrix d d ℂ ↦ ((2 : ℂ) • M).trace) (buresOmega_lyapunov_eq hσ ρ)
      simpa [smul_smul, Matrix.trace_smul] using h
    rw [Matrix.trace_add, Matrix.trace_mul_comm (buresOmega σ ρ) σ, ← two_mul, hρtr] at hlyap
    exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) hlyap
  have htr_eq : ((ρ - σ) * buresOmega σ (ρ - σ)).trace = (ρ * buresOmega σ ρ).trace - 1 := by
    rw [buresOmega_sub, buresOmega_self hσ, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul,
      Matrix.mul_one, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub,
      hρtr, hσtr, htr_sig]
    ring
  rw [buresChi2_def, htr_eq, map_sub, RCLike.one_re]

/-- Self-adjointness of `Ω_σ` under the Hilbert-Schmidt pairing (lines 1256–1262):
`Tr[A Ω_σ(B)] = Tr[Ω_σ(A) B]`. -/
theorem trace_mul_buresOmega_comm {σ : Matrix d d ℂ} (hσ : σ.PosDef) (A B : Matrix d d ℂ) :
    (A * buresOmega σ B).trace = (buresOmega σ A * B).trace := by
  let X := buresOmega σ A
  let Y := buresOmega σ B
  have hA : A = (1 / 2 : ℂ) • (σ * X + X * σ) := (buresOmega_lyapunov_eq hσ A).symm
  have hB : B = (1 / 2 : ℂ) • (σ * Y + Y * σ) := (buresOmega_lyapunov_eq hσ B).symm
  calc (A * buresOmega σ B).trace
      = ((1 / 2 : ℂ) • (σ * X + X * σ) * Y).trace := by rw [← hA]
    _ = (1 / 2 : ℂ) * ((σ * (X * Y)).trace + (X * (σ * Y)).trace) := by
          rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Matrix.add_mul, Matrix.trace_add,
            Matrix.mul_assoc σ X Y, Matrix.mul_assoc X σ Y]
    _ = (1 / 2 : ℂ) * ((X * (Y * σ)).trace + (X * (σ * Y)).trace) := by
          rw [Matrix.trace_mul_comm σ (X * Y), Matrix.mul_assoc X Y σ]
    _ = (X * ((1 / 2 : ℂ) • (σ * Y + Y * σ))).trace := by
          rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_add, Matrix.trace_add,
            add_comm (X * (σ * Y)).trace, ← Matrix.mul_assoc X σ Y, ← Matrix.mul_assoc X Y σ]
    _ = (buresOmega σ A * B).trace := by rw [← hB]

/-- Directional complex trace derivative of Bures `χ²`-divergence:
`∇ χ²_B(ρ ‖ σ) = 2 • Ω_σ(ρ)` (lines 1251–1266). -/
theorem hasDerivAt_buresChi2_trace {σ : Matrix d d ℂ} (hσ : σ.PosDef) (ρ X : Matrix d d ℂ) :
    HasDerivAt (fun s : ℝ ↦ ((ρ + (s : ℂ) • X) * buresOmega σ (ρ + (s : ℂ) • X)).trace - 1)
      (((2 : ℂ) • buresOmega σ ρ * X).trace) 0 := by
  have hfn : (fun s : ℝ ↦ ((ρ + (s : ℂ) • X) * buresOmega σ (ρ + (s : ℂ) • X)).trace - 1) =
      fun s : ℝ ↦ ((ρ * buresOmega σ ρ).trace - 1) +
        (s : ℂ) * ((2 : ℂ) • buresOmega σ ρ * X).trace +
        (s : ℂ) ^ 2 * (X * buresOmega σ X).trace := by
    funext s
    rw [buresOmega_add, buresOmega_smul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_add,
      Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      trace_mul_buresOmega_comm hσ ρ X, Matrix.trace_mul_comm X (buresOmega σ ρ),
      Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    ring
  rw [hfn]
  have hs : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 0 := (hasDerivAt_id (0 : ℝ)).ofReal_comp
  have hlin := (hs.mul_const (((2 : ℂ) • buresOmega σ ρ * X).trace)).const_add
    ((ρ * buresOmega σ ρ).trace - 1)
  have hquad := (hs.pow 2).mul_const (X * buresOmega σ X).trace
  convert hlin.add hquad using 1
  simp

theorem hasDerivAt_buresChi2 {σ : Matrix d d ℂ} (hσ : σ.PosDef) (ρ X : Matrix d d ℂ) :
    HasDerivAt (fun s : ℝ ↦ buresChi2 (ρ + (s : ℂ) • X) σ)
      (RCLike.re (((2 : ℂ) • buresOmega σ ρ * X).trace)) 0 := by
  have hfd := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_buresChi2_trace hσ ρ X)
  refine hfd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
  simp [buresChi2_def]

theorem buresChi2TraceGrad_unique {σ ρ G : Matrix d d ℂ} (hσ : σ.PosDef)
    (hderiv : ∀ X : Matrix d d ℂ, X.IsHermitian →
      HasDerivAt (fun s : ℝ ↦ ((ρ + (s : ℂ) • X) * buresOmega σ (ρ + (s : ℂ) • X)).trace - 1)
        ((G * X).trace) 0) :
    G = (2 : ℂ) • buresOmega σ ρ := by
  refine eq_of_forall_isHermitian_trace_mul_eq fun X hX ↦ ?_
  exact (hderiv X hX).unique (hasDerivAt_buresChi2_trace hσ ρ X)

theorem buresChi2Grad_unique {σ ρ G : Matrix d d ℂ} (hσ : σ.PosDef) (hρ : ρ.IsHermitian)
    (hG : G.IsHermitian)
    (hderiv : ∀ X : Matrix d d ℂ, X.IsHermitian →
      HasDerivAt (fun s : ℝ ↦ buresChi2 (ρ + (s : ℂ) • X) σ) (RCLike.re (G * X).trace) 0) :
    G = (2 : ℂ) • buresOmega σ ρ := by
  have hOm : ((2 : ℂ) • buresOmega σ ρ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, (isHermitian_buresOmega hσ hρ).eq]
    simp
  let X : Matrix d d ℂ := G - (2 : ℂ) • buresOmega σ ρ
  have hX : X.IsHermitian := hG.sub hOm
  have huniq : RCLike.re (G * X).trace = RCLike.re (((2 : ℂ) • buresOmega σ ρ * X).trace) :=
    (hderiv X hX).unique (hasDerivAt_buresChi2 hσ ρ X)
  have hzero : RCLike.re (Xᴴ * X).trace = 0 := by
    have hmul : RCLike.re (X * X).trace = 0 := by
      dsimp only [X]
      rw [Matrix.sub_mul, Matrix.trace_sub, map_sub, huniq, sub_self]
    rwa [hX.eq]
  have hsum : ∑ i : d, ∑ j : d, ‖X j i‖ ^ 2 = 0 := by
    rw [← hzero]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      map_sum, RCLike.re_eq_complex_re]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hX0 : X = 0 := by
    ext j i
    have hi : ∑ j' : d, ‖X j' i‖ ^ 2 = 0 :=
      Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        |>.mp hsum i (Finset.mem_univ i)
    have hj : ‖X j i‖ ^ 2 = 0 :=
      Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ sq_nonneg _) |>.mp hi j (Finset.mem_univ j)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hj)
  exact sub_eq_zero.mp hX0

theorem neg_isComplexHurwitzStable_of_posDef [DecidableEq d] {σ : Matrix d d ℂ} (hσ : σ.PosDef) :
    (-σ).IsComplexHurwitzStable := by
  rw [Matrix.isComplexHurwitzStable_iff_forall_eigenvector]
  intro z v hv hmv
  have hσv : σ *ᵥ v = (-z) • v := by
    rw [Matrix.neg_mulVec] at hmv
    simpa [neg_smul] using congrArg (-·) hmv
  have hpos := hσ.re_dotProduct_pos hv
  have hnorm_pos : 0 < ∑ i : d, ‖v i‖ ^ 2 := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
    refine Finset.sum_pos' (fun i _ ↦ sq_nonneg (‖v i‖))
      ⟨i₀, Finset.mem_univ i₀, sq_pos_iff.mpr (norm_ne_zero_iff.mpr hi₀)⟩
  have hdot : star v ⬝ᵥ v = ((∑ i : d, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Complex.conj_mul', Complex.ofReal_pow]
  have hre : RCLike.re (star v ⬝ᵥ (σ *ᵥ v)) = -z.re * ∑ i : d, ‖v i‖ ^ 2 := by
    rw [hσv, dotProduct_smul, hdot, smul_eq_mul, RCLike.re_eq_complex_re, mul_comm,
      Complex.re_ofReal_mul, Complex.neg_re]
    ring
  rw [hre] at hpos
  linarith [pos_of_mul_pos_left hpos hnorm_pos.le]

/-- Appendix D integral representation of the inverse SLD super-operator
(lines 2213 and 2231): `Ω_σ(ρ) = 2 ∫_0^∞ e^{-τ σ} ρ e^{-τ σ} dτ`. -/
theorem buresOmega_eq_integral [DecidableEq d] {σ : Matrix d d ℂ} (hσ : σ.PosDef)
    (ρ : Matrix d d ℂ) :
    buresOmega σ ρ =
      (2 : ℂ) • ∫ τ in Set.Ioi (0 : ℝ),
        NormedSpace.exp (-(τ : ℂ) • σ) * ρ * NormedSpace.exp (-(τ : ℂ) • σ) := by
  obtain ⟨_, hsol, _, _⟩ := lyapunov_integral_solution (neg_isComplexHurwitzStable_of_posDef hσ) ρ
  set I : Matrix d d ℂ := ∫ τ in Set.Ioi (0 : ℝ),
    NormedSpace.exp ((τ : ℂ) • (-σ)) * ρ * NormedSpace.exp ((τ : ℂ) • (-σ)ᴴ)
  have hI_eq : I = ∫ τ in Set.Ioi (0 : ℝ),
      NormedSpace.exp (-(τ : ℂ) • σ) * ρ * NormedSpace.exp (-(τ : ℂ) • σ) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ ?_
    rw [Matrix.conjTranspose_neg, hσ.isHermitian.eq, smul_neg, neg_smul]
  have hlyap : σ * I + I * σ = ρ := by
    have hsol' : -(σ * I + I * σ) + ρ = 0 := by
      rw [← hsol]
      simp [Matrix.conjTranspose_neg, hσ.isHermitian.eq]
      abel
    exact neg_add_eq_zero.mp hsol'
  rw [← hI_eq, buresOmega_def, hσ.lyapunovSolve_eq_of_eq hlyap]

/-- **Lemma (`\label{lem:integral_measured_chi2}`, line 1224)**:
`χ²_B(ρ ‖ σ) = 2 ∫_0^∞ Tr[(ρ e^{-τ σ})²] dτ - 1`. -/
theorem integral_measured_chi2 [DecidableEq d] {σ : Matrix d d ℂ} (hσ : σ.PosDef)
    (ρ : Matrix d d ℂ) :
    buresChi2 ρ σ =
      2 * (∫ τ in Set.Ioi (0 : ℝ),
        RCLike.re ((ρ * NormedSpace.exp (-(τ : ℂ) • σ)) ^ 2).trace) - 1 := by
  obtain ⟨hint, _, _, _⟩ := lyapunov_integral_solution (neg_isComplexHurwitzStable_of_posDef hσ) ρ
  have hint' : IntegrableOn (fun τ : ℝ ↦
      NormedSpace.exp (-(τ : ℂ) • σ) * ρ * NormedSpace.exp (-(τ : ℂ) • σ)) (Set.Ioi 0) := by
    refine hint.congr_fun (fun τ _ ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [Matrix.conjTranspose_neg, hσ.isHermitian.eq, smul_neg, neg_smul]
  let T : Matrix d d ℂ →L[ℝ] ℝ :=
    { toFun := fun M ↦ RCLike.re (ρ * M).trace
      map_add' := fun M N ↦ by rw [Matrix.mul_add, Matrix.trace_add, map_add]
      map_smul' := fun c M ↦ by
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [Matrix.mul_smul, Matrix.trace_smul, RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul]
      cont := RCLike.continuous_re.comp ((continuous_const.mul continuous_id).matrix_trace) }
  have hcomm := T.integral_comp_comm hint'
  have h2 : (2 : ℂ) • ∫ τ in Set.Ioi (0 : ℝ),
      NormedSpace.exp (-(τ : ℂ) • σ) * ρ * NormedSpace.exp (-(τ : ℂ) • σ) =
      (2 : ℝ) • ∫ τ in Set.Ioi (0 : ℝ),
        NormedSpace.exp (-(τ : ℂ) • σ) * ρ * NormedSpace.exp (-(τ : ℂ) • σ) := rfl
  rw [buresChi2_def, buresOmega_eq_integral hσ ρ, h2]
  change T ((2 : ℝ) • ∫ τ in Set.Ioi (0 : ℝ), _) - 1 = _
  rw [map_smul, smul_eq_mul, ← hcomm]
  congr 1; congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ ?_
  change RCLike.re (ρ * (NormedSpace.exp (-(τ : ℂ) • σ) * ρ *
    NormedSpace.exp (-(τ : ℂ) • σ))).trace = _
  rw [sq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc (ρ * _)]

private lemma exp_neg_smul_eq_spectral_diagonal [DecidableEq d] {σ : Matrix d d ℂ}
    (hσ : σ.PosDef) (τ : ℝ) :
    NormedSpace.exp (-(τ : ℂ) • σ) =
      (hσ.isHermitian.eigenvectorUnitary : Matrix d d ℂ) *
        Matrix.diagonal (fun i : d ↦ (Real.exp (-τ * hσ.isHermitian.eigenvalues i) : ℂ)) *
        (hσ.isHermitian.eigenvectorUnitary : Matrix d d ℂ)ᴴ := by
  let U := hσ.isHermitian.eigenvectorUnitary
  have hspec :
      σ = (U : Matrix d d ℂ) * Matrix.diagonal (RCLike.ofReal ∘ hσ.isHermitian.eigenvalues) *
        (U : Matrix d d ℂ)ᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hσ.isHermitian.spectral_theorem
  have harg :
      -(τ : ℂ) • σ = (U : Matrix d d ℂ) *
        Matrix.diagonal (fun i : d ↦ ((-τ * hσ.isHermitian.eigenvalues i : ℝ) : ℂ)) *
        (U : Matrix d d ℂ)ᴴ := by
    conv_lhs => rw [hspec]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
    congr 1; congr 1; ext i j
    by_cases hij : i = j
    · subst hij; simp [Matrix.diagonal_apply_eq]
    · simp [Matrix.diagonal_apply_ne _ hij]
  have h1 : (Unitary.toUnits U : Matrix d d ℂ) = U := rfl
  have h2 : (((Unitary.toUnits U)⁻¹ : (Matrix d d ℂ)ˣ) : Matrix d d ℂ) = (U : Matrix d d ℂ)ᴴ := by
    change (↑U⁻¹ : Matrix d d ℂ) = (U : Matrix d d ℂ)ᴴ
    simp [Matrix.star_eq_conjTranspose]
  rw [harg]
  have hconj := Matrix.exp_units_conj (Unitary.toUnits U)
    (Matrix.diagonal (fun i : d ↦ ((-τ * hσ.isHermitian.eigenvalues i : ℝ) : ℂ)))
  rw [h1, h2, Matrix.exp_diagonal, Pi.exp_def] at hconj
  have hexp (x : ℝ) : NormedSpace.exp (x : ℂ) = (Real.exp x : ℂ) := RCLike.exp_ofReal x
  simpa only [U, hexp] using hconj

/-- Spectral decomposition of `exp (-τ • σ)` in terms of `buresSpectralProj hσ` (line 2234). -/
theorem exp_neg_smul_eq_sum_buresSpectralProj [DecidableEq d] {σ : Matrix d d ℂ} (hσ : σ.PosDef)
    (τ : ℝ) :
    NormedSpace.exp (-(τ : ℂ) • σ) =
      ∑ i : d, (Real.exp (-τ * hσ.isHermitian.eigenvalues i) : ℂ) • buresSpectralProj hσ i := by
  rw [exp_neg_smul_eq_spectral_diagonal hσ τ]
  have hdiag : (Matrix.diagonal fun i : d ↦ (Real.exp (-τ * hσ.isHermitian.eigenvalues i) : ℂ)) =
      ∑ i : d, (Real.exp (-τ * hσ.isHermitian.eigenvalues i) : ℂ) • Matrix.single i i (1 : ℂ) := by
    ext a b
    simp only [Matrix.diagonal_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply,
      smul_eq_mul]
    by_cases hab : a = b
    · subst hab
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        Finset.sum_eq_single a (fun i _ hi ↦ by simp [hi]) (by simp)]
      simp
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hab, Finset.sum_eq_zero]
      intro i _; by_cases hia : i = a <;> simp [hia, hab]
  rw [hdiag, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, buresSpectralProj_def]

/-- **Corollary (`\label{cor:spectral_omega}`, line 1238)**:
`Ω_σ(ρ) = ∑_{x,y} (2 / (λ_x + λ_y)) |x⟩⟨x| ρ |y⟩⟨y|`. -/
theorem buresOmega_eq_buresOmegaSpectral [DecidableEq d] {σ : Matrix d d ℂ} (hσ : σ.PosDef)
    (ρ : Matrix d d ℂ) :
    buresOmega σ ρ = buresOmegaSpectral hσ ρ := by
  rw [buresOmega_eq_integral hσ ρ, buresOmegaSpectral_def]
  let g (x y : d) (τ : ℝ) : Matrix d d ℂ :=
    (Real.exp (-(hσ.isHermitian.eigenvalues x + hσ.isHermitian.eigenvalues y) * τ) : ℂ) •
      (buresSpectralProj hσ x * ρ * buresSpectralProj hσ y)
  have hintegrand : ∀ τ : ℝ,
      NormedSpace.exp (-(τ : ℂ) • σ) * ρ * NormedSpace.exp (-(τ : ℂ) • σ) =
        ∑ x : d, ∑ y : d, g x y τ := fun τ ↦ by
    rw [exp_neg_smul_eq_sum_buresSpectralProj hσ τ, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    congr 1
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    congr 2; ring
  have hg_int (x y : d) : IntegrableOn (g x y) (Set.Ioi 0) := by
    have hpos : 0 < hσ.isHermitian.eigenvalues x + hσ.isHermitian.eigenvalues y :=
      add_pos (hσ.eigenvalues_pos x) (hσ.eigenvalues_pos y)
    have hreal : IntegrableOn
        (fun τ : ℝ ↦ Real.exp (-(hσ.isHermitian.eigenvalues x + hσ.isHermitian.eigenvalues y) * τ))
        (Set.Ioi 0) := integrableOn_exp_mul_Ioi (by linarith) 0
    have hsc : IntegrableOn (fun τ : ℝ ↦
        ((Real.exp (-(hσ.isHermitian.eigenvalues x + hσ.isHermitian.eigenvalues y) * τ) : ℝ) : ℂ))
        (Set.Ioi 0) := Complex.ofRealCLM.integrable_comp hreal
    exact hsc.smul_const (buresSpectralProj hσ x * ρ * buresSpectralProj hσ y)
  have hsum_int : ∀ x ∈ (Finset.univ : Finset d),
      IntegrableOn (fun τ ↦ ∑ y : d, g x y τ) (Set.Ioi 0) := fun x _ ↦
    integrable_finsetSum Finset.univ fun y _ ↦ hg_int x y
  have hI : (∫ τ in Set.Ioi (0 : ℝ),
      NormedSpace.exp (-(τ : ℂ) • σ) * ρ * NormedSpace.exp (-(τ : ℂ) • σ)) =
      ∑ x : d, ∑ y : d, ∫ τ in Set.Ioi (0 : ℝ), g x y τ := by
    rw [setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ hintegrand τ,
      MeasureTheory.integral_finsetSum Finset.univ hsum_int]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    exact MeasureTheory.integral_finsetSum Finset.univ fun y _ ↦ hg_int x y
  rw [hI, Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hpos : 0 < hσ.isHermitian.eigenvalues x + hσ.isHermitian.eigenvalues y :=
    add_pos (hσ.eigenvalues_pos x) (hσ.eigenvalues_pos y)
  have hint_real :
      (∫ τ in Set.Ioi (0 : ℝ),
        Real.exp (-(hσ.isHermitian.eigenvalues x + hσ.isHermitian.eigenvalues y) * τ)) =
        (hσ.isHermitian.eigenvalues x + hσ.isHermitian.eigenvalues y)⁻¹ := by
    rw [integral_exp_mul_Ioi (by linarith) 0, mul_zero, Real.exp_zero, neg_div_neg_eq, one_div]
  have hint_c : (∫ τ in Set.Ioi (0 : ℝ),
      ((Real.exp (-(hσ.isHermitian.eigenvalues x + hσ.isHermitian.eigenvalues y) * τ) : ℝ) : ℂ)) =
      (((hσ.isHermitian.eigenvalues x + hσ.isHermitian.eigenvalues y : ℝ) : ℂ)⁻¹) := by
    have hclm := Complex.ofRealCLM.integral_comp_comm (integrableOn_exp_mul_Ioi (a :=
      -(hσ.isHermitian.eigenvalues x + hσ.isHermitian.eigenvalues y)) (by linarith) 0)
    change (∫ τ in Set.Ioi (0 : ℝ), Complex.ofRealCLM
      (Real.exp (-(hσ.isHermitian.eigenvalues x + hσ.isHermitian.eigenvalues y) * τ))) = _
    rw [hclm, Complex.ofRealCLM_apply, hint_real, Complex.ofReal_inv]
  have hsmul_int : (∫ τ in Set.Ioi (0 : ℝ), g x y τ) =
      ((hσ.isHermitian.eigenvalues x + hσ.isHermitian.eigenvalues y : ℝ) : ℂ)⁻¹ •
        (buresSpectralProj hσ x * ρ * buresSpectralProj hσ y) := by
    have h := integral_smul_const (μ := volume.restrict (Set.Ioi (0 : ℝ)))
      (fun τ : ℝ ↦
        (Real.exp (-(hσ.isHermitian.eigenvalues x + hσ.isHermitian.eigenvalues y) * τ) : ℂ))
      (buresSpectralProj hσ x * ρ * buresSpectralProj hσ y)
    rw [h, hint_c]
  rw [hsmul_int, smul_smul]

/-- Bures `χ²`-divergence coincides with the polynomial functional `buresChi2SpectralPoly`. -/
theorem buresChi2_eq_evalPoly_buresChi2SpectralPoly [DecidableEq d] {σ : Matrix d d ℂ}
    (hσ : σ.PosDef) (ρ : Matrix d d ℂ) :
    buresChi2 ρ σ = RCLike.re (evalPoly (buresChi2SpectralPoly σ hσ) ρ) := by
  rw [buresChi2_def, buresOmega_eq_buresOmegaSpectral hσ ρ, buresOmegaSpectral_def,
    evalPoly_buresChi2SpectralPoly hσ ρ, Matrix.mul_sum, Matrix.trace_sum]
  have htr : (∑ x : d, (ρ * ∑ y : d, ((2 : ℂ) *
      ((hσ.isHermitian.eigenvalues x + hσ.isHermitian.eigenvalues y : ℝ) : ℂ)⁻¹) •
        (buresSpectralProj hσ x * ρ * buresSpectralProj hσ y)).trace) =
      ∑ x : d, ∑ y : d, (2 : ℂ) *
        ((hσ.isHermitian.eigenvalues x + hσ.isHermitian.eigenvalues y : ℝ) : ℂ)⁻¹ *
        (buresSpectralProj hσ x * ρ * buresSpectralProj hσ y * ρ).trace := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Matrix.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      Matrix.trace_mul_comm ρ (buresSpectralProj hσ x * ρ * buresSpectralProj hσ y)]
  rw [htr, map_sub, RCLike.one_re]

theorem buresChi2_nonneg {ρ σ : Matrix d d ℂ} (hσ : σ.PosDef) (hρ : ρ.IsHermitian)
    (hρtr : ρ.trace = 1) (hσtr : σ.trace = 1) : 0 ≤ buresChi2 ρ σ := by
  classical
  rw [buresChi2_eq_diff hσ hρtr hσtr, buresOmega_eq_buresOmegaSpectral hσ (ρ - σ),
    buresOmegaSpectral_def, Matrix.mul_sum, Matrix.trace_sum, map_sum]
  refine Finset.sum_nonneg fun x _ ↦ ?_
  rw [Matrix.mul_sum, Matrix.trace_sum, map_sum]
  refine Finset.sum_nonneg fun y _ ↦ ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    Matrix.trace_mul_comm (ρ - σ) (buresSpectralProj hσ x * (ρ - σ) * buresSpectralProj hσ y),
    trace_buresSpectralProj_mul_eq_normSq hσ (hρ.sub hσ.isHermitian) x y]
  have hw : (2 : ℂ) * ((hσ.isHermitian.eigenvalues x + hσ.isHermitian.eigenvalues y : ℝ) : ℂ)⁻¹ =
      (((2 * (hσ.isHermitian.eigenvalues x + hσ.isHermitian.eigenvalues y)⁻¹ : ℝ) : ℂ)) := by
    push_cast; rfl
  rw [hw, ← Complex.ofReal_mul, RCLike.re_eq_complex_re, Complex.ofReal_re]
  exact mul_nonneg
    (mul_nonneg zero_le_two
      (inv_nonneg.mpr (add_pos (hσ.eigenvalues_pos x) (hσ.eigenvalues_pos y)).le))
    (Complex.normSq_nonneg _)

theorem buresChi2_nonneg_of_isDensityMatrix {ρ σ : Matrix d d ℂ}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) (hσpd : σ.PosDef) :
    0 ≤ buresChi2 ρ σ :=
  buresChi2_nonneg hσpd hρ.isHermitian hρ.trace hσ.trace

end BuresChi2

section SpectralBounds

/-! ### Section IV-E: Sufficiency of Spectral Bounds -/

variable {d : Type*} [Fintype d] [DecidableEq d]

private lemma l2_opNorm_le_one_of_isDensityMatrix {ρ : Matrix d d ℂ} (hρ : ρ.IsDensityMatrix) :
    ‖ρ‖ ≤ 1 := by
  have hsum : ∑ i : d, hρ.isHermitian.eigenvalues i = 1 := by
    have h := congrArg Complex.re hρ.isHermitian.trace_eq_sum_eigenvalues
    rw [hρ.trace, Complex.one_re, Complex.re_sum] at h
    simpa using h.symm
  rw [hρ.isHermitian.l2_opNorm_eq_norm_eigenvalues, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [Real.norm_of_nonneg (hρ.posSemidef.eigenvalues_nonneg i)]
  calc hρ.isHermitian.eigenvalues i
      ≤ ∑ j : d, hρ.isHermitian.eigenvalues j :=
          Finset.single_le_sum (fun j _ ↦ hρ.posSemidef.eigenvalues_nonneg j) (Finset.mem_univ i)
    _ = 1 := hsum

private lemma norm_trace_density_mul_le_local {ρ : Matrix d d ℂ} (hρ : ρ.IsDensityMatrix)
    (A : Matrix d d ℂ) : ‖(ρ * A).trace‖ ≤ ‖A‖ := by
  let U : Matrix d d ℂ := (hρ.isHermitian.eigenvectorUnitary : Matrix d d ℂ)
  have hspec : ρ = U * Matrix.diagonal (RCLike.ofReal ∘ hρ.isHermitian.eigenvalues) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hρ.isHermitian.spectral_theorem
  have htr : (ρ * A).trace =
      (Matrix.diagonal (RCLike.ofReal ∘ hρ.isHermitian.eigenvalues) * (Uᴴ * A * U)).trace := by
    have htr0 : ρ * A =
        U * Matrix.diagonal (RCLike.ofReal ∘ hρ.isHermitian.eigenvalues) * Uᴴ * A :=
      congrArg (· * A) hspec
    rw [htr0, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm U]
    simp only [Matrix.mul_assoc]
  have hU_le : ‖U‖ ≤ 1 := by
    have hUU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hρ.isHermitian.eigenvectorUnitary
    have hsq : ‖U‖ * ‖U‖ ≤ 1 := by
      rw [← Matrix.l2_opNorm_conjTranspose_mul_self U, hUU]; exact Matrix.l2_opNorm_one_le
    nlinarith [norm_nonneg U]
  have hUh_le : ‖Uᴴ‖ ≤ 1 := by rwa [Matrix.l2_opNorm_conjTranspose]
  have hUAU_le : ‖Uᴴ * A * U‖ ≤ ‖A‖ := calc
    ‖Uᴴ * A * U‖ ≤ ‖Uᴴ * A‖ * ‖U‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖Uᴴ‖ * ‖A‖) * ‖U‖ := mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ (1 * ‖A‖) * 1 :=
      mul_le_mul (mul_le_mul_of_nonneg_right hUh_le (norm_nonneg _)) hU_le (norm_nonneg _)
        (by positivity)
    _ = ‖A‖ := by ring
  have hsum_lam : ∑ i : d, hρ.isHermitian.eigenvalues i = 1 := by
    have h := congrArg Complex.re hρ.isHermitian.trace_eq_sum_eigenvalues
    rw [hρ.trace, Complex.one_re, Complex.re_sum] at h; simpa using h.symm
  rw [htr]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, Function.comp_apply]
  calc ‖∑ i : d, (hρ.isHermitian.eigenvalues i : ℂ) * (Uᴴ * A * U) i i‖
      ≤ ∑ i : d, ‖(hρ.isHermitian.eigenvalues i : ℂ) * (Uᴴ * A * U) i i‖ := norm_sum_le _ _
    _ = ∑ i : d, hρ.isHermitian.eigenvalues i * ‖(Uᴴ * A * U) i i‖ :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (hρ.posSemidef.eigenvalues_nonneg i)]
    _ ≤ ∑ i : d, hρ.isHermitian.eigenvalues i * ‖A‖ :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
          ((Matrix.norm_apply_le_l2_opNorm _ i i).trans hUAU_le)
          (hρ.posSemidef.eigenvalues_nonneg i)
    _ = (∑ i : d, hρ.isHermitian.eigenvalues i) * ‖A‖ := (Finset.sum_mul _ _ _).symm
    _ = ‖A‖ := by rw [hsum_lam, one_mul]

private lemma l2_opNorm_exp_neg_smul_le {σ : Matrix d d ℂ} (hσ : σ.PosDef) {δ : ℝ}
    (heig : ∀ i, δ ≤ hσ.isHermitian.eigenvalues i) {τ : ℝ} (hτ : 0 ≤ τ) :
    ‖NormedSpace.exp (-(τ : ℂ) • σ)‖ ≤ Real.exp (-δ * τ) := by
  let U := hσ.isHermitian.eigenvectorUnitary
  have hU_le : ‖(U : Matrix d d ℂ)‖ ≤ 1 := by
    have hUU : (U : Matrix d d ℂ)ᴴ * (U : Matrix d d ℂ) = 1 :=
      Unitary.coe_star_mul_self hσ.isHermitian.eigenvectorUnitary
    have hsq : ‖(U : Matrix d d ℂ)‖ * ‖(U : Matrix d d ℂ)‖ ≤ 1 := by
      rw [← Matrix.l2_opNorm_conjTranspose_mul_self, hUU]; exact Matrix.l2_opNorm_one_le
    nlinarith [norm_nonneg (U : Matrix d d ℂ)]
  have hUh_le : ‖(U : Matrix d d ℂ)ᴴ‖ ≤ 1 := by rwa [Matrix.l2_opNorm_conjTranspose]
  have hdiag : ‖Matrix.diagonal (fun i : d ↦ (Real.exp (-τ * hσ.isHermitian.eigenvalues i) : ℂ))‖ ≤
      Real.exp (-δ * τ) := by
    rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (Real.exp_nonneg _)]
    intro i
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_exp]
    nlinarith [heig i]
  rw [exp_neg_smul_eq_spectral_diagonal hσ τ]
  calc ‖(U : Matrix d d ℂ) *
        Matrix.diagonal (fun i : d ↦ (Real.exp (-τ * hσ.isHermitian.eigenvalues i) : ℂ)) *
        (U : Matrix d d ℂ)ᴴ‖
      ≤ ‖(U : Matrix d d ℂ) *
          Matrix.diagonal (fun i : d ↦ (Real.exp (-τ * hσ.isHermitian.eigenvalues i) : ℂ))‖ *
          ‖(U : Matrix d d ℂ)ᴴ‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖(U : Matrix d d ℂ)‖ *
          ‖Matrix.diagonal (fun i : d ↦ (Real.exp (-τ * hσ.isHermitian.eigenvalues i) : ℂ))‖) *
          ‖(U : Matrix d d ℂ)ᴴ‖ :=
          mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ (1 * Real.exp (-δ * τ)) * 1 :=
          mul_le_mul (mul_le_mul hU_le hdiag (norm_nonneg _) zero_le_one) hUh_le (norm_nonneg _)
            (by positivity)
    _ = Real.exp (-δ * τ) := by ring

/-- Operator norm bound `‖Ω_σ(ρ)‖ ≤ 1 / δ` when `λ_min(σ) ≥ δ > 0`
(`\label{thm:variance_spectral_bound}`, line 1279). -/
theorem l2_opNorm_buresOmega_le {σ ρ : Matrix d d ℂ} (hσ : σ.PosDef) (hρ : ρ.IsDensityMatrix)
    {δ : ℝ} (hδ : 0 < δ) (heig : ∀ i, δ ≤ hσ.isHermitian.eigenvalues i) :
    ‖buresOmega σ ρ‖ ≤ 1 / δ := by
  obtain ⟨hint, _, _, _⟩ := lyapunov_integral_solution (neg_isComplexHurwitzStable_of_posDef hσ) ρ
  have hint' : IntegrableOn (fun τ : ℝ ↦
      NormedSpace.exp (-(τ : ℂ) • σ) * ρ * NormedSpace.exp (-(τ : ℂ) • σ)) (Set.Ioi 0) := by
    refine hint.congr_fun (fun τ _ ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [Matrix.conjTranspose_neg, hσ.isHermitian.eq, smul_neg, neg_smul]
  have hdom_int : IntegrableOn (fun τ : ℝ ↦ Real.exp (-(2 * δ) * τ)) (Set.Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  have hpoint : ∀ τ ∈ Set.Ioi (0 : ℝ),
      ‖NormedSpace.exp (-(τ : ℂ) • σ) * ρ * NormedSpace.exp (-(τ : ℂ) • σ)‖ ≤
        Real.exp (-(2 * δ) * τ) := by
    intro τ hτ
    have hE := l2_opNorm_exp_neg_smul_le hσ heig (le_of_lt hτ)
    have hρ1 := l2_opNorm_le_one_of_isDensityMatrix hρ
    have hexp : Real.exp (-δ * τ) * Real.exp (-δ * τ) = Real.exp (-(2 * δ) * τ) := by
      rw [← Real.exp_add]; congr 1; ring
    calc ‖NormedSpace.exp (-(τ : ℂ) • σ) * ρ * NormedSpace.exp (-(τ : ℂ) • σ)‖
        ≤ ‖NormedSpace.exp (-(τ : ℂ) • σ) * ρ‖ * ‖NormedSpace.exp (-(τ : ℂ) • σ)‖ :=
            Matrix.l2_opNorm_mul _ _
      _ ≤ (‖NormedSpace.exp (-(τ : ℂ) • σ)‖ * ‖ρ‖) * ‖NormedSpace.exp (-(τ : ℂ) • σ)‖ :=
            mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ (Real.exp (-δ * τ) * 1) * Real.exp (-δ * τ) :=
            mul_le_mul (mul_le_mul hE hρ1 (norm_nonneg _) (Real.exp_nonneg _)) hE (norm_nonneg _)
              (by positivity)
      _ = Real.exp (-(2 * δ) * τ) := by rw [mul_one, hexp]
  have hint_le : ‖∫ τ in Set.Ioi (0 : ℝ),
      NormedSpace.exp (-(τ : ℂ) • σ) * ρ * NormedSpace.exp (-(τ : ℂ) • σ)‖ ≤
      ∫ τ in Set.Ioi (0 : ℝ), Real.exp (-(2 * δ) * τ) := by
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
    exact MeasureTheory.setIntegral_mono_on hint'.norm hdom_int measurableSet_Ioi hpoint
  have hval : (∫ τ in Set.Ioi (0 : ℝ), Real.exp (-(2 * δ) * τ)) = (2 * δ)⁻¹ := by
    rw [integral_exp_mul_Ioi (by linarith) 0, mul_zero, Real.exp_zero, neg_div_neg_eq, one_div]
  rw [buresOmega_eq_integral hσ ρ, norm_smul, Complex.norm_ofNat]
  calc 2 * ‖∫ τ in Set.Ioi (0 : ℝ),
        NormedSpace.exp (-(τ : ℂ) • σ) * ρ * NormedSpace.exp (-(τ : ℂ) • σ)‖
      ≤ 2 * (2 * δ)⁻¹ := mul_le_mul_of_nonneg_left (hint_le.trans_eq hval) zero_le_two
    _ = 1 / δ := by field_simp

/-- Variance bound `Var_ρ(Ω_σ(ρ)) ≤ 1 / δ²` (`\label{thm:variance_spectral_bound}`, line 1280). -/
theorem qVar_buresOmega_le {σ ρ : Matrix d d ℂ} (hσ : σ.PosDef) (hρ : ρ.IsDensityMatrix)
    {δ : ℝ} (hδ : 0 < δ) (heig : ∀ i, δ ≤ hσ.isHermitian.eigenvalues i) :
    qVar ρ (buresOmega σ ρ) ≤ 1 / δ ^ 2 := by
  have hnorm := l2_opNorm_buresOmega_le hσ hρ hδ heig
  calc qVar ρ (buresOmega σ ρ)
      = qExpect ρ (buresOmega σ ρ ^ 2) - (qExpect ρ (buresOmega σ ρ)) ^ 2 := qVar_def _ _
    _ ≤ qExpect ρ (buresOmega σ ρ ^ 2) := sub_le_self _ (sq_nonneg _)
    _ = RCLike.re (ρ * buresOmega σ ρ ^ 2).trace := by rw [qExpect_def, Matrix.trace_mul_comm]
    _ ≤ ‖(ρ * buresOmega σ ρ ^ 2).trace‖ := RCLike.re_le_norm _
    _ ≤ ‖buresOmega σ ρ ^ 2‖ := norm_trace_density_mul_le_local hρ _
    _ ≤ ‖buresOmega σ ρ‖ ^ 2 := by rw [sq, sq]; exact Matrix.l2_opNorm_mul _ _
    _ ≤ (1 / δ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ = 1 / δ ^ 2 := by rw [one_div, inv_pow, one_div]

/-- Gradient variance bound `Var_ρ(2 Ω_σ(ρ)) ≤ 4 / δ²`
(`\label{thm:variance_spectral_bound}`, line 1281). -/
theorem qVar_two_smul_buresOmega_le {σ ρ : Matrix d d ℂ} (hσ : σ.PosDef) (hρ : ρ.IsDensityMatrix)
    {δ : ℝ} (hδ : 0 < δ) (heig : ∀ i, δ ≤ hσ.isHermitian.eigenvalues i) :
    qVar ρ ((2 : ℂ) • buresOmega σ ρ) ≤ 4 / δ ^ 2 := by
  have h2 : (2 : ℂ) • buresOmega σ ρ = (2 : ℝ) • buresOmega σ ρ := rfl
  rw [h2, qVar_smul_real, show (2 : ℝ) ^ 2 = 4 by norm_num]
  calc 4 * qVar ρ (buresOmega σ ρ)
      ≤ 4 * (1 / δ ^ 2) :=
          mul_le_mul_of_nonneg_left (qVar_buresOmega_le hσ hρ hδ heig) (by norm_num)
    _ = 4 / δ ^ 2 := by ring

/-- Divergence upper bound `χ²_B(ρ ‖ σ) ≤ 1 / δ - 1` when `λ_min(σ) ≥ δ > 0`
(`\label{thm:variance_spectral_bound}`, line 1275). -/
theorem buresChi2_le_of_minEigenvalue_ge {σ ρ : Matrix d d ℂ} (hσ : σ.PosDef)
    (hρ : ρ.IsDensityMatrix) {δ : ℝ} (hδ : 0 < δ) (heig : ∀ i, δ ≤ hσ.isHermitian.eigenvalues i) :
    buresChi2 ρ σ ≤ 1 / δ - 1 := by
  rw [buresChi2_def]
  have htr : RCLike.re (ρ * buresOmega σ ρ).trace ≤ ‖buresOmega σ ρ‖ :=
    (RCLike.re_le_norm _).trans (norm_trace_density_mul_le_local hρ _)
  linarith [l2_opNorm_buresOmega_le hσ hρ hδ heig]

/-- Forward implication of Theorem `\label{thm:variance_spectral_bound}`: `λ_min(σ) ≥ δ > 0`
implies uniform bounds on `χ²_B(ρ ‖ σ)` and `Var_ρ(∇ χ²_B(ρ ‖ σ))`. -/
theorem bures_variance_spectral_bound {σ ρ : Matrix d d ℂ} (hσ : σ.PosDef) (hρ : ρ.IsDensityMatrix)
    {δ : ℝ} (hδ : 0 < δ) (heig : ∀ i, δ ≤ hσ.isHermitian.eigenvalues i) :
    buresChi2 ρ σ ≤ 1 / δ - 1 ∧ qVar ρ ((2 : ℂ) • buresOmega σ ρ) ≤ 4 / δ ^ 2 :=
  ⟨buresChi2_le_of_minEigenvalue_ge hσ hρ hδ heig, qVar_two_smul_buresOmega_le hσ hρ hδ heig⟩

end SpectralBounds

section ConverseCounterexample

/-! ### Section IV-E: Repaired `n ≥ 3` Non-Necessity Family (`thm:variance_spectral_bound`) -/

/-- Unknown `2 × 2` density state `ρ_n` (valid for `n ≥ 3`) in the non-necessity family
(`\label{thm:variance_spectral_bound}`, line 1284). -/
def buresExRho (n : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![((1 - (n : ℝ) ^ (-(2 / 3 : ℝ)) : ℝ) : ℂ), ((n : ℝ)⁻¹ : ℂ)],
              ![((n : ℝ)⁻¹ : ℂ), (((n : ℝ) ^ (-(2 / 3 : ℝ)) : ℝ) : ℂ)]]

/-- Known diagonal `2 × 2` reference state `σ_n = diag(1 - 1/n, 1/n)` (valid for `n ≥ 2`). -/
def buresExSigma (n : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![((1 - (n : ℝ)⁻¹ : ℝ) : ℂ), ((n : ℝ)⁻¹ : ℂ)]

/-- Exact inverse-SLD operator `Ω_{σ_n}(ρ_n)` with repaired off-diagonal entry `2 / n`
(replacing `1 / n` on line 1286). -/
def buresExOmega (n : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![(((1 - (n : ℝ) ^ (-(2 / 3 : ℝ))) / (1 - (n : ℝ)⁻¹) : ℝ) : ℂ), (2 / (n : ℂ))],
              ![(2 / (n : ℂ)), (((n : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ)]]

private lemma nat_rpow_two_thirds_gt_two {n : ℕ} (hn : 3 ≤ n) :
    2 < (n : ℝ) ^ (2 / 3 : ℝ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hpow : ((n : ℝ) ^ (2 / 3 : ℝ)) ^ 3 = (n : ℝ) ^ 2 := by
    rw [← Real.rpow_natCast ((n : ℝ) ^ (2 / 3 : ℝ)) 3, ← Real.rpow_mul hn0.le]
    norm_num
  have h8 : (2 : ℝ) ^ 3 < ((n : ℝ) ^ (2 / 3 : ℝ)) ^ 3 := by
    rw [hpow]
    have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  exact (pow_lt_pow_iff_left₀ (by norm_num) (Real.rpow_nonneg hn0.le _) (by norm_num)).mp h8

theorem isHermitian_buresExRho (n : ℕ) : (buresExRho n).IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [buresExRho]

theorem isHermitian_buresExSigma (n : ℕ) : (buresExSigma n).IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [buresExSigma]

theorem isDensityMatrix_buresExRho {n : ℕ} (hn : 3 ≤ n) : (buresExRho n).IsDensityMatrix := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  let x : ℝ := (n : ℝ) ^ (2 / 3 : ℝ)
  have hx2 : 2 < x := nat_rpow_two_thirds_gt_two hn
  have hx0 : 0 < x := by linarith
  have hx3 : x ^ 3 = (n : ℝ) ^ 2 := by
    dsimp only [x]
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hn0.le]
    norm_num
  have hp_eq : (n : ℝ) ^ (-(2 / 3 : ℝ)) = x⁻¹ := by rw [Real.rpow_neg hn0.le]
  have hn2_eq : (n : ℝ)⁻¹ ^ 2 = x⁻¹ ^ 3 := by rw [inv_pow, ← hx3, inv_pow]
  have hH := isHermitian_buresExRho n
  have htr : (buresExRho n).trace = 1 := by simp [buresExRho]
  have hdet_real : (1 - (n : ℝ) ^ (-(2 / 3 : ℝ))) * (n : ℝ) ^ (-(2 / 3 : ℝ)) -
      (n : ℝ)⁻¹ ^ 2 = (x ^ 2 - x - 1) / x ^ 3 := by
    rw [hp_eq, hn2_eq]; field_simp [hx0.ne']
  have hdet_pos_real : 0 < (1 - (n : ℝ) ^ (-(2 / 3 : ℝ))) * (n : ℝ) ^ (-(2 / 3 : ℝ)) -
      (n : ℝ)⁻¹ ^ 2 := by
    rw [hdet_real]
    exact div_pos (by nlinarith) (pow_pos hx0 3)
  have hdet : 0 < (buresExRho n).det := by
    have hdet_eq : (buresExRho n).det =
        (((1 - (n : ℝ) ^ (-(2 / 3 : ℝ))) * (n : ℝ) ^ (-(2 / 3 : ℝ)) - (n : ℝ)⁻¹ ^ 2 : ℝ) : ℂ) := by
      simp [buresExRho, Matrix.det_fin_two]
      ring
    rw [hdet_eq, Complex.zero_lt_real]
    exact hdet_pos_real
  have hpos_tr : 0 < (buresExRho n).trace := by rw [htr]; exact zero_lt_one
  have hpd := hH.posDef_fin_two_iff_trace_pos_and_det_pos.mpr ⟨hpos_tr, hdet⟩
  exact Matrix.isDensityMatrix_iff.mpr ⟨hpd.posSemidef, htr⟩

theorem posDef_buresExSigma {n : ℕ} (hn : 3 ≤ n) : (buresExSigma n).PosDef := by
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hn0 : (0 : ℝ) < n := by linarith
  rw [buresExSigma, Matrix.posDef_diagonal_iff]
  intro i; fin_cases i
  · dsimp; rw [Complex.zero_lt_real, sub_pos]; exact inv_lt_one_of_one_lt₀ hn1
  · dsimp; rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.zero_lt_real]
    exact inv_pos.mpr hn0

theorem isDensityMatrix_buresExSigma {n : ℕ} (hn : 3 ≤ n) : (buresExSigma n).IsDensityMatrix := by
  refine Matrix.isDensityMatrix_iff.mpr ⟨(posDef_buresExSigma hn).posSemidef, ?_⟩
  simp [buresExSigma]

theorem buresOmega_buresExSigma_buresExRho {n : ℕ} (hn : 3 ≤ n) :
    buresOmega (buresExSigma n) (buresExRho n) = buresExOmega n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hsub_ne : 1 - (n : ℝ)⁻¹ ≠ 0 := sub_ne_zero.mpr (inv_lt_one_of_one_lt₀ hn1).ne'
  have hsub_c : (1 : ℂ) - (n : ℂ)⁻¹ ≠ 0 := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_one,
      ← Complex.ofReal_sub, Complex.ofReal_ne_zero]
    exact hsub_ne
  have hn_ne : (n : ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
  have hrpow : (n : ℝ)⁻¹ * (n : ℝ) ^ (3⁻¹ : ℝ) = (n : ℝ) ^ (-(2 / 3 : ℝ)) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hn0]; norm_num
  have hrpow_c : (n : ℂ)⁻¹ * (((n : ℝ) ^ (3⁻¹ : ℝ) : ℝ) : ℂ) =
      (((n : ℝ) ^ (-(2 / 3 : ℝ)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_mul, hrpow]
  refine buresOmega_eq_of_eq (posDef_buresExSigma hn) ?_
  ext i j
  dsimp only [buresExSigma]
  rw [Matrix.smul_apply, Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  fin_cases i <;> fin_cases j
  · suffices h : (2⁻¹ : ℂ) * ((1 - (n : ℂ)⁻¹) *
        ((1 - (((n : ℝ) ^ (-(2 / 3 : ℝ)) : ℝ) : ℂ)) / (1 - (n : ℂ)⁻¹)) +
        ((1 - (((n : ℝ) ^ (-(2 / 3 : ℝ)) : ℝ) : ℂ)) / (1 - (n : ℂ)⁻¹)) * (1 - (n : ℂ)⁻¹)) =
        1 - (((n : ℝ) ^ (-(2 / 3 : ℝ)) : ℝ) : ℂ) by simpa [buresExOmega, buresExRho] using h
    rw [mul_div_cancel₀ _ hsub_c, div_mul_cancel₀ _ hsub_c]; ring
  · simp [buresExOmega, buresExRho]; field_simp [hn_ne]; ring
  · simp [buresExOmega, buresExRho]; field_simp [hn_ne]; ring
  · suffices h : (2⁻¹ : ℂ) * ((n : ℂ)⁻¹ * (((n : ℝ) ^ (3⁻¹ : ℝ) : ℝ) : ℂ) +
        (((n : ℝ) ^ (3⁻¹ : ℝ) : ℝ) : ℂ) * (n : ℂ)⁻¹) =
        (((n : ℝ) ^ (-(2 / 3 : ℝ)) : ℝ) : ℂ) by simpa [buresExOmega, buresExRho] using h
    rw [mul_comm (((n : ℝ) ^ (3⁻¹ : ℝ) : ℝ) : ℂ) (n : ℂ)⁻¹, hrpow_c]; ring

theorem buresOmega_buresEx_zero_one {n : ℕ} (hn : 3 ≤ n) :
    buresOmega (buresExSigma n) (buresExRho n) 0 1 = 2 / (n : ℂ) := by
  rw [buresOmega_buresExSigma_buresExRho hn]; simp [buresExOmega]

theorem minEigenvalue_buresExSigma {n : ℕ} (hn : 3 ≤ n) :
    (isHermitian_buresExSigma n).minEigenvalue = (n : ℝ)⁻¹ := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hH := isHermitian_buresExSigma n
  have htr : RCLike.re (buresExSigma n).trace = 1 := by simp [buresExSigma]
  have hdet : RCLike.re (buresExSigma n).det = (1 - (n : ℝ)⁻¹) * (n : ℝ)⁻¹ := by
    simp [buresExSigma]
  have hdisc : (1 : ℝ) ^ 2 - 4 * ((1 - (n : ℝ)⁻¹) * (n : ℝ)⁻¹) = (1 - 2 * (n : ℝ)⁻¹) ^ 2 := by ring
  have hnn : 0 ≤ 1 - 2 * (n : ℝ)⁻¹ := by
    have hinv : (n : ℝ)⁻¹ ≤ 1 / 3 := by rw [one_div]; exact inv_anti₀ (by norm_num) hn3
    linarith
  rw [hH.minEigenvalue_fin_two, htr, hdet, hdisc, Real.sqrt_sq hnn]; ring

theorem exists_eigenvalue_buresExSigma_eq_inv {n : ℕ} (hn : 3 ≤ n) :
    ∃ i : Fin 2, (isHermitian_buresExSigma n).eigenvalues i = (n : ℝ)⁻¹ :=
  let ⟨i, hi⟩ := (isHermitian_buresExSigma n).isLeast_range_eigenvalues_minEigenvalue.1
  ⟨i, hi.trans (minEigenvalue_buresExSigma hn)⟩

theorem tendsto_minEigenvalue_buresExSigma : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop

theorem buresChi2_buresEx {n : ℕ} (hn : 3 ≤ n) :
    buresChi2 (buresExRho n) (buresExSigma n) =
      (1 - (n : ℝ) ^ (-(2 / 3 : ℝ))) ^ 2 / (1 - (n : ℝ)⁻¹) +
        4 * (n : ℝ)⁻¹ ^ 2 + (n : ℝ) ^ (-(1 / 3 : ℝ)) - 1 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hrpow : (n : ℝ) ^ (-(2 / 3 : ℝ)) * (n : ℝ) ^ (1 / 3 : ℝ) = (n : ℝ) ^ (-(1 / 3 : ℝ)) := by
    rw [← Real.rpow_add hn0]; norm_num
  rw [buresChi2_def, buresOmega_buresExSigma_buresExRho hn]
  simp only [buresExRho, buresExOmega, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
    Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  have hc : (2 : ℂ) / (n : ℂ) = (((2 * (n : ℝ)⁻¹ : ℝ) : ℂ)) := by
    rw [div_eq_mul_inv]; push_cast; rfl
  rw [hc]
  simp only [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_add,
    RCLike.re_eq_complex_re, Complex.ofReal_re]
  rw [← hrpow]; ring

theorem tendsto_buresChi2_buresEx :
    Tendsto (fun n : ℕ ↦ buresChi2 (buresExRho n) (buresExSigma n)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(2 / 3 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h3 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 3 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n : ℕ ↦
      (1 - (n : ℝ) ^ (-(2 / 3 : ℝ))) ^ 2 / (1 - (n : ℝ)⁻¹) +
        4 * (n : ℝ)⁻¹ ^ 2 + (n : ℝ) ^ (-(1 / 3 : ℝ)) - 1) atTop (𝓝 0) := by
    have hnum : Tendsto (fun n : ℕ ↦ (1 - (n : ℝ) ^ (-(2 / 3 : ℝ))) ^ 2) atTop (𝓝 1) := by
      simpa only [sub_zero, one_pow] using
        (((tendsto_const_nhds (x := (1 : ℝ))).sub h1).pow 2).congr fun _ ↦ rfl
    have hden : Tendsto (fun n : ℕ ↦ 1 - (n : ℝ)⁻¹) atTop (𝓝 1) := by
      simpa only [sub_zero] using
        ((tendsto_const_nhds (x := (1 : ℝ))).sub h2).congr fun _ ↦ rfl
    have hdiv : Tendsto (fun n : ℕ ↦ (1 - (n : ℝ) ^ (-(2 / 3 : ℝ))) ^ 2 / (1 - (n : ℝ)⁻¹))
        atTop (𝓝 1) := by
      have hdiv_pi := hnum.div hden one_ne_zero
      rw [Pi.div_def, div_one] at hdiv_pi; exact hdiv_pi
    have hsq : Tendsto (fun n : ℕ ↦ 4 * (n : ℝ)⁻¹ ^ 2) atTop (𝓝 0) := by
      simpa only [zero_pow (by norm_num : 2 ≠ 0), mul_zero] using
        ((tendsto_const_nhds (x := (4 : ℝ))).mul (h2.pow 2)).congr fun _ ↦ rfl
    simpa only [add_zero, sub_self] using
      (((hdiv.add hsq).add h3).sub (tendsto_const_nhds (x := (1 : ℝ)))).congr fun _ ↦ rfl
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  exact (buresChi2_buresEx hn).symm

theorem qVar_buresEx {n : ℕ} (hn : 3 ≤ n) :
    qVar (buresExRho n) (buresOmega (buresExSigma n) (buresExRho n)) =
      ((1 - (n : ℝ) ^ (-(2 / 3 : ℝ))) *
          (((1 - (n : ℝ) ^ (-(2 / 3 : ℝ))) / (1 - (n : ℝ)⁻¹)) ^ 2 + 4 * (n : ℝ)⁻¹ ^ 2) +
        4 * (n : ℝ)⁻¹ ^ 2 *
          ((1 - (n : ℝ) ^ (-(2 / 3 : ℝ))) / (1 - (n : ℝ)⁻¹) + (n : ℝ) ^ (1 / 3 : ℝ)) +
        (n : ℝ) ^ (-(2 / 3 : ℝ)) * (4 * (n : ℝ)⁻¹ ^ 2 + (n : ℝ) ^ (2 / 3 : ℝ))) -
      ((1 - (n : ℝ) ^ (-(2 / 3 : ℝ))) ^ 2 / (1 - (n : ℝ)⁻¹) +
        4 * (n : ℝ)⁻¹ ^ 2 + (n : ℝ) ^ (-(1 / 3 : ℝ))) ^ 2 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hrpow2 : (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) = (n : ℝ) ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_add hn0]; norm_num
  rw [qVar_def, buresOmega_buresExSigma_buresExRho hn]
  have hE1 : qExpect (buresExRho n) (buresExOmega n) =
      (1 - (n : ℝ) ^ (-(2 / 3 : ℝ))) ^ 2 / (1 - (n : ℝ)⁻¹) +
        4 * (n : ℝ)⁻¹ ^ 2 + (n : ℝ) ^ (-(1 / 3 : ℝ)) := by
    have hchi := buresChi2_buresEx hn
    rw [buresChi2_def, buresOmega_buresExSigma_buresExRho hn] at hchi
    change RCLike.re (buresExOmega n * buresExRho n).trace = _
    rw [Matrix.trace_mul_comm]
    linarith
  have hE2 : qExpect (buresExRho n) (buresExOmega n ^ 2) =
      (1 - (n : ℝ) ^ (-(2 / 3 : ℝ))) *
          (((1 - (n : ℝ) ^ (-(2 / 3 : ℝ))) / (1 - (n : ℝ)⁻¹)) ^ 2 + 4 * (n : ℝ)⁻¹ ^ 2) +
        4 * (n : ℝ)⁻¹ ^ 2 *
          ((1 - (n : ℝ) ^ (-(2 / 3 : ℝ))) / (1 - (n : ℝ)⁻¹) + (n : ℝ) ^ (1 / 3 : ℝ)) +
        (n : ℝ) ^ (-(2 / 3 : ℝ)) * (4 * (n : ℝ)⁻¹ ^ 2 + (n : ℝ) ^ (2 / 3 : ℝ)) := by
    rw [qExpect_def, sq]
    simp only [buresExOmega, buresExRho, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    have hc : (2 : ℂ) / (n : ℂ) = (((2 * (n : ℝ)⁻¹ : ℝ) : ℂ)) := by
      rw [div_eq_mul_inv]; push_cast; rfl
    rw [hc]
    simp only [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_add,
      RCLike.re_eq_complex_re, Complex.ofReal_re]
    rw [← hrpow2]
    ring
  rw [hE1, hE2]

theorem tendsto_qVar_buresEx :
    Tendsto (fun n : ℕ ↦ qVar (buresExRho n) (buresOmega (buresExSigma n) (buresExRho n)))
      atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(2 / 3 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h3 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 3 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop
  have h4 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(5 / 3 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 5 / 3)).comp tendsto_natCast_atTop_atTop
  have ha : Tendsto (fun n : ℕ ↦ 1 - (n : ℝ) ^ (-(2 / 3 : ℝ))) atTop (𝓝 1) := by
    simpa only [sub_zero] using ((tendsto_const_nhds (x := (1 : ℝ))).sub h1).congr fun _ ↦ rfl
  have hden : Tendsto (fun n : ℕ ↦ 1 - (n : ℝ)⁻¹) atTop (𝓝 1) := by
    simpa only [sub_zero] using ((tendsto_const_nhds (x := (1 : ℝ))).sub h2).congr fun _ ↦ rfl
  have hx00 : Tendsto (fun n : ℕ ↦ (1 - (n : ℝ) ^ (-(2 / 3 : ℝ))) / (1 - (n : ℝ)⁻¹))
      atTop (𝓝 1) := by
    have hdiv_pi := ha.div hden one_ne_zero
    rw [Pi.div_def, div_one] at hdiv_pi
    exact hdiv_pi
  have hsq : Tendsto (fun n : ℕ ↦ 4 * (n : ℝ)⁻¹ ^ 2) atTop (𝓝 0) := by
    simpa only [zero_pow (by norm_num : 2 ≠ 0), mul_zero] using
      ((tendsto_const_nhds (x := (4 : ℝ))).mul (h2.pow 2)).congr fun _ ↦ rfl
  have hE1 : Tendsto (fun n : ℕ ↦
      (1 - (n : ℝ) ^ (-(2 / 3 : ℝ))) ^ 2 / (1 - (n : ℝ)⁻¹) +
        4 * (n : ℝ)⁻¹ ^ 2 + (n : ℝ) ^ (-(1 / 3 : ℝ))) atTop (𝓝 1) := by
    have hdiv : Tendsto (fun n : ℕ ↦ (1 - (n : ℝ) ^ (-(2 / 3 : ℝ))) ^ 2 / (1 - (n : ℝ)⁻¹))
        atTop (𝓝 1) := by
      have ha2 : Tendsto (fun n : ℕ ↦ (1 - (n : ℝ) ^ (-(2 / 3 : ℝ))) ^ 2) atTop (𝓝 1) := by
        simpa only [one_pow] using (ha.pow 2).congr fun _ ↦ rfl
      have hdiv_pi := ha2.div hden one_ne_zero
      rw [Pi.div_def, div_one] at hdiv_pi
      exact hdiv_pi
    simpa only [add_zero] using ((hdiv.add hsq).add h3).congr fun _ ↦ rfl
  have hT1 : Tendsto (fun n : ℕ ↦
      (1 - (n : ℝ) ^ (-(2 / 3 : ℝ))) *
        (((1 - (n : ℝ) ^ (-(2 / 3 : ℝ))) / (1 - (n : ℝ)⁻¹)) ^ 2 + 4 * (n : ℝ)⁻¹ ^ 2))
      atTop (𝓝 1) := by
    have hbr : Tendsto (fun n : ℕ ↦
        ((1 - (n : ℝ) ^ (-(2 / 3 : ℝ))) / (1 - (n : ℝ)⁻¹)) ^ 2 + 4 * (n : ℝ)⁻¹ ^ 2)
        atTop (𝓝 1) := by
      have hx2 : Tendsto (fun n : ℕ ↦
          ((1 - (n : ℝ) ^ (-(2 / 3 : ℝ))) / (1 - (n : ℝ)⁻¹)) ^ 2) atTop (𝓝 1) := by
        simpa only [one_pow] using (hx00.pow 2).congr fun _ ↦ rfl
      simpa only [add_zero] using (hx2.add hsq).congr fun _ ↦ rfl
    simpa only [mul_one] using (ha.mul hbr).congr fun _ ↦ rfl
  have hT2a : Tendsto (fun n : ℕ ↦
      4 * (n : ℝ)⁻¹ ^ 2 * ((1 - (n : ℝ) ^ (-(2 / 3 : ℝ))) / (1 - (n : ℝ)⁻¹)))
      atTop (𝓝 0) := by
    simpa only [zero_mul] using (hsq.mul hx00).congr fun _ ↦ rfl
  have hT2b : Tendsto (fun n : ℕ ↦ 4 * (n : ℝ)⁻¹ ^ 2 * (n : ℝ) ^ (1 / 3 : ℝ)) atTop (𝓝 0) := by
    have heq : (fun n : ℕ ↦ 4 * (n : ℝ) ^ (-(5 / 3 : ℝ))) =ᶠ[atTop]
        fun n : ℕ ↦ 4 * (n : ℝ)⁻¹ ^ 2 * (n : ℝ) ^ (1 / 3 : ℝ) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      rw [← Real.rpow_neg_one, ← Real.rpow_natCast ((n : ℝ) ^ (-1 : ℝ)) 2,
        ← Real.rpow_mul hn0.le, mul_assoc, ← Real.rpow_add hn0]
      norm_num
    have h0 : Tendsto (fun n : ℕ ↦ 4 * (n : ℝ) ^ (-(5 / 3 : ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero] using ((tendsto_const_nhds (x := (4 : ℝ))).mul h4).congr fun _ ↦ rfl
    exact h0.congr' heq
  have hT3 : Tendsto (fun n : ℕ ↦
      (n : ℝ) ^ (-(2 / 3 : ℝ)) * (4 * (n : ℝ)⁻¹ ^ 2 + (n : ℝ) ^ (2 / 3 : ℝ))) atTop (𝓝 1) := by
    have heq : (fun n : ℕ ↦ 4 * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (n : ℝ)⁻¹ ^ 2 + 1) =ᶠ[atTop]
        fun n : ℕ ↦ (n : ℝ) ^ (-(2 / 3 : ℝ)) * (4 * (n : ℝ)⁻¹ ^ 2 + (n : ℝ) ^ (2 / 3 : ℝ)) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hprod : (n : ℝ) ^ (-(2 / 3 : ℝ)) * (n : ℝ) ^ (2 / 3 : ℝ) = 1 := by
        rw [← Real.rpow_add hn0]; norm_num
      rw [mul_add, hprod]; ring
    have hlim' : Tendsto (fun n : ℕ ↦ 4 * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (n : ℝ)⁻¹ ^ 2 + 1)
        atTop (𝓝 1) := by
      have h41 : Tendsto (fun n : ℕ ↦ 4 * (n : ℝ) ^ (-(2 / 3 : ℝ))) atTop (𝓝 0) := by
        simpa only [mul_zero] using ((tendsto_const_nhds (x := (4 : ℝ))).mul h1).congr fun _ ↦ rfl
      have h412 : Tendsto (fun n : ℕ ↦ 4 * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (n : ℝ)⁻¹ ^ 2)
          atTop (𝓝 0) := by
        simpa only [zero_pow (by norm_num : 2 ≠ 0), mul_zero] using
          (h41.mul (h2.pow 2)).congr fun _ ↦ rfl
      simpa only [zero_add] using
        (h412.add (tendsto_const_nhds (x := (1 : ℝ)))).congr fun _ ↦ rfl
    exact hlim'.congr' heq
  have hT2 : Tendsto (fun n : ℕ ↦
      4 * (n : ℝ)⁻¹ ^ 2 *
        ((1 - (n : ℝ) ^ (-(2 / 3 : ℝ))) / (1 - (n : ℝ)⁻¹) + (n : ℝ) ^ (1 / 3 : ℝ)))
      atTop (𝓝 0) := by
    have heq : (fun n : ℕ ↦
        4 * (n : ℝ)⁻¹ ^ 2 * ((1 - (n : ℝ) ^ (-(2 / 3 : ℝ))) / (1 - (n : ℝ)⁻¹)) +
          4 * (n : ℝ)⁻¹ ^ 2 * (n : ℝ) ^ (1 / 3 : ℝ)) =
        fun n : ℕ ↦ 4 * (n : ℝ)⁻¹ ^ 2 *
          ((1 - (n : ℝ) ^ (-(2 / 3 : ℝ))) / (1 - (n : ℝ)⁻¹) + (n : ℝ) ^ (1 / 3 : ℝ)) := by
      funext n; ring
    have hsum : Tendsto (fun n : ℕ ↦
        4 * (n : ℝ)⁻¹ ^ 2 * ((1 - (n : ℝ) ^ (-(2 / 3 : ℝ))) / (1 - (n : ℝ)⁻¹)) +
          4 * (n : ℝ)⁻¹ ^ 2 * (n : ℝ) ^ (1 / 3 : ℝ)) atTop (𝓝 0) := by
      simpa only [add_zero] using (hT2a.add hT2b).congr fun _ ↦ rfl
    exact hsum.congr (congrFun heq)
  have hlim : Tendsto (fun n : ℕ ↦
      ((1 - (n : ℝ) ^ (-(2 / 3 : ℝ))) *
          (((1 - (n : ℝ) ^ (-(2 / 3 : ℝ))) / (1 - (n : ℝ)⁻¹)) ^ 2 + 4 * (n : ℝ)⁻¹ ^ 2) +
        4 * (n : ℝ)⁻¹ ^ 2 *
          ((1 - (n : ℝ) ^ (-(2 / 3 : ℝ))) / (1 - (n : ℝ)⁻¹) + (n : ℝ) ^ (1 / 3 : ℝ)) +
        (n : ℝ) ^ (-(2 / 3 : ℝ)) * (4 * (n : ℝ)⁻¹ ^ 2 + (n : ℝ) ^ (2 / 3 : ℝ))) -
      ((1 - (n : ℝ) ^ (-(2 / 3 : ℝ))) ^ 2 / (1 - (n : ℝ)⁻¹) +
        4 * (n : ℝ)⁻¹ ^ 2 + (n : ℝ) ^ (-(1 / 3 : ℝ))) ^ 2) atTop (𝓝 1) := by
    simpa only [add_zero, one_pow, add_sub_cancel_right] using
      (((hT1.add hT2).add hT3).sub (hE1.pow 2)).congr fun _ ↦ rfl
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  exact (qVar_buresEx hn).symm

/-- **Converse non-necessity of spectral lower bounds (`\label{thm:variance_spectral_bound}`,
lines 1274–1294)**: bounded `χ²_B(ρ ‖ σ)` and bounded `Var_ρ(∇ χ²_B(ρ ‖ σ))` do not imply any
positive uniform lower bound `λ_min(σ) ≥ δ`. -/
theorem bures_spectral_bound_not_necessary :
    ∀ δ : ℝ, 0 < δ →
      ∃ (ρ σ : Matrix (Fin 2) (Fin 2) ℂ),
        ρ.IsDensityMatrix ∧ σ.IsDensityMatrix ∧ σ.PosDef ∧
          buresChi2 ρ σ ≤ 1 ∧ qVar ρ ((2 : ℂ) • buresOmega σ ρ) ≤ 8 ∧
          ∀ hσ : σ.IsHermitian, ∃ i : Fin 2, hσ.eigenvalues i < δ := by
  intro δ hδ
  have hchi : ∀ᶠ n : ℕ in atTop, buresChi2 (buresExRho n) (buresExSigma n) ≤ 1 :=
    (tendsto_buresChi2_buresEx.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le
  have hvar4 : Tendsto (fun n : ℕ ↦
      qVar (buresExRho n) ((2 : ℂ) • buresOmega (buresExSigma n) (buresExRho n)))
      atTop (𝓝 4) := by
    have h4 : (fun n : ℕ ↦
        4 * qVar (buresExRho n) (buresOmega (buresExSigma n) (buresExRho n))) =
        fun n : ℕ ↦ qVar (buresExRho n) ((2 : ℂ) • buresOmega (buresExSigma n) (buresExRho n)) := by
      funext n
      change _ = qVar (buresExRho n) ((2 : ℝ) • buresOmega (buresExSigma n) (buresExRho n))
      rw [qVar_smul_real]; norm_num
    have hmul : Tendsto (fun n : ℕ ↦
        4 * qVar (buresExRho n) (buresOmega (buresExSigma n) (buresExRho n))) atTop (𝓝 4) := by
      simpa only [mul_one] using
        ((tendsto_const_nhds (x := (4 : ℝ))).mul tendsto_qVar_buresEx).congr fun _ ↦ rfl
    exact hmul.congr (congrFun h4)
  have hvar : ∀ᶠ n : ℕ in atTop,
      qVar (buresExRho n) ((2 : ℂ) • buresOmega (buresExSigma n) (buresExRho n)) ≤ 8 :=
    (hvar4.eventually (gt_mem_nhds (by norm_num : (4 : ℝ) < 8))).mono fun _ h ↦ h.le
  have heig : ∀ᶠ n : ℕ in atTop, (n : ℝ)⁻¹ < δ :=
    tendsto_minEigenvalue_buresExSigma.eventually (gt_mem_nhds hδ)
  obtain ⟨n, hn3, hchi_n, hvar_n, heig_n⟩ :=
    ((eventually_ge_atTop 3).and (hchi.and (hvar.and heig))).exists
  refine ⟨buresExRho n, buresExSigma n, isDensityMatrix_buresExRho hn3,
    isDensityMatrix_buresExSigma hn3, posDef_buresExSigma hn3, hchi_n, hvar_n, fun hσ ↦ ?_⟩
  obtain ⟨i, hi⟩ := exists_eigenvalue_buresExSigma_eq_inv hn3
  exact ⟨i, hi.trans_lt heig_n⟩

end ConverseCounterexample

section PurityAndHilbertSchmidt

/-! ### Sections IV-F and IV-G: Purity and Squared Hilbert-Schmidt Distance -/

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Purity `Pur(ρ) = Re Tr[ρ²]` of a quantum state `ρ` (Section IV-F, line 1300). -/
def purity (ρ : Matrix d d ℂ) : ℝ := RCLike.re (ρ ^ 2).trace

theorem purity_def (ρ : Matrix d d ℂ) : purity ρ = RCLike.re (ρ ^ 2).trace := rfl

theorem purity_eq_evalPoly (ρ : Matrix d d ℂ) :
    purity ρ = RCLike.re (evalPoly (purityPoly d) ρ) := by rw [purity_def, evalPoly_purityPoly]

theorem purity_nonneg {ρ : Matrix d d ℂ} (hρ : ρ.IsHermitian) : 0 ≤ purity ρ := by
  rw [purity_def, sq]; nth_rw 1 [← hρ.eq]; rw [← Matrix.one_mul (ρᴴ * ρ)]
  exact re_trace_mul_nonneg Matrix.PosSemidef.one (Matrix.posSemidef_conjTranspose_mul_self ρ)

theorem purity_le_one {ρ : Matrix d d ℂ} (hρ : ρ.IsDensityMatrix) : purity ρ ≤ 1 := by
  have htr : RCLike.re (ρ ^ 2).trace = ∑ i : d, hρ.isHermitian.eigenvalues i ^ 2 := by
    rw [hρ.isHermitian.trace_pow_eq_sum_eigenvalues_pow 2, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← RCLike.ofReal_pow, RCLike.ofReal_re]
  have hsum : ∑ i : d, hρ.isHermitian.eigenvalues i = 1 := by
    have h := congrArg Complex.re hρ.isHermitian.trace_eq_sum_eigenvalues
    rw [hρ.trace, Complex.one_re, Complex.re_sum] at h; simpa using h.symm
  have hle1 (i : d) : hρ.isHermitian.eigenvalues i ≤ 1 :=
    (Finset.single_le_sum (fun j _ ↦ hρ.posSemidef.eigenvalues_nonneg j) (Finset.mem_univ i)).trans
      hsum.le
  rw [purity_def, htr]
  calc ∑ i : d, hρ.isHermitian.eigenvalues i ^ 2
      ≤ ∑ i : d, hρ.isHermitian.eigenvalues i := Finset.sum_le_sum fun i _ ↦ by
          have h0 := hρ.posSemidef.eigenvalues_nonneg i; nlinarith [hle1 i]
    _ = 1 := hsum

theorem qVar_polyGrad_purityPoly (ρ : Matrix d d ℂ) :
    qVar ρ (polyGrad (purityPoly d) ρ) = 4 * qVar ρ ρ := by
  rw [polyGrad_purityPoly]
  change qVar ρ ((2 : ℝ) • ρ) = 4 * qVar ρ ρ; rw [qVar_smul_real]; norm_num

/-- Hilbert-Schmidt distance `D_HS(ρ, σ) = √(Re Tr[(ρ - σ)²])` (`\label{def:hil_smith}`,
line 1327). -/
def hsDist (ρ σ : Matrix d d ℂ) : ℝ := Real.sqrt (RCLike.re ((ρ - σ) ^ 2).trace)

theorem hsDist_def (ρ σ : Matrix d d ℂ) :
    hsDist ρ σ = Real.sqrt (RCLike.re ((ρ - σ) ^ 2).trace) := rfl

theorem hsDist_nonneg (ρ σ : Matrix d d ℂ) : 0 ≤ hsDist ρ σ := Real.sqrt_nonneg _

theorem hsDist_symm (ρ σ : Matrix d d ℂ) : hsDist ρ σ = hsDist σ ρ := by
  rw [hsDist_def, hsDist_def, ← neg_sub σ ρ, neg_sq]

@[simp] theorem hsDist_self (ρ : Matrix d d ℂ) : hsDist ρ ρ = 0 := by simp [hsDist_def]

theorem hsDist_sq_eq_re_trace {ρ σ : Matrix d d ℂ} (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) :
    hsDist ρ σ ^ 2 = RCLike.re ((ρ - σ) ^ 2).trace := by
  have hH : (ρ - σ).IsHermitian := hρ.sub hσ
  have hnn : 0 ≤ RCLike.re ((ρ - σ) ^ 2).trace := by
    rw [sq]; nth_rw 1 [← hH.eq]; rw [← Matrix.one_mul ((ρ - σ)ᴴ * (ρ - σ))]
    exact re_trace_mul_nonneg Matrix.PosSemidef.one
      (Matrix.posSemidef_conjTranspose_mul_self (ρ - σ))
  exact Real.sq_sqrt hnn

theorem hsDist_eq_sqrt_evalPoly (ρ σ : Matrix d d ℂ) :
    hsDist ρ σ = Real.sqrt (RCLike.re (evalPoly (hsDistSqPoly σ) ρ)) := by
  rw [hsDist_def, evalPoly_hsDistSqPoly]

theorem hsDist_sq_eq_evalPoly {ρ σ : Matrix d d ℂ} (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) :
    hsDist ρ σ ^ 2 = RCLike.re (evalPoly (hsDistSqPoly σ) ρ) := by
  rw [hsDist_sq_eq_re_trace hρ hσ, evalPoly_hsDistSqPoly]

theorem qVar_polyGrad_hsDistSqPoly (ρ σ : Matrix d d ℂ) :
    qVar ρ (polyGrad (hsDistSqPoly σ) ρ) = 4 * qVar ρ (ρ - σ) := by
  rw [polyGrad_hsDistSqPoly]
  change qVar ρ ((2 : ℝ) • (ρ - σ)) = 4 * qVar ρ (ρ - σ); rw [qVar_smul_real]; norm_num

end PurityAndHilbertSchmidt

end arxiv_2609_08745

end Papers
