module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jiale Tang and Bin Zhu,
"Line Spectral Estimation Using a G-Filter: Atomic Norm Minimization with Multiple Output Vectors",
arXiv:2601.18279 (v1), https://arxiv.org/abs/2601.18279.
Original paper copyright (c) 2026 Jiale Tang and Bin Zhu, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors or copyright holders is implied.
See Papers/arxiv_2601_18279/README.md.
-/

public import PaperLib.LinearAlgebra.KalmanObservability.Decomposition
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Cisoidal Signal Model and Georgiou Filter Banks with Multiple Output Vectors

This module formalizes the discrete-time cisoidal signal model, Georgiou's state-space filter bank
(G-filter), the Chebyshev/Krylov full-rank property of the G-filter steering matrix, and
steady-state and finite-horizon zero-initial-state filtering from `arXiv:2601.18279v1`. The
single-pole and two-pole Jordan G-filter bank examples are formalized in
`Papers.arxiv-2601.18279.JordanExamples`.

## Main declarations

- **Cisoidal signal model**:
  `cisoidSignal`, `noisyCisoidSignal`, `cisoidAmpVec`,
  `cisoidAmpMatrix`.
- **G-filter stability, reachability, and transfer function**:
  `IsComplexSchurStable`, `IsComplexSchurStable.exists_frobenius_pow_bound`,
  `isComplexSchurStable_iff_tendsto_pow_zero`,
  `IsComplexSchurStable.isUnit_smul_one_sub`,
  `IsComplexSchurStable.isUnit_exp_smul_one_sub`, `IsReachablePair`,
  `range_controllabilityVectorMatrix_eq_top_iff`, `IsReachablePair.ne_zero`,
  `IsReachablePair.norm_toLp_pos`, `IsReachablePair.star_dotProduct_self_ne_zero`,
  `IsGFilter`, `gFilterTransfer`, `Matrix.smul_one_sub_mulVec_gFilterTransfer`,
  `Matrix.smul_gFilterTransfer`, `IsComplexSchurStable.hasSum_gFilterTransfer`,
  `gFilterFreqVec`, `IsComplexSchurStable.continuous_gFilterFreqVec`,
  `IsGFilter.gFilterFreqVec_ne_zero`, `IsGFilter.norm_toLp_gFilterFreqVec_pos`,
  `gFilterMatrix`.
- **Chebyshev / Krylov full-rank property of the G-filter steering matrix**:
  `IsGFilter.exists_polynomial_charpoly_mul_resolvent`,
  `card_zeros_gFilterFreqVec_lt`, `mulVec_injective_gFilterMatrix`,
  `rank_gFilterMatrix`, `isUnit_gFilterMatrix`.
- **Steady-state and finite-length G-filtering**:
  `gFilterSteadyState`, `gFilterSteadyStateMatrix`,
  `IsComplexSchurStable.summable_gFilterSteadyState`,
  `IsComplexSchurStable.gFilterSteadyState_eq`,
  `IsComplexSchurStable.gFilterSteadyState_cisoidSignal`,
  `IsComplexSchurStable.gFilterSteadyState_noisyCisoidSignal`,
  `IsComplexSchurStable.gFilterSteadyStateMatrix_cisoidSignal`,
  `IsComplexSchurStable.gFilterSteadyStateMatrix_noisyCisoidSignal`,
  `gFilterZeroInitState`, `IsComplexSchurStable.exists_pow_norm_lt`,
  `IsComplexSchurStable.gFilterZeroInitState_sub_cisoid`.

## Source correspondence

Corresponds to Section 2 of `arXiv:2601.18279v1`:
- `\eqref{signal_model}`: `cisoidSignal`, `noisyCisoidSignal`.
- `\eqref{filter_bank_rewrite}` and `\eqref{trans_func_filter_bank_rewrite}`:
  `IsComplexSchurStable`, `IsReachablePair`, `IsGFilter`,
  `gFilterTransfer`, `gFilterFreqVec`, `gFilterMatrix`,
  `card_zeros_gFilterFreqVec_lt`, `rank_gFilterMatrix`.
- `\eqref{state_plus_noise}`, `\eqref{state_atomic_decomp}`, and `\eqref{model_mat}`:
  `cisoidAmpVec`, `cisoidAmpMatrix`, `gFilterSteadyState`,
  `gFilterSteadyStateMatrix`, `IsComplexSchurStable.gFilterSteadyState_eq`,
  `IsComplexSchurStable.gFilterSteadyState_cisoidSignal`,
  `IsComplexSchurStable.gFilterSteadyState_noisyCisoidSignal`,
  `IsComplexSchurStable.gFilterSteadyStateMatrix_cisoidSignal`,
  `IsComplexSchurStable.gFilterSteadyStateMatrix_noisyCisoidSignal`.
- `\label{rem:input_filtering_revised}`:
  `gFilterZeroInitState`, `IsComplexSchurStable.exists_pow_norm_lt`,
  `IsComplexSchurStable.gFilterZeroInitState_sub_cisoid`.

## Formalization Notes

None.
-/

@[expose] public noncomputable section

open Filter Topology Matrix
open scoped Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2601_18279

/-! ### Helper lemmas -/

private lemma norm_exp_I_mul_ofReal (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
  rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ

private lemma norm_exp_I_mul_ofReal_mul_int (θ : ℝ) (t : ℤ) :
    ‖Complex.exp (Complex.I * (θ : ℂ) * (t : ℂ))‖ = 1 := by
  rw [show Complex.I * (θ : ℂ) * (t : ℂ) = ((θ * (t : ℝ) : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I (θ * (t : ℝ))

private lemma injOn_exp_I_mul_Ico_two_pi :
    Set.InjOn (fun θ : ℝ ↦ Complex.exp (Complex.I * (θ : ℂ)))
      (Set.Ico (0 : ℝ) (2 * Real.pi)) := by
  intro θ₁ hθ₁ θ₂ hθ₂ heq
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp heq
  have hre : θ₁ = θ₂ + (k : ℝ) * (2 * Real.pi) := by
    have hmul : Complex.I * ((θ₁ : ℂ) - (θ₂ : ℂ) - (k : ℂ) * (2 * (Real.pi : ℂ))) = 0 := by
      linear_combination hk
    have hre0 := congrArg Complex.re ((mul_eq_zero.mp hmul).resolve_left Complex.I_ne_zero)
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.intCast_re,
      Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_im, mul_zero,
      sub_zero, Complex.zero_re] at hre0
    linarith
  have hk_lt : k < (1 : ℤ) := Int.cast_lt.mp (by simpa using
    (show (k : ℝ) < 1 by nlinarith [hθ₁.1, hθ₁.2, hθ₂.1, hθ₂.2, Real.pi_pos]))
  have hk_gt : (-1 : ℤ) < k := Int.cast_lt.mp (by simpa using
    (show (-1 : ℝ) < (k : ℝ) by nlinarith [hθ₁.1, hθ₁.2, hθ₂.1, hθ₂.2, Real.pi_pos]))
  have hk0 : k = 0 := by omega
  subst hk0; simpa using hre

private lemma star_dotProduct_self_eq_zero_iff {n : ℕ} {v : Fin n → ℂ} :
    star v ⬝ᵥ v = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hre : ∑ i : Fin n, Complex.normSq (v i) = 0 := by
    have h0 := congrArg Complex.re h
    simpa [dotProduct, Complex.normSq_apply, ← sq] using h0
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ Complex.normSq_nonneg (v i)).mp hre
  ext i; exact Complex.normSq_eq_zero.mp (hall i (Finset.mem_univ i))

private lemma norm_entry_le_frobenius {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    ‖M i j‖ ≤ ‖M‖ := by
  have hfn : ‖M‖ ^ 2 = ∑ a : Fin n, ∑ b : Fin n, ‖M a b‖ ^ 2 := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
    simp
  refine le_of_sq_le_sq ?_ (norm_nonneg M)
  rw [hfn]
  exact (Finset.single_le_sum (fun b _ ↦ sq_nonneg ‖M i b‖) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ sq_nonneg ‖M a b‖)
      (Finset.mem_univ i))

private lemma norm_mulVec_le_card_mul_frobenius {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (v : Fin n → ℂ) :
    ‖M *ᵥ v‖ ≤ (n : ℝ) * ‖M‖ * ‖v‖ := by
  refine pi_norm_le_iff_of_nonneg (by positivity) |>.mpr fun i ↦ ?_
  calc ‖(M *ᵥ v) i‖
      = ‖∑ j : Fin n, M i j * v j‖ := rfl
    _ ≤ ∑ j : Fin n, ‖M i j * v j‖ := norm_sum_le _ _
    _ = ∑ j : Fin n, ‖M i j‖ * ‖v j‖ := by simp only [norm_mul]
    _ ≤ ∑ _j : Fin n, ‖M‖ * ‖v‖ := by
        gcongr with j _
        · exact norm_entry_le_frobenius M i j
        · exact norm_le_pi_norm v j
    _ = (n : ℝ) * ‖M‖ * ‖v‖ := by simp [mul_assoc]

private lemma mulVec_finsetSum {n : ℕ} {ι : Type*} (M : Matrix (Fin n) (Fin n) ℂ) (s : Finset ι)
    (f : ι → Fin n → ℂ) :
    M *ᵥ (∑ k ∈ s, f k) = ∑ k ∈ s, M *ᵥ f k := map_sum M.mulVecLin f s

private lemma sum_smul_mulVec {n : ℕ} {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    (M : ι → Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) :
    (∑ k ∈ s, c k • M k) *ᵥ v = ∑ k ∈ s, c k • (M k *ᵥ v) := by
  let L : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] (Fin n → ℂ) :=
    { toFun := fun N ↦ N *ᵥ v
      map_add' := fun N₁ N₂ ↦ add_mulVec N₁ N₂ v
      map_smul' := fun r N ↦ smul_mulVec r N v }
  exact (map_sum L (fun k ↦ c k • M k) s).trans (Finset.sum_congr rfl fun k _ ↦ L.map_smul _ _)

private lemma aeval_mulVec_eq_sum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ)
    (P : Polynomial ℂ) :
    Polynomial.aeval A P *ᵥ v =
      ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k • (A ^ k *ᵥ v) := by
  have haeval : Polynomial.aeval A P =
      ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k • A ^ k := by
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow P]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  rw [haeval, sum_smul_mulVec]

/-! ### 1. Cisoidal signal model -/

section CisoidSignalModel

/-- Discrete-time noiseless superposition of `m` complex sinusoids (cisoids)
$s(t) = \sum_{k=1}^m a_k e^{i \theta_k t}$ for amplitudes $a \in \mathbb{C}^m$, angular frequencies
$\theta \in \mathbb{R}^m$, and integer time $t \in \mathbb{Z}$. -/
def cisoidSignal {m : ℕ} (a : Fin m → ℂ) (θ : Fin m → ℝ) (t : ℤ) : ℂ :=
  ∑ k : Fin m, a k * Complex.exp (Complex.I * (θ k : ℂ) * (t : ℂ))

/-- Definitional unfolding of `cisoidSignal`. -/
theorem cisoidSignal_def {m : ℕ} (a : Fin m → ℂ) (θ : Fin m → ℝ) (t : ℤ) :
    cisoidSignal a θ t = ∑ k : Fin m, a k * Complex.exp (Complex.I * (θ k : ℂ) * (t : ℂ)) := rfl

@[simp] theorem cisoidSignal_zero_amp {m : ℕ} (θ : Fin m → ℝ) (t : ℤ) :
    cisoidSignal (0 : Fin m → ℂ) θ t = 0 := by simp [cisoidSignal_def]

@[simp] theorem cisoidSignal_zero_time {m : ℕ} (a : Fin m → ℂ) (θ : Fin m → ℝ) :
    cisoidSignal a θ 0 = ∑ k : Fin m, a k := by simp [cisoidSignal_def]

/-- Uniform bound on `cisoidSignal a θ t` across all integer times $t \in \mathbb{Z}$. -/
theorem norm_cisoidSignal_le {m : ℕ} (a : Fin m → ℂ) (θ : Fin m → ℝ) (t : ℤ) :
    ‖cisoidSignal a θ t‖ ≤ ∑ k : Fin m, ‖a k‖ := by
  rw [cisoidSignal_def]
  refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun k _ ↦ ?_))
  rw [norm_mul, norm_exp_I_mul_ofReal_mul_int, mul_one]

/-- Discrete-time noisy cisoidal signal $y(t) = s(t) + w(t)$ with additive noise $w : \mathbb{Z}
\to \mathbb{C}$. -/
def noisyCisoidSignal {m : ℕ} (a : Fin m → ℂ) (θ : Fin m → ℝ) (w : ℤ → ℂ) (t : ℤ) : ℂ :=
  cisoidSignal a θ t + w t

/-- Definitional unfolding of `noisyCisoidSignal`. -/
theorem noisyCisoidSignal_def {m : ℕ} (a : Fin m → ℂ) (θ : Fin m → ℝ) (w : ℤ → ℂ) (t : ℤ) :
    noisyCisoidSignal a θ w t = cisoidSignal a θ t + w t := rfl

@[simp] theorem noisyCisoidSignal_zero_noise {m : ℕ} (a : Fin m → ℂ) (θ : Fin m → ℝ) (t : ℤ) :
    noisyCisoidSignal a θ 0 t = cisoidSignal a θ t := by simp [noisyCisoidSignal_def]

/-- Time-indexed cisoidal amplitude vector $\mathbf{c}(t) \in \mathbb{C}^m$ with components
$c_k(t) = a_k e^{i \theta_k t}$. -/
def cisoidAmpVec {m : ℕ} (a : Fin m → ℂ) (θ : Fin m → ℝ) (t : ℤ) : Fin m → ℂ :=
  fun k ↦ a k * Complex.exp (Complex.I * (θ k : ℂ) * (t : ℂ))

/-- Definitional unfolding of `cisoidAmpVec`. -/
theorem cisoidAmpVec_def {m : ℕ} (a : Fin m → ℂ) (θ : Fin m → ℝ) (t : ℤ) :
    cisoidAmpVec a θ t = fun k ↦ a k * Complex.exp (Complex.I * (θ k : ℂ) * (t : ℂ)) := rfl

@[simp, grind =] theorem cisoidAmpVec_apply {m : ℕ} (a : Fin m → ℂ) (θ : Fin m → ℝ) (t : ℤ)
    (k : Fin m) :
    cisoidAmpVec a θ t k = a k * Complex.exp (Complex.I * (θ k : ℂ) * (t : ℂ)) := rfl

@[simp] theorem cisoidAmpVec_zero_time {m : ℕ} (a : Fin m → ℂ) (θ : Fin m → ℝ) :
    cisoidAmpVec a θ 0 = a := by ext k; simp

/-- Summing the entries of `cisoidAmpVec a θ t` recovers `cisoidSignal a θ t`. -/
theorem sum_cisoidAmpVec {m : ℕ} (a : Fin m → ℂ) (θ : Fin m → ℝ) (t : ℤ) :
    ∑ k : Fin m, cisoidAmpVec a θ t k = cisoidSignal a θ t := rfl

/-- Multi-snapshot cisoidal amplitude matrix
$C = [\mathbf{c}(0) \ \cdots \ \mathbf{c}(L_{\mathbf{x}} - 1)] \in \mathbb{C}^{m \times
L_{\mathbf{x}}}$. -/
def cisoidAmpMatrix {m : ℕ} (a : Fin m → ℂ) (θ : Fin m → ℝ) (L_x : ℕ) :
    Matrix (Fin m) (Fin L_x) ℂ :=
  Matrix.of fun k (j : Fin L_x) ↦ cisoidAmpVec a θ (j : ℤ) k

/-- Definitional unfolding of `cisoidAmpMatrix`. -/
theorem cisoidAmpMatrix_def {m : ℕ} (a : Fin m → ℂ) (θ : Fin m → ℝ) (L_x : ℕ) :
    cisoidAmpMatrix a θ L_x = Matrix.of fun k (j : Fin L_x) ↦ cisoidAmpVec a θ (j : ℤ) k := rfl

@[simp, grind =] theorem cisoidAmpMatrix_apply {m : ℕ} (a : Fin m → ℂ) (θ : Fin m → ℝ) (L_x : ℕ)
    (k : Fin m) (j : Fin L_x) :
    cisoidAmpMatrix a θ L_x k j = a k * Complex.exp (Complex.I * (θ k : ℂ) * (j : ℂ)) := by
  simp [cisoidAmpMatrix_def]

/-- Multiplying `cisoidAmpMatrix a θ L_x` by a standard basis vector extracts the column
`cisoidAmpVec a θ j`. -/
@[grind =] theorem cisoidAmpMatrix_mulVec_single {m L_x : ℕ} (a : Fin m → ℂ) (θ : Fin m → ℝ)
    (j : Fin L_x) :
    cisoidAmpMatrix a θ L_x *ᵥ Pi.single j 1 = cisoidAmpVec a θ (j : ℤ) := by ext k; simp

end CisoidSignalModel

/-! ### 2. G-filter stability, reachability, and transfer function -/

section GFilterStabilityReachability

/-- Discrete-time Schur stability of a complex square matrix $A \in M_n(\mathbb{C})$: every
eigenvalue $\mu \in \mathrm{spectrum}_{\mathbb{C}}(A)$ satisfies $|\mu| < 1$. -/
def IsComplexSchurStable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ μ ∈ spectrum ℂ A, ‖μ‖ < 1

/-- Definitional unfolding of `IsComplexSchurStable`. -/
theorem isComplexSchurStable_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    IsComplexSchurStable A = (∀ μ ∈ spectrum ℂ A, ‖μ‖ < 1) := rfl

@[simp, grind =] theorem isComplexSchurStable_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} :
    IsComplexSchurStable A ↔ ∀ μ ∈ spectrum ℂ A, ‖μ‖ < 1 := Iff.rfl

/-- Gelfand spectral-radius exponential Frobenius-norm contraction bound for a Schur-stable complex
matrix: there exist $C > 0$ and $\gamma \in (0, 1)$ with $\|A^k\|_{\mathrm{F}} \le C \gamma^k$ for
all $k \in \mathbb{N}$. -/
theorem IsComplexSchurStable.exists_frobenius_pow_bound {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : IsComplexSchurStable A) :
    ∃ C > 0, ∃ γ ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℕ, ‖A ^ k‖ ≤ C * γ ^ k := by
  by_cases hne : Nonempty (Fin n)
  · have hlt : spectralRadius ℂ A < (1 : NNReal) :=
      spectrum.spectralRadius_lt_of_forall_lt A (r := 1) fun μ hμ ↦ mod_cast hA μ hμ
    rw [spectrum.spectralRadius_eq_gelfandRadius] at hlt
    have hgr : gelfandRadius A < 1 := ENNReal.ofReal_lt_one.mp (by simpa using hlt)
    have hgr0 : 0 ≤ gelfandRadius A := gelfandRadius_nonneg A
    let γ : ℝ := (gelfandRadius A + 1) / 2
    obtain ⟨C, hC, hpow⟩ :=
      norm_pow_le_mul_pow_of_gelfandRadius_lt A (r := γ) (by dsimp [γ]; linarith)
    exact ⟨C, hC, γ, ⟨by dsimp [γ]; linarith, by dsimp [γ]; linarith⟩, hpow⟩
  · have : IsEmpty (Fin n) := not_nonempty_iff.mp hne
    refine ⟨1, zero_lt_one, 1 / 2, ⟨by norm_num, by norm_num⟩, fun k ↦ ?_⟩
    rw [Subsingleton.elim (A ^ k) 0, norm_zero]; positivity

/-- A complex square matrix $A \in M_n(\mathbb{C})$ is Schur stable if and only if $A^k \to 0$ as
$k \to \infty$. -/
theorem isComplexSchurStable_iff_tendsto_pow_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} :
    IsComplexSchurStable A ↔ Tendsto (fun k : ℕ ↦ A ^ k) atTop (𝓝 0) := by
  constructor
  · intro hA
    obtain ⟨C, _, γ, hγ, hpow⟩ := hA.exists_frobenius_pow_bound
    exact squeeze_zero_norm hpow <| by
      simpa [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ.1.le hγ.2).const_mul C
  · intro hlim μ hμ
    obtain ⟨v, hv_ne, hAv⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
    have hpow : ∀ k : ℕ, (A ^ k) *ᵥ v = (μ ^ k) • v := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, hAv, smul_smul, pow_succ]
    obtain ⟨i, hi⟩ : ∃ i : Fin n, v i ≠ 0 := Function.ne_iff.mp hv_ne
    have hcont : Continuous (fun M : Matrix (Fin n) (Fin n) ℂ ↦ (M *ᵥ v) i) := by fun_prop
    have hv_tendsto : Tendsto (fun k : ℕ ↦ ((A ^ k) *ᵥ v) i) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (hcont.tendsto 0).comp hlim
    have hμ_tendsto : Tendsto (fun k : ℕ ↦ μ ^ k * v i) atTop (𝓝 0) :=
      hv_tendsto.congr fun k ↦ by simp [hpow k]
    exact tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.mp
      (by simpa [hi] using hμ_tendsto.mul_const (v i)⁻¹)

/-- Resolvent invertibility outside the open unit disk: if $A$ is Schur stable and $|z| \ge 1$,
then $z I - A$ is invertible. -/
theorem IsComplexSchurStable.isUnit_smul_one_sub {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : IsComplexSchurStable A) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    IsUnit (z • (1 : Matrix (Fin n) (Fin n) ℂ) - A) := by
  by_contra hnot
  have hmem : z ∈ spectrum ℂ A := by
    rw [spectrum.mem_iff]; simpa [Algebra.algebraMap_eq_smul_one] using hnot
  linarith [hA z hmem]

/-- Resolvent invertibility on the unit circle: if $A$ is Schur stable, then $e^{i \theta} I - A$
is invertible for every $\theta \in \mathbb{R}$. -/
theorem IsComplexSchurStable.isUnit_exp_smul_one_sub {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : IsComplexSchurStable A) (θ : ℝ) :
    IsUnit (Complex.exp (Complex.I * (θ : ℂ)) • (1 : Matrix (Fin n) (Fin n) ℂ) - A) :=
  hA.isUnit_smul_one_sub (by rw [norm_exp_I_mul_ofReal])

/-- Single-input Kalman reachability of $(A, \mathbf{b})$ over $\mathbb{C}$: the controllability
matrix $[\mathbf{b}, A \mathbf{b}, \dots, A^{n-1} \mathbf{b}]$ has full rank $n$. -/
def IsReachablePair {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (b : Fin n → ℂ) : Prop :=
  (Matrix.controllabilityVectorMatrix A b).rank = n

/-- Definitional unfolding of `IsReachablePair`. -/
theorem isReachablePair_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (b : Fin n → ℂ) :
    IsReachablePair A b = ((Matrix.controllabilityVectorMatrix A b).rank = n) := rfl

@[simp, grind =] theorem isReachablePair_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    {b : Fin n → ℂ} :
    IsReachablePair A b ↔ (Matrix.controllabilityVectorMatrix A b).rank = n := Iff.rfl

/-- Column-space characterization of `IsReachablePair`: the range of multiplication by
`controllabilityVectorMatrix A b` spans all of $\mathbb{C}^n$ if and only if $(A, \mathbf{b})$ is
reachable. -/
theorem range_controllabilityVectorMatrix_eq_top_iff {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (b : Fin n → ℂ) :
    LinearMap.range (Matrix.controllabilityVectorMatrix A b).mulVecLin = ⊤ ↔
      IsReachablePair A b := by
  have hcard : Module.finrank ℂ (Fin n → ℂ) = n := Module.finrank_fin_fun ℂ
  rw [isReachablePair_iff, Matrix.rank]
  exact ⟨fun h ↦ by rw [h, finrank_top, hcard],
    fun h ↦ Submodule.eq_top_of_finrank_eq (h.trans hcard.symm)⟩

/-- In positive state dimension $n > 0$, reachability of $(A, \mathbf{b})$ implies $\mathbf{b} \neq
0$. -/
theorem IsReachablePair.ne_zero {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℂ} {b : Fin n → ℂ}
    (h : IsReachablePair A b) : b ≠ 0 := by
  rintro rfl
  have hzero : Matrix.controllabilityVectorMatrix A (0 : Fin n → ℂ) = 0 := by ext i t; simp
  exact NeZero.ne n (h.symm.trans (by rw [hzero, Matrix.rank_zero]))

/-- In positive state dimension $n > 0$, reachability of $(A, \mathbf{b})$ implies strictly
positive Euclidean norm $\|\mathbf{b}\|_2 > 0$. -/
theorem IsReachablePair.norm_toLp_pos {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℂ}
    {b : Fin n → ℂ} (h : IsReachablePair A b) : 0 < ‖WithLp.toLp 2 b‖ := by
  rw [norm_pos_iff]; simp [h.ne_zero]

/-- In positive state dimension $n > 0$, reachability of $(A, \mathbf{b})$ implies
$\mathbf{b}^* \mathbf{b} \neq 0$. -/
theorem IsReachablePair.star_dotProduct_self_ne_zero {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℂ} {b : Fin n → ℂ} (h : IsReachablePair A b) :
    star b ⬝ᵥ b ≠ 0 := star_dotProduct_self_eq_zero_iff.not.mpr h.ne_zero

/-- Georgiou filter bank (G-filter) parameter condition: $A \in M_n(\mathbb{C})$ is Schur stable
and $(A, \mathbf{b})$ is a reachable pair. -/
def IsGFilter {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (b : Fin n → ℂ) : Prop :=
  IsComplexSchurStable A ∧ IsReachablePair A b

/-- Definitional unfolding of `IsGFilter`. -/
theorem isGFilter_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (b : Fin n → ℂ) :
    IsGFilter A b = (IsComplexSchurStable A ∧ IsReachablePair A b) := rfl

@[simp, grind =] theorem isGFilter_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} {b : Fin n → ℂ} :
    IsGFilter A b ↔ IsComplexSchurStable A ∧ IsReachablePair A b := Iff.rfl

/-- Projection from `IsGFilter` to `IsComplexSchurStable`. -/
theorem IsGFilter.isComplexSchurStable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} {b : Fin n → ℂ}
    (h : IsGFilter A b) : IsComplexSchurStable A := h.1

/-- Projection from `IsGFilter` to `IsReachablePair`. -/
theorem IsGFilter.isReachablePair {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} {b : Fin n → ℂ}
    (h : IsGFilter A b) : IsReachablePair A b := h.2

/-- Transfer function $G(z) = z (z I - A)^{-1} \mathbf{b} \in \mathbb{C}^n$ of the G-filter with
state matrix $A$ and input vector $\mathbf{b}$. -/
def gFilterTransfer {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (b : Fin n → ℂ) (z : ℂ) : Fin n → ℂ :=
  z • ((z • (1 : Matrix (Fin n) (Fin n) ℂ) - A)⁻¹ *ᵥ b)

/-- Definitional unfolding of `gFilterTransfer`. -/
theorem gFilterTransfer_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (b : Fin n → ℂ) (z : ℂ) :
    gFilterTransfer A b z = z • ((z • (1 : Matrix (Fin n) (Fin n) ℂ) - A)⁻¹ *ᵥ b) := rfl

@[simp] theorem gFilterTransfer_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (b : Fin n → ℂ) :
    gFilterTransfer A b 0 = 0 := by simp [gFilterTransfer_def]

/-- Resolvent equation $(z I - A) G(z) = z \mathbf{b}$ whenever $z I - A$ is invertible. -/
theorem smul_one_sub_mulVec_gFilterTransfer {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (b : Fin n → ℂ) {z : ℂ} (hz : IsUnit (z • (1 : Matrix (Fin n) (Fin n) ℂ) - A)) :
    (z • (1 : Matrix (Fin n) (Fin n) ℂ) - A) *ᵥ gFilterTransfer A b z = z • b := by
  rw [gFilterTransfer_def, mulVec_smul, mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hz), one_mulVec]

/-- Shift-eigenvalue identity $z G(z) = A G(z) + z \mathbf{b}$ whenever $z I - A$ is invertible. -/
theorem smul_gFilterTransfer {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (b : Fin n → ℂ) {z : ℂ}
    (hz : IsUnit (z • (1 : Matrix (Fin n) (Fin n) ℂ) - A)) :
    z • gFilterTransfer A b z = A *ᵥ gFilterTransfer A b z + z • b := by
  have hsub := smul_one_sub_mulVec_gFilterTransfer A b hz
  rw [sub_mulVec, smul_mulVec, one_mulVec] at hsub; exact sub_eq_iff_eq_add'.mp hsub

/-- Convergent Laurent series expansion $G(z) = \sum_{\tau = 0}^\infty z^{-\tau} A^\tau \mathbf{b}$
for any Schur-stable $A$ and any $z \in \mathbb{C}$ with $|z| \ge 1$. -/
theorem IsComplexSchurStable.hasSum_gFilterTransfer {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : IsComplexSchurStable A) (b : Fin n → ℂ) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    HasSum (fun τ : ℕ ↦ (z ^ (-(τ : ℤ))) • (A ^ τ *ᵥ b)) (gFilterTransfer A b z) := by
  have hz0 : z ≠ 0 := by rintro rfl; norm_num at hz
  let B : Matrix (Fin n) (Fin n) ℂ := z⁻¹ • A
  obtain ⟨C, _, γ, hγ, hpow⟩ := hA.exists_frobenius_pow_bound
  have hz_inv_le : ‖z⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ hz
  have hB_norm : ∀ τ : ℕ, ‖B ^ τ‖ ≤ C * γ ^ τ := fun τ ↦ by
    rw [smul_pow, norm_smul, norm_pow]
    exact (mul_le_mul (pow_le_one₀ (norm_nonneg _) hz_inv_le) (hpow τ)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hB_summable : Summable (fun τ : ℕ ↦ B ^ τ) :=
    Summable.of_norm_bounded ((summable_geometric_of_lt_one hγ.1.le hγ.2).mul_left C) hB_norm
  have hB_tendsto : Tendsto (fun N : ℕ ↦ B ^ N) atTop (𝓝 0) :=
    squeeze_zero_norm hB_norm <| by
      simpa [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ.1.le hγ.2).const_mul C
  have hgeom : ∀ N : ℕ, (1 - B) * (∑ τ ∈ Finset.range N, B ^ τ) = 1 - B ^ N := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, mul_add, ih, sub_mul, one_mul, ← pow_succ']; abel
  let S : Matrix (Fin n) (Fin n) ℂ := ∑' τ : ℕ, B ^ τ
  have hS_hasSum : HasSum (fun τ : ℕ ↦ B ^ τ) S := hB_summable.hasSum
  have hmul_lim : Tendsto (fun N : ℕ ↦ (1 - B) * ∑ τ ∈ Finset.range N, B ^ τ)
      atTop (𝓝 ((1 - B) * S)) := by
    have hcont : Continuous (fun M : Matrix (Fin n) (Fin n) ℂ ↦ (1 - B) * M) := by fun_prop
    exact (hcont.tendsto S).comp hS_hasSum.tendsto_sum_nat
  have h1BS : (1 - B) * S = 1 := tendsto_nhds_unique (hmul_lim.congr fun N ↦ hgeom N)
    (by simpa using tendsto_const_nhds.sub hB_tendsto)
  have hinv_S : z • (z • (1 : Matrix (Fin n) (Fin n) ℂ) - A)⁻¹ = S := by
    have hz_sub : z • (1 - B) = z • (1 : Matrix (Fin n) (Fin n) ℂ) - A := by
      simp [B, smul_sub, smul_smul, hz0]
    have hmul : (z • (1 : Matrix (Fin n) (Fin n) ℂ) - A) * (z⁻¹ • S) = 1 := by
      rw [← hz_sub, smul_mul_assoc, mul_smul_comm, smul_smul, mul_inv_cancel₀ hz0, one_smul, h1BS]
    rw [Matrix.inv_eq_right_inv hmul, smul_smul, mul_inv_cancel₀ hz0, one_smul]
  let L : Matrix (Fin n) (Fin n) ℂ →L[ℂ] (Fin n → ℂ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ M *ᵥ b
        map_add' := fun M₁ M₂ ↦ add_mulVec M₁ M₂ b
        map_smul' := fun c M ↦ smul_mulVec c M b }
  have hvec := hS_hasSum.map L L.continuous
  have hterm : (L ∘ fun τ : ℕ ↦ B ^ τ) = fun τ : ℕ ↦ (z ^ (-(τ : ℤ))) • (A ^ τ *ᵥ b) := by
    ext τ i; simp [L, B, smul_pow, smul_mulVec, zpow_natCast, inv_pow]
  have hval : L S = gFilterTransfer A b z := by simp [L, ← hinv_S, gFilterTransfer_def]
  rwa [hterm, hval] at hvec

/-- Frequency-response vector $G(e^{i \theta}) \in \mathbb{C}^n$ of the G-filter evaluated on the
unit circle at angular frequency $\theta \in \mathbb{R}$. -/
def gFilterFreqVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (b : Fin n → ℂ) (θ : ℝ) : Fin n → ℂ :=
  gFilterTransfer A b (Complex.exp (Complex.I * (θ : ℂ)))

/-- Definitional unfolding of `gFilterFreqVec`. -/
theorem gFilterFreqVec_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (b : Fin n → ℂ) (θ : ℝ) :
    gFilterFreqVec A b θ = gFilterTransfer A b (Complex.exp (Complex.I * (θ : ℂ))) := rfl

/-- For a Schur-stable matrix $A$, the frequency-response map $\theta \mapsto G(e^{i \theta})$ is
continuous on $\mathbb{R}$. -/
theorem IsComplexSchurStable.continuous_gFilterFreqVec {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : IsComplexSchurStable A) (b : Fin n → ℂ) : Continuous (gFilterFreqVec A b) := by
  let M : ℝ → Matrix (Fin n) (Fin n) ℂ :=
    fun θ ↦ Complex.exp (Complex.I * (θ : ℂ)) • (1 : Matrix (Fin n) (Fin n) ℂ) - A
  have hM_cont : Continuous M := by fun_prop
  have hdet_ne : ∀ θ : ℝ, (M θ).det ≠ 0 := fun θ ↦
    ((isUnit_iff_isUnit_det _).mp (hA.isUnit_exp_smul_one_sub θ)).ne_zero
  have hinv_cont : Continuous (fun θ : ℝ ↦ (M θ)⁻¹) := by
    have heq : (fun θ : ℝ ↦ (M θ)⁻¹) = fun θ : ℝ ↦ ((M θ).det)⁻¹ • (M θ).adjugate := by
      ext θ i j; rw [Matrix.inv_def, Ring.inverse_eq_inv']
    rw [heq]; exact (hM_cont.matrix_det.inv₀ hdet_ne).smul hM_cont.matrix_adjugate
  have hexp_cont : Continuous (fun θ : ℝ ↦ Complex.exp (Complex.I * (θ : ℂ))) := by fun_prop
  have hmul_cont : Continuous (fun N : Matrix (Fin n) (Fin n) ℂ ↦ N *ᵥ b) := by fun_prop
  exact hexp_cont.smul (hmul_cont.comp hinv_cont)

/-- In positive state dimension $n > 0$, the G-filter frequency-response vector $G(e^{i \theta})$
never vanishes. -/
theorem IsGFilter.gFilterFreqVec_ne_zero {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℂ}
    {b : Fin n → ℂ} (hG : IsGFilter A b) (θ : ℝ) : gFilterFreqVec A b θ ≠ 0 := by
  intro h0
  have hz := smul_one_sub_mulVec_gFilterTransfer A b
    (hG.isComplexSchurStable.isUnit_exp_smul_one_sub θ)
  rw [← gFilterFreqVec_def, h0, mulVec_zero] at hz
  exact hG.isReachablePair.ne_zero ((smul_eq_zero.mp hz.symm).resolve_left (Complex.exp_ne_zero _))

/-- In positive state dimension $n > 0$, the Euclidean norm $\|G(e^{i \theta})\|_2$ is strictly
positive at every angular frequency $\theta \in \mathbb{R}$. -/
theorem IsGFilter.norm_toLp_gFilterFreqVec_pos {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℂ}
    {b : Fin n → ℂ} (hG : IsGFilter A b) (θ : ℝ) :
    0 < ‖WithLp.toLp 2 (gFilterFreqVec A b θ)‖ := by
  rw [norm_pos_iff]; simp [hG.gFilterFreqVec_ne_zero θ]

/-- G-filter steering matrix $\mathbf{G}(\boldsymbol{\theta}) = [G(e^{i \theta_1}) \ \cdots \
G(e^{i \theta_m})] \in \mathbb{C}^{n \times m}$ evaluated at a tuple of angular frequencies
$\boldsymbol{\theta} \in \mathbb{R}^m$. -/
def gFilterMatrix {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (b : Fin n → ℂ) (θ : Fin m → ℝ) :
    Matrix (Fin n) (Fin m) ℂ :=
  Matrix.of fun j k ↦ gFilterFreqVec A b (θ k) j

/-- Definitional unfolding of `gFilterMatrix`. -/
theorem gFilterMatrix_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (b : Fin n → ℂ)
    (θ : Fin m → ℝ) :
    gFilterMatrix A b θ = Matrix.of fun j k ↦ gFilterFreqVec A b (θ k) j := rfl

@[simp, grind =] theorem gFilterMatrix_apply {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (b : Fin n → ℂ) (θ : Fin m → ℝ) (j : Fin n) (k : Fin m) :
    gFilterMatrix A b θ j k = gFilterFreqVec A b (θ k) j := rfl

/-- Multiplying `gFilterMatrix A b θ` by a standard basis vector extracts the steering column
`gFilterFreqVec A b (θ k)`. -/
@[grind =] theorem gFilterMatrix_mulVec_single {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (b : Fin n → ℂ) (θ : Fin m → ℝ) (k : Fin m) :
    gFilterMatrix A b θ *ᵥ Pi.single k 1 = gFilterFreqVec A b (θ k) := by ext j; simp

/-- Action of `gFilterMatrix A b θ` on a coefficient vector $c \in \mathbb{C}^m$ as a linear
combination of the columns $G(e^{i \theta_k})$. -/
theorem gFilterMatrix_mulVec {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (b : Fin n → ℂ)
    (θ : Fin m → ℝ) (c : Fin m → ℂ) :
    gFilterMatrix A b θ *ᵥ c = ∑ k : Fin m, c k • gFilterFreqVec A b (θ k) := by
  ext j; simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

end GFilterStabilityReachability

/-! ### 3. Chebyshev / Krylov full-rank property of `gFilterMatrix` -/

section GFilterChebyshevRank

private def charpolyKrylovVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (b : Fin n → ℂ) (d : ℕ) :
    Fin n → ℂ :=
  ∑ j ∈ Finset.range (n - d), A.charpoly.coeff (d + 1 + j) • (A ^ j *ᵥ b)

private lemma charpolyKrylovVec_mulVec_sub {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℂ)
    (b : Fin n → ℂ) (z : ℂ) :
    (z • (1 : Matrix (Fin n) (Fin n) ℂ) - A) *ᵥ
        (∑ d ∈ Finset.range n, z ^ d • charpolyKrylovVec A b d) =
      A.charpoly.eval z • b := by
  let χ : Polynomial ℂ := A.charpoly
  have hχ_deg : χ.natDegree = n := by simp [χ, Matrix.charpoly_natDegree_eq_dim]
  have hv_ge : ∀ d : ℕ, n ≤ d → charpolyKrylovVec A b d = 0 := fun d hd ↦ by
    simp [charpolyKrylovVec, Nat.sub_eq_zero_of_le hd]
  have hv_step : ∀ d < n,
      charpolyKrylovVec A b d - A *ᵥ charpolyKrylovVec A b (d + 1) = χ.coeff (d + 1) • b := by
    intro d hd
    have hvd : charpolyKrylovVec A b d = (∑ l ∈ Finset.range (n - (d + 1)),
        χ.coeff (d + 2 + l) • (A ^ (l + 1) *ᵥ b)) + χ.coeff (d + 1) • b := by
      dsimp [charpolyKrylovVec, χ]
      rw [show n - d = (n - (d + 1)) + 1 by omega, Finset.sum_range_succ']
      simp only [Nat.add_zero, pow_zero, one_mulVec]
      exact congrArg (· + χ.coeff (d + 1) • b) (Finset.sum_congr rfl fun l _ ↦ by
        rw [show d + 1 + (l + 1) = d + 2 + l by omega])
    have hAv : A *ᵥ charpolyKrylovVec A b (d + 1) =
        ∑ l ∈ Finset.range (n - (d + 1)), χ.coeff (d + 2 + l) • (A ^ (l + 1) *ᵥ b) := by
      dsimp [charpolyKrylovVec, χ]; rw [mulVec_finsetSum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [mulVec_smul, mulVec_mulVec, ← pow_succ', show d + 1 + 1 + l = d + 2 + l by omega]
    rw [hvd, hAv, add_sub_cancel_left]
  have hv_zero : -(A *ᵥ charpolyKrylovVec A b 0) = χ.coeff 0 • b := by
    have hch : (Polynomial.aeval A χ) *ᵥ b = 0 := by rw [Matrix.aeval_self_charpoly A, zero_mulVec]
    rw [aeval_mulVec_eq_sum A b χ, hχ_deg, Finset.sum_range_succ'] at hch
    have hAv0 : A *ᵥ charpolyKrylovVec A b 0 =
        ∑ j ∈ Finset.range n, χ.coeff (j + 1) • (A ^ (j + 1) *ᵥ b) := by
      rw [show charpolyKrylovVec A b 0 =
        ∑ j ∈ Finset.range n, χ.coeff (0 + 1 + j) • (A ^ j *ᵥ b) by simp [charpolyKrylovVec, χ]]
      rw [mulVec_finsetSum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mulVec_smul, mulVec_mulVec, ← pow_succ', show 0 + 1 + j = j + 1 by omega]
    rw [← hAv0, pow_zero, one_mulVec] at hch
    exact neg_eq_iff_add_eq_zero.mpr (by simpa [add_comm] using hch)
  have hzV : z • ∑ d ∈ Finset.range n, z ^ d • charpolyKrylovVec A b d =
      ∑ d ∈ Finset.range n, z ^ (d + 1) • charpolyKrylovVec A b d := by
    rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun d _ ↦ by rw [smul_smul, pow_succ']
  have hAV : A *ᵥ ∑ d ∈ Finset.range n, z ^ d • charpolyKrylovVec A b d =
      (∑ d ∈ Finset.range n, z ^ (d + 1) • (A *ᵥ charpolyKrylovVec A b (d + 1))) +
        A *ᵥ charpolyKrylovVec A b 0 := by
    rw [mulVec_finsetSum]; simp_rw [mulVec_smul]
    have hL : ∑ x ∈ Finset.range n, z ^ x • (A *ᵥ charpolyKrylovVec A b x) =
        (∑ d ∈ Finset.range (n - 1), z ^ (d + 1) • (A *ᵥ charpolyKrylovVec A b (d + 1))) +
          A *ᵥ charpolyKrylovVec A b 0 := by
      conv_lhs => arg 1; rw [show n = (n - 1) + 1 by omega]
      rw [Finset.sum_range_succ']; simp
    have hR : ∑ d ∈ Finset.range n, z ^ (d + 1) • (A *ᵥ charpolyKrylovVec A b (d + 1)) =
        ∑ d ∈ Finset.range (n - 1), z ^ (d + 1) • (A *ᵥ charpolyKrylovVec A b (d + 1)) := by
      conv_lhs => arg 1; rw [show n = (n - 1) + 1 by omega]
      rw [Finset.sum_range_succ, hv_ge ((n - 1) + 1) (by omega), mulVec_zero, smul_zero, add_zero]
    rw [hL, hR]
  rw [sub_mulVec, smul_mulVec, one_mulVec, hzV, hAV]
  have hsub : (∑ d ∈ Finset.range n, z ^ (d + 1) • charpolyKrylovVec A b d) -
      ∑ d ∈ Finset.range n, z ^ (d + 1) • (A *ᵥ charpolyKrylovVec A b (d + 1)) =
      ∑ d ∈ Finset.range n,
        z ^ (d + 1) • (charpolyKrylovVec A b d - A *ᵥ charpolyKrylovVec A b (d + 1)) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun d _ ↦ (smul_sub _ _ _).symm
  rw [sub_add_eq_sub_sub, hsub, sub_eq_add_neg, hv_zero]
  have hsteps : ∑ d ∈ Finset.range n,
      z ^ (d + 1) • (charpolyKrylovVec A b d - A *ᵥ charpolyKrylovVec A b (d + 1)) =
      ∑ d ∈ Finset.range n, (χ.coeff (d + 1) * z ^ (d + 1)) • b :=
    Finset.sum_congr rfl fun d hd ↦ by rw [hv_step d (Finset.mem_range.mp hd), smul_smul, mul_comm]
  have hχ_eval : χ.eval z = ∑ k ∈ Finset.range (n + 1), χ.coeff k * z ^ k := by
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow χ, hχ_deg]
    simp [Polynomial.eval_finsetSum]
  rw [hsteps, show A.charpoly.eval z = χ.eval z from rfl, hχ_eval, Finset.sum_range_succ',
    pow_zero, mul_one, add_smul, Finset.sum_smul]

/-- Rational numerator identity for a G-filter: for any nonzero vector $\mathbf{u} \in
\mathbb{C}^n$, there exists a nonzero polynomial $P \in \mathbb{C}[X]$ of degree strictly less than
$n$ such that $\chi_A(z) \cdot \mathbf{u}^* (z I - A)^{-1} \mathbf{b} = P(z)$ whenever $z I - A$ is
invertible. -/
theorem IsGFilter.exists_polynomial_charpoly_mul_resolvent {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} {b : Fin n → ℂ} (hG : IsGFilter A b)
    {u : Fin n → ℂ} (hu : u ≠ 0) :
    ∃ P : Polynomial ℂ, P ≠ 0 ∧ P.natDegree < n ∧
      ∀ z : ℂ, IsUnit (z • (1 : Matrix (Fin n) (Fin n) ℂ) - A) →
        A.charpoly.eval z * (star u ⬝ᵥ ((z • (1 : Matrix (Fin n) (Fin n) ℂ) - A)⁻¹ *ᵥ b)) =
          P.eval z := by
  have hn : 0 < n := by
    by_contra hn0; obtain rfl : n = 0 := by omega
    exact hu (Subsingleton.elim _ _)
  let P : Polynomial ℂ :=
    ∑ d ∈ Finset.range n, Polynomial.C (star u ⬝ᵥ charpolyKrylovVec A b d) * Polynomial.X ^ d
  have hP_deg : P.natDegree < n :=
    (Polynomial.natDegree_sum_le _ _).trans_lt
      ((Finset.sup_lt_iff hn).mpr fun d hd ↦
        (Polynomial.natDegree_C_mul_X_pow_le _ d).trans_lt (Finset.mem_range.mp hd))
  have hP_ne : P ≠ 0 := by
    intro hP0
    have hvd_zero : ∀ d < n, star u ⬝ᵥ charpolyKrylovVec A b d = 0 := fun d hd ↦ by
      have hcoeff : P.coeff d = 0 := by rw [hP0, Polynomial.coeff_zero]
      dsimp [P] at hcoeff
      rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single d] at hcoeff
      · simpa using hcoeff
      · intro k _ hkd; simp [Polynomial.coeff_X_pow, hkd.symm]
      · intro hd'; exact False.elim (hd' (Finset.mem_range.mpr hd))
    have hpow_zero : ∀ m < n, star u ⬝ᵥ (A ^ m *ᵥ b) = 0 := by
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        intro hm
        have hzero_d := hvd_zero (n - 1 - m) (by omega)
        have hv_decomp : charpolyKrylovVec A b (n - 1 - m) =
            (∑ j ∈ Finset.range m, A.charpoly.coeff (n - m + j) • (A ^ j *ᵥ b)) + A ^ m *ᵥ b := by
          dsimp [charpolyKrylovVec]
          rw [show n - (n - 1 - m) = m + 1 by omega, Finset.sum_range_succ]
          have hlead : A.charpoly.coeff n = 1 := by
            have hdeg : A.charpoly.natDegree = n := by simp [Matrix.charpoly_natDegree_eq_dim]
            have hlc := A.charpoly_monic.leadingCoeff
            rwa [Polynomial.leadingCoeff, hdeg] at hlc
          rw [show (n - 1 - m) + 1 + m = n by omega, hlead, one_smul]
          exact congrArg (· + A ^ m *ᵥ b)
            (Finset.sum_congr rfl fun j _ ↦ by rw [show (n - 1 - m) + 1 + j = n - m + j by omega])
        rw [hv_decomp, dotProduct_add, dotProduct_sum] at hzero_d
        have hprev : ∑ j ∈ Finset.range m,
            star u ⬝ᵥ (A.charpoly.coeff (n - m + j) • (A ^ j *ᵥ b)) = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by
            rw [dotProduct_smul, smul_eq_mul,
              ih j (Finset.mem_range.mp hj) ((Finset.mem_range.mp hj).trans hm), mul_zero]
        rwa [hprev, zero_add] at hzero_d
    have hu_mem : u ∈ LinearMap.range (Matrix.controllabilityVectorMatrix A b).mulVecLin := by
      rw [(range_controllabilityVectorMatrix_eq_top_iff A b).mpr hG.isReachablePair]; trivial
    obtain ⟨w, hw⟩ := LinearMap.mem_range.mp hu_mem
    have hu_sum : u = ∑ t : Fin (Fintype.card (Fin n)), w t • (A ^ (t : ℕ) *ᵥ b) := by
      rw [← hw]; ext i; simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
    have huu : star u ⬝ᵥ u = 0 := by
      nth_rw 2 [hu_sum]
      rw [dotProduct_sum]
      exact Finset.sum_eq_zero fun t _ ↦ by
        rw [dotProduct_smul, smul_eq_mul, hpow_zero t.1 (t.isLt.trans_eq (Fintype.card_fin n)),
          mul_zero]
    exact hu (star_dotProduct_self_eq_zero_iff.mp huu)
  refine ⟨P, hP_ne, hP_deg, fun z hz ↦ ?_⟩
  have hmul := congrArg ((z • (1 : Matrix (Fin n) (Fin n) ℂ) - A)⁻¹ *ᵥ ·)
    (charpolyKrylovVec_mulVec_sub hn A b z)
  rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hz), one_mulVec,
    mulVec_smul] at hmul
  have hdot := congrArg (star u ⬝ᵥ ·) hmul
  rw [dotProduct_smul, smul_eq_mul] at hdot
  rw [← hdot]
  dsimp [P]
  rw [dotProduct_sum, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [dotProduct_smul, smul_eq_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, mul_comm]

/-- Chebyshev root bound for a G-filter: for any nonzero vector $\mathbf{u} \in \mathbb{C}^n$,
at most $n - 1$ angular frequencies in $[0, 2 \pi)$ satisfy $\mathbf{u}^* G(e^{i \theta}) = 0$. -/
theorem card_zeros_gFilterFreqVec_lt {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} {b : Fin n → ℂ} (hG : IsGFilter A b)
    {u : Fin n → ℂ} (hu : u ≠ 0) (s : Finset ℝ)
    (hs_mem : ∀ θ ∈ s, θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi))
    (hs_zero : ∀ θ ∈ s, star u ⬝ᵥ gFilterFreqVec A b θ = 0) : s.card < n := by
  obtain ⟨P, hP_ne, hP_deg, hP_eval⟩ := hG.exists_polynomial_charpoly_mul_resolvent hu
  let f : ℝ → ℂ := fun θ ↦ Complex.exp (Complex.I * (θ : ℂ))
  have hinj : Set.InjOn f s := fun θ₁ h₁ θ₂ h₂ heq ↦
    injOn_exp_I_mul_Ico_two_pi (hs_mem θ₁ h₁) (hs_mem θ₂ h₂) heq
  have hsub : s.image f ⊆ P.roots.toFinset := by
    intro z hz
    obtain ⟨θ, hθs, rfl⟩ := Finset.mem_image.mp hz
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
    have hdot0 := hs_zero θ hθs
    rw [gFilterFreqVec_def, gFilterTransfer_def, dotProduct_smul, smul_eq_mul] at hdot0
    have hres0 := (mul_eq_zero.mp hdot0).resolve_left (Complex.exp_ne_zero _)
    rw [← hP_eval (f θ) (hG.isComplexSchurStable.isUnit_exp_smul_one_sub θ), hres0, mul_zero]
  calc s.card
      = (s.image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ P.roots.card := Multiset.toFinset_card_le P.roots
    _ ≤ P.natDegree := Polynomial.card_roots' P
    _ < n := hP_deg

private lemma exists_injective_extension_Ico {r : ℕ} (k : ℕ) {θ : Fin r → ℝ}
    (hθ_inj : Function.Injective θ)
    (hθ_mem : ∀ i : Fin r, θ i ∈ Set.Ico (0 : ℝ) (2 * Real.pi)) :
    ∃ θ' : Fin (r + k) → ℝ, Function.Injective θ' ∧
      (∀ i : Fin (r + k), θ' i ∈ Set.Ico (0 : ℝ) (2 * Real.pi)) ∧
      ∀ i : Fin r, θ' (Fin.castAdd k i) = θ i := by
  induction k with
  | zero =>
    let e : Fin (r + 0) ≃ Fin r := finCongr (Nat.add_zero r)
    exact ⟨θ ∘ e, hθ_inj.comp e.injective, fun i ↦ hθ_mem (e i), fun _ ↦ congrArg θ rfl⟩
  | succ k ih =>
    obtain ⟨θ₁, hθ₁_inj, hθ₁_mem, hθ₁_ext⟩ := ih
    obtain ⟨x, hx_mem, hx_not_range⟩ :=
      ((Set.Ico_infinite (by positivity : (0 : ℝ) < 2 * Real.pi)).sdiff
        (Set.finite_range θ₁)).nonempty
    let θ' : Fin (r + k + 1) → ℝ := Fin.snoc θ₁ x
    refine ⟨θ', ?_, ?_, ?_⟩
    · intro i j
      refine i.lastCases ?_ (fun i₀ ↦ ?_)
      · refine j.lastCases (fun _ ↦ rfl) (fun j₀ hij ↦ ?_)
        dsimp [θ'] at hij; rw [Fin.snoc_last, Fin.snoc_castSucc] at hij
        exact False.elim (hx_not_range ⟨j₀, hij.symm⟩)
      · refine j.lastCases (fun hij ↦ ?_) (fun j₀ hij ↦ ?_)
        · dsimp [θ'] at hij; rw [Fin.snoc_castSucc, Fin.snoc_last] at hij
          exact False.elim (hx_not_range ⟨i₀, hij⟩)
        · dsimp [θ'] at hij; rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at hij
          exact congrArg Fin.castSucc (hθ₁_inj hij)
    · intro i
      exact i.lastCases (by simpa [θ'] using hx_mem) (fun i₀ ↦ by simpa [θ'] using hθ₁_mem i₀)
    · intro i
      dsimp [θ']
      have hcast : Fin.castAdd (k + 1) i = (Fin.castAdd k i).castSucc := rfl
      rw [hcast, Fin.snoc_castSucc, hθ₁_ext i]

private lemma mulVec_injective_gFilterMatrix_square {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} {b : Fin n → ℂ} (hG : IsGFilter A b)
    {θ : Fin n → ℝ} (hθ_inj : Function.Injective θ)
    (hθ_mem : ∀ k : Fin n, θ k ∈ Set.Ico (0 : ℝ) (2 * Real.pi)) :
    Function.Injective (gFilterMatrix A b θ).mulVec := by
  rw [← Matrix.rank_eq_card_iff_mulVec_injective, Fintype.card_fin]
  by_contra hne
  have hlt : (gFilterMatrix A b θ).rank < n :=
    lt_of_le_of_ne (by simpa using (gFilterMatrix A b θ).rank_le_card_width) hne
  have hnot_inj : ¬ Function.Injective (gFilterMatrix A b θ)ᵀ.mulVec := by
    rw [← Matrix.rank_eq_card_iff_mulVec_injective, Matrix.rank_transpose, Fintype.card_fin]
    exact ne_of_lt hlt
  have hker_ne : LinearMap.ker (gFilterMatrix A b θ)ᵀ.mulVecLin ≠ ⊥ := fun hbot ↦
    hnot_inj (LinearMap.ker_eq_bot.mp hbot)
  obtain ⟨w, hw_mem, hw_ne⟩ :=
    Submodule.ne_bot_iff (LinearMap.ker (gFilterMatrix A b θ)ᵀ.mulVecLin) |>.mp hker_ne
  have hw0 : (gFilterMatrix A b θ)ᵀ *ᵥ w = 0 := LinearMap.mem_ker.mp hw_mem
  let u : Fin n → ℂ := star w
  have hzeros : ∀ k : Fin n, star u ⬝ᵥ gFilterFreqVec A b (θ k) = 0 := fun k ↦ by
    simpa [u, Matrix.mulVec, dotProduct, mul_comm] using congrFun hw0 k
  let s : Finset ℝ := Finset.univ.image θ
  have hs_card : s.card = n := by rw [Finset.card_image_of_injective _ hθ_inj, Finset.card_fin]
  have hlt_n := card_zeros_gFilterFreqVec_lt hG (star_ne_zero.mpr hw_ne) s
    (fun ϑ hϑ ↦ by obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hϑ; exact hθ_mem k)
    (fun ϑ hϑ ↦ by obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hϑ; exact hzeros k)
  omega

/-- Full-column-rank injectivity of `gFilterMatrix A b θ`: for any G-filter $(A, \mathbf{b})$ of
dimension $n$, any $r \le n$, and any $r$ distinct frequencies $\theta_k \in [0, 2 \pi)$,
matrix-vector multiplication by $\mathbf{G}(\boldsymbol{\theta})$ is injective. -/
theorem mulVec_injective_gFilterMatrix {n r : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} {b : Fin n → ℂ}
    (hG : IsGFilter A b) (hr : r ≤ n) {θ : Fin r → ℝ} (hθ_inj : Function.Injective θ)
    (hθ_mem : ∀ k : Fin r, θ k ∈ Set.Ico (0 : ℝ) (2 * Real.pi)) :
    Function.Injective (gFilterMatrix A b θ).mulVec := by
  obtain ⟨θ₀, hθ₀_inj, hθ₀_mem, hθ₀_ext⟩ :=
    exists_injective_extension_Ico (n - r) hθ_inj hθ_mem
  let e : Fin n ≃ Fin (r + (n - r)) := finCongr (Nat.add_sub_cancel' hr).symm
  let θ' : Fin n → ℝ := θ₀ ∘ e
  have hθ'_cast : ∀ k : Fin r, θ' (Fin.castLE hr k) = θ k := fun k ↦ by
    have he : e (Fin.castLE hr k) = Fin.castAdd (n - r) k := by ext; simp [e]
    dsimp [θ']; rw [he, hθ₀_ext]
  have hinj_sq := mulVec_injective_gFilterMatrix_square hG (hθ₀_inj.comp e.injective)
    (fun i ↦ hθ₀_mem (e i))
  refine LinearMap.ker_eq_bot.mp
    ((Submodule.eq_bot_iff (LinearMap.ker (gFilterMatrix A b θ).mulVecLin)).mpr fun c hc ↦ ?_)
  change gFilterMatrix A b θ *ᵥ c = 0 at hc
  let c' : Fin n → ℂ := fun i ↦ if hi : i.1 < r then c ⟨i.1, hi⟩ else 0
  have hc'_eq : gFilterMatrix A b θ' *ᵥ c' = 0 := by
    rw [gFilterMatrix_mulVec]
    have hsplit : ∑ i : Fin n, c' i • gFilterFreqVec A b (θ' i) =
        ∑ k : Fin r, c k • gFilterFreqVec A b (θ k) := by
      rw [← e.symm.sum_comp, Fin.sum_univ_add]
      have hzero : ∑ j : Fin (n - r),
          c' (e.symm (Fin.natAdd r j)) • gFilterFreqVec A b (θ' (e.symm (Fin.natAdd r j))) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          have hge : ¬ (e.symm (Fin.natAdd r j)).1 < r := by simp [e]
          simp [c', hge]
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have heq : e.symm (Fin.castAdd (n - r) k) = Fin.castLE hr k := by ext; simp [e]
      simp [c', heq, hθ'_cast]
    rw [hsplit, ← gFilterMatrix_mulVec]; exact hc
  have hc'0 : c' = 0 := hinj_sq (by simpa using hc'_eq)
  ext k; simpa [c', k.isLt] using congrFun hc'0 (Fin.castLE hr k)

/-- For any G-filter $(A, \mathbf{b})$ of dimension $n$, any $r \le n$, and any $r$ distinct
frequencies $\theta_k \in [0, 2 \pi)$, the steering matrix $\mathbf{G}(\boldsymbol{\theta})$ has
full column rank $r$. -/
theorem rank_gFilterMatrix {n r : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} {b : Fin n → ℂ}
    (hG : IsGFilter A b) (hr : r ≤ n) {θ : Fin r → ℝ} (hθ_inj : Function.Injective θ)
    (hθ_mem : ∀ k : Fin r, θ k ∈ Set.Ico (0 : ℝ) (2 * Real.pi)) :
    (gFilterMatrix A b θ).rank = r := by
  simpa using (Matrix.rank_eq_card_iff_mulVec_injective (gFilterMatrix A b θ)).mpr
    (mulVec_injective_gFilterMatrix hG hr hθ_inj hθ_mem)

/-- Square invertibility of `gFilterMatrix A b θ`: for $n$ distinct frequencies $\theta_k \in
[0, 2 \pi)$, the $n \times n$ steering matrix $\mathbf{G}(\boldsymbol{\theta})$ is invertible. -/
theorem isUnit_gFilterMatrix {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} {b : Fin n → ℂ}
    (hG : IsGFilter A b) {θ : Fin n → ℝ} (hθ_inj : Function.Injective θ)
    (hθ_mem : ∀ k : Fin n, θ k ∈ Set.Ico (0 : ℝ) (2 * Real.pi)) :
    IsUnit (gFilterMatrix A b θ) :=
  Matrix.mulVec_injective_iff_isUnit.mp (mulVec_injective_gFilterMatrix hG le_rfl hθ_inj hθ_mem)

end GFilterChebyshevRank

/-! ### 4. Steady-state and finite-length G-filtering -/

section GFilterSteadyStateAndTransient

/-- Steady-state bilateral convolution output
$\mathbf{x}(t) = \sum_{\tau = 0}^\infty y(t - \tau) A^\tau \mathbf{b} \in \mathbb{C}^n$ of the
G-filter driven by a discrete-time signal $y : \mathbb{Z} \to \mathbb{C}$. -/
def gFilterSteadyState {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (b : Fin n → ℂ)
    (y : ℤ → ℂ) (t : ℤ) : Fin n → ℂ :=
  ∑' τ : ℕ, y (t - τ) • (A ^ τ *ᵥ b)

/-- Definitional unfolding of `gFilterSteadyState`. -/
theorem gFilterSteadyState_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (b : Fin n → ℂ)
    (y : ℤ → ℂ) (t : ℤ) :
    gFilterSteadyState A b y t = ∑' τ : ℕ, y (t - τ) • (A ^ τ *ᵥ b) := rfl

/-- Multi-snapshot output matrix $X = [\mathbf{x}(0) \ \cdots \ \mathbf{x}(L_{\mathbf{x}} - 1)] \in
\mathbb{C}^{n \times L_{\mathbf{x}}}$ collecting $L_{\mathbf{x}}$ successive steady-state output
vectors of the G-filter. -/
def gFilterSteadyStateMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (b : Fin n → ℂ)
    (y : ℤ → ℂ) (L_x : ℕ) : Matrix (Fin n) (Fin L_x) ℂ :=
  Matrix.of fun i (j : Fin L_x) ↦ gFilterSteadyState A b y (j : ℤ) i

/-- Definitional unfolding of `gFilterSteadyStateMatrix`. -/
theorem gFilterSteadyStateMatrix_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (b : Fin n → ℂ)
    (y : ℤ → ℂ) (L_x : ℕ) :
    gFilterSteadyStateMatrix A b y L_x =
      Matrix.of fun i (j : Fin L_x) ↦ gFilterSteadyState A b y (j : ℤ) i := rfl

@[simp, grind =] theorem gFilterSteadyStateMatrix_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (b : Fin n → ℂ) (y : ℤ → ℂ) (L_x : ℕ) (i : Fin n) (j : Fin L_x) :
    gFilterSteadyStateMatrix A b y L_x i j = gFilterSteadyState A b y (j : ℤ) i := rfl

/-- Unconditional summability of the G-filter steady-state series for any Schur-stable matrix $A$
and uniformly bounded input $y : \mathbb{Z} \to \mathbb{C}$. -/
theorem IsComplexSchurStable.summable_gFilterSteadyState {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : IsComplexSchurStable A) (b : Fin n → ℂ) {y : ℤ → ℂ}
    (hy : ∃ M : ℝ, ∀ t : ℤ, ‖y t‖ ≤ M) (t : ℤ) :
    Summable (fun τ : ℕ ↦ y (t - τ) • (A ^ τ *ᵥ b)) := by
  obtain ⟨M₀, hM₀⟩ := hy
  obtain ⟨C, _, γ, hγ, hpow⟩ := hA.exists_frobenius_pow_bound
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one hγ.1.le hγ.2).mul_left (max M₀ 0 * ((n : ℝ) * C * ‖b‖)))
    fun τ ↦ ?_
  rw [norm_smul]
  have hvec : ‖A ^ τ *ᵥ b‖ ≤ ((n : ℝ) * C * ‖b‖) * γ ^ τ :=
    (norm_mulVec_le_card_mul_frobenius (A ^ τ) b).trans <| by
      calc (n : ℝ) * ‖A ^ τ‖ * ‖b‖
          ≤ (n : ℝ) * (C * γ ^ τ) * ‖b‖ := by gcongr; exact hpow τ
        _ = ((n : ℝ) * C * ‖b‖) * γ ^ τ := by ring
  exact (mul_le_mul ((hM₀ (t - τ)).trans (le_max_left M₀ 0)) hvec (norm_nonneg _)
    (le_max_right M₀ 0)).trans_eq (by ring)

/-- State-space recursion $\mathbf{x}(t) = A \mathbf{x}(t - 1) + y(t) \mathbf{b}$ satisfied by
`gFilterSteadyState A b y` for any Schur-stable $A$ and bounded signal $y$. -/
theorem IsComplexSchurStable.gFilterSteadyState_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : IsComplexSchurStable A) (b : Fin n → ℂ) {y : ℤ → ℂ}
    (hy : ∃ M : ℝ, ∀ t : ℤ, ‖y t‖ ≤ M) (t : ℤ) :
    gFilterSteadyState A b y t = A *ᵥ gFilterSteadyState A b y (t - 1) + y t • b := by
  have hsum_t := hA.summable_gFilterSteadyState b hy t
  have hsum_prev := hA.summable_gFilterSteadyState b hy (t - 1)
  rw [gFilterSteadyState_def, hsum_t.tsum_eq_zero_add]
  have h0 : y (t - ((0 : ℕ) : ℤ)) • (A ^ 0 *ᵥ b) = y t • b := by simp
  have htail : (fun τ : ℕ ↦ y (t - ((τ + 1 : ℕ) : ℤ)) • (A ^ (τ + 1) *ᵥ b)) =
      fun τ : ℕ ↦ A *ᵥ (y ((t - 1) - (τ : ℤ)) • (A ^ τ *ᵥ b)) := by
    ext τ i
    rw [show t - ((τ + 1 : ℕ) : ℤ) = (t - 1) - (τ : ℤ) by push_cast; ring,
      pow_succ', ← mulVec_mulVec, mulVec_smul]
  let L : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) := LinearMap.toContinuousLinearMap A.mulVecLin
  have hL : ∑' τ : ℕ, A *ᵥ (y ((t - 1) - (τ : ℤ)) • (A ^ τ *ᵥ b)) =
      A *ᵥ gFilterSteadyState A b y (t - 1) := by
    have hmap := (hsum_prev.hasSum.map L L.continuous).tsum_eq
    have hfun : (L ∘ fun τ : ℕ ↦ y ((t - 1) - (τ : ℤ)) • (A ^ τ *ᵥ b)) =
        fun τ : ℕ ↦ A *ᵥ (y ((t - 1) - (τ : ℤ)) • (A ^ τ *ᵥ b)) := rfl
    rwa [hfun] at hmap
  rw [h0, htail, hL, add_comm]

/-- Superposition of `gFilterSteadyState` for bounded signals $y_1, y_2 : \mathbb{Z} \to
\mathbb{C}$. -/
theorem IsComplexSchurStable.gFilterSteadyState_add {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : IsComplexSchurStable A) (b : Fin n → ℂ) {y₁ y₂ : ℤ → ℂ}
    (hy₁ : ∃ M : ℝ, ∀ t : ℤ, ‖y₁ t‖ ≤ M) (hy₂ : ∃ M : ℝ, ∀ t : ℤ, ‖y₂ t‖ ≤ M) (t : ℤ) :
    gFilterSteadyState A b (fun s ↦ y₁ s + y₂ s) t =
      gFilterSteadyState A b y₁ t + gFilterSteadyState A b y₂ t := by
  dsimp [gFilterSteadyState]; simp_rw [add_smul]
  exact (hA.summable_gFilterSteadyState b hy₁ t).tsum_add (hA.summable_gFilterSteadyState b hy₂ t)

/-- Steady-state response to a noiseless cisoidal signal:
$\tilde{\mathbf{s}}(t) = \mathbf{G}(\boldsymbol{\theta}) \mathbf{c}(t)$. -/
theorem IsComplexSchurStable.gFilterSteadyState_cisoidSignal {n m : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsComplexSchurStable A) (b : Fin n → ℂ)
    (a : Fin m → ℂ) (θ : Fin m → ℝ) (t : ℤ) :
    gFilterSteadyState A b (cisoidSignal a θ) t = gFilterMatrix A b θ *ᵥ cisoidAmpVec a θ t := by
  have hhas_sum := hasSum_sum (s := (Finset.univ : Finset (Fin m))) fun k _ ↦
    (hA.hasSum_gFilterTransfer b (by rw [norm_exp_I_mul_ofReal] :
      1 ≤ ‖Complex.exp (Complex.I * (θ k : ℂ))‖)).const_smul (cisoidAmpVec a θ t k)
  have hterm : (fun τ : ℕ ↦ ∑ k : Fin m, (cisoidAmpVec a θ t k) •
      ((Complex.exp (Complex.I * (θ k : ℂ))) ^ (-(τ : ℤ)) • (A ^ τ *ᵥ b))) =
      fun τ : ℕ ↦ cisoidSignal a θ (t - τ) • (A ^ τ *ᵥ b) := by
    ext τ i
    rw [cisoidSignal_def, Finset.sum_smul]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [cisoidAmpVec_apply, ← Complex.exp_int_mul]
    have hexp : Complex.exp (Complex.I * (θ k : ℂ) * (t : ℂ)) *
        Complex.exp ((-(τ : ℤ) : ℤ) * (Complex.I * (θ k : ℂ))) =
        Complex.exp (Complex.I * (θ k : ℂ) * ((t - (τ : ℤ) : ℤ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [← mul_assoc, mul_assoc (a k), hexp]
  change HasSum _ (∑ k : Fin m, cisoidAmpVec a θ t k • gFilterFreqVec A b (θ k)) at hhas_sum
  rw [hterm, ← gFilterMatrix_mulVec] at hhas_sum
  exact hhas_sum.tsum_eq

/-- Steady-state signal-plus-noise decomposition
$\mathbf{x}(t) = \mathbf{G}(\boldsymbol{\theta}) \mathbf{c}(t) + \tilde{\mathbf{w}}(t)$ for a noisy
cisoidal signal with bounded noise $w$. -/
theorem IsComplexSchurStable.gFilterSteadyState_noisyCisoidSignal {n m : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsComplexSchurStable A) (b : Fin n → ℂ)
    (a : Fin m → ℂ) (θ : Fin m → ℝ) {w : ℤ → ℂ} (hw : ∃ M : ℝ, ∀ t : ℤ, ‖w t‖ ≤ M) (t : ℤ) :
    gFilterSteadyState A b (noisyCisoidSignal a θ w) t =
      gFilterMatrix A b θ *ᵥ cisoidAmpVec a θ t + gFilterSteadyState A b w t := by
  change gFilterSteadyState A b (fun s ↦ cisoidSignal a θ s + w s) t = _
  rw [hA.gFilterSteadyState_add b ⟨∑ k : Fin m, ‖a k‖, norm_cisoidSignal_le a θ⟩ hw t,
    hA.gFilterSteadyState_cisoidSignal b a θ t]

/-- Multi-snapshot noiseless steady-state output matrix factorization
$\tilde{S} = \mathbf{G}(\boldsymbol{\theta}) C$. -/
theorem IsComplexSchurStable.gFilterSteadyStateMatrix_cisoidSignal {n m : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsComplexSchurStable A) (b : Fin n → ℂ)
    (a : Fin m → ℂ) (θ : Fin m → ℝ) (L_x : ℕ) :
    gFilterSteadyStateMatrix A b (cisoidSignal a θ) L_x =
      gFilterMatrix A b θ * cisoidAmpMatrix a θ L_x := by
  ext i j
  rw [gFilterSteadyStateMatrix_apply, hA.gFilterSteadyState_cisoidSignal]
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

/-- Multi-snapshot noisy steady-state output matrix model
$X = \mathbf{G}(\boldsymbol{\theta}) C + \tilde{W}$ for bounded noise $w$. -/
theorem IsComplexSchurStable.gFilterSteadyStateMatrix_noisyCisoidSignal {n m : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsComplexSchurStable A) (b : Fin n → ℂ)
    (a : Fin m → ℂ) (θ : Fin m → ℝ) {w : ℤ → ℂ} (hw : ∃ M : ℝ, ∀ t : ℤ, ‖w t‖ ≤ M) (L_x : ℕ) :
    gFilterSteadyStateMatrix A b (noisyCisoidSignal a θ w) L_x =
      gFilterMatrix A b θ * cisoidAmpMatrix a θ L_x + gFilterSteadyStateMatrix A b w L_x := by
  ext i j
  change gFilterSteadyState A b (noisyCisoidSignal a θ w) (j : ℤ) i =
    (gFilterMatrix A b θ * cisoidAmpMatrix a θ L_x) i j + gFilterSteadyStateMatrix A b w L_x i j
  rw [hA.gFilterSteadyState_noisyCisoidSignal b a θ hw, Pi.add_apply,
    ← hA.gFilterSteadyState_cisoidSignal b a θ (j : ℤ),
    ← gFilterSteadyStateMatrix_apply A b (cisoidSignal a θ) L_x i j,
    hA.gFilterSteadyStateMatrix_cisoidSignal, gFilterSteadyStateMatrix_apply]

/-- Finite-horizon G-filter state sequence $\mathbf{x}_0(t)$ starting from the zero initial state
$\mathbf{x}_0(-1) = \mathbf{0}$: $\mathbf{x}_0(0) = y(0) \mathbf{b}$ and
$\mathbf{x}_0(t + 1) = A \mathbf{x}_0(t) + y(t + 1) \mathbf{b}$. -/
def gFilterZeroInitState {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (b : Fin n → ℂ)
    (y : ℕ → ℂ) : ℕ → Fin n → ℂ
  | 0 => y 0 • b
  | t + 1 => A *ᵥ gFilterZeroInitState A b y t + y (t + 1) • b

/-- Structural recursion characterization of `gFilterZeroInitState`. -/
theorem gFilterZeroInitState_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (b : Fin n → ℂ)
    (y : ℕ → ℂ) :
    gFilterZeroInitState A b y = Nat.rec (y 0 • b) (fun t xt ↦ A *ᵥ xt + y (t + 1) • b) := by
  funext t; induction t with
  | zero => rfl
  | succ t ih => simp only [gFilterZeroInitState, ih]

@[simp, grind =] theorem gFilterZeroInitState_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (b : Fin n → ℂ) (y : ℕ → ℂ) : gFilterZeroInitState A b y 0 = y 0 • b := rfl

@[simp, grind =] theorem gFilterZeroInitState_succ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (b : Fin n → ℂ) (y : ℕ → ℂ) (t : ℕ) :
    gFilterZeroInitState A b y (t + 1) = A *ᵥ gFilterZeroInitState A b y t + y (t + 1) • b := rfl

/-- Explicit finite-convolution formula
$\mathbf{x}_0(t) = \sum_{\tau = 0}^t y(t - \tau) A^\tau \mathbf{b}$ for `gFilterZeroInitState`. -/
theorem gFilterZeroInitState_eq_sum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (b : Fin n → ℂ)
    (y : ℕ → ℂ) (t : ℕ) :
    gFilterZeroInitState A b y t = ∑ τ ∈ Finset.range (t + 1), y (t - τ) • (A ^ τ *ᵥ b) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [gFilterZeroInitState_succ, ih, mulVec_finsetSum, Finset.sum_range_succ'
      (fun τ ↦ y (t + 1 - τ) • (A ^ τ *ᵥ b)) (t + 1), pow_zero, one_mulVec, Nat.sub_zero]
    refine congrArg (· + y (t + 1) • b) (Finset.sum_congr rfl fun τ _ ↦ ?_)
    rw [mulVec_smul, mulVec_mulVec, ← pow_succ', Nat.succ_sub_succ_eq_sub]

/-- Existence of a transient burn-in horizon $L_{\mathrm{s}} \in \mathbb{N}$ satisfying
$\|A^{L_{\mathrm{s}}}\|_{\mathrm{F}} < \varepsilon$ for any Schur-stable $A$ and tolerance
$\varepsilon > 0$. -/
theorem IsComplexSchurStable.exists_pow_norm_lt {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : IsComplexSchurStable A) {ε : ℝ} (hε : 0 < ε) : ∃ L_s : ℕ, ‖A ^ L_s‖ < ε := by
  have hlim :=
    tendsto_zero_iff_norm_tendsto_zero.mp (isComplexSchurStable_iff_tendsto_pow_zero.mp hA)
  exact ((tendsto_order.mp hlim).2 ε hε).exists

/-- Exact transient discrepancy between the zero-initial-state filtered cisoid
`gFilterZeroInitState` and the steady-state cisoidal decomposition
$\mathbf{G}(\boldsymbol{\theta}) \mathbf{c}(L_{\mathrm{s}} + \tau)$ after discarding
$L_{\mathrm{s}}$ samples. -/
theorem IsComplexSchurStable.gFilterZeroInitState_sub_cisoid {n m : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsComplexSchurStable A) (b : Fin n → ℂ)
    (a : Fin m → ℂ) (θ : Fin m → ℝ) (L_s τ : ℕ) :
    gFilterZeroInitState A b (fun k : ℕ ↦ cisoidSignal a θ k) (L_s + τ) -
        gFilterMatrix A b θ *ᵥ cisoidAmpVec a θ (L_s + τ) =
      -(A ^ (L_s + τ + 1) *ᵥ gFilterSteadyState A b (cisoidSignal a θ) (-1)) := by
  have hs_bdd : ∃ M : ℝ, ∀ s : ℤ, ‖cisoidSignal a θ s‖ ≤ M :=
    ⟨∑ k : Fin m, ‖a k‖, norm_cisoidSignal_le a θ⟩
  have hind : ∀ t : ℕ,
      gFilterZeroInitState A b (fun k : ℕ ↦ cisoidSignal a θ k) t -
        gFilterSteadyState A b (cisoidSignal a θ) (t : ℤ) =
        -(A ^ (t + 1) *ᵥ gFilterSteadyState A b (cisoidSignal a θ) (-1)) := fun t ↦ by
    induction t with
    | zero =>
      rw [gFilterZeroInitState_zero, Nat.cast_zero, hA.gFilterSteadyState_eq b hs_bdd 0]
      simp [zero_sub]
    | succ t ih =>
      rw [gFilterZeroInitState_succ, hA.gFilterSteadyState_eq b hs_bdd ((t + 1 : ℕ) : ℤ),
        show ((t + 1 : ℕ) : ℤ) - 1 = (t : ℤ) by push_cast; ring]
      have hsub : A *ᵥ gFilterZeroInitState A b (fun k : ℕ ↦ cisoidSignal a θ k) t +
            cisoidSignal a θ ((t + 1 : ℕ) : ℤ) • b -
            (A *ᵥ gFilterSteadyState A b (cisoidSignal a θ) (t : ℤ) +
              cisoidSignal a θ ((t + 1 : ℕ) : ℤ) • b) =
          A *ᵥ (gFilterZeroInitState A b (fun k : ℕ ↦ cisoidSignal a θ k) t -
            gFilterSteadyState A b (cisoidSignal a θ) (t : ℤ)) := by
        rw [mulVec_sub]; abel
      rw [hsub, ih, mulVec_neg, mulVec_mulVec, ← pow_succ']
  have hspec := hind (L_s + τ)
  rwa [hA.gFilterSteadyState_cisoidSignal, Nat.cast_add] at hspec

end GFilterSteadyStateAndTransient

end Papers.arxiv_2601_18279
