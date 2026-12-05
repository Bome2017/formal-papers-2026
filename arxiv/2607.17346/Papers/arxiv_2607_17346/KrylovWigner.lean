module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ritam Basu, "The Information Content of
   Krylov Observables: A Machine Learning Approach", arXiv:2607.17346 (v2),
   https://arxiv.org/abs/2607.17346, DOI: https://doi.org/10.1103/hqts-lp2n. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.UnitaryDesign.WeylHeisenberg
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Real.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Krylov Observables, Tridiagonal Chains, and Discrete Wigner Negativity

Formalization of the Krylov-chain observables and odd-dimension discrete Wigner phase-space
identities from Section 1 (`eq:spread`, `eq:chi`) and Section 2.1 (`sec:channels`, `eq:fftneg`)
of `arXiv:2607.17346v2` ("The Information Content of Krylov Observables: A Machine Learning
Approach", Ritam Basu).

## Main declarations

- `Papers.«arxiv-2607.17346».spreadComplexity`, `infSpreadComplexity`, `survivalAmplitude`,
  `infSurvivalAmplitude`, `normalizedNegativity`.
- `Papers.«arxiv-2607.17346».spectralFormFactor`, `tfdSurvivalAmplitude`, `tfdGibbsWeight`,
  `normSq_tfdSurvivalAmplitude_uniform_eq_spectralFormFactor`,
  `normSq_tfdSurvivalAmplitude_gibbs_eq`, `norm_tfdSurvivalAmplitude_le_one`.
- `Papers.«arxiv-2607.17346».tridiagChainHamiltonian`, `tridiagChainHamiltonian_isSymm`,
  `tridiagChainHamiltonian_pow_mulVec_mem_krylovSubspace`,
  `krylovSubspace_tridiagChainHamiltonian_eq_span`.
- `Papers.«arxiv-2607.17346».woottersPhasePointOp`, `woottersPhasePointOp_conjTranspose`,
  `woottersPhasePointOp_mul_self`, `woottersPhasePointOp_mem_unitaryGroup`,
  `trace_woottersPhasePointOp`, `trace_woottersPhasePointOp_mul`, `sum_woottersPhasePointOp`.
- `Papers.«arxiv-2607.17346».discreteWigner`, `wignerNegativity`, `wignerCorrMatrix`,
  `fftNegativity`, `wignerNegativity_eq_fftNegativity`, `wignerNegativity_basisVec`,
  `wignerNegativity_star`, `wignerNegativity_le_sqrt_mul_norm_sq`.

All results are proved unconditionally under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2607_17346

open Complex Matrix

/-! ### 1. Spread complexity, survival amplitude, and normalized negativity -/

section KrylovObservables

/-- Finite-chain Krylov spread complexity `C(ψ) = ∑ n : Fin D, n * ‖ψ n‖^2` (`eq:spread`). -/
noncomputable def spreadComplexity (D : ℕ) (ψ : Fin D → ℂ) : ℝ :=
  ∑ n : Fin D, (n : ℝ) * ‖ψ n‖ ^ 2

/-- Definitional expansion of `spreadComplexity`. -/
theorem spreadComplexity_def (D : ℕ) (ψ : Fin D → ℂ) :
    spreadComplexity D ψ = ∑ n : Fin D, (n : ℝ) * ‖ψ n‖ ^ 2 := by rfl

/-- Spread complexity is nonnegative. -/
theorem spreadComplexity_nonneg (D : ℕ) (ψ : Fin D → ℂ) : 0 ≤ spreadComplexity D ψ := by
  rw [spreadComplexity_def]
  exact Finset.sum_nonneg fun n _ ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)

/-- Spread complexity of the `j`-th chain basis state `|e_j⟩` equals `j`. -/
theorem spreadComplexity_basisVec (D : ℕ) (j : Fin D) :
    spreadComplexity D (Pi.single j (1 : ℂ)) = (j : ℝ) := by
  rw [spreadComplexity_def, Finset.sum_eq_single j]
  · simp
  · intro n _ hn; simp [Pi.single_eq_of_ne hn]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Semi-infinite Krylov spread complexity `C(ψ) = ∑' n : ℕ, n * ‖ψ n‖^2`. -/
noncomputable def infSpreadComplexity (ψ : ℕ → ℂ) : ℝ :=
  ∑' n : ℕ, (n : ℝ) * ‖ψ n‖ ^ 2

/-- Definitional expansion of `infSpreadComplexity`. -/
theorem infSpreadComplexity_def (ψ : ℕ → ℂ) :
    infSpreadComplexity ψ = ∑' n : ℕ, (n : ℝ) * ‖ψ n‖ ^ 2 := by rfl

/-- Semi-infinite spread complexity is nonnegative. -/
theorem infSpreadComplexity_nonneg (ψ : ℕ → ℂ) : 0 ≤ infSpreadComplexity ψ :=
  tsum_nonneg fun n ↦ mul_nonneg (Nat.cast_nonneg n) (sq_nonneg _)

/-- Survival amplitude `S(ψ) = ψ 0` on a nonempty finite Krylov chain (`eq:chi`). -/
def survivalAmplitude {D : ℕ} [NeZero D] (ψ : Fin D → ℂ) : ℂ := ψ 0

/-- Definitional expansion of `survivalAmplitude`. -/
theorem survivalAmplitude_def {D : ℕ} [NeZero D] (ψ : Fin D → ℂ) :
    survivalAmplitude ψ = ψ 0 := by rfl

/-- Survival amplitude `S(ψ) = ψ 0` on a semi-infinite Krylov chain (`eq:chi`). -/
def infSurvivalAmplitude (ψ : ℕ → ℂ) : ℂ := ψ 0

/-- Definitional expansion of `infSurvivalAmplitude`. -/
theorem infSurvivalAmplitude_def (ψ : ℕ → ℂ) : infSurvivalAmplitude ψ = ψ 0 := by rfl

/-- Normalized Wigner negativity `χ = N / ‖S‖` (`eq:chi`). -/
noncomputable def normalizedNegativity (N : ℝ) (S : ℂ) : ℝ := N / ‖S‖

/-- Definitional expansion of `normalizedNegativity`. -/
theorem normalizedNegativity_def (N : ℝ) (S : ℂ) : normalizedNegativity N S = N / ‖S‖ := by rfl

/-- Division identity `normalizedNegativity N S = N / ‖S‖`. -/
theorem normalizedNegativity_eq_div (N : ℝ) (S : ℂ) : normalizedNegativity N S = N / ‖S‖ := by rfl

/-- Nonnegativity of `normalizedNegativity` when `0 ≤ N`. -/
theorem normalizedNegativity_nonneg {N : ℝ} (hN : 0 ≤ N) (S : ℂ) :
    0 ≤ normalizedNegativity N S :=
  div_nonneg hN (norm_nonneg S)

end KrylovObservables

/-! ### 2. Spectral form factor and TFD survival amplitude -/

section SpectralFormFactor

/-- Spectral form factor `SFF(t) = ‖∑ n, exp (-I * E_n * t)‖^2 / D^2` (`sec:channels`). -/
noncomputable def spectralFormFactor (D : ℕ) (E : Fin D → ℝ) (t : ℝ) : ℝ :=
  ‖∑ n : Fin D, Complex.exp (-Complex.I * (E n : ℂ) * (t : ℂ))‖ ^ 2 / (D : ℝ) ^ 2

/-- Definitional expansion of `spectralFormFactor`. -/
theorem spectralFormFactor_def (D : ℕ) (E : Fin D → ℝ) (t : ℝ) :
    spectralFormFactor D E t =
      ‖∑ n : Fin D, Complex.exp (-Complex.I * (E n : ℂ) * (t : ℂ))‖ ^ 2 / (D : ℝ) ^ 2 := by
  rfl

/-- Spectral form factor is nonnegative. -/
theorem spectralFormFactor_nonneg (D : ℕ) (E : Fin D → ℝ) (t : ℝ) :
    0 ≤ spectralFormFactor D E t := by
  rw [spectralFormFactor_def]; exact div_nonneg (sq_nonneg _) (sq_nonneg _)

private lemma norm_exp_neg_I_mul_real (r : ℝ) : ‖Complex.exp (-Complex.I * (r : ℂ))‖ = 1 := by
  rw [show -Complex.I * (r : ℂ) = (((-r : ℝ) : ℂ) * Complex.I) by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

/-- Every spectral form factor satisfies `spectralFormFactor D E t ≤ 1`. -/
theorem spectralFormFactor_le_one (D : ℕ) (E : Fin D → ℝ) (t : ℝ) :
    spectralFormFactor D E t ≤ 1 := by
  rw [spectralFormFactor_def]
  by_cases hD : D = 0
  · subst hD; simp
  · have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hD)
    have hnorm :
        ‖∑ n : Fin D, Complex.exp (-Complex.I * (E n : ℂ) * (t : ℂ))‖ ≤ (D : ℝ) := by
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ n : Fin D, ‖Complex.exp (-Complex.I * (E n : ℂ) * (t : ℂ))‖ = 1 :=
        fun n ↦ by rw [mul_assoc, ← ofReal_mul]; exact norm_exp_neg_I_mul_real (E n * t)
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      exact le_rfl
    exact (div_le_one (sq_pos_of_pos hDpos)).mpr
      (by nlinarith [norm_nonneg (∑ n : Fin D, Complex.exp (-Complex.I * (E n : ℂ) * (t : ℂ)))])

/-- Thermofield-double survival amplitude `S(t) = ∑ n, w_n * exp (-I * E_n * t)`. -/
noncomputable def tfdSurvivalAmplitude (D : ℕ) (w E : Fin D → ℝ) (t : ℝ) : ℂ :=
  ∑ n : Fin D, (w n : ℂ) * Complex.exp (-Complex.I * (E n : ℂ) * (t : ℂ))

/-- Definitional expansion of `tfdSurvivalAmplitude`. -/
theorem tfdSurvivalAmplitude_def (D : ℕ) (w E : Fin D → ℝ) (t : ℝ) :
    tfdSurvivalAmplitude D w E t =
      ∑ n : Fin D, (w n : ℂ) * Complex.exp (-Complex.I * (E n : ℂ) * (t : ℂ)) := by rfl

/-- For uniform infinite-temperature weights `w n = D⁻¹`, `‖tfdSurvivalAmplitude‖^2` equals
`spectralFormFactor D E t`. -/
theorem normSq_tfdSurvivalAmplitude_uniform_eq_spectralFormFactor (D : ℕ) (w E : Fin D → ℝ)
    (hw : ∀ n : Fin D, w n = (D : ℝ)⁻¹) (t : ℝ) :
    ‖tfdSurvivalAmplitude D w E t‖ ^ 2 = spectralFormFactor D E t := by
  rw [tfdSurvivalAmplitude_def, spectralFormFactor_def]
  have hsum :
      (∑ n : Fin D, (w n : ℂ) * Complex.exp (-Complex.I * (E n : ℂ) * (t : ℂ))) =
        (((D : ℝ)⁻¹ : ℝ) : ℂ) * ∑ n : Fin D, Complex.exp (-Complex.I * (E n : ℂ) * (t : ℂ)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [hw n]
  rw [hsum, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow,
    inv_mul_eq_div]

/-- Canonical thermofield-double Gibbs weights `w_n = exp (-β E_n) / ∑_m exp (-β E_m)`
(`sec:channels`). -/
noncomputable def tfdGibbsWeight (D : ℕ) (β : ℝ) (E : Fin D → ℝ) (n : Fin D) : ℝ :=
  Real.exp (-β * E n) / ∑ m : Fin D, Real.exp (-β * E m)

/-- Definitional expansion of `tfdGibbsWeight`. -/
theorem tfdGibbsWeight_def (D : ℕ) (β : ℝ) (E : Fin D → ℝ) (n : Fin D) :
    tfdGibbsWeight D β E n = Real.exp (-β * E n) / ∑ m : Fin D, Real.exp (-β * E m) := by rfl

/-- Gibbs weights are nonnegative. -/
theorem tfdGibbsWeight_nonneg (D : ℕ) (β : ℝ) (E : Fin D → ℝ) (n : Fin D) :
    0 ≤ tfdGibbsWeight D β E n := by
  rw [tfdGibbsWeight_def]
  exact div_nonneg (Real.exp_nonneg _) (Finset.sum_nonneg fun _ _ ↦ Real.exp_nonneg _)

/-- For nonempty spectra, Gibbs weights are strictly positive. -/
theorem tfdGibbsWeight_pos (D : ℕ) [NeZero D] (β : ℝ) (E : Fin D → ℝ) (n : Fin D) :
    0 < tfdGibbsWeight D β E n := by
  rw [tfdGibbsWeight_def]
  exact div_pos (Real.exp_pos _)
    (Finset.sum_pos (fun m _ ↦ Real.exp_pos _) Finset.univ_nonempty)

/-- For nonempty spectra, Gibbs weights sum to `1`. -/
theorem sum_tfdGibbsWeight (D : ℕ) [NeZero D] (β : ℝ) (E : Fin D → ℝ) :
    ∑ n : Fin D, tfdGibbsWeight D β E n = 1 := by
  simp_rw [tfdGibbsWeight_def, ← Finset.sum_div]
  have hpos : 0 < ∑ m : Fin D, Real.exp (-β * E m) :=
    Finset.sum_pos (fun m _ ↦ Real.exp_pos _) Finset.univ_nonempty
  exact div_self hpos.ne'

/-- At `β = 0`, Gibbs weights reduce to the uniform weight `D⁻¹`. -/
theorem tfdGibbsWeight_zero (D : ℕ) (E : Fin D → ℝ) (n : Fin D) :
    tfdGibbsWeight D 0 E n = (D : ℝ)⁻¹ := by
  simp [tfdGibbsWeight_def]

/-- Any survival amplitude with weights summing to `1` satisfies `S(0) = 1`. -/
theorem tfdSurvivalAmplitude_zero_of_sum_eq_one (D : ℕ) (w E : Fin D → ℝ)
    (hsum : ∑ n : Fin D, w n = 1) :
    tfdSurvivalAmplitude D w E 0 = 1 := by
  rw [tfdSurvivalAmplitude_def]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, ← Complex.ofReal_sum,
    hsum, Complex.ofReal_one]

/-- Any survival amplitude with nonnegative weights summing to `1` satisfies `‖S(t)‖ ≤ 1`. -/
theorem norm_tfdSurvivalAmplitude_le_one (D : ℕ) (w E : Fin D → ℝ)
    (hw_nn : ∀ n : Fin D, 0 ≤ w n) (hsum : ∑ n : Fin D, w n = 1) (t : ℝ) :
    ‖tfdSurvivalAmplitude D w E t‖ ≤ 1 := by
  rw [tfdSurvivalAmplitude_def]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ n : Fin D, ‖(w n : ℂ) * Complex.exp (-Complex.I * (E n : ℂ) * (t : ℂ))‖ =
      w n := fun n ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw_nn n), mul_assoc, ← ofReal_mul,
      norm_exp_neg_I_mul_real, mul_one]
  simp_rw [hterm, hsum]
  exact le_rfl

/-- For Gibbs weights `tfdGibbsWeight D β E`, `‖S(t)‖^2` equals the filtered spectral form
factor `‖∑ n, exp (-(β + I t) E_n)‖^2 / Z(β)^2` (`sec:channels`). -/
theorem normSq_tfdSurvivalAmplitude_gibbs_eq (D : ℕ) (β : ℝ) (E : Fin D → ℝ) (t : ℝ) :
    ‖tfdSurvivalAmplitude D (tfdGibbsWeight D β E) E t‖ ^ 2 =
      ‖∑ n : Fin D, Complex.exp (-((β : ℂ) + Complex.I * (t : ℂ)) * (E n : ℂ))‖ ^ 2 /
        (∑ m : Fin D, Real.exp (-β * E m)) ^ 2 := by
  rw [tfdSurvivalAmplitude_def]
  let Z : ℝ := ∑ m : Fin D, Real.exp (-β * E m)
  have hsum :
      (∑ n : Fin D, (tfdGibbsWeight D β E n : ℂ) *
          Complex.exp (-Complex.I * (E n : ℂ) * (t : ℂ))) =
        ((Z⁻¹ : ℝ) : ℂ) *
          ∑ n : Fin D, Complex.exp (-((β : ℂ) + Complex.I * (t : ℂ)) * (E n : ℂ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [tfdGibbsWeight_def, div_eq_inv_mul]
    change (((Z⁻¹ * Real.exp (-β * E n) : ℝ) : ℂ) *
      Complex.exp (-Complex.I * (E n : ℂ) * (t : ℂ))) = _
    push_cast
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  rw [hsum, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow,
    inv_mul_eq_div]

end SpectralFormFactor

/-! ### 3. Tridiagonal Krylov chain Hamiltonian -/

section TridiagonalChain

/-- Real symmetric tridiagonal Krylov chain Hamiltonian with diagonal `a i` and
off-diagonal `b (i + 1)` when `|i - j| = 1`. -/
def tridiagChainHamiltonian (D : ℕ) (a b : ℕ → ℝ) : Matrix (Fin D) (Fin D) ℝ :=
  Matrix.of fun (i j : Fin D) ↦
    if (i : ℕ) = (j : ℕ) then a i
    else if (i : ℕ) + 1 = (j : ℕ) then b j
    else if (j : ℕ) + 1 = (i : ℕ) then b i
    else 0

/-- Definitional expansion of `tridiagChainHamiltonian`. -/
theorem tridiagChainHamiltonian_def (D : ℕ) (a b : ℕ → ℝ) :
    tridiagChainHamiltonian D a b = Matrix.of fun (i j : Fin D) ↦
      if (i : ℕ) = (j : ℕ) then a i
      else if (i : ℕ) + 1 = (j : ℕ) then b j
      else if (j : ℕ) + 1 = (i : ℕ) then b i
      else 0 := by rfl

/-- Entrywise evaluation of `tridiagChainHamiltonian`. -/
@[simp, grind =]
theorem tridiagChainHamiltonian_apply (D : ℕ) (a b : ℕ → ℝ) (i j : Fin D) :
    tridiagChainHamiltonian D a b i j =
      if (i : ℕ) = (j : ℕ) then a i
      else if (i : ℕ) + 1 = (j : ℕ) then b j
      else if (j : ℕ) + 1 = (i : ℕ) then b i
      else 0 := by rfl

/-- `tridiagChainHamiltonian D a b` is symmetric (`Hᵀ = H`). -/
theorem tridiagChainHamiltonian_isSymm (D : ℕ) (a b : ℕ → ℝ) :
    (tridiagChainHamiltonian D a b).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, tridiagChainHamiltonian_apply, tridiagChainHamiltonian_apply]
  by_cases h1 : (i : ℕ) = (j : ℕ)
  · simp [h1]
  · by_cases h2 : (i : ℕ) + 1 = (j : ℕ)
    · have h3 : (j : ℕ) ≠ (i : ℕ) := fun h ↦ h1 h.symm
      have h4 : (j : ℕ) + 1 ≠ (i : ℕ) := by omega
      simp [h1, h2, h3, h4]
    · by_cases h3 : (j : ℕ) + 1 = (i : ℕ)
      · have h4 : (j : ℕ) ≠ (i : ℕ) := fun h ↦ h1 h.symm
        simp [h1, h2, h3, h4]
      · have h4 : (j : ℕ) ≠ (i : ℕ) := fun h ↦ h1 h.symm
        simp [h1, h2, h3, h4]

/-- `tridiagChainHamiltonian D a b` is upper Hessenberg. -/
theorem tridiagChainHamiltonian_isUpperHessenberg (D : ℕ) (a b : ℕ → ℝ) :
    (tridiagChainHamiltonian D a b).IsUpperHessenberg := by
  rw [Matrix.isUpperHessenberg_fin_iff]
  intro i j hij
  rw [tridiagChainHamiltonian_apply]
  split_ifs <;> first | rfl | omega

private lemma mulVecLin_pow_mulVec {D : ℕ} (H : Matrix (Fin D) (Fin D) ℝ) (j : ℕ)
    (v : Fin D → ℝ) :
    (((Matrix.mulVecLin H : Module.End ℝ (Fin D → ℝ)) ^ j) v) = (H ^ j) *ᵥ v := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, ih, Matrix.mulVecLin_apply,
      Matrix.mulVec_mulVec]

/-- Every Krylov iterate `(H ^ j) *ᵥ e₀` with `j < k` lies in `krylovSubspace` of order `k`. -/
theorem tridiagChainHamiltonian_pow_mulVec_mem_krylovSubspace (D : ℕ) [NeZero D]
    (a b : ℕ → ℝ) {j k : ℕ} (hj : j < k) :
    (tridiagChainHamiltonian D a b ^ j) *ᵥ Pi.single (0 : Fin D) (1 : ℝ) ∈
      Module.End.krylovSubspace
        (Matrix.mulVecLin (tridiagChainHamiltonian D a b) : Module.End ℝ (Fin D → ℝ))
        (Pi.single (0 : Fin D) (1 : ℝ)) k := by
  rw [← mulVecLin_pow_mulVec]
  exact Module.End.pow_apply_mem_krylovSubspace _ _ hj

/-- Causality along the tridiagonal chain: `((H ^ j) *ᵥ e₀) r = 0` whenever `j < r`. -/
theorem tridiagChainHamiltonian_pow_mulVec_single_zero_eq_zero (D : ℕ) [NeZero D]
    (a b : ℕ → ℝ) : ∀ j : ℕ, ∀ r : Fin D, j < (r : ℕ) →
      ((tridiagChainHamiltonian D a b ^ j) *ᵥ Pi.single (0 : Fin D) (1 : ℝ)) r = 0
  | 0, r, hr => by
    rw [pow_zero, Matrix.one_mulVec, Pi.single_eq_of_ne (fun h ↦ by simp [h] at hr)]
  | j + 1, r, hr => by
    rw [pow_succ', ← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    by_cases hsr : (s : ℕ) + 1 < (r : ℕ)
    · have hzero := (Matrix.isUpperHessenberg_fin_iff.mp
        (tridiagChainHamiltonian_isUpperHessenberg D a b)) r s hsr
      rw [hzero, zero_mul]
    · rw [tridiagChainHamiltonian_pow_mulVec_single_zero_eq_zero D a b j s (by omega), mul_zero]

/-- For `j < k`, `(H ^ j) *ᵥ e₀` lies in the span of the first `k` chain basis vectors. -/
theorem tridiagChainHamiltonian_pow_mulVec_mem_span (D : ℕ) [NeZero D] (a b : ℕ → ℝ)
    {j k : ℕ} (hj : j < k) :
    (tridiagChainHamiltonian D a b ^ j) *ᵥ Pi.single (0 : Fin D) (1 : ℝ) ∈
      Submodule.span ℝ
        ((fun r : Fin D ↦ (Pi.single r (1 : ℝ) : Fin D → ℝ)) ''
          {r : Fin D | (r : ℕ) < k}) := by
  let v : Fin D → ℝ := (tridiagChainHamiltonian D a b ^ j) *ᵥ Pi.single (0 : Fin D) (1 : ℝ)
  have hv : v = ∑ r : Fin D, v r • (Pi.single r (1 : ℝ) : Fin D → ℝ) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  change v ∈ _
  rw [hv]
  refine Submodule.sum_mem _ fun r _ ↦ ?_
  by_cases hr : (r : ℕ) < k
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, hr, rfl⟩)
  · have hzero : v r = 0 :=
      tridiagChainHamiltonian_pow_mulVec_single_zero_eq_zero D a b j r (by omega)
    rw [hzero, zero_smul]; exact Submodule.zero_mem _

private lemma mulVec_single_tridiag (D : ℕ) (a b : ℕ → ℝ) (m : Fin D) :
    tridiagChainHamiltonian D a b *ᵥ (Pi.single m (1 : ℝ) : Fin D → ℝ) =
      fun i ↦ tridiagChainHamiltonian D a b i m := by
  ext i
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single m]
  · simp
  · intro x _ hx; simp [Pi.single_eq_of_ne hx]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma map_krylovSubspace_le {D : ℕ} (f : Module.End ℝ (Fin D → ℝ)) (v : Fin D → ℝ)
    (k : ℕ) :
    (Module.End.krylovSubspace f v k).map f ≤ Module.End.krylovSubspace f v (k + 1) := by
  rw [Module.End.krylovSubspace_def, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
  change f ((f ^ j) v) ∈ Module.End.krylovSubspace f v (k + 1)
  rw [← mul_apply_eq_comp, ← pow_succ']
  exact Module.End.pow_apply_mem_krylovSubspace f v (Nat.succ_lt_succ hj)

private lemma tridiag_step_sub {D : ℕ} (a b : ℕ → ℝ) {n : ℕ} (hn : n + 1 < D)
    (hn_lt : n < D) :
    let H := tridiagChainHamiltonian D a b
    let prevTerm : Fin D → ℝ :=
      if h0 : n = 0 then 0 else b n • Pi.single (⟨n - 1, by omega⟩ : Fin D) (1 : ℝ)
    (H *ᵥ Pi.single (⟨n, hn_lt⟩ : Fin D) (1 : ℝ)) -
        a n • Pi.single (⟨n, hn_lt⟩ : Fin D) (1 : ℝ) - prevTerm =
      b (n + 1) • Pi.single (⟨n + 1, hn⟩ : Fin D) (1 : ℝ) := by
  intro H prevTerm
  ext i
  dsimp only [H]
  rw [mulVec_single_tridiag, Pi.sub_apply, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul, tridiagChainHamiltonian_apply]
  dsimp only [prevTerm]
  by_cases h0 : n = 0
  · subst h0
    simp only [↓reduceDIte, Pi.zero_apply, sub_zero, Pi.single_apply, Fin.ext_iff]
    by_cases hi0 : (i : ℕ) = 0
    · rw [hi0]; simp
    · by_cases hi1 : (i : ℕ) = 1
      · rw [hi1]; simp
      · rw [ite_eq_right hi0,
          ite_eq_right (by omega : ¬((i : ℕ) + 1 = 0)),
          ite_eq_right (fun h ↦ hi1 h.symm),
          ite_eq_right hi0,
          ite_eq_right hi1]
        ring
  · simp only [h0, ↓reduceDIte, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Fin.ext_iff]
    by_cases hi_eq : (i : ℕ) = n
    · rw [hi_eq, ite_eq_left rfl,
        ite_eq_left rfl,
        ite_eq_right (by omega : ¬(n = n - 1)),
        ite_eq_right (by omega : ¬(n = n + 1))]
      ring
    · by_cases hi_prev : (i : ℕ) + 1 = n
      · have hi_p : (i : ℕ) = n - 1 := by omega
        rw [ite_eq_right hi_eq,
          ite_eq_left hi_prev,
          ite_eq_right hi_eq,
          ite_eq_left hi_p,
          ite_eq_right (by omega : ¬((i : ℕ) = n + 1))]
        ring
      · by_cases hi_succ : (i : ℕ) = n + 1
        · rw [ite_eq_right hi_eq,
            ite_eq_right hi_prev,
            ite_eq_left hi_succ.symm,
            ite_eq_right hi_eq,
            ite_eq_right (by omega : ¬((i : ℕ) = n - 1)),
            ite_eq_left hi_succ, hi_succ]
          ring
        · rw [ite_eq_right hi_eq,
            ite_eq_right hi_prev,
            ite_eq_right (fun h ↦ hi_succ h.symm),
            ite_eq_right hi_eq,
            ite_eq_right (by omega : ¬((i : ℕ) = n - 1)),
            ite_eq_right hi_succ]
          ring

private lemma basisVec_mem_krylovSubspace_of_offDiag_ne_zero (D : ℕ) [NeZero D]
    (a b : ℕ → ℝ) {k : ℕ} (hb : ∀ i : ℕ, i + 1 < k → b (i + 1) ≠ 0) :
    ∀ (m : Fin D), (m : ℕ) < k →
      (Pi.single m (1 : ℝ) : Fin D → ℝ) ∈
        Module.End.krylovSubspace
          (Matrix.mulVecLin (tridiagChainHamiltonian D a b) : Module.End ℝ (Fin D → ℝ))
          (Pi.single (0 : Fin D) (1 : ℝ)) k := by
  let H := tridiagChainHamiltonian D a b
  let f : Module.End ℝ (Fin D → ℝ) := Matrix.mulVecLin H
  let e₀ : Fin D → ℝ := Pi.single (0 : Fin D) (1 : ℝ)
  have hrec : ∀ m : ℕ, (hm : m < D) → m < k →
      (Pi.single (⟨m, hm⟩ : Fin D) (1 : ℝ) : Fin D → ℝ) ∈
        Module.End.krylovSubspace f e₀ (m + 1) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      cases m with
      | zero =>
        intro _ _; exact Module.End.mem_krylovSubspace_self (Nat.succ_pos 0)
      | succ n =>
        intro hn hnk
        have hn_lt : n < D := Nat.lt_of_succ_lt hn
        have ih_n := ih n (Nat.lt_succ_self n) hn_lt (Nat.lt_of_succ_lt hnk)
        have hsucc : f (Pi.single (⟨n, hn_lt⟩ : Fin D) (1 : ℝ)) ∈
            Module.End.krylovSubspace f e₀ (n + 2) :=
          map_krylovSubspace_le f e₀ (n + 1) (Submodule.mem_map_of_mem ih_n)
        have hsub1 : a n • (Pi.single (⟨n, hn_lt⟩ : Fin D) (1 : ℝ) : Fin D → ℝ) ∈
            Module.End.krylovSubspace f e₀ (n + 2) :=
          Submodule.smul_mem _ _ (Module.End.krylovSubspace_mono f e₀ (by omega) ih_n)
        let prevTerm : Fin D → ℝ :=
          if h0 : n = 0 then 0 else b n • Pi.single (⟨n - 1, by omega⟩ : Fin D) (1 : ℝ)
        have hprev : prevTerm ∈ Module.End.krylovSubspace f e₀ (n + 2) := by
          dsimp only [prevTerm]
          split_ifs with h0
          · exact Submodule.zero_mem _
          · have ih_p := ih (n - 1) (by omega) (by omega) (by omega)
            exact Submodule.smul_mem _ _
              (Module.End.krylovSubspace_mono f e₀ (by omega) ih_p)
        have hdiff := tridiag_step_sub a b hn hn_lt
        have hmem := Submodule.sub_mem _ (Submodule.sub_mem _ hsucc hsub1) hprev
        change f (Pi.single (⟨n, hn_lt⟩ : Fin D) (1 : ℝ)) -
            a n • Pi.single (⟨n, hn_lt⟩ : Fin D) (1 : ℝ) - prevTerm ∈
          Module.End.krylovSubspace f e₀ (n + 2) at hmem
        change (H *ᵥ Pi.single (⟨n, hn_lt⟩ : Fin D) (1 : ℝ)) -
            a n • Pi.single (⟨n, hn_lt⟩ : Fin D) (1 : ℝ) - prevTerm =
          b (n + 1) • Pi.single (⟨n + 1, hn⟩ : Fin D) (1 : ℝ) at hdiff
        dsimp only [f] at hmem
        rw [Matrix.mulVecLin_apply, hdiff] at hmem
        have hsmul := Submodule.smul_mem _ (b (n + 1))⁻¹ hmem
        rwa [smul_smul, inv_mul_cancel₀ (hb n hnk), one_smul] at hsmul
  intro m hm
  exact Module.End.krylovSubspace_mono f e₀ (Nat.succ_le_of_lt hm) (hrec m.1 m.2 hm)

/-- When `b 1, ..., b (k - 1)` are all nonzero, the order-`k` Krylov subspace of
`tridiagChainHamiltonian D a b` generated by `|e₀⟩` equals the span of the first `k` sites. -/
theorem krylovSubspace_tridiagChainHamiltonian_eq_span (D : ℕ) [NeZero D] (a b : ℕ → ℝ)
    {k : ℕ} (hb : ∀ i : ℕ, i + 1 < k → b (i + 1) ≠ 0) :
    Module.End.krylovSubspace
        (Matrix.mulVecLin (tridiagChainHamiltonian D a b) : Module.End ℝ (Fin D → ℝ))
        (Pi.single (0 : Fin D) (1 : ℝ)) k =
      Submodule.span ℝ
        ((fun r : Fin D ↦ (Pi.single r (1 : ℝ) : Fin D → ℝ)) ''
          {r : Fin D | (r : ℕ) < k}) := by
  refine le_antisymm ?_ ?_
  · rw [Module.End.krylovSubspace_def, Submodule.span_le]
    rintro _ ⟨j, hj, rfl⟩
    dsimp only
    rw [mulVecLin_pow_mulVec]
    exact tridiagChainHamiltonian_pow_mulVec_mem_span D a b hj
  · rw [Submodule.span_le]
    rintro _ ⟨r, hr, rfl⟩
    exact basisVec_mem_krylovSubspace_of_offDiag_ne_zero D a b hb r hr

end TridiagonalChain

/-! ### 4. Odd-dimension Wootters phase-point operators -/

section WoottersPhasePoint

/-- In `ZMod D`, `2` is a unit whenever `D` is odd. -/
theorem isUnit_two_zmod_of_odd {D : ℕ} (hD : Odd D) : IsUnit (2 : ZMod D) :=
  (ZMod.isUnit_iff_coprime 2 D).mpr hD.coprime_two_left

private noncomputable def zmodTwoMulAddEquiv {D : ℕ} (hD : Odd D) (c : ZMod D) :
    ZMod D ≃ ZMod D :=
  let u := (isUnit_two_zmod_of_odd hD).unit
  { toFun := fun a ↦ 2 * a + c
    invFun := fun y ↦ (u⁻¹ : (ZMod D)ˣ) * (y - c)
    left_inv := fun a ↦ by
      have hu : (u : ZMod D) = 2 := by simp [u]
      dsimp only
      rw [add_sub_cancel_right, ← hu, ← mul_assoc, Units.inv_mul, one_mul]
    right_inv := fun y ↦ by
      have hu : (u : ZMod D) = 2 := by simp [u]
      dsimp only
      rw [← hu, ← mul_assoc, Units.mul_inv, one_mul, sub_add_cancel] }

private lemma two_mul_eq_iff {D : ℕ} (hD : Odd D) (x y : ZMod D) :
    2 * x = y ↔ x = (zmodTwoMulAddEquiv hD 0).symm y := by
  have h : (zmodTwoMulAddEquiv hD 0) x = 2 * x := by simp [zmodTwoMulAddEquiv]
  rw [← h]
  exact (Equiv.eq_symm_apply (zmodTwoMulAddEquiv hD 0)).symm

private lemma norm_rootOfUnity {D : ℕ} (x : ZMod D) : ‖WeylHeisenberg.rootOfUnity x‖ = 1 := by
  rw [WeylHeisenberg.rootOfUnity_def]
  have harg : (2 * (Real.pi : ℂ) * Complex.I * (x.val : ℂ) / (D : ℂ)) =
      (((2 * Real.pi * (x.val : ℝ) / (D : ℝ) : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

/-- Character orthogonality sum `∑ x : ZMod D, rootOfUnity (v * x) = δ_{v,0} * D`. -/
theorem sum_rootOfUnity_mul {D : ℕ} [NeZero D] (v : ZMod D) :
    ∑ x : ZMod D, WeylHeisenberg.rootOfUnity (v * x) = if v = 0 then (D : ℂ) else 0 := by
  by_cases hv : v = 0
  · subst hv; simp [ZMod.card D]
  · simp only [hv, ↓reduceIte]
    have hshift : WeylHeisenberg.rootOfUnity v *
        ∑ x : ZMod D, WeylHeisenberg.rootOfUnity (v * x) =
        ∑ x : ZMod D, WeylHeisenberg.rootOfUnity (v * x) := by
      calc WeylHeisenberg.rootOfUnity v * ∑ x : ZMod D, WeylHeisenberg.rootOfUnity (v * x)
          = ∑ x : ZMod D, WeylHeisenberg.rootOfUnity (v * (x + 1)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [← WeylHeisenberg.rootOfUnity_add]; congr 1; ring
        _ = ∑ y : ZMod D, WeylHeisenberg.rootOfUnity (v * y) :=
            Fintype.sum_equiv (Equiv.addRight 1) _ _ fun _ ↦ rfl
    have hsub : (WeylHeisenberg.rootOfUnity v - 1) *
        ∑ x : ZMod D, WeylHeisenberg.rootOfUnity (v * x) = 0 := by linear_combination hshift
    have hne : WeylHeisenberg.rootOfUnity v - 1 ≠ 0 :=
      sub_ne_zero.mpr (mt (WeylHeisenberg.rootOfUnity_eq_one_iff v).mp hv)
    exact (mul_eq_zero.mp hsub).resolve_left hne

/-- Wootters discrete phase-point operator `A_{x, p}` on `ZMod D` (`sec:channels`). -/
noncomputable def woottersPhasePointOp (D : ℕ) (x p : ZMod D) :
    Matrix (ZMod D) (ZMod D) ℂ :=
  Matrix.of fun a b ↦
    if a + b = 2 * x - 1 then WeylHeisenberg.rootOfUnity (p * (a - b)) else 0

/-- Definitional expansion of `woottersPhasePointOp`. -/
theorem woottersPhasePointOp_def (D : ℕ) (x p : ZMod D) :
    woottersPhasePointOp D x p = Matrix.of fun a b ↦
      if a + b = 2 * x - 1 then WeylHeisenberg.rootOfUnity (p * (a - b)) else 0 := by rfl

/-- Entrywise evaluation of `woottersPhasePointOp`. -/
@[simp, grind =]
theorem woottersPhasePointOp_apply (D : ℕ) (x p a b : ZMod D) :
    woottersPhasePointOp D x p a b =
      if a + b = 2 * x - 1 then WeylHeisenberg.rootOfUnity (p * (a - b)) else 0 := by rfl

/-- Every Wootters phase-point operator is Hermitian (`Aᴴ = A`). -/
theorem woottersPhasePointOp_conjTranspose (D : ℕ) [NeZero D] (x p : ZMod D) :
    (woottersPhasePointOp D x p)ᴴ = woottersPhasePointOp D x p := by
  ext a b
  rw [Matrix.conjTranspose_apply, woottersPhasePointOp_apply, woottersPhasePointOp_apply,
    add_comm b a]
  split_ifs with h
  · rw [WeylHeisenberg.rootOfUnity_star]; congr 1; ring
  · simp

/-- Every Wootters phase-point operator is an involution (`A * A = 1`). -/
theorem woottersPhasePointOp_mul_self (D : ℕ) [NeZero D] (x p : ZMod D) :
    woottersPhasePointOp D x p * woottersPhasePointOp D x p = 1 := by
  ext a b
  rw [Matrix.mul_apply, Finset.sum_eq_single (2 * x - 1 - a)]
  · rw [woottersPhasePointOp_apply, woottersPhasePointOp_apply, add_sub_cancel]
    by_cases hab : a = b
    · subst hab
      rw [sub_add_cancel, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), Matrix.one_apply_eq,
        ← WeylHeisenberg.rootOfUnity_add]
      rw [show p * (a - (2 * x - 1 - a)) + p * (2 * x - 1 - a - a) = 0 by ring,
        WeylHeisenberg.rootOfUnity_zero]
    · have hne : (2 * x - 1 - a) + b ≠ 2 * x - 1 := fun h ↦ hab (by linear_combination -h)
      simp [hne, Matrix.one_apply_ne hab]
  · intro c _ hc
    have hne : a + c ≠ 2 * x - 1 := fun h ↦ hc (by linear_combination h)
    simp [hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Every Wootters phase-point operator belongs to the unitary group. -/
theorem woottersPhasePointOp_mem_unitaryGroup (D : ℕ) [NeZero D] (x p : ZMod D) :
    woottersPhasePointOp D x p ∈ Matrix.unitaryGroup (ZMod D) ℂ :=
  Matrix.mem_unitaryGroup_iff.mpr <| by
    rw [Matrix.star_eq_conjTranspose, woottersPhasePointOp_conjTranspose,
      woottersPhasePointOp_mul_self]

/-- For odd `D`, every Wootters phase-point operator has trace `1`. -/
theorem trace_woottersPhasePointOp (D : ℕ) [NeZero D] (hD : Odd D) (x p : ZMod D) :
    (woottersPhasePointOp D x p).trace = 1 := by
  let a₀ : ZMod D := (zmodTwoMulAddEquiv hD 0).symm (2 * x - 1)
  have ha₀ : a₀ + a₀ = 2 * x - 1 := by
    rw [← two_mul]; exact (two_mul_eq_iff hD a₀ (2 * x - 1)).mpr rfl
  rw [Matrix.trace, Finset.sum_eq_single a₀]
  · simp [ha₀]
  · intro a _ hne
    have hneq : a + a ≠ 2 * x - 1 := fun h ↦
      hne ((two_mul_eq_iff hD a (2 * x - 1)).mp (by rw [← two_mul] at h; exact h))
    simp [hneq]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- For odd `D`, the Wootters phase-point operators satisfy Hilbert-Schmidt orthogonality
`trace (A_{x, p} * A_{x', p'}) = D` if `(x, p) = (x', p')` and `0` otherwise. -/
theorem trace_woottersPhasePointOp_mul (D : ℕ) [NeZero D] (hD : Odd D)
    (x p x' p' : ZMod D) :
    (woottersPhasePointOp D x p * woottersPhasePointOp D x' p').trace =
      if x = x' ∧ p = p' then (D : ℂ) else 0 := by
  rw [Matrix.trace]
  have hdiag : ∀ a : ZMod D,
      (woottersPhasePointOp D x p * woottersPhasePointOp D x' p') a a =
        if x = x' then
          WeylHeisenberg.rootOfUnity ((p - p') * (2 * a - (2 * x - 1)))
        else 0 := fun a ↦ by
    rw [Matrix.mul_apply, Finset.sum_eq_single (2 * x - 1 - a)]
    · rw [woottersPhasePointOp_apply, woottersPhasePointOp_apply, add_sub_cancel, sub_add_cancel]
      by_cases hxx : x = x'
      · subst hxx
        simp only [↓reduceIte, ← WeylHeisenberg.rootOfUnity_add]
        congr 1; ring
      · have hne : 2 * x - 1 ≠ 2 * x' - 1 := fun h ↦ hxx <| by
          have h2 : 2 * x = 2 * x' := by linear_combination h
          rw [two_mul_eq_iff hD x (2 * x')] at h2
          exact h2.trans ((two_mul_eq_iff hD x' (2 * x')).mp rfl).symm
        simp [hxx, hne]
    · intro c _ hc
      have hne : a + c ≠ 2 * x - 1 := fun h ↦ hc (by linear_combination h)
      simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp_rw [Matrix.diag_apply, hdiag]
  by_cases hxx : x = x'
  · subst hxx
    simp only [true_and, ↓reduceIte]
    let e := zmodTwoMulAddEquiv hD (-(2 * x - 1))
    have he : ∀ a : ZMod D, 2 * a - (2 * x - 1) = e a := fun a ↦ by
      simp [e, zmodTwoMulAddEquiv, sub_eq_add_neg]
    simp_rw [he]
    rw [Fintype.sum_equiv e (fun a ↦ WeylHeisenberg.rootOfUnity ((p - p') * e a))
      (fun y ↦ WeylHeisenberg.rootOfUnity ((p - p') * y)) (fun _ ↦ rfl),
      sum_rootOfUnity_mul]
    simp only [sub_eq_zero]
  · simp [hxx]

/-- For odd `D`, the Wootters phase-point operators sum to `D • 1`. -/
theorem sum_woottersPhasePointOp (D : ℕ) [NeZero D] (hD : Odd D) :
    ∑ x : ZMod D, ∑ p : ZMod D, woottersPhasePointOp D x p =
      (D : ℂ) • (1 : Matrix (ZMod D) (ZMod D) ℂ) := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, woottersPhasePointOp_apply]
  let x₀ : ZMod D := (zmodTwoMulAddEquiv hD 0).symm (a + b + 1)
  have hx₀ : a + b = 2 * x₀ - 1 := by
    have h2 := (two_mul_eq_iff hD x₀ (a + b + 1)).mpr rfl
    linear_combination -h2
  rw [Finset.sum_eq_single x₀]
  · simp only [← hx₀, ↓reduceIte]
    simp_rw [mul_comm _ (a - b), sum_rootOfUnity_mul]
    by_cases hab : a = b
    · subst hab; simp [Matrix.one_apply_eq]
    · simp [hab, Matrix.one_apply_ne hab, sub_eq_zero]
  · intro x _ hne
    have hneq : a + b ≠ 2 * x - 1 := fun h ↦
      hne ((two_mul_eq_iff hD x (a + b + 1)).mp (by linear_combination -h))
    simp [hneq]
  · intro h; exact (h (Finset.mem_univ _)).elim

end WoottersPhasePoint

/-! ### 5. Discrete Wigner function, negativity, and exact FFT identity -/

section DiscreteWigner

/-- Discrete Wigner function `W_{x, p}(ψ) = Re ⟨ψ, A_{x, p} ψ⟩` (`sec:channels`). -/
noncomputable def discreteWigner (D : ℕ) [NeZero D] (ψ : ZMod D → ℂ) (x p : ZMod D) : ℝ :=
  (∑ a : ZMod D, ∑ b : ZMod D, star (ψ a) * woottersPhasePointOp D x p a b * ψ b).re

/-- Definitional expansion of `discreteWigner`. -/
theorem discreteWigner_def (D : ℕ) [NeZero D] (ψ : ZMod D → ℂ) (x p : ZMod D) :
    discreteWigner D ψ x p =
      (∑ a : ZMod D, ∑ b : ZMod D, star (ψ a) * woottersPhasePointOp D x p a b * ψ b).re := by
  rfl

/-- The quadratic form `⟨ψ, A_{x, p} ψ⟩` has vanishing imaginary part because `A_{x, p}` is
Hermitian. -/
theorem discreteWigner_im (D : ℕ) [NeZero D] (ψ : ZMod D → ℂ) (x p : ZMod D) :
    (∑ a : ZMod D, ∑ b : ZMod D, star (ψ a) * woottersPhasePointOp D x p a b * ψ b).im = 0 := by
  let z : ℂ := ∑ a : ZMod D, ∑ b : ZMod D, star (ψ a) * woottersPhasePointOp D x p a b * ψ b
  have hconj : star z = z := by
    dsimp only [z]
    simp only [RCLike.star_def, map_sum, map_mul, Complex.conj_conj]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    have hH := congr_fun₂ (woottersPhasePointOp_conjTranspose D x p) b a
    rw [Matrix.conjTranspose_apply, RCLike.star_def] at hH
    rw [hH]
    ring
  have him : -z.im = z.im := by
    have := congr_arg Complex.im hconj
    simpa [RCLike.star_def] using this
  linarith

/-- Complex embedding of `discreteWigner` recovers `⟨ψ, A_{x, p} ψ⟩`. -/
theorem discreteWigner_coe (D : ℕ) [NeZero D] (ψ : ZMod D → ℂ) (x p : ZMod D) :
    ((discreteWigner D ψ x p : ℝ) : ℂ) =
      ∑ a : ZMod D, ∑ b : ZMod D, star (ψ a) * woottersPhasePointOp D x p a b * ψ b := by
  apply Complex.ext
  · simp [discreteWigner_def]
  · exact (discreteWigner_im D ψ x p).symm

private lemma discreteWigner_coe_single_sum (D : ℕ) [NeZero D] (ψ : ZMod D → ℂ)
    (x p : ZMod D) :
    ((discreteWigner D ψ x p : ℝ) : ℂ) =
      ∑ a : ZMod D,
        star (ψ a) * WeylHeisenberg.rootOfUnity (p * (2 * a - (2 * x - 1))) *
          ψ (2 * x - 1 - a) := by
  rw [discreteWigner_coe]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_eq_single (2 * x - 1 - a)]
  · rw [woottersPhasePointOp_apply, add_sub_cancel]
    simp only [↓reduceIte, show p * (a - (2 * x - 1 - a)) = p * (2 * a - (2 * x - 1)) by ring]
  · intro b _ hb
    have hne : a + b ≠ 2 * x - 1 := fun h ↦ hb (by linear_combination h)
    simp [hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Uniform pointwise bound `|W_{x, p}(ψ)| ≤ ∑ a, ‖ψ a‖^2`. -/
theorem abs_discreteWigner_le_norm_sq (D : ℕ) [NeZero D] (ψ : ZMod D → ℂ) (x p : ZMod D) :
    |discreteWigner D ψ x p| ≤ ∑ a : ZMod D, ‖ψ a‖ ^ 2 := by
  rw [← Real.norm_eq_abs, ← Complex.norm_real, discreteWigner_coe_single_sum]
  calc ‖∑ a : ZMod D,
          star (ψ a) * WeylHeisenberg.rootOfUnity (p * (2 * a - (2 * x - 1))) *
            ψ (2 * x - 1 - a)‖
      ≤ ∑ a : ZMod D,
          ‖star (ψ a) * WeylHeisenberg.rootOfUnity (p * (2 * a - (2 * x - 1))) *
            ψ (2 * x - 1 - a)‖ := norm_sum_le _ _
    _ = ∑ a : ZMod D, ‖ψ a‖ * ‖ψ (2 * x - 1 - a)‖ := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [norm_mul, norm_mul, norm_star, norm_rootOfUnity, mul_one]
    _ ≤ ∑ a : ZMod D, (2⁻¹ * (‖ψ a‖ ^ 2 + ‖ψ (2 * x - 1 - a)‖ ^ 2)) := by
        refine Finset.sum_le_sum fun a _ ↦ ?_
        nlinarith [sq_nonneg (‖ψ a‖ - ‖ψ (2 * x - 1 - a)‖)]
    _ = 2⁻¹ * ((∑ a : ZMod D, ‖ψ a‖ ^ 2) + ∑ a : ZMod D, ‖ψ (2 * x - 1 - a)‖ ^ 2) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ = ∑ a : ZMod D, ‖ψ a‖ ^ 2 := by
        let e : ZMod D ≃ ZMod D :=
          { toFun := fun a ↦ 2 * x - 1 - a
            invFun := fun b ↦ 2 * x - 1 - b
            left_inv := fun a ↦ by ring
            right_inv := fun b ↦ by ring }
        rw [Fintype.sum_equiv e (fun a ↦ ‖ψ (2 * x - 1 - a)‖ ^ 2) (fun b ↦ ‖ψ b‖ ^ 2)
          (fun _ ↦ rfl)]
        ring

private lemma sum_quad_swap {α : Type*} [Fintype α] (F : α → α → α → α → ℂ) :
    (∑ x : α, ∑ p : α, ∑ a : α, ∑ b : α, F x p a b) =
      ∑ a : α, ∑ b : α, ∑ x : α, ∑ p : α, F x p a b := by
  calc (∑ x : α, ∑ p : α, ∑ a : α, ∑ b : α, F x p a b)
      = ∑ x : α, ∑ a : α, ∑ p : α, ∑ b : α, F x p a b := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.sum_comm]
    _ = ∑ a : α, ∑ x : α, ∑ p : α, ∑ b : α, F x p a b := Finset.sum_comm
    _ = ∑ a : α, ∑ x : α, ∑ b : α, ∑ p : α, F x p a b := by
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.sum_comm]
    _ = ∑ a : α, ∑ b : α, ∑ x : α, ∑ p : α, F x p a b := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_comm]

/-- For odd `D`, the discrete Wigner function sums to `D * ∑ a, ‖ψ a‖^2`. -/
theorem sum_discreteWigner (D : ℕ) [NeZero D] (hD : Odd D) (ψ : ZMod D → ℂ) :
    ∑ x : ZMod D, ∑ p : ZMod D, discreteWigner D ψ x p = (D : ℝ) * ∑ a : ZMod D, ‖ψ a‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  simp_rw [discreteWigner_coe]
  calc ∑ x : ZMod D, ∑ p : ZMod D,
          ∑ a : ZMod D, ∑ b : ZMod D, star (ψ a) * woottersPhasePointOp D x p a b * ψ b
      = ∑ a : ZMod D, ∑ b : ZMod D,
          ∑ x : ZMod D, ∑ p : ZMod D, star (ψ a) * woottersPhasePointOp D x p a b * ψ b :=
        sum_quad_swap _
    _ = ∑ a : ZMod D, ∑ b : ZMod D,
          star (ψ a) * ((∑ x : ZMod D, ∑ p : ZMod D, woottersPhasePointOp D x p) a b) * ψ b := by
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        simp_rw [Matrix.sum_apply, Finset.mul_sum, Finset.sum_mul]
    _ = ∑ a : ZMod D, ∑ b : ZMod D,
          star (ψ a) * (((D : ℂ) • (1 : Matrix (ZMod D) (ZMod D) ℂ)) a b) * ψ b := by
        rw [sum_woottersPhasePointOp D hD]
    _ = (D : ℂ) * ∑ a : ZMod D, (‖ψ a‖ : ℂ) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_eq_single a]
        · simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
          rw [mul_comm (star (ψ a)) (D : ℂ), mul_assoc, RCLike.star_def, Complex.conj_mul']
        · intro b _ hb; simp [Matrix.one_apply_ne hb.symm]
        · intro h; exact (h (Finset.mem_univ _)).elim

/-- Integrated discrete Wigner negativity `N(ψ) = D⁻¹ * ∑_{x, p} |W_{x, p}(ψ)|`
(`sec:channels`, `eq:fftneg`). -/
noncomputable def wignerNegativity (D : ℕ) [NeZero D] (ψ : ZMod D → ℂ) : ℝ :=
  (D : ℝ)⁻¹ * ∑ x : ZMod D, ∑ p : ZMod D, |discreteWigner D ψ x p|

/-- Definitional expansion of `wignerNegativity`. -/
theorem wignerNegativity_def (D : ℕ) [NeZero D] (ψ : ZMod D → ℂ) :
    wignerNegativity D ψ =
      (D : ℝ)⁻¹ * ∑ x : ZMod D, ∑ p : ZMod D, |discreteWigner D ψ x p| := by
  rfl

/-- Discrete Wigner negativity is nonnegative. -/
theorem wignerNegativity_nonneg (D : ℕ) [NeZero D] (ψ : ZMod D → ℂ) :
    0 ≤ wignerNegativity D ψ := by
  rw [wignerNegativity_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg D))
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

/-- For odd `D`, `∑ a, ‖ψ a‖^2 ≤ wignerNegativity D ψ` (hence `1 ≤ N(ψ)` for unit vectors). -/
theorem sum_norm_sq_le_wignerNegativity (D : ℕ) [NeZero D] (hD : Odd D) (ψ : ZMod D → ℂ) :
    ∑ a : ZMod D, ‖ψ a‖ ^ 2 ≤ wignerNegativity D ψ := by
  have hD0 : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne D)
  have hsum : (D : ℝ) * ∑ a : ZMod D, ‖ψ a‖ ^ 2 ≤
      ∑ x : ZMod D, ∑ p : ZMod D, |discreteWigner D ψ x p| := by
    rw [← sum_discreteWigner D hD ψ]
    exact Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun p _ ↦ le_abs_self _
  rw [wignerNegativity_def]
  calc ∑ a : ZMod D, ‖ψ a‖ ^ 2
      = (D : ℝ)⁻¹ * ((D : ℝ) * ∑ a : ZMod D, ‖ψ a‖ ^ 2) := by
        rw [← mul_assoc, inv_mul_cancel₀ hD0, one_mul]
    _ ≤ (D : ℝ)⁻¹ * ∑ x : ZMod D, ∑ p : ZMod D, |discreteWigner D ψ x p| :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg D))

/-- Correlation matrix `ρ_{x, ℓ}(ψ) = ψ(2x - ℓ - 1) * star (ψ ℓ)` appearing in `eq:fftneg`. -/
def wignerCorrMatrix (D : ℕ) (ψ : ZMod D → ℂ) (x ℓ : ZMod D) : ℂ :=
  ψ (2 * x - ℓ - 1) * star (ψ ℓ)

/-- Definitional expansion of `wignerCorrMatrix`. -/
theorem wignerCorrMatrix_def (D : ℕ) (ψ : ZMod D → ℂ) (x ℓ : ZMod D) :
    wignerCorrMatrix D ψ x ℓ = ψ (2 * x - ℓ - 1) * star (ψ ℓ) := by rfl

/-- Entrywise evaluation of `wignerCorrMatrix`. -/
@[simp, grind =]
theorem wignerCorrMatrix_apply (D : ℕ) (ψ : ZMod D → ℂ) (x ℓ : ZMod D) :
    wignerCorrMatrix D ψ x ℓ = ψ (2 * x - ℓ - 1) * star (ψ ℓ) := by rfl

/-- Discrete Fourier transform formula for Wigner negativity (`eq:fftneg`). -/
noncomputable def fftNegativity (D : ℕ) [NeZero D] (ψ : ZMod D → ℂ) : ℝ :=
  (D : ℝ)⁻¹ * ∑ x : ZMod D, ∑ k : ZMod D,
    ‖∑ ℓ : ZMod D, WeylHeisenberg.rootOfUnity (k * ℓ) * wignerCorrMatrix D ψ x ℓ‖

/-- Definitional expansion of `fftNegativity`. -/
theorem fftNegativity_def (D : ℕ) [NeZero D] (ψ : ZMod D → ℂ) :
    fftNegativity D ψ = (D : ℝ)⁻¹ * ∑ x : ZMod D, ∑ k : ZMod D,
      ‖∑ ℓ : ZMod D, WeylHeisenberg.rootOfUnity (k * ℓ) * wignerCorrMatrix D ψ x ℓ‖ := by rfl

private lemma norm_discreteWigner_eq_norm_dft (D : ℕ) [NeZero D] (ψ : ZMod D → ℂ)
    (x p : ZMod D) :
    |discreteWigner D ψ x p| =
      ‖∑ ℓ : ZMod D, WeylHeisenberg.rootOfUnity ((2 * p) * ℓ) * wignerCorrMatrix D ψ x ℓ‖ := by
  rw [← Real.norm_eq_abs, ← Complex.norm_real, discreteWigner_coe_single_sum]
  have hfac :
      (∑ ℓ : ZMod D,
          star (ψ ℓ) * WeylHeisenberg.rootOfUnity (p * (2 * ℓ - (2 * x - 1))) *
            ψ (2 * x - 1 - ℓ)) =
        WeylHeisenberg.rootOfUnity (-(p * (2 * x - 1))) *
          ∑ ℓ : ZMod D, WeylHeisenberg.rootOfUnity ((2 * p) * ℓ) *
            wignerCorrMatrix D ψ x ℓ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [wignerCorrMatrix_apply,
      show 2 * x - 1 - ℓ = 2 * x - ℓ - 1 by ring,
      show p * (2 * ℓ - (2 * x - 1)) = -(p * (2 * x - 1)) + (2 * p) * ℓ by ring,
      WeylHeisenberg.rootOfUnity_add]
    ring
  rw [hfac, norm_mul, norm_rootOfUnity, one_mul]

/-- Exact FFT identity `eq:fftneg`: for odd `D`, `wignerNegativity D ψ = fftNegativity D ψ`. -/
theorem wignerNegativity_eq_fftNegativity (D : ℕ) [NeZero D] (hD : Odd D) (ψ : ZMod D → ℂ) :
    wignerNegativity D ψ = fftNegativity D ψ := by
  let e := zmodTwoMulAddEquiv hD 0
  have he : ∀ p : ZMod D, 2 * p = e p := fun p ↦ by simp [e, zmodTwoMulAddEquiv]
  rw [wignerNegativity_def, fftNegativity_def]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp_rw [norm_discreteWigner_eq_norm_dft, he]
  exact Fintype.sum_equiv e _
    (fun k ↦ ‖∑ ℓ : ZMod D, WeylHeisenberg.rootOfUnity (k * ℓ) * wignerCorrMatrix D ψ x ℓ‖)
    (fun _ ↦ rfl)

/-- For odd `D`, discrete Wigner functions satisfy the $L^2$ Plancherel identity
`∑_{x, p} W_{x, p}(ψ)^2 = D * (∑ a, ‖ψ a‖^2)^2`. -/
theorem sum_discreteWigner_sq (D : ℕ) [NeZero D] (hD : Odd D) (ψ : ZMod D → ℂ) :
    ∑ x : ZMod D, ∑ p : ZMod D, discreteWigner D ψ x p ^ 2 =
      (D : ℝ) * (∑ a : ZMod D, ‖ψ a‖ ^ 2) ^ 2 := by
  let eMul := zmodTwoMulAddEquiv hD 0
  have heMul : ∀ p : ZMod D, 2 * p = eMul p := fun p ↦ by simp [eMul, zmodTwoMulAddEquiv]
  have hsq_abs : ∀ x p : ZMod D, discreteWigner D ψ x p ^ 2 = |discreteWigner D ψ x p| ^ 2 :=
    fun x p ↦ (sq_abs _).symm
  simp_rw [hsq_abs, norm_discreteWigner_eq_norm_dft, heMul]
  have hrow : ∀ x : ZMod D,
      (∑ p : ZMod D,
          ‖∑ ℓ : ZMod D, WeylHeisenberg.rootOfUnity (eMul p * ℓ) *
            wignerCorrMatrix D ψ x ℓ‖ ^ 2) =
        (D : ℝ) * ∑ ℓ : ZMod D, ‖wignerCorrMatrix D ψ x ℓ‖ ^ 2 := fun x ↦ by
    rw [Fintype.sum_equiv eMul
      (fun p ↦ ‖∑ ℓ : ZMod D, WeylHeisenberg.rootOfUnity (eMul p * ℓ) *
        wignerCorrMatrix D ψ x ℓ‖ ^ 2)
      (fun k ↦ ‖∑ ℓ : ZMod D, WeylHeisenberg.rootOfUnity (k * ℓ) *
        wignerCorrMatrix D ψ x ℓ‖ ^ 2) (fun _ ↦ rfl)]
    apply Complex.ofReal_injective
    push_cast
    have hnormSq : ∀ z : ℂ, (‖z‖ : ℂ) ^ 2 = z * star z := fun z ↦ by
      rw [← Complex.mul_conj', RCLike.star_def]
    simp_rw [hnormSq]
    calc ∑ k : ZMod D,
            (∑ ℓ : ZMod D, WeylHeisenberg.rootOfUnity (k * ℓ) * wignerCorrMatrix D ψ x ℓ) *
              star (∑ m : ZMod D,
                WeylHeisenberg.rootOfUnity (k * m) * wignerCorrMatrix D ψ x m)
        = ∑ ℓ : ZMod D, ∑ m : ZMod D,
            wignerCorrMatrix D ψ x ℓ * star (wignerCorrMatrix D ψ x m) *
              ∑ k : ZMod D, WeylHeisenberg.rootOfUnity ((ℓ - m) * k) := by
          simp_rw [RCLike.star_def, map_sum, map_mul, ← RCLike.star_def,
            WeylHeisenberg.rootOfUnity_star, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [show (ℓ - m) * k = k * ℓ + -(k * m) by ring, WeylHeisenberg.rootOfUnity_add]
          ring
      _ = (D : ℂ) * ∑ ℓ : ZMod D,
            wignerCorrMatrix D ψ x ℓ * star (wignerCorrMatrix D ψ x ℓ) := by
          simp_rw [sum_rootOfUnity_mul, sub_eq_zero]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
          rw [Finset.sum_eq_single ℓ]
          · simp [mul_comm]
          · intro m _ hm; simp [hm.symm]
          · intro h; exact (h (Finset.mem_univ _)).elim
  simp_rw [hrow, ← Finset.mul_sum]
  congr 1
  calc ∑ x : ZMod D, ∑ ℓ : ZMod D, ‖wignerCorrMatrix D ψ x ℓ‖ ^ 2
      = ∑ ℓ : ZMod D, ∑ x : ZMod D, ‖ψ (2 * x - ℓ - 1)‖ ^ 2 * ‖ψ ℓ‖ ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
        rw [wignerCorrMatrix_apply, norm_mul, norm_star, mul_pow]
    _ = (∑ a : ZMod D, ‖ψ a‖ ^ 2) ^ 2 := by
        have hinner : ∀ ℓ : ZMod D,
            ∑ x : ZMod D, ‖ψ (2 * x - ℓ - 1)‖ ^ 2 = ∑ a : ZMod D, ‖ψ a‖ ^ 2 := fun ℓ ↦ by
          let eShift := zmodTwoMulAddEquiv hD (-ℓ - 1)
          have heShift : ∀ x : ZMod D, 2 * x - ℓ - 1 = eShift x := fun x ↦ by
            simp [eShift, zmodTwoMulAddEquiv]; ring
          simp_rw [heShift]
          exact Fintype.sum_equiv eShift (fun x ↦ ‖ψ (eShift x)‖ ^ 2)
            (fun a ↦ ‖ψ a‖ ^ 2) (fun _ ↦ rfl)
        simp_rw [← Finset.sum_mul, hinner, ← Finset.mul_sum, sq]

/-- For odd `D`, discrete Wigner negativity satisfies `N(ψ) ≤ √D * ∑ a, ‖ψ a‖^2`. -/
theorem wignerNegativity_le_sqrt_mul_norm_sq (D : ℕ) [NeZero D] (hD : Odd D) (ψ : ZMod D → ℂ) :
    wignerNegativity D ψ ≤ Real.sqrt D * ∑ a : ZMod D, ‖ψ a‖ ^ 2 := by
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (NeZero.pos D)
  have hDne : (D : ℝ) ≠ 0 := hDpos.ne'
  have hcs :
      (∑ x : ZMod D, ∑ p : ZMod D, |discreteWigner D ψ x p|) ^ 2 ≤
        ((D : ℝ) ^ 2) * ∑ x : ZMod D, ∑ p : ZMod D, discreteWigner D ψ x p ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (ZMod D × ZMod D)))
      (f := fun xp ↦ |discreteWigner D ψ xp.1 xp.2|)
    simp only [Finset.card_univ, Fintype.card_prod, ZMod.card D, ← sq, sq_abs] at h
    simpa [Fintype.sum_prod_type] using h
  rw [sum_discreteWigner_sq D hD ψ] at hcs
  have hbound_sq :
      wignerNegativity D ψ ^ 2 ≤ (Real.sqrt D * ∑ a : ZMod D, ‖ψ a‖ ^ 2) ^ 2 := by
    rw [wignerNegativity_def, mul_pow, inv_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg D)]
    calc ((D : ℝ) ^ 2)⁻¹ * (∑ x : ZMod D, ∑ p : ZMod D, |discreteWigner D ψ x p|) ^ 2
        ≤ ((D : ℝ) ^ 2)⁻¹ * ((D : ℝ) ^ 2 * ((D : ℝ) * (∑ a : ZMod D, ‖ψ a‖ ^ 2) ^ 2)) :=
          mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr (sq_nonneg _))
      _ = (D : ℝ) * (∑ a : ZMod D, ‖ψ a‖ ^ 2) ^ 2 := by field_simp [hDne]
  exact (Real.le_sqrt_of_sq_le hbound_sq).trans_eq
    (Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg D) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))

/-- Discrete Wigner function of the `j`-th basis vector `|e_j⟩`. -/
theorem discreteWigner_basisVec (D : ℕ) [NeZero D] (j x p : ZMod D) :
    discreteWigner D (Pi.single j (1 : ℂ)) x p =
      if (2 : ZMod D) * j = 2 * x - 1 then 1 else 0 := by
  rw [discreteWigner_def, Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single j]
    · simp only [Pi.single_eq_same, star_one, one_mul, mul_one, woottersPhasePointOp_apply,
        sub_self, mul_zero, WeylHeisenberg.rootOfUnity_zero, ← two_mul]
      split_ifs <;> simp
    · intro b _ hb; simp [Pi.single_eq_of_ne hb]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro a _ ha; simp [Pi.single_eq_of_ne ha]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- For odd `D`, every chain basis state `|e_j⟩` has unit Wigner negativity `N(|e_j⟩) = 1`. -/
theorem wignerNegativity_basisVec (D : ℕ) [NeZero D] (hD : Odd D) (j : ZMod D) :
    wignerNegativity D (Pi.single j (1 : ℂ)) = 1 := by
  have hDne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne D)
  let x₀ : ZMod D := (zmodTwoMulAddEquiv hD 0).symm (2 * j + 1)
  have hx₀ : (2 : ZMod D) * j = 2 * x₀ - 1 := by
    have h2 := (two_mul_eq_iff hD x₀ (2 * j + 1)).mpr rfl
    linear_combination -h2
  rw [wignerNegativity_def]
  simp_rw [discreteWigner_basisVec]
  rw [Finset.sum_eq_single x₀]
  · simp [hx₀, ZMod.card D, inv_mul_cancel₀ hDne]
  · intro x _ hx
    have hneq : (2 : ZMod D) * j ≠ 2 * x - 1 := fun h ↦
      hx ((two_mul_eq_iff hD x (2 * j + 1)).mp (by linear_combination -h))
    simp [hneq]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma star_woottersPhasePointOp_apply (D : ℕ) [NeZero D] (x p a b : ZMod D) :
    star (woottersPhasePointOp D x p a b) = woottersPhasePointOp D x (-p) a b := by
  simp only [woottersPhasePointOp_apply]
  split_ifs
  · rw [WeylHeisenberg.rootOfUnity_star]; congr 1; ring
  · simp

/-- Complex conjugation of the wavefunction reflects momentum `p ↦ -p` in the discrete Wigner
function. -/
theorem discreteWigner_star (D : ℕ) [NeZero D] (ψ : ZMod D → ℂ) (x p : ZMod D) :
    discreteWigner D (star ∘ ψ) x p = discreteWigner D ψ x (-p) := by
  rw [discreteWigner_def, discreteWigner_def, ← Complex.conj_re]
  congr 1
  simp only [Function.comp_apply, ← RCLike.star_def, star_sum, star_mul', star_star]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [star_woottersPhasePointOp_apply]

/-- Discrete Wigner negativity is invariant under complex conjugation `ψ ↦ star ∘ ψ`. -/
theorem wignerNegativity_star (D : ℕ) [NeZero D] (ψ : ZMod D → ℂ) :
    wignerNegativity D (star ∘ ψ) = wignerNegativity D ψ := by
  rw [wignerNegativity_def, wignerNegativity_def]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp_rw [discreteWigner_star]
  exact Fintype.sum_equiv (Equiv.neg (ZMod D)) _ (fun p ↦ |discreteWigner D ψ x p|)
    (fun _ ↦ rfl)

end DiscreteWigner

end Papers.arxiv_2607_17346
