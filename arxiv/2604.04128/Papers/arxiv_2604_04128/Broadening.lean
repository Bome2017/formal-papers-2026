module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Jiménez-López, V. J.
   García-Garrido, "Quantization of Lagrangian Descriptors", arXiv:2604.04128,
   https://arxiv.org/abs/2604.04128. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_04128.Defs
public import Papers.arxiv_2604_04128.Formalism
public import Papers.arxiv_2604_04128.SaddleSpectral

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Quantum Broadening of Invariant Manifolds for the 1-DoF Hamiltonian Saddle

Closed-form derivation of the transverse quantum fluctuation variance, the root-mean-square
broadening `σ_rms = √(N / (4 T λ))` of the stable and unstable invariant manifolds of the
1-DoF Hamiltonian saddle under `N`-mode spectral regularization, the cutoff-independent
broadening ratio across parameter pairs `(λ₁, T₁)` and `(λ₂, T₂)`, and the classical saddle
Lagrangian descriptor evaluation.

## Main declarations

* `Papers.arxiv_2604_04128.saddleTransverseFluct_normSq`: Pointwise modulus squared
  `‖δu(y, t)‖² = (1 / 2) (∑_{i=0}^{N-1} y_i a_{i+1}(t))²`.
* `Papers.arxiv_2604_04128.saddle_transverse_variance_eq`: Instantaneous transverse variance
  `⟨‖δu(t)‖²⟩ = (λ / 2) ∑_{n=1}^{N} a_n(t)² / (k_n² + λ²)` under the thimble Gaussian measure.
* `Papers.arxiv_2604_04128.saddleTransverseMode_sq_integral`: Mode energy integral
  `∫_{-T}^{T} a_n(t)² dt = (k_n² + λ²) / λ²` for both stable and unstable transverse modes.
* `Papers.arxiv_2604_04128.saddle_manifoldBroadening_eq`,
  `Papers.arxiv_2604_04128.saddle_unstableManifold_broadening`, and
  `Papers.arxiv_2604_04128.saddle_stableManifold_broadening`: Main analytical formula
  `σ_rms = √(N / (4 T λ))`.
* `Papers.arxiv_2604_04128.saddle_manifoldBroadening_ratio`: Cutoff-independent broadening
  ratio `σ_rms^{(1)} / σ_rms^{(2)} = √((λ₂ T₂) / (λ₁ T₁))`.
* `Papers.arxiv_2604_04128.saddleClassicalLD` and
  `Papers.arxiv_2604_04128.saddleClassicalLD_eq`: Classical `M_{1/2}` Lagrangian descriptor
  along hyperbolic saddle trajectories.

## Source correspondence

* `final_version.tex` (`arXiv:2604.04128`):
  * Section 4, Eqs. (30)–(32) (transverse fluctuation and
    instantaneous variance `⟨|δu(t)|²⟩`), Eq. (33) (`\label{eq:width}`,
    `σ_rms = √(N / (4 T λ))` for both `𝒲^u` and `𝒲^s`), Eq. (34) (`\label{eq:ratio}`,
    cutoff-independent ratio), and Eq. (35) (classical saddle LD; retaining the exact `√λ`
    prefactor from Eqs. (1)–(3) and (15)).
-/

public section

namespace Papers.arxiv_2604_04128

open MeasureTheory ProbabilityTheory

section TransverseVariance

/-- Pointwise squared complex modulus of the `N`-mode transverse fluctuation:
`‖δu(y, t)‖² = (1 / 2) (∑_{i=0}^{N-1} y_i a_{i+1}(t))²`. -/
theorem saddleTransverseFluct_normSq (N : ℕ) (lam T sign : ℝ) (y : Fin N → ℝ) (t : ℝ) :
    Complex.normSq (saddleTransverseFluct N lam T sign y t) =
      (1 / 2 : ℝ) * (∑ i : Fin N, y i * saddleTransverseMode lam T sign (i + 1) t) ^ 2 := by
  rw [saddleTransverseFluct_def, Complex.normSq_mul, Complex.normSq_div,
    normSq_exp_i_pi_div_four]
  have hsum :
      (∑ i : Fin N, (y i : ℂ) * (saddleTransverseMode lam T sign (i + 1) t : ℂ)) =
        ((∑ i : Fin N, y i * saddleTransverseMode lam T sign (i + 1) t : ℝ) : ℂ) := by
    simp only [Complex.ofReal_sum, Complex.ofReal_mul]
  rw [hsum, Complex.normSq_ofReal, Complex.normSq_ofReal,
    Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

/-- Instantaneous transverse variance under the `N`-mode thimble Gaussian measure:
`∫ ‖δu(y, t)‖² dμ_thimble(y) = (λ / 2) ∑_{i=0}^{N-1} a_{i+1}(t)² / (k_{i+1}² + λ²)`. -/
theorem saddle_transverse_variance_eq {N : ℕ} {lam T : ℝ} (hlam : 0 < lam) (sign t : ℝ) :
    ∫ y : Fin N → ℝ, Complex.normSq (saddleTransverseFluct N lam T sign y t)
      ∂(saddleThimbleMeasure N lam T) =
        (lam / 2) * ∑ i : Fin N,
          saddleTransverseMode lam T sign (i + 1) t ^ 2 /
            (saddleWavenumber T (i + 1) ^ 2 + lam ^ 2) := by
  simp_rw [saddleTransverseFluct_normSq]
  rw [saddleThimbleMeasure_def, MeasureTheory.integral_const_mul,
    pi_gaussianReal_integral_linear_sq]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hv : 0 ≤ saddleModeVariance lam T (i + 1) :=
    le_of_lt (saddleModeVariance_pos hlam (i + 1))
  rw [Real.coe_toNNReal _ hv, saddleModeVariance_def]
  ring

end TransverseVariance

section ModeEnergyCancellation

/-- Vanishing of the boundary cross-term `∫_{-T}^{T} ϕ̇_n(t) ϕ_n(t) dt = 0` for Dirichlet
eigenmodes `ϕ_n` on `[-T, T]`. -/
theorem saddleEigenmode_mul_deriv_integral {T : ℝ} (hT : 0 < T) (n : ℕ) :
    ∫ t in (-T)..T, saddleModeDeriv T n t * saddleEigenmode T n t = 0 := by
  have hderiv : ∀ t ∈ Set.uIcc (-T) T,
      HasDerivAt (fun s ↦ (1 / 2 : ℝ) * saddleEigenmode T n s ^ 2)
        (saddleModeDeriv T n t * saddleEigenmode T n t) t := by
    intro t _
    have hd := (saddleEigenmode_hasDerivAt T n t).pow 2
    convert hd.const_mul (1 / 2 : ℝ) using 1
    ring
  have hint : IntervalIntegrable
      (fun t ↦ saddleModeDeriv T n t * saddleEigenmode T n t) volume (-T) T := by
    refine Continuous.intervalIntegrable ?_ (-T) T
    simp_rw [saddleModeDeriv_def, saddleEigenmode_def]
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
    saddleEigenmode_boundary_pos hT.ne', saddleEigenmode_boundary_neg]
  ring

/-- Integrated squared transverse mode over `[-T, T]`:
`∫_{-T}^{T} a_n^∓(t)² dt = (k_n² + λ²) / λ²` for `n ≥ 1`, `λ ≠ 0`, `T > 0`, and `sign² = 1`. -/
theorem saddleTransverseMode_sq_integral {lam T sign : ℝ} (hlam : lam ≠ 0) (hT : 0 < T)
    (hsign : sign ^ 2 = 1) {n : ℕ} (hn : 1 ≤ n) :
    ∫ t in (-T)..T, saddleTransverseMode lam T sign n t ^ 2 =
      (saddleWavenumber T n ^ 2 + lam ^ 2) / lam ^ 2 := by
  have hcontD : Continuous (saddleModeDeriv T n) := by
    change Continuous fun t ↦ saddleModeDeriv T n t
    simp_rw [saddleModeDeriv_def]
    fun_prop
  have hcontE : Continuous (saddleEigenmode T n) := by
    change Continuous fun t ↦ saddleEigenmode T n t
    simp_rw [saddleEigenmode_def]
    fun_prop
  have hi1 : IntervalIntegrable (fun t ↦ (1 / lam ^ 2) * (saddleModeDeriv T n t ^ 2))
      volume (-T) T := (hcontD.pow 2).const_mul _ |>.intervalIntegrable _ _
  have hi2 : IntervalIntegrable
      (fun t ↦ (2 * sign / lam) * (saddleModeDeriv T n t * saddleEigenmode T n t))
      volume (-T) T := (hcontD.mul hcontE).const_mul _ |>.intervalIntegrable _ _
  have hi3 : IntervalIntegrable (fun t ↦ sign ^ 2 * (saddleEigenmode T n t ^ 2))
      volume (-T) T := (hcontE.pow 2).const_mul _ |>.intervalIntegrable _ _
  have hexp : (fun t ↦ saddleTransverseMode lam T sign n t ^ 2) =
      (fun t ↦
        ((1 / lam ^ 2) * (saddleModeDeriv T n t ^ 2) +
          (2 * sign / lam) * (saddleModeDeriv T n t * saddleEigenmode T n t)) +
        sign ^ 2 * (saddleEigenmode T n t ^ 2)) := by
    ext t
    rw [saddleTransverseMode_def]
    ring
  rw [hexp, intervalIntegral.integral_add (hi1.add hi2) hi3,
    intervalIntegral.integral_add hi1 hi2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  have hd : ∫ t in (-T)..T, saddleModeDeriv T n t ^ 2 = saddleWavenumber T n ^ 2 := by
    have h := saddleModeDeriv_orthogonal hT hn hn
    simp only [↓reduceIte] at h
    simpa only [sq] using h
  have he : ∫ t in (-T)..T, saddleEigenmode T n t ^ 2 = 1 := by
    have h := saddleEigenmode_orthonormal hT hn hn
    simp only [↓reduceIte] at h
    simpa only [sq] using h
  rw [hd, saddleEigenmode_mul_deriv_integral hT n, he, hsign]
  field_simp [hlam]
  ring

end ModeEnergyCancellation

section ManifoldBroadening

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) (a b : ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ t in a..b, ∑ i ∈ s, f i t = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h1 : IntervalIntegrable (f i) volume a b := hf i (Finset.mem_insert_self i s)
    have h2 : IntervalIntegrable (fun t ↦ ∑ j ∈ s, f j t) volume a b := by
      convert IntervalIntegrable.sum s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj) using 1
      ext t
      exact (Finset.sum_apply t s f).symm
    simp only [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add h1 h2, ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

/-- Time-integrated transverse variance over `[-T, T]`:
`∫_{-T}^{T} ⟨‖δu(t)‖²⟩ dt = N / (2 λ)`. -/
theorem saddle_integral_transverse_variance {N : ℕ} {lam T : ℝ} (hlam : 0 < lam) (hT : 0 < T)
    {sign : ℝ} (hsign : sign ^ 2 = 1) :
    ∫ t in (-T)..T,
        (∫ y : Fin N → ℝ, Complex.normSq (saddleTransverseFluct N lam T sign y t)
          ∂(saddleThimbleMeasure N lam T)) =
      (N : ℝ) / (2 * lam) := by
  simp_rw [saddle_transverse_variance_eq hlam sign]
  rw [intervalIntegral.integral_const_mul]
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      IntervalIntegrable
        (fun t ↦ saddleTransverseMode lam T sign (i + 1) t ^ 2 /
          (saddleWavenumber T (i + 1) ^ 2 + lam ^ 2))
        volume (-T) T := by
    intro i _
    refine Continuous.intervalIntegrable ?_ (-T) T
    simp_rw [saddleTransverseMode_def, saddleModeDeriv_def, saddleEigenmode_def]
    fun_prop
  rw [intervalIntegral_finset_sum Finset.univ _ (-T) T hint]
  have hterm : ∀ i : Fin N,
      (∫ t in (-T)..T,
        saddleTransverseMode lam T sign (i + 1) t ^ 2 /
          (saddleWavenumber T (i + 1) ^ 2 + lam ^ 2)) =
      1 / lam ^ 2 := by
    intro i
    rw [intervalIntegral.integral_div,
      saddleTransverseMode_sq_integral hlam.ne' hT hsign (Nat.succ_pos i)]
    have hden : saddleWavenumber T (i + 1) ^ 2 + lam ^ 2 ≠ 0 := by positivity
    field_simp [hlam.ne', hden]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hlam.ne']

/-- **Main Theorem (`Eq. (33)` / `\label{eq:width}`)**: Root-mean-square quantum broadening
of the invariant manifolds of the 1-DoF Hamiltonian saddle under `N`-mode spectral truncation:
`σ_rms = √(N / (4 T λ))` for both the unstable (`sign = -1`) and stable (`sign = 1`)
manifolds. -/
theorem saddle_manifoldBroadening_eq {N : ℕ} {lam T sign : ℝ} (hlam : 0 < lam) (hT : 0 < T)
    (hsign : sign ^ 2 = 1) :
    manifoldBroadening
      (fun t ↦ ∫ y : Fin N → ℝ, Complex.normSq (saddleTransverseFluct N lam T sign y t)
        ∂(saddleThimbleMeasure N lam T))
      T =
      Real.sqrt ((N : ℝ) / (4 * T * lam)) := by
  rw [manifoldBroadening_def, saddle_integral_transverse_variance hlam hT hsign]
  congr 1
  field_simp [hlam.ne', hT.ne']
  ring

/-- Quantum broadening `σ_rms = √(N / (4 T λ))` of the unstable invariant manifold
`𝒲^u = {p = q}` (`sign = -1`). -/
theorem saddle_unstableManifold_broadening {N : ℕ} {lam T : ℝ} (hlam : 0 < lam) (hT : 0 < T) :
    manifoldBroadening
      (fun t ↦ ∫ y : Fin N → ℝ, Complex.normSq (saddleTransverseFluct N lam T (-1) y t)
        ∂(saddleThimbleMeasure N lam T))
      T =
      Real.sqrt ((N : ℝ) / (4 * T * lam)) :=
  saddle_manifoldBroadening_eq hlam hT (by norm_num)

/-- Quantum broadening `σ_rms = √(N / (4 T λ))` of the stable invariant manifold
`𝒲^s = {p = -q}` (`sign = 1`). -/
theorem saddle_stableManifold_broadening {N : ℕ} {lam T : ℝ} (hlam : 0 < lam) (hT : 0 < T) :
    manifoldBroadening
      (fun t ↦ ∫ y : Fin N → ℝ, Complex.normSq (saddleTransverseFluct N lam T 1 y t)
        ∂(saddleThimbleMeasure N lam T))
      T =
      Real.sqrt ((N : ℝ) / (4 * T * lam)) :=
  saddle_manifoldBroadening_eq hlam hT (by norm_num)

/-- **Main Corollary (`Eq. (34)` / `\label{eq:ratio}`)**: Cutoff-independent ratio of
quantum invariant-manifold broadenings between two 1-DoF saddle systems `(λ₁, T₁)` and
`(λ₂, T₂)` evaluated at the same mode cutoff `N ≥ 1`:
`σ_rms^{(1)} / σ_rms^{(2)} = √((λ₂ T₂) / (λ₁ T₁))`. -/
theorem saddle_manifoldBroadening_ratio {N : ℕ} (hN : 1 ≤ N)
    {lam₁ T₁ lam₂ T₂ sign : ℝ} (hlam₁ : 0 < lam₁) (hT₁ : 0 < T₁)
    (hlam₂ : 0 < lam₂) (hT₂ : 0 < T₂) (hsign : sign ^ 2 = 1) :
    manifoldBroadening
        (fun t ↦ ∫ y : Fin N → ℝ, Complex.normSq (saddleTransverseFluct N lam₁ T₁ sign y t)
          ∂(saddleThimbleMeasure N lam₁ T₁))
        T₁ /
      manifoldBroadening
        (fun t ↦ ∫ y : Fin N → ℝ, Complex.normSq (saddleTransverseFluct N lam₂ T₂ sign y t)
          ∂(saddleThimbleMeasure N lam₂ T₂))
        T₂ =
      Real.sqrt ((lam₂ * T₂) / (lam₁ * T₁)) := by
  rw [saddle_manifoldBroadening_eq hlam₁ hT₁ hsign,
    saddle_manifoldBroadening_eq hlam₂ hT₂ hsign]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hN)
  have h1 : 0 ≤ (N : ℝ) / (4 * T₁ * lam₁) := by positivity
  have h2 : 0 ≤ (N : ℝ) / (4 * T₂ * lam₂) := by positivity
  rw [← Real.sqrt_div h1]
  congr 1
  field_simp [hNpos.ne', hlam₁.ne', hT₁.ne', hlam₂.ne', hT₂.ne']

end ManifoldBroadening

section ClassicalSaddleLD

/-- Classical `M_{1/2}` Lagrangian descriptor along the hyperbolic flow `saddleFlow lam q₀ p₀`
of the 1-DoF Hamiltonian saddle on `[-T, T]`. -/
noncomputable def saddleClassicalLD (lam q₀ p₀ T : ℝ) : ℝ :=
  lagrangianDescriptor
    (fun qp _ ↦
      ldHalfNormIntegrand
        (fun x : ℝ × ℝ ↦
          ![(hamiltonianFlowField (saddleHamiltonian lam) x).1,
            (hamiltonianFlowField (saddleHamiltonian lam) x).2])
        qp)
    (saddleFlow lam q₀ p₀) 0 T

/-- Evaluation of the classical saddle Lagrangian descriptor (`Eq. (35)`, retaining the exact
`√λ` prefactor from Eqs. (1)–(3) and (15)):
`ℒ_cl(q₀, p₀, T) = √λ ∫_{-T}^{T} (|q_cl(t)|^{1/2} + |p_cl(t)|^{1/2}) dt` for `λ ≥ 0`. -/
theorem saddleClassicalLD_eq {lam : ℝ} (hlam : 0 ≤ lam) (q₀ p₀ T : ℝ) :
    saddleClassicalLD lam q₀ p₀ T =
      Real.sqrt lam *
        ∫ t in (-T)..T,
          (|(saddleFlow lam q₀ p₀ t).1| ^ ((1 : ℝ) / 2) +
            |(saddleFlow lam q₀ p₀ t).2| ^ ((1 : ℝ) / 2)) := by
  unfold saddleClassicalLD
  rw [lagrangianDescriptor_zero_center]
  have hpt : ∀ t : ℝ,
      ldHalfNormIntegrand
          (fun x : ℝ × ℝ ↦
            ![(hamiltonianFlowField (saddleHamiltonian lam) x).1,
              (hamiltonianFlowField (saddleHamiltonian lam) x).2])
          (saddleFlow lam q₀ p₀ t) =
        Real.sqrt lam *
          (|(saddleFlow lam q₀ p₀ t).1| ^ ((1 : ℝ) / 2) +
            |(saddleFlow lam q₀ p₀ t).2| ^ ((1 : ℝ) / 2)) := by
    intro t
    rw [ldHalfNormIntegrand_def, Fin.sum_univ_two,
      ← Prod.mk.eta (p := saddleFlow lam q₀ p₀ t), saddleHamiltonian_vectorField]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      abs_mul, abs_of_nonneg hlam, Real.mul_rpow hlam (abs_nonneg _),
      Real.sqrt_eq_rpow]
    ring
  simp_rw [hpt, intervalIntegral.integral_const_mul]

end ClassicalSaddleLD

end Papers.arxiv_2604_04128
