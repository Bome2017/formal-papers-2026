module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauricio Herrera-Marín, "Quenched
   Amplification and Tail Shaping in Networked Systems with Memory and Regime Switching",
   arXiv:2605.00750 (v1), https://arxiv.org/abs/2605.00750. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import Papers.arxiv_2605_00750.LiftedModel

import PaperLib.Analysis.Matrix.RayleighBound
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp

/-!
# Volterra-SOE Markovian Embedding, Burst Observables, and Indicators

Formalizes the exact Markovian embedding identity equating the SOE lifted memory feedback
`∑_k w_k y_k(t)` with the Volterra convolution `∫_0^t g^(K)(t - s) x(s) ds`, together with the
energy observable `E(t)`, finite-horizon burst size `B_T`, latent memory load `L(t)`, and
operator susceptibility `S(t) = μ_2(A(t)) = λ_max((A(t) + A(t)^T)/2)`.

## Main declarations

* `Papers.«arxiv-2605.00750».soeKernel`, `memoryBlock_eq_integral_exp_of_isLiftedODESol`,
  `sum_smul_memoryBlock_eq_volterra_integral`: exact SOE Markovian embedding equivalence.
* `energy`, `burstSize`, `memoryLoad`, `symmPart`, `susceptibility`, `susceptibilityPath`:
  burst observables and the two DDDAS early-warning indicators.
* `susceptibility_eq_half_maxEigenvalue`, `susceptibility_eq_maxEigenvalue_symmPart`,
  `susceptibility_eq_sSup_rayleigh`, `inner_le_susceptibility_mul_norm_sq`,
  `exists_unit_vector_inner_eq_susceptibility`: spectral and Rayleigh characterizations.

## Source correspondence

* `arxiv_Physica_mathDS.tex` (`arXiv:2605.00750v1`):
  `\label{subsec:observables_indicators}`, `\label{eq:burst_obs}`, `\label{eq:indicator_L}`,
  `\label{eq:indicator_S}`, `\label{subsec:indicators}`, `\label{app:soe}`.
-/

public section

open Filter MeasureTheory Set
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2605_00750

/-! ### 1. Markovian Embedding Equivalence for SOE Volterra Kernels -/

section VolterraEmbedding

variable {n K : ℕ}

/-- Positive sum-of-exponentials (SOE) Volterra memory kernel `g^(K)(t) = ∑_k w_k exp(-r_k t)`. -/
noncomputable def soeKernel (w r : Fin K → ℝ) (t : ℝ) : ℝ :=
  ∑ k : Fin K, w k * Real.exp (-r k * t)

/-- Definitional unfolding of `soeKernel`. -/
theorem soeKernel_def (w r : Fin K → ℝ) (t : ℝ) :
    soeKernel w r t = ∑ k : Fin K, w k * Real.exp (-r k * t) := by rfl

@[simp]
theorem soeKernel_apply (w r : Fin K → ℝ) (t : ℝ) :
    soeKernel w r t = ∑ k : Fin K, w k * Real.exp (-r k * t) := by rfl

/-- Exact variation-of-constants formula for each auxiliary memory block `y_k(t)` when
`Apath(t) = liftedBlockMatrix (B t) (W t) r` with time-independent decay rates `r`. -/
theorem memoryBlock_eq_integral_exp_of_isLiftedODESol
    {B : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {W : ℝ → Fin K → Matrix (Fin n) (Fin n) ℝ}
    {r : Fin K → ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin n)} {T : ℝ}
    {X₀ : EuclideanSpace ℝ (LiftedIdx n K)}
    {X : ℝ → EuclideanSpace ℝ (LiftedIdx n K)}
    (hX : IsLiftedODESol (fun t ↦ liftedBlockMatrix (B t) (W t) r) f T X₀ X)
    (k : Fin K) {t : ℝ} (ht : t ∈ Icc 0 T) :
    memoryBlock (X t) k =
      Real.exp (-r k * t) • memoryBlock X₀ k +
        ∫ s in (0 : ℝ)..t, Real.exp (-r k * (t - s)) • stateBlock (X s) := by
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  let y : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ memoryBlock (X s) k
  let x : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ stateBlock (X s)
  have hy_ac : AbsolutelyContinuousOnInterval y 0 t :=
    (ac_memoryBlock hX.ac k).mono
      (by rw [uIcc_of_le ht.1, uIcc_of_le (ht.1.trans ht.2)]; exact hsub)
  have hy_ae : ∀ᵐ s ∂volume.restrict (Icc 0 t),
      HasDerivAt y (x s - r k • y s) s := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hX.ae_hasDerivAt] with s hs
    have hd := (memoryBlockCLM (n := n) (K := K) k).hasFDerivAt.comp_hasDerivAt s hs
    simpa only [Function.comp_def, memoryBlockCLM_apply, map_add,
      memoryBlock_toLpCLM_liftedBlockMatrix, show memoryBlock (embedState (K := K) (f s)) k = 0 from
        by ext i; simp, add_zero] using hd
  let Φ : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ Real.exp (r k * s) • y s
  have hφ_cd : ContDiff ℝ 1 (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ Real.exp (r k * p.1) • p.2) :=
    ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_fst)).smul contDiff_snd)
  have hΦ_ac : AbsolutelyContinuousOnInterval Φ 0 t :=
    ((LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval).prodMk
      hy_ac).comp_of_contDiffAt fun _ _ ↦ hφ_cd.contDiffAt
  have hΦ_ae : ∀ᵐ s ∂volume.restrict (Icc 0 t),
      HasDerivAt Φ (Real.exp (r k * s) • x s) s := by
    filter_upwards [hy_ae] with s hys
    have hexp_d : HasDerivAt (fun τ : ℝ ↦ Real.exp (r k * τ)) (r k * Real.exp (r k * s)) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).const_mul (r k)).exp
    refine (hexp_d.smul hys).congr_deriv ?_
    rw [smul_sub, smul_smul, mul_comm (r k) (Real.exp (r k * s))]
    abel
  have h_int : IntegrableOn (fun s ↦ Real.exp (r k * s) • x s) (Icc 0 t) := by
    have hx_cont : ContinuousOn x (Icc 0 t) := (continuousOn_stateBlock hX.continuousOn).mono hsub
    exact (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.smul
      hx_cont).integrableOn_Icc)
  have hΦ_eq := ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    ht.1 h_int).mp ⟨hΦ_ac, hΦ_ae⟩) t ⟨ht.1, le_rfl⟩
  have hsmul := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-r k * t) • v) hΦ_eq
  rw [smul_add, ← intervalIntegral.integral_smul] at hsmul
  have hlhs : Real.exp (-r k * t) • Φ t = y t := by
    simp only [Φ, smul_smul, ← Real.exp_add]
    rw [show -r k * t + r k * t = 0 by ring, Real.exp_zero, one_smul]
  have hrhs0 : Real.exp (-r k * t) • Φ 0 = Real.exp (-r k * t) • memoryBlock X₀ k := by
    simp [Φ, hX.initial, y]
  have hint_fn : (fun s ↦ Real.exp (-r k * t) • (Real.exp (r k * s) • x s)) =
      fun s ↦ Real.exp (-r k * (t - s)) • x s := by
    ext s i
    simp only [PiLp.smul_apply, smul_eq_mul, ← mul_assoc, ← Real.exp_add]
    congr 2; ring
  rw [hlhs, hrhs0, hint_fn] at hsmul
  exact hsmul

/-- Exact Volterra convolution identity when memory states start at zero
(`∀ k, memoryBlock X₀ k = 0`): `∑_k w_k y_k(t) = ∫_0^t g^(K)(t - s) x(s) ds`. -/
theorem sum_smul_memoryBlock_eq_volterra_integral
    {B : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {w r : Fin K → ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin n)} {T : ℝ}
    {X₀ : EuclideanSpace ℝ (LiftedIdx n K)}
    (hmem0 : ∀ k : Fin K, memoryBlock X₀ k = 0)
    {X : ℝ → EuclideanSpace ℝ (LiftedIdx n K)}
    (hX : IsLiftedODESol (fun t ↦ soeNominalMatrix (B t) w r) f T X₀ X)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∑ k : Fin K, w k • memoryBlock (X t) k =
      ∫ s in (0 : ℝ)..t, soeKernel w r (t - s) • stateBlock (X s) := by
  have hX' : IsLiftedODESol
      (fun t ↦ liftedBlockMatrix (B t) (fun k ↦ w k • (1 : Matrix (Fin n) (Fin n) ℝ)) r)
      f T X₀ X := by
    simpa only [soeNominalMatrix_def] using hX
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hx_cont : ContinuousOn (fun s ↦ stateBlock (X s)) (Icc 0 t) :=
    (continuousOn_stateBlock hX'.continuousOn).mono hsub
  have hint_k : ∀ k : Fin K,
      IntervalIntegrable (fun s ↦ (w k * Real.exp (-r k * (t - s))) • stateBlock (X s))
        volume 0 t := fun k ↦ by
    have hcont : ContinuousOn (fun s ↦ (w k * Real.exp (-r k * (t - s))) • stateBlock (X s))
        (Icc 0 t) :=
      ((continuousOn_const.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn).smul hx_cont)
    exact hcont.intervalIntegrable_of_Icc ht.1
  have hmem : ∀ k : Fin K,
      w k • memoryBlock (X t) k =
        ∫ s in (0 : ℝ)..t, (w k * Real.exp (-r k * (t - s))) • stateBlock (X s) := fun k ↦ by
    have hmk := memoryBlock_eq_integral_exp_of_isLiftedODESol
      (B := B) (W := fun _ k ↦ w k • (1 : Matrix (Fin n) (Fin n) ℝ)) (r := r) hX' k ht
    rw [hmem0 k, smul_zero, zero_add] at hmk
    rw [hmk, ← intervalIntegral.integral_smul]
    congr 1; ext s i; simp [smul_smul]
  rw [Finset.sum_congr rfl fun k _ ↦ hmem k,
    ← intervalIntegral.integral_finsetSum (fun k _ ↦ hint_k k)]
  congr 1; ext s i
  simp [soeKernel_apply, Finset.sum_smul]

end VolterraEmbedding

/-! ### 2. Energy, Burst Size, Memory Load, and Operator Susceptibility -/

section Indicators

variable {n K : ℕ}

/-- Instantaneous network energy `E(t) := ‖x(t)‖₂`. -/
noncomputable def energy (X : ℝ → EuclideanSpace ℝ (LiftedIdx n K)) (t : ℝ) : ℝ :=
  ‖stateBlock (X t)‖

/-- Definitional unfolding of `energy`. -/
theorem energy_def (X : ℝ → EuclideanSpace ℝ (LiftedIdx n K)) (t : ℝ) :
    energy X t = ‖stateBlock (X t)‖ := by rfl

@[simp]
theorem energy_nonneg (X : ℝ → EuclideanSpace ℝ (LiftedIdx n K)) (t : ℝ) :
    0 ≤ energy X t := norm_nonneg _

/-- Pointwise domination `E(t) ≤ ‖X(t)‖₂`. -/
theorem energy_le_norm (X : ℝ → EuclideanSpace ℝ (LiftedIdx n K)) (t : ℝ) :
    energy X t ≤ ‖X t‖ := norm_stateBlock_le (X t)

/-- Finite-horizon burst observable `B_T := sup_{0 ≤ t ≤ T} E(t)`. -/
noncomputable def burstSize (X : ℝ → EuclideanSpace ℝ (LiftedIdx n K)) (T : ℝ) : ℝ :=
  sSup ((fun t : ℝ ↦ energy X t) '' Icc 0 T)

/-- Definitional unfolding of `burstSize`. -/
theorem burstSize_def (X : ℝ → EuclideanSpace ℝ (LiftedIdx n K)) (T : ℝ) :
    burstSize X T = sSup ((fun t : ℝ ↦ energy X t) '' Icc 0 T) := by rfl

/-- On `[0, T]`, a continuous curve `X` has bounded image of `energy X` on `[0, T]`. -/
theorem bddAbove_energy_image {X : ℝ → EuclideanSpace ℝ (LiftedIdx n K)} {T : ℝ}
    (hcont : ContinuousOn X (Icc 0 T)) : BddAbove ((fun t : ℝ ↦ energy X t) '' Icc 0 T) := by
  have hE : ContinuousOn (fun t ↦ energy X t) (Icc 0 T) := by
    simpa only [energy_def] using (continuousOn_stateBlock hcont).norm
  exact (isCompact_Icc.image_of_continuousOn hE).bddAbove

/-- For `t ∈ [0, T]`, `energy X t ≤ burstSize X T` whenever `X` is continuous on `[0, T]`. -/
theorem energy_le_burstSize {X : ℝ → EuclideanSpace ℝ (LiftedIdx n K)} {T : ℝ}
    (hcont : ContinuousOn X (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    energy X t ≤ burstSize X T :=
  le_csSup (bddAbove_energy_image hcont) ⟨t, ht, rfl⟩

/-- Upper bound `burstSize X T ≤ M` from a pointwise energy bound on `[0, T]`. -/
theorem burstSize_le_of_forall {X : ℝ → EuclideanSpace ℝ (LiftedIdx n K)} {T M : ℝ}
    (hT : 0 ≤ T) (hM : ∀ t ∈ Icc 0 T, energy X t ≤ M) : burstSize X T ≤ M := by
  refine csSup_le ⟨energy X 0, 0, ⟨le_rfl, hT⟩, rfl⟩ ?_
  rintro _ ⟨t, ht, rfl⟩; exact hM t ht

/-- Nonnegativity of `burstSize X T` for `0 ≤ T`. -/
theorem burstSize_nonneg {X : ℝ → EuclideanSpace ℝ (LiftedIdx n K)} {T : ℝ} (hT : 0 ≤ T)
    (hcont : ContinuousOn X (Icc 0 T)) : 0 ≤ burstSize X T :=
  (energy_nonneg X 0).trans (energy_le_burstSize hcont (left_mem_Icc.mpr hT))

/-- Indicator 1: latent memory load `L(t) := ∑_{k=1}^K ‖y_k(t)‖₂`. -/
noncomputable def memoryLoad (X : ℝ → EuclideanSpace ℝ (LiftedIdx n K)) (t : ℝ) : ℝ :=
  ∑ k : Fin K, ‖memoryBlock (X t) k‖

/-- Definitional unfolding of `memoryLoad`. -/
theorem memoryLoad_def (X : ℝ → EuclideanSpace ℝ (LiftedIdx n K)) (t : ℝ) :
    memoryLoad X t = ∑ k : Fin K, ‖memoryBlock (X t) k‖ := by rfl

@[simp]
theorem memoryLoad_nonneg (X : ℝ → EuclideanSpace ℝ (LiftedIdx n K)) (t : ℝ) :
    0 ≤ memoryLoad X t :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

/-- Symmetric part `(A + A^T) / 2` of a real square matrix. -/
noncomputable def symmPart {ι : Type*} (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (1 / 2 : ℝ) • (A + Aᵀ)

/-- Definitional unfolding of `symmPart`. -/
theorem symmPart_def {ι : Type*} (A : Matrix ι ι ℝ) :
    symmPart A = (1 / 2 : ℝ) • (A + Aᵀ) := by rfl

/-- `symmPart A` is Hermitian (symmetric). -/
theorem isHermitian_symmPart {ι : Type*} (A : Matrix ι ι ℝ) :
    (symmPart A).IsHermitian := by
  rw [symmPart_def, Matrix.IsHermitian, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_add, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose, star_trivial,
    add_comm]

/-- Instantaneous operator susceptibility `μ_2(A) = λ_max((A + A^T) / 2)` via the Euclidean
logarithmic norm `Matrix.lpLogNorm 2 A`. -/
noncomputable def susceptibility {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) : ℝ :=
  Matrix.lpLogNorm 2 A

/-- Definitional unfolding of `susceptibility`. -/
theorem susceptibility_def {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    susceptibility A = Matrix.lpLogNorm 2 A := by rfl

/-- Along a matrix path `Apath`, the instantaneous susceptibility indicator `S(t)`. -/
noncomputable def susceptibilityPath {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Apath : ℝ → Matrix ι ι ℝ) (t : ℝ) : ℝ :=
  susceptibility (Apath t)

/-- Definitional unfolding of `susceptibilityPath`. -/
theorem susceptibilityPath_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Apath : ℝ → Matrix ι ι ℝ) (t : ℝ) :
    susceptibilityPath Apath t = susceptibility (Apath t) := by rfl

@[simp]
theorem susceptibilityPath_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Apath : ℝ → Matrix ι ι ℝ) (t : ℝ) :
    susceptibilityPath Apath t = susceptibility (Apath t) := by rfl

/-- **Spectral characterization of `susceptibility`**:
`susceptibility A = (1 / 2) * (Matrix.isHermitian_add_transpose A).maxEigenvalue`. -/
theorem susceptibility_eq_half_maxEigenvalue {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (A : Matrix ι ι ℝ) :
    susceptibility A = (1 / 2 : ℝ) * (Matrix.isHermitian_add_transpose A).maxEigenvalue :=
  Matrix.lpLogNorm_two_eq_half_maxEigenvalue A

/-- **Symmetric-part spectral identity**:
`susceptibility A = (isHermitian_symmPart A).maxEigenvalue`. -/
theorem susceptibility_eq_maxEigenvalue_symmPart {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (A : Matrix ι ι ℝ) :
    susceptibility A = (isHermitian_symmPart A).maxEigenvalue := by
  have hH := Matrix.isHermitian_add_transpose A
  have hS := isHermitian_symmPart A
  rw [susceptibility_eq_half_maxEigenvalue]
  have hquad : ∀ v : EuclideanSpace ℝ ι,
      ⟪v, (symmPart A).toEuclideanLin v⟫_ℝ = (1 / 2 : ℝ) * ⟪v, (A + Aᵀ).toEuclideanLin v⟫_ℝ := by
    intro v
    have hsm : (symmPart A).toEuclideanLin v = (1 / 2 : ℝ) • (A + Aᵀ).toEuclideanLin v := by
      rw [symmPart_def, map_smul]; rfl
    rw [hsm, real_inner_smul_right]
  obtain ⟨jS, hjS⟩ := hS.isGreatest_range_eigenvalues_maxEigenvalue.1
  let uS : EuclideanSpace ℝ ι := hS.eigenvectorBasis jS
  have huS_norm : ‖uS‖ = 1 := hS.eigenvectorBasis.norm_eq_one jS
  have hS_att : ⟪uS, (symmPart A).toEuclideanLin uS⟫_ℝ = hS.maxEigenvalue := by
    have hv := hS.mulVec_eigenvectorBasis jS
    rw [hjS] at hv
    have hlin : (symmPart A).toEuclideanLin uS = hS.maxEigenvalue • uS :=
      congrArg (WithLp.toLp 2) hv
    rw [hlin, real_inner_smul_right, inner_self_eq_norm_sq_to_K, huS_norm]
    simp
  obtain ⟨jH, hjH⟩ := hH.isGreatest_range_eigenvalues_maxEigenvalue.1
  let uH : EuclideanSpace ℝ ι := hH.eigenvectorBasis jH
  have huH_norm : ‖uH‖ = 1 := hH.eigenvectorBasis.norm_eq_one jH
  have hH_att : ⟪uH, (A + Aᵀ).toEuclideanLin uH⟫_ℝ = hH.maxEigenvalue := by
    have hv := hH.mulVec_eigenvectorBasis jH
    rw [hjH] at hv
    have hlin : (A + Aᵀ).toEuclideanLin uH = hH.maxEigenvalue • uH :=
      congrArg (WithLp.toLp 2) hv
    rw [hlin, real_inner_smul_right, inner_self_eq_norm_sq_to_K, huH_norm]
    simp
  have hle1 : (1 / 2 : ℝ) * hH.maxEigenvalue ≤ hS.maxEigenvalue := by
    have h1 := hS.re_inner_le_maxEigenvalue_mul_norm_sq uH
    rw [RCLike.re_to_real, hquad uH, hH_att, huH_norm, one_pow, mul_one] at h1
    exact h1
  have hle2 : hS.maxEigenvalue ≤ (1 / 2 : ℝ) * hH.maxEigenvalue := by
    have h1 := hH.re_inner_le_maxEigenvalue_mul_norm_sq uS
    rw [RCLike.re_to_real, huS_norm, one_pow, mul_one] at h1
    have h2 : hS.maxEigenvalue = (1 / 2 : ℝ) * ⟪uS, (A + Aᵀ).toEuclideanLin uS⟫_ℝ := by
      rw [← hS_att, hquad uS]
    linarith
  exact le_antisymm hle1 hle2

/-- **Rayleigh supremum characterization** of `susceptibility A`. -/
theorem susceptibility_eq_sSup_rayleigh {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (A : Matrix ι ι ℝ) :
    susceptibility A =
      sSup ((fun v : EuclideanSpace ℝ ι ↦ ⟪v, Matrix.toLpCLM 2 A v⟫_ℝ) '' Metric.sphere 0 1) := by
  have : Nontrivial (EuclideanSpace ℝ ι) := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact ⟨0, WithLp.toLp 2 (fun _ ↦ 1), fun h ↦
      zero_ne_one (congrArg (fun x : EuclideanSpace ℝ ι ↦ x.ofLp i₀) h)⟩
  rw [susceptibility_def, Matrix.lpLogNorm_def]
  exact ContinuousLinearMap.logNorm_eq_sSup_inner_sphere (Matrix.toLpCLM 2 A)

/-- Quadratic form bound `⟪v, A v⟫ ≤ susceptibility A * ‖v‖^2`. -/
theorem inner_le_susceptibility_mul_norm_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    ⟪v, Matrix.toLpCLM 2 A v⟫_ℝ ≤ susceptibility A * ‖v‖ ^ 2 := by
  rw [susceptibility_def, Matrix.lpLogNorm_def]
  exact ContinuousLinearMap.inner_le_logNorm_mul_norm_sq (Matrix.toLpCLM 2 A) v

/-- **Existence of an attaining unit direction** `v_U` satisfying `‖v_U‖ = 1` and
`⟪v_U, A v_U⟫ = susceptibility A`. -/
theorem exists_unit_vector_inner_eq_susceptibility {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (A : Matrix ι ι ℝ) :
    ∃ v : EuclideanSpace ℝ ι, ‖v‖ = 1 ∧ ⟪v, Matrix.toLpCLM 2 A v⟫_ℝ = susceptibility A := by
  let hH := Matrix.isHermitian_add_transpose A
  obtain ⟨j, hj⟩ := hH.isGreatest_range_eigenvalues_maxEigenvalue.1
  let u : EuclideanSpace ℝ ι := hH.eigenvectorBasis j
  refine ⟨u, hH.eigenvectorBasis.norm_eq_one j, ?_⟩
  have hto : ∀ (M : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι),
      Matrix.toLpCLM 2 M v = M.toEuclideanLin v := fun M v ↦ by
    rw [Matrix.toLpCLM_apply]
    rfl
  have hT : ⟪u, Matrix.toLpCLM 2 Aᵀ u⟫_ℝ = ⟪u, Matrix.toLpCLM 2 A u⟫_ℝ := by
    rw [hto Aᵀ u, hto A u, ← Matrix.conjTranspose_eq_transpose_of_trivial A,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
      real_inner_comm]
  have hAu : (A + Aᵀ).toEuclideanLin u = hH.maxEigenvalue • u := by
    have hv := hH.mulVec_eigenvectorBasis j
    rw [hj] at hv
    exact congrArg (WithLp.toLp 2) hv
  have hsum : ⟪u, Matrix.toLpCLM 2 A u⟫_ℝ + ⟪u, Matrix.toLpCLM 2 Aᵀ u⟫_ℝ =
      ⟪u, (A + Aᵀ).toEuclideanLin u⟫_ℝ := by
    rw [hto A u, hto Aᵀ u, ← inner_add_right]
    congr 1
    exact (congrArg (fun L ↦ L u) (Matrix.toEuclideanLin.map_add A Aᵀ)).symm
  rw [hT, hAu, real_inner_smul_right, inner_self_eq_norm_sq_to_K,
    hH.eigenvectorBasis.norm_eq_one j] at hsum
  simp only [RCLike.ofReal_real_eq_id, id_eq, one_pow, mul_one] at hsum
  rw [susceptibility_eq_half_maxEigenvalue]
  linarith

end Indicators

end Papers.arxiv_2605_00750
