/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Ransford, "On the coefficient
   formula for de Branges-Rovnyak norms", arXiv:2605.30114 (v3),
   https://arxiv.org/abs/2605.30114v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.DeBrangesRovnyak.PythagoreanSmirnov
public import Papers.arxiv_2605_30114.Defs

import PaperLib.Analysis.Fourier.Pseudomeasure.SobolevDuality
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Fourier.Hardy.DiskFunction
import TauCeti.Analysis.Fourier.Uniqueness

/-!
# The $H^2$ Case of the Coefficient Formula (`arXiv:2605.30114v3`, Section 3)

Formalization of Section 3 (`\label{S:H2}`, Theorem `\label{T:H2}` and display
`arXiv_R2.tex:325`) of Thomas Ransford, *"On the coefficient formula for de Branges--Rovnyak
norms"*, `arXiv:2605.30114v3`.

When $(a, b)$ is a Pythagorean pair (`Complex.IsPythagoreanPair a b`, paper $(b, a)$) whose
Smirnov quotient $\phi = b / a$ belongs to $H^2(\mathbb{D})$, every $f \in H^2$ yields
absolutely summable shifted convolution series $\sum_{n \ge 0} \overline{\hat{\phi}(n)}
\hat{f}(m + n)$ for all $m \in \mathbb{Z}$ (`h2_case_abs_summable`), equal to the Fourier
coefficients $\widehat{\overline{\phi} f}(m)$ (`fourierCoeff_conj_mul_hardySpace`), and
$f \in \mathcal{H}(b)$ if and only if these values for $m \ge 0$ are $\ell^2$-summable, in which
case the Chevrot--Guillot--Ransford norm identity holds (`h2_case_mem_iff_and_norm_sq`).

## Main declarations

* `Papers.arxiv_2605_30114.exists_hardySpace_smirnovQuot_of_memDiskHardySpace_two`:
  realizes $\phi = b / a \in H^2(\mathbb{D})$ as a unique element $\Phi \in H^2(\mathbb{T})$
  with $T_a \Phi = b$ and $a^* \Phi^* = b^*$ a.e.
* `Papers.arxiv_2605_30114.fourierCoeff_conj_mul_hardySpace`: display `arXiv_R2.tex:325`,
  identifying $\widehat{\overline{\Phi} f}(m)$ with $\sum_{n \ge 0} \overline{\hat{\Phi}(n)}
  \hat{f}(m + n)$ for all $m \in \mathbb{Z}$, with Cauchy--Schwarz bound.
* `Papers.arxiv_2605_30114.h2_case_abs_summable`: Theorem `\label{T:H2}` part (i).
* `Papers.arxiv_2605_30114.h2_case_mem_iff_and_norm_sq`: Theorem `\label{T:H2}` part (ii).

## Source correspondence

* `arXiv_R2.tex`:
  - Display `arXiv_R2.tex:325`: `fourierCoeff_conj_mul_hardySpace`.
  - `\label{T:H2}` (i): `h2_case_abs_summable`.
  - `\label{T:H2}` (ii), `\label{E:H2cond,E:H2formula}`: `h2_case_mem_iff_and_norm_sq`.
-/

public section
noncomputable section

namespace Papers.arxiv_2605_30114

open Complex ContinuousLinearMap Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal InnerProduct InnerProductSpace NNReal lp

open TauCeti DeBrangesRovnyak

private abbrev μT : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)
private abbrev L2T : Type := Lp ℂ 2 μT
private abbrev LinfT : Type := Lp ℂ ∞ μT
private abbrev toC (t : UnitAddCircle) : ℂ := (AddCircle.toCircle t : ℂ)

private lemma haar_vol : (volume : Measure UnitAddCircle) = μT := by
  simp [μT, AddCircle.volume_eq_smul_haarAddCircle]

private lemma ae_symbolHardy_eq_radialBoundaryValue
    (ψ : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) :
    ∀ᵐ t ∂μT, ((symbolHardy ψ : HardySpace) : L2T) t = Complex.radialBoundaryValue ψ t := by
  rw [symbolHardy_def, analyticToeplitz_def,
    TauCeti.coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra (Complex.hInftyBoundaryEquiv ψ).2]
  have h0 : ((hardyBasis 0 : HardySpace) : L2T) =ᵐ[μT] fun _ ↦ (1 : ℂ) := by
    rw [coe_hardyBasis, coe_fourierBasis]
    filter_upwards [coeFn_fourierLp (T := 1) 2 (0 : ℤ)] with t ht
    change ((fourierLp (T := 1) 2 (0 : ℤ) : L2T) t) = 1
    rw [ht, fourier_zero]
  filter_upwards [Lp.multiplicationOperator_ae (Complex.hInftyBoundaryEquiv ψ : LinfT)
    (hardyBasis 0 : L2T), Complex.ae_hInftyBoundaryEquiv ψ, h0] with t ht hbd h1
  rw [ht, smul_eq_mul, hbd, h1, mul_one]

private lemma ae_analyticToeplitz_eq_radialBoundaryValue_mul
    (ψ : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) (u : HardySpace) :
    ∀ᵐ t ∂μT, ((analyticToeplitz ψ u : HardySpace) : L2T) t =
      Complex.radialBoundaryValue ψ t * (u : L2T) t := by
  rw [analyticToeplitz_def,
    TauCeti.coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra (Complex.hInftyBoundaryEquiv ψ).2]
  filter_upwards [Lp.multiplicationOperator_ae (Complex.hInftyBoundaryEquiv ψ : LinfT) (u : L2T),
    Complex.ae_hInftyBoundaryEquiv ψ] with t ht hbd
  rw [ht, smul_eq_mul, hbd]

private lemma hardyBasis_repr_adjoint_analyticToeplitz_eq_fourierCoeff
    (ψ : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) (u : HardySpace) (m : ℕ) :
    hardyBasis.repr (((analyticToeplitz ψ)†) u) m =
      _root_.fourierCoeff (fun t : UnitAddCircle ↦
        starRingEnd ℂ (Complex.radialBoundaryValue ψ t) * (u : L2T) t) (m : ℤ) := by
  rw [analyticToeplitz_def, TauCeti.adjoint_toeplitz, TauCeti.hardyBasis_repr_toeplitz_apply]
  refine congrFun (fourierCoeff_congr_ae
    (f := (star (Complex.hInftyBoundaryEquiv ψ : LinfT) • (u : L2T) : L2T)) ?_) (m : ℤ)
  filter_upwards
    [Lp.coeFn_lpSMul (r := 2) (star (Complex.hInftyBoundaryEquiv ψ : LinfT)) (u : L2T),
    Lp.coeFn_star (Complex.hInftyBoundaryEquiv ψ : LinfT),
    Complex.ae_hInftyBoundaryEquiv ψ] with t hsmul hst hbd
  rw [hsmul, Pi.smul_apply', hst, Pi.star_apply, RCLike.star_def, hbd, smul_eq_mul]

private lemma ae_radialBoundaryValue_mul
    (x y : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) :
    ∀ᵐ t ∂μT, Complex.radialBoundaryValue (x * y) t =
      Complex.radialBoundaryValue x t * Complex.radialBoundaryValue y t := by
  filter_upwards [haar_vol ▸ Complex.fatouRadialLimitProperty x,
    haar_vol ▸ Complex.fatouRadialLimitProperty y] with t ⟨_, hLx⟩ ⟨_, hLy⟩
  rw [(hLx.mul hLy).radialBoundaryValue_eq, hLx.radialBoundaryValue_eq, hLy.radialBoundaryValue_eq]

private lemma integral_radialBoundaryValue_eq_eval_zero
    (u : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) :
    ∫ t : UnitAddCircle, Complex.radialBoundaryValue u t ∂μT = Complex.evalHInftyDisc u 0 := by
  have hdisk := (symbolHardy u).diskFunction_eq_integral_poissonKernel (mem_ball_self zero_lt_one)
  rw [diskFunction_symbolHardy u (by norm_num)] at hdisk
  rw [hdisk]
  refine integral_congr_ae ?_
  filter_upwards [ae_symbolHardy_eq_radialBoundaryValue u] with t ht
  have hpk : poissonKernel 0 0 (toC t) = 1 := by
    rw [poissonKernel_def, sub_zero, sub_zero, norm_zero, Circle.norm_coe]; norm_num
  rw [ht, hpk, one_smul]

/-! ### 1. Boundary realization of $\phi \in H^2(\mathbb{D})$ and Theorem `\label{T:H2}` (i) -/

/-- When `(a, b)` is a Pythagorean pair whose Smirnov quotient $\phi = b / a$ lies in
$H^2(\mathbb{D})$, there exists a unique `Φ : HardySpace` representing $\phi$ on the unit disc,
satisfying `analyticToeplitz a Φ = symbolHardy b` and $a^* \Phi^* = b^*$ almost everywhere on
$\mathbb{T}$. -/
theorem exists_hardySpace_smirnovQuot_of_memDiskHardySpace_two
    {a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hab : Complex.IsPythagoreanPair a b)
    (hφ : Complex.MemDiskHardySpace (smirnovQuot a b) 2) :
    ∃! Φ : HardySpace,
      (∀ z ∈ ball (0 : ℂ) 1, Φ.diskFunction z = smirnovQuot a b z) ∧
      (∀ n : ℕ, hardyBasis.repr Φ n = Complex.diskTaylorCoeff (smirnovQuot a b) n) ∧
      ‖Φ‖ = ‖Complex.DiskHardySpace.ofMemDiskHardySpace hφ‖ ∧
      analyticToeplitz a Φ = symbolHardy b ∧
      (∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
        Complex.radialBoundaryValue a t *
          (Φ : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t =
          Complex.radialBoundaryValue b t) := by
  have hparseval := Complex.parseval_diskTaylorCoeff_two hφ
  obtain ⟨Φ, hΦ_disk, hΦ_coeff, hΦ_norm_sq⟩ :=
    exists_hardySpace_of_differentiableOn_summable (differentiableOn_smirnovQuot hab)
      hparseval.summable
  have hΦ_norm : ‖Φ‖ = ‖Complex.DiskHardySpace.ofMemDiskHardySpace hφ‖ := by
    have hsq : ‖Φ‖ ^ 2 = ‖Complex.DiskHardySpace.ofMemDiskHardySpace hφ‖ ^ 2 := by
      rw [hΦ_norm_sq, hparseval.tsum_eq]
    nlinarith [norm_nonneg Φ,
      Complex.DiskHardySpace.norm_nonneg_of_pos (Complex.DiskHardySpace.ofMemDiskHardySpace hφ)]
  have hTΦ : analyticToeplitz a Φ = symbolHardy b := by
    refine sub_eq_zero.mp ((HardySpace.eqOn_diskFunction_zero_iff _).mp fun z hz ↦ ?_)
    rw [Pi.zero_apply, HardySpace.diskFunction_sub _ _ (mem_ball_zero_iff.mp hz),
      diskFunction_analyticToeplitz a Φ (mem_ball_zero_iff.mp hz), hΦ_disk z hz,
      smirnovQuot_apply, mul_div_cancel₀ _ (hab.evalHInftyDisc_ne_zero z hz),
      diskFunction_symbolHardy b (mem_ball_zero_iff.mp hz), sub_self]
  have hae : ∀ᵐ t ∂μT,
      Complex.radialBoundaryValue a t * (Φ : L2T) t = Complex.radialBoundaryValue b t := by
    have h_eq_lp : ((analyticToeplitz a Φ : HardySpace) : L2T) =
        ((symbolHardy b : HardySpace) : L2T) := congrArg Subtype.val hTΦ
    filter_upwards [ae_analyticToeplitz_eq_radialBoundaryValue_mul a Φ,
      ae_symbolHardy_eq_radialBoundaryValue b] with t ht1 ht2
    rw [← ht1, h_eq_lp, ht2]
  refine ⟨Φ, ⟨hΦ_disk, hΦ_coeff, hΦ_norm, hTΦ, hae⟩, fun Φ' ⟨hΦ'_disk, _⟩ ↦ ?_⟩
  refine sub_eq_zero.mp ((HardySpace.eqOn_diskFunction_zero_iff _).mp fun z hz ↦ ?_)
  rw [Pi.zero_apply, HardySpace.diskFunction_sub _ _ (mem_ball_zero_iff.mp hz),
    hΦ'_disk z hz, hΦ_disk z hz, sub_self]

private lemma hasSum_norm_sq_fourierCoeff_hardySpace (f : HardySpace) :
    HasSum (fun k : ℤ ↦ ‖hardyCoeff f k‖ ^ 2) (‖f‖ ^ 2) := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hC : HasSum (fun k : ℤ ↦ ((‖hardyCoeff f k‖ ^ 2 : ℝ) : ℂ)) (((‖f‖ ^ 2 : ℝ) : ℂ)) := by
    have hbasis := (fourierBasis (T := 1)).hasSum_inner_mul_inner (f : L2T) (f : L2T)
    rw [inner_self_eq_norm_sq_to_K, Submodule.norm_coe] at hbasis
    simp only [Complex.coe_algebraMap] at hbasis
    rw [Complex.ofReal_pow]
    refine hbasis.congr_fun fun k ↦ ?_
    have h1 : ⟪(f : L2T), fourierBasis (T := 1) k⟫_ℂ = starRingEnd ℂ (hardyCoeff f k) := by
      rw [← inner_conj_symm, ← HilbertBasis.repr_apply_apply, fourierBasis_repr, hardyCoeff_def]
    have h2 : ⟪fourierBasis (T := 1) k, (f : L2T)⟫_ℂ = hardyCoeff f k := by
      rw [← HilbertBasis.repr_apply_apply, fourierBasis_repr, hardyCoeff_def]
    rw [h1, h2, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  exact Complex.hasSum_ofReal.mp hC

/-- Fourier coefficient formula (`arXiv:2605.30114v3`, display `arXiv_R2.tex:325`) for
$\overline{\Phi} f$ when $\Phi, f \in H^2(\mathbb{T})$, together with absolute summability and
Cauchy--Schwarz bound for every $m \in \mathbb{Z}$. -/
theorem fourierCoeff_conj_mul_hardySpace (Φ f : HardySpace) (m : ℤ) :
    (Summable fun n : ℕ ↦ ‖starRingEnd ℂ (hardyCoeff Φ n) * hardyCoeff f (m + n)‖) ∧
    (∑' n : ℕ, ‖starRingEnd ℂ (hardyCoeff Φ n) * hardyCoeff f (m + n)‖ ≤ ‖Φ‖ * ‖f‖) ∧
    Integrable (fun t : UnitAddCircle ↦
      starRingEnd ℂ ((Φ : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t) *
        (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t)
      (AddCircle.haarAddCircle (T := 1)) ∧
    _root_.fourierCoeff (fun t : UnitAddCircle ↦
      starRingEnd ℂ ((Φ : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t) *
        (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t) m =
      ∑' n : ℕ, starRingEnd ℂ (hardyCoeff Φ n) * hardyCoeff f (m + n) := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let term : ℕ → ℝ := fun n ↦ ‖starRingEnd ℂ (hardyCoeff Φ n) * hardyCoeff f (m + n)‖
  have hΦ_sum := hasSum_norm_sq_hardyBasis_repr Φ
  have hf_all_sum := hasSum_norm_sq_fourierCoeff_hardySpace f
  have hfin : ∀ s : Finset ℕ, ∑ n ∈ s, term n ≤ ‖Φ‖ * ‖f‖ := fun s ↦ by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq s
      (fun n ↦ ‖hardyBasis.repr Φ n‖) (fun n ↦ ‖hardyCoeff f (m + n)‖)
    have h1 : ∑ n ∈ s, ‖hardyBasis.repr Φ n‖ ^ 2 ≤ ‖Φ‖ ^ 2 := by
      rw [← hΦ_sum.tsum_eq]
      exact hΦ_sum.summable.sum_le_tsum s fun _ _ ↦ sq_nonneg _
    have h2 : ∑ n ∈ s, ‖hardyCoeff f (m + n)‖ ^ 2 ≤ ‖f‖ ^ 2 := by
      have hinj : Function.Injective (fun n : ℕ ↦ m + (n : ℤ)) := fun n₁ n₂ h ↦
        Nat.cast_injective (add_left_cancel h)
      have hf_shift : Summable (fun n : ℕ ↦ ‖hardyCoeff f (m + n)‖ ^ 2) :=
        hf_all_sum.summable.comp_injective hinj
      rw [← hf_all_sum.tsum_eq]
      exact (hf_shift.sum_le_tsum s fun _ _ ↦ sq_nonneg _).trans
        (tsum_comp_le_tsum_of_inj hf_all_sum.summable (fun _ ↦ sq_nonneg _) hinj)
    have hterm_eq : ∑ n ∈ s, term n = ∑ n ∈ s, ‖hardyBasis.repr Φ n‖ * ‖hardyCoeff f (m + n)‖ :=
      Finset.sum_congr rfl fun n _ ↦ by
        dsimp only [term]; rw [norm_mul, Complex.norm_conj, hardyCoeff_natCast]
    have hsq_le : (∑ n ∈ s, term n) ^ 2 ≤ (‖Φ‖ * ‖f‖) ^ 2 := by
      rw [hterm_eq]
      calc (∑ n ∈ s, ‖hardyBasis.repr Φ n‖ * ‖hardyCoeff f (m + n)‖) ^ 2
          ≤ (∑ n ∈ s, ‖hardyBasis.repr Φ n‖ ^ 2) * ∑ n ∈ s, ‖hardyCoeff f (m + n)‖ ^ 2 := hcs
        _ ≤ ‖Φ‖ ^ 2 * ‖f‖ ^ 2 :=
            mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)
        _ = (‖Φ‖ * ‖f‖) ^ 2 := by ring
    nlinarith [Finset.sum_nonneg (s := s) (f := term) fun _ _ ↦ norm_nonneg _,
      mul_nonneg (norm_nonneg Φ) (norm_nonneg f)]
  have hstar : (star (Φ : L2T) : L2T) =ᵐ[μT]
      fun t : UnitAddCircle ↦ starRingEnd ℂ ((Φ : L2T) t) := by
    filter_upwards [Lp.coeFn_star (Φ : L2T)] with t ht
    rw [ht, Pi.star_apply, RCLike.star_def]
  have hΦ_mem : MemLp (fun t : UnitAddCircle ↦ starRingEnd ℂ ((Φ : L2T) t)) 2 μT :=
    (Lp.memLp (star (Φ : L2T))).ae_eq hstar
  have hf_mem : MemLp (f : L2T) 2 μT := Lp.memLp (f : L2T)
  have hconj_coeff (k : ℤ) :
      _root_.fourierCoeff (fun t : UnitAddCircle ↦ starRingEnd ℂ ((Φ : L2T) t)) k =
        starRingEnd ℂ (hardyCoeff Φ (-k)) := by
    rw [← fourierCoeff_congr_ae hstar, Lp.fourierCoeff_star (Φ : L2T) k, RCLike.star_def,
      hardyCoeff_def]
  have hsum_Z : HasSum (fun k : ℤ ↦ starRingEnd ℂ (hardyCoeff Φ k) * hardyCoeff f (m + k))
      (_root_.fourierCoeff (fun t : UnitAddCircle ↦
        starRingEnd ℂ ((Φ : L2T) t) * (f : L2T) t) m) := by
    rw [← (Equiv.neg ℤ).hasSum_iff]
    exact (hΦ_mem.hasSum_fourierCoeff_mul hf_mem m).congr_fun fun k ↦ by
      simp only [Function.comp_apply, Equiv.neg_apply, hconj_coeff, hardyCoeff_def,
        sub_eq_add_neg]
  have hsum_N : HasSum (fun n : ℕ ↦ starRingEnd ℂ (hardyCoeff Φ n) * hardyCoeff f (m + n))
      (_root_.fourierCoeff (fun t : UnitAddCircle ↦
        starRingEnd ℂ ((Φ : L2T) t) * (f : L2T) t) m) := by
    refine (Int.ofNat_injective.hasSum_iff (f := fun k : ℤ ↦
        starRingEnd ℂ (hardyCoeff Φ k) * hardyCoeff f (m + k)) fun k hk ↦ ?_).mpr hsum_Z
    have hk_lt : k < 0 := by
      by_contra hk_ge; push Not at hk_ge
      obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk_ge
      exact hk ⟨n, rfl⟩
    rw [hardyCoeff_neg Φ hk_lt, map_zero, zero_mul]
  exact ⟨summable_of_sum_le (fun _ ↦ norm_nonneg _) hfin,
    Real.tsum_le_of_sum_le (fun _ ↦ norm_nonneg _) hfin, hΦ_mem.integrable_mul hf_mem,
    hsum_N.tsum_eq.symm⟩

/-- **Theorem `\label{T:H2}` part (i)** (`arXiv:2605.30114v3`): if $(a, b)$ is a Pythagorean pair
with $\phi = b / a \in H^2(\mathbb{D})$ and $f \in H^2$, then for every $m \in \mathbb{Z}$ the
series $\sum_{n \ge 0} |\overline{\hat{\phi}(n)} \hat{f}(m + n)|$ converges with bound
$\|\phi\|_{H^2} \|f\|_{H^2}$. -/
theorem h2_case_abs_summable {a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hab : Complex.IsPythagoreanPair a b)
    (hφ : Complex.MemDiskHardySpace (smirnovQuot a b) 2) (f : HardySpace) (m : ℤ) :
    Summable (fun n : ℕ ↦
      ‖starRingEnd ℂ (Complex.diskTaylorCoeff (smirnovQuot a b) n) * hardyCoeff f (m + n)‖) ∧
    ∑' n : ℕ,
      ‖starRingEnd ℂ (Complex.diskTaylorCoeff (smirnovQuot a b) n) * hardyCoeff f (m + n)‖ ≤
      ‖Complex.DiskHardySpace.ofMemDiskHardySpace hφ‖ * ‖f‖ := by
  obtain ⟨Φ, ⟨_, hΦ_coeff, hΦ_norm, _⟩, _⟩ :=
    exists_hardySpace_smirnovQuot_of_memDiskHardySpace_two hab hφ
  obtain ⟨hsum, hbd, _⟩ := fourierCoeff_conj_mul_hardySpace Φ f m
  have hcongr : ∀ n : ℕ,
      ‖starRingEnd ℂ (Complex.diskTaylorCoeff (smirnovQuot a b) n) * hardyCoeff f (m + n)‖ =
      ‖starRingEnd ℂ (hardyCoeff Φ n) * hardyCoeff f (m + n)‖ := fun n ↦ by
    rw [hardyCoeff_natCast, hΦ_coeff n]
  simp_rw [hcongr]
  exact ⟨hsum, hbd.trans_eq (by rw [hΦ_norm])⟩

/-! ### 2. Proof of Theorem `\label{T:H2}` part (ii) -/

private lemma fourierCoeff_conj_evalHInftyDisc_mul_eq_zero
    (a : Complex.HInftyBanachAlg (ball (0 : ℂ) 1))
    {k : UnitAddCircle → ℂ} (hk_int : Integrable k μT)
    (hk_coeff : ∀ m : ℤ, 0 ≤ m → _root_.fourierCoeff k m = 0) (m : ℕ) :
    _root_.fourierCoeff (fun t : UnitAddCircle ↦
      starRingEnd ℂ (Complex.radialBoundaryValue a t) * k t) (m : ℤ) = 0 := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let u_k : Fourier.PeriodicDist 1 ℂ := Fourier.PeriodicDist.ofCircleIntegrable hk_int
  have huk_coeff : ∀ n : ℤ, 0 ≤ n → Fourier.fourierCoeffDist u_k (fun _ ↦ n) = 0 :=
    fun n hn ↦ by rw [Fourier.fourierCoeffDist_ofCircleIntegrable]; exact hk_coeff n hn
  have har_coeff : ∀ {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1),
      _root_.fourierCoeff (fun t : UnitAddCircle ↦
        starRingEnd ℂ (Complex.evalHInftyDisc a ((r : ℂ) * toC t)) * k t) (m : ℤ) = 0 := by
    intro r hr0 hr1
    let a_r : Fourier.SmoothTwoPiFun 1 :=
      Fourier.radialSlice (Complex.differentiableOn_evalHInftyDisc a) hr0 hr1
    have har_an : ∀ n : ℤ, n < 0 → _root_.fourierCoeff (Fourier.circleFunOfSmooth a_r) n = 0 :=
      fun n hn ↦ by
        rw [Fourier.fourierCoeff_radialSlice, ite_eq_right_iff.mpr (by intro h; omega)]
    have hzero := Fourier.fourierCoeffDist_mulSmooth_conj_eq_zero_of_analytic har_an
      huk_coeff (Int.natCast_nonneg m)
    rw [← hzero, Fourier.fourierCoeffDist_def, Fourier.PeriodicDist.mulSmooth_apply,
      Fourier.PeriodicDist.ofCircleIntegrable_apply, _root_.fourierCoeff]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only
    have hneg : -(fun _ : Fin 1 ↦ (m : ℤ)) = fun _ : Fin 1 ↦ -(m : ℤ) := rfl
    rw [Fourier.circleFunOfSmooth_mul, Pi.mul_apply, Fourier.circleFunOfSmooth_conj, Pi.star_apply,
      Fourier.circleFunOfSmooth_radialSlice, hneg, Fourier.circleFunOfSmooth_twoPiCharSmooth,
      smul_eq_mul, smul_eq_mul, Complex.star_def]
    ring
  have hlim_a : ∀ᵐ t ∂μT, Tendsto (fun r : ℝ ↦
      starRingEnd ℂ (Complex.evalHInftyDisc a ((r : ℂ) * toC t)) * k t)
      (𝓝[<] (1 : ℝ)) (𝓝 (starRingEnd ℂ (Complex.radialBoundaryValue a t) * k t)) := by
    filter_upwards [haar_vol ▸ Complex.fatouRadialLimitProperty a] with t ⟨_, hL⟩
    have hLt : Tendsto (fun r : ℝ ↦ Complex.evalHInftyDisc a ((r : ℂ) * toC t))
        (𝓝[<] (1 : ℝ)) (𝓝 (Complex.radialBoundaryValue a t)) := by
      rw [hL.radialBoundaryValue_eq]
      exact (Complex.hasRadialBoundaryLimitAt_iff.mp hL).congr (fun r ↦
        (Complex.evalHInftyDisc_def a ((r : ℂ) * toC t)).symm)
    exact (continuous_star.continuousAt.tendsto.comp hLt).mul tendsto_const_nhds
  have hmeas : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ), AEStronglyMeasurable (fun t : UnitAddCircle ↦
      fourier (T := 1) (-(m : ℤ)) t •
        (starRingEnd ℂ (Complex.evalHInftyDisc a ((r : ℂ) * toC t)) * k t)) μT := by
    refine Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) fun r ⟨hr0, hr1⟩ ↦ ?_
    have hcont_a : Continuous (fun t : UnitAddCircle ↦
        starRingEnd ℂ (Complex.evalHInftyDisc a ((r : ℂ) * toC t))) := by
      refine Complex.continuous_conj.comp
        ((Complex.differentiableOn_evalHInftyDisc a).continuousOn.comp_continuous
          (continuous_const.mul (continuous_subtype_val.comp AddCircle.continuous_toCircle))
          fun t ↦ ?_)
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le,
        Circle.norm_coe, mul_one]
      exact hr1
    exact (fourier (T := 1) (-(m : ℤ))).continuous.aestronglyMeasurable.smul
      (hcont_a.aestronglyMeasurable.mul hk_int.aestronglyMeasurable)
  have hbound : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ), ∀ᵐ t ∂μT,
      ‖fourier (T := 1) (-(m : ℤ)) t •
        (starRingEnd ℂ (Complex.evalHInftyDisc a ((r : ℂ) * toC t)) * k t)‖ ≤ ‖a‖ * ‖k t‖ :=
    Filter.Eventually.of_forall fun _ ↦ Filter.Eventually.of_forall fun t ↦ by
      rw [norm_smul, fourier_apply, Circle.norm_coe, one_mul, norm_mul, Complex.norm_conj]
      exact mul_le_mul_of_nonneg_right (Complex.norm_evalHInftyDisc_le a _) (norm_nonneg _)
  have hlim_int : ∀ᵐ t ∂μT, Tendsto (fun r : ℝ ↦ fourier (T := 1) (-(m : ℤ)) t •
      (starRingEnd ℂ (Complex.evalHInftyDisc a ((r : ℂ) * toC t)) * k t))
      (𝓝[<] (1 : ℝ))
      (𝓝 (fourier (T := 1) (-(m : ℤ)) t •
        (starRingEnd ℂ (Complex.radialBoundaryValue a t) * k t))) :=
    hlim_a.mono fun _ ht ↦ tendsto_const_nhds.smul ht
  have htend := tendsto_integral_filter_of_dominated_convergence
    (fun t ↦ ‖a‖ * ‖k t‖) hmeas hbound (hk_int.norm.const_mul ‖a‖) hlim_int
  have hev0 : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ),
      (∫ t : UnitAddCircle, fourier (T := 1) (-(m : ℤ)) t •
        (starRingEnd ℂ (Complex.evalHInftyDisc a ((r : ℂ) * toC t)) * k t) ∂μT) = 0 :=
    Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) fun _ ⟨hr0, hr1⟩ ↦ har_coeff hr0.le hr1
  change ∫ t : UnitAddCircle, fourier (T := 1) (-(m : ℤ)) t •
    (starRingEnd ℂ (Complex.radialBoundaryValue a t) * k t) ∂μT = 0
  exact tendsto_nhds_unique htend (tendsto_const_nhds.congr' (hev0.mono fun _ h ↦ h.symm))

private lemma ae_star_smul_sub_eq_zero_of_cond
    {a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hab : Complex.IsPythagoreanPair a b)
    (hφ : Complex.MemDiskHardySpace (smirnovQuot a b) 2) {f : HardySpace}
    (hcond : Summable fun m : ℕ ↦ ‖∑' n : ℕ,
      starRingEnd ℂ (Complex.diskTaylorCoeff (smirnovQuot a b) n) *
        hardyBasis.repr f (m + n)‖ ^ 2) :
    ((analyticToeplitz b)†) f = ((analyticToeplitz a)†) (hardySpaceOfSummable hcond) := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  obtain ⟨Φ, ⟨_, hΦ_coeff, _, _, hae_Φ⟩, _⟩ :=
    exists_hardySpace_smirnovQuot_of_memDiskHardySpace_two hab hφ
  let g : HardySpace := hardySpaceOfSummable hcond
  let k : UnitAddCircle → ℂ := fun t ↦ starRingEnd ℂ ((Φ : L2T) t) * (f : L2T) t - (g : L2T) t
  have hΦf_int : Integrable (fun t : UnitAddCircle ↦ starRingEnd ℂ ((Φ : L2T) t) * (f : L2T) t)
      μT := (fourierCoeff_conj_mul_hardySpace Φ f 0).2.2.1
  have hg_int : Integrable (g : L2T) μT := (Lp.memLp (g : L2T)).integrable one_le_two
  have hk_int : Integrable k μT := hΦf_int.sub hg_int
  have hk_coeff : ∀ m : ℤ, 0 ≤ m → _root_.fourierCoeff k m = 0 := by
    intro m hm
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    have hsub : _root_.fourierCoeff k n =
        _root_.fourierCoeff (fun t : UnitAddCircle ↦
          starRingEnd ℂ ((Φ : L2T) t) * (f : L2T) t) n -
        _root_.fourierCoeff (g : L2T) n := by
      simp only [_root_.fourierCoeff, k, smul_sub]
      exact integral_sub (hΦf_int.fourier_smul _) (hg_int.fourier_smul _)
    rw [hsub, (fourierCoeff_conj_mul_hardySpace Φ f n).2.2.2, ← hardyBasis_repr g n,
      hardyBasis_repr_hardySpaceOfSummable hcond n]
    have htsum : ∑' j : ℕ, starRingEnd ℂ (hardyCoeff Φ j) * hardyCoeff f ((n : ℤ) + j) =
        ∑' j : ℕ, starRingEnd ℂ (Complex.diskTaylorCoeff (smirnovQuot a b) j) *
          hardyBasis.repr f (n + j) := tsum_congr fun j ↦ by
      rw [hardyCoeff_natCast, hΦ_coeff j,
        show (n : ℤ) + (j : ℤ) = ((n + j : ℕ) : ℤ) by push_cast; rfl, hardyCoeff_natCast]
    rw [htsum, sub_self]
  refine hardyBasis.repr.injective ?_
  ext m
  rw [hardyBasis_repr_adjoint_analyticToeplitz_eq_fourierCoeff,
    hardyBasis_repr_adjoint_analyticToeplitz_eq_fourierCoeff]
  have hdiff_ae : (fun t : UnitAddCircle ↦
      starRingEnd ℂ (Complex.radialBoundaryValue b t) * (f : L2T) t -
        starRingEnd ℂ (Complex.radialBoundaryValue a t) * (g : L2T) t) =ᵐ[μT]
      fun t : UnitAddCircle ↦ starRingEnd ℂ (Complex.radialBoundaryValue a t) * k t := by
    filter_upwards [hae_Φ] with t ht
    dsimp only [k]; rw [← ht, map_mul]; ring
  have h_bd_int (ψ : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) (u : HardySpace) :
      Integrable (fun t : UnitAddCircle ↦
        starRingEnd ℂ (Complex.radialBoundaryValue ψ t) * (u : L2T) t) μT :=
    (MemLp.of_bound (p := 2) (continuous_star.comp_aestronglyMeasurable
      (haar_vol ▸ (Complex.integrable_radialBoundaryValue_hInfty ψ).aestronglyMeasurable))
      ‖ψ‖ (Filter.Eventually.of_forall fun t ↦ by
        rw [norm_star]; exact Complex.norm_radialBoundaryValue_le_norm ψ t)
      ).integrable_mul (Lp.memLp (u : L2T))
  have hsub : _root_.fourierCoeff (fun t : UnitAddCircle ↦
      starRingEnd ℂ (Complex.radialBoundaryValue b t) * (f : L2T) t) (m : ℤ) -
      _root_.fourierCoeff (fun t : UnitAddCircle ↦
        starRingEnd ℂ (Complex.radialBoundaryValue a t) * (g : L2T) t) (m : ℤ) = 0 := by
    rw [← fourierCoeff_conj_evalHInftyDisc_mul_eq_zero a hk_int hk_coeff m,
      ← fourierCoeff_congr_ae hdiff_ae]
    simp only [_root_.fourierCoeff, smul_sub]
    exact (integral_sub ((h_bd_int b f).fourier_smul _) ((h_bd_int a g).fourier_smul _)).symm
  exact sub_eq_zero.mp hsub

private lemma exists_outer_truncation_seq {a : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)}
    (ha_le1 : ‖a‖ ≤ 1) (ha_out : Complex.IsOuterElement a)
    (ha0_pos : 0 < (Complex.evalHInftyDisc a 0).re)
    (ha0_im : (Complex.evalHInftyDisc a 0).im = 0) :
    ∃ (a_seq u_seq : ℕ → Complex.HInftyBanachAlg (ball (0 : ℂ) 1)),
      (∀ j, IsUnit (a_seq j)) ∧ (∀ j, ‖u_seq j‖ ≤ 1) ∧ (∀ j, u_seq j * a_seq j = a) ∧
      ∃ ns : ℕ → ℕ, ∀ᵐ t ∂μT,
        Tendsto (fun i : ℕ ↦ Complex.radialBoundaryValue (u_seq (ns i)) t) atTop (𝓝 1) := by
  obtain ⟨_, _, ha_ae_nz, ha_log_int, _⟩ := Complex.isOuterElement_iff.mp ha_out
  let ε : ℕ → ℝ := fun j ↦ 1 / ((j : ℝ) + 1)
  have h_approx : ∀ j : ℕ, ∃ a_j : Complex.HInftyBanachAlg (ball (0 : ℂ) 1),
      IsUnit a_j ∧ Complex.IsOuterElement a_j ∧
      Complex.evalHInftyDisc a_j 0 = (Real.exp (∫ s : UnitAddCircle,
        Real.log (max ‖Complex.radialBoundaryValue a s‖ (ε j)) ∂μT) : ℂ) ∧
      (∀ᵐ t ∂μT, ‖Complex.radialBoundaryValue a_j t‖ =
        max ‖Complex.radialBoundaryValue a t‖ (ε j)) := fun j ↦ by
    obtain ⟨v, hv_unit, hv_out, _, hv_norm⟩ :=
      Complex.exists_isUnit_isOuterElement_ae_norm_eq_max a (by positivity : 0 < ε j)
    let v0 : ℂ := Complex.evalHInftyDisc v 0
    have hv0_pos : 0 < ‖v0‖ :=
      norm_pos_iff.mpr (hv_out.evalHInftyDisc_ne_zero (mem_ball_self zero_lt_one))
    let c : ℂ := starRingEnd ℂ v0 / (‖v0‖ : ℂ)
    have hc_norm : ‖c‖ = 1 := by
      dsimp only [c]
      rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg hv0_pos.le,
        div_self hv0_pos.ne']
    have ha_j_unit : IsUnit (c • v) := by
      rw [show c • v = algebraMap ℂ (Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) c * v by
        rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]]
      exact (RingHom.isUnit_map _ (isUnit_iff_ne_zero.mpr (norm_ne_zero_iff.mp
        (by rw [hc_norm]; exact one_ne_zero)))).mul hv_unit
    have ha_j_out : Complex.IsOuterElement (c • v) := hv_out.smul_circle hc_norm
    have ha_j_norm : ∀ᵐ t ∂μT, ‖Complex.radialBoundaryValue (c • v) t‖ =
        max ‖Complex.radialBoundaryValue a t‖ (ε j) := by
      filter_upwards [haar_vol ▸ (Complex.isOuterElement_iff.mp hv_out).2.1, haar_vol ▸ hv_norm]
        with t ⟨_, hLv⟩ hvt
      rw [(hLv.smul c).radialBoundaryValue_eq, norm_mul, hc_norm, one_mul,
        ← hLv.radialBoundaryValue_eq, hvt]
    have ha_j_0_val : Complex.evalHInftyDisc (c • v) 0 = (‖v0‖ : ℂ) := by
      rw [Complex.evalHInftyDisc_smul]
      change (starRingEnd ℂ v0 / (‖v0‖ : ℂ)) * v0 = (‖v0‖ : ℂ)
      rw [div_mul_eq_mul_div, Complex.conj_mul', sq,
        mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hv0_pos.ne')]
    have ha_j_0_exp : (‖v0‖ : ℂ) = (Real.exp (∫ s : UnitAddCircle,
        Real.log (max ‖Complex.radialBoundaryValue a s‖ (ε j)) ∂μT) : ℂ) := by
      have hexp := ha_j_out.norm_evalHInftyDisc_eq_exp (mem_ball_self zero_lt_one)
      rw [ha_j_0_val, Complex.norm_of_nonneg hv0_pos.le] at hexp
      congr 1; rw [hexp]; congr 1; rw [← haar_vol]
      refine integral_congr_ae ?_
      filter_upwards [haar_vol ▸ ha_j_norm] with s hs
      have hpk : poissonKernel 0 0 (AddCircle.toCircle s : ℂ) = 1 := by
        rw [poissonKernel_def, sub_zero, sub_zero, norm_zero, Circle.norm_coe]; norm_num
      rw [hpk, one_mul, hs]
    exact ⟨c • v, ha_j_unit, ha_j_out, ha_j_0_val.trans ha_j_0_exp, ha_j_norm⟩
  choose a_seq ha_unit ha_out_seq ha_zero ha_norm using h_approx
  have hu_ex : ∀ j : ℕ, ∃ u_j : Complex.HInftyBanachAlg (ball (0 : ℂ) 1),
      ‖u_j‖ ≤ 1 ∧ u_j * a_seq j = a := fun j ↦
    (ha_out_seq j).div_of_ae_norm_le zero_le_one <|
      (haar_vol ▸ ha_norm j).mono fun _ h ↦ by rw [one_mul, h]; exact le_max_left _ _
  choose u_seq hu_norm hu_mul using hu_ex
  have ha0_eq : Complex.evalHInftyDisc a 0 =
      (Real.exp (∫ s : UnitAddCircle, Real.log ‖Complex.radialBoundaryValue a s‖ ∂μT) : ℂ) := by
    have ha_real : Complex.evalHInftyDisc a 0 = ((Complex.evalHInftyDisc a 0).re : ℂ) :=
      Complex.ext rfl (by simp [ha0_im])
    have hexp := ha_out.norm_evalHInftyDisc_eq_exp (mem_ball_self zero_lt_one)
    rw [ha_real, Complex.norm_of_nonneg ha0_pos.le] at hexp
    have hint_eq : (∫ s : UnitAddCircle, poissonKernel 0 0 (AddCircle.toCircle s : ℂ) *
          Real.log ‖Complex.radialBoundaryValue a s‖) =
        ∫ s : UnitAddCircle, Real.log ‖Complex.radialBoundaryValue a s‖ ∂μT := by
      rw [← haar_vol]
      refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
      dsimp only
      have hnorm : ‖(AddCircle.toCircle s : ℂ)‖ = 1 := Circle.norm_coe _
      rw [poissonKernel_def, sub_zero, sub_zero, norm_zero]
      simp [hnorm]
    rw [ha_real, hexp, hint_eq]
  have hlog_tendsto : Tendsto (fun j : ℕ ↦
      ∫ s : UnitAddCircle, Real.log (max ‖Complex.radialBoundaryValue a s‖ (ε j)) ∂μT)
      atTop (𝓝 (∫ s : UnitAddCircle, Real.log ‖Complex.radialBoundaryValue a s‖ ∂μT)) := by
    have h_a_log_int : Integrable (fun s : UnitAddCircle ↦
        Real.log ‖Complex.radialBoundaryValue a s‖) μT := haar_vol ▸ ha_log_int
    refine tendsto_integral_of_dominated_convergence
      (fun s ↦ ‖Real.log ‖Complex.radialBoundaryValue a s‖‖)
      (fun j ↦ (Real.measurable_log.comp_aemeasurable
        (((haar_vol ▸ (Complex.integrable_radialBoundaryValue_hInfty a).aestronglyMeasurable
          ).norm.aemeasurable).max aemeasurable_const)).aestronglyMeasurable)
      h_a_log_int.norm (fun j ↦ ?_) ?_
    · filter_upwards [haar_vol ▸ ha_ae_nz] with s hs_nz
      have ha_pos : 0 < ‖Complex.radialBoundaryValue a s‖ := norm_pos_iff.mpr hs_nz
      have h_le1 : ‖Complex.radialBoundaryValue a s‖ ≤ 1 :=
        (Complex.norm_radialBoundaryValue_le_norm a s).trans ha_le1
      have hmax_le1 : max ‖Complex.radialBoundaryValue a s‖ (ε j) ≤ 1 :=
        max_le h_le1 (by dsimp only [ε]; rw [one_div]; exact inv_le_one_of_one_le₀ (by linarith))
      rw [Real.norm_eq_abs, abs_of_nonpos (Real.log_nonpos (ha_pos.trans_le (le_max_left _ _)).le
        hmax_le1), Real.norm_eq_abs, abs_of_nonpos (Real.log_nonpos ha_pos.le h_le1)]
      exact neg_le_neg (Real.log_le_log ha_pos (le_max_left _ _))
    · filter_upwards [haar_vol ▸ ha_ae_nz] with s hs_nz
      have ha_pos : 0 < ‖Complex.radialBoundaryValue a s‖ := norm_pos_iff.mpr hs_nz
      have hev : ∀ᶠ j in atTop,
          Real.log (max ‖Complex.radialBoundaryValue a s‖ (ε j)) =
            Real.log ‖Complex.radialBoundaryValue a s‖ :=
        (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds ha_pos)).mono
          fun j hj ↦ by dsimp only [ε]; rw [max_eq_left hj.le]
      exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  have hu0_tendsto : Tendsto (fun j : ℕ ↦ Complex.evalHInftyDisc (u_seq j) 0) atTop (𝓝 1) := by
    have h_eq : ∀ j : ℕ, Complex.evalHInftyDisc (u_seq j) 0 =
        ((Real.exp (∫ s : UnitAddCircle, Real.log ‖Complex.radialBoundaryValue a s‖ ∂μT) /
          Real.exp (∫ s : UnitAddCircle, Real.log (max ‖Complex.radialBoundaryValue a s‖ (ε j))
            ∂μT) : ℝ) : ℂ) := fun j ↦ by
      have hmul0 := congrArg (fun x ↦ Complex.evalHInftyDisc x 0) (hu_mul j)
      rw [Complex.evalHInftyDisc_mul_of_mem _ _ (mem_ball_self zero_lt_one), ha_zero j, ha0_eq]
        at hmul0
      rw [eq_div_of_mul_eq (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne') hmul0,
        ← Complex.ofReal_div]
    simp_rw [h_eq]
    let num : ℝ := Real.exp (∫ s : UnitAddCircle, Real.log ‖Complex.radialBoundaryValue a s‖ ∂μT)
    have hnum_ne : num ≠ 0 := (Real.exp_pos _).ne'
    have hexp_lim : Tendsto (fun j ↦ Real.exp (∫ s : UnitAddCircle,
        Real.log (max ‖Complex.radialBoundaryValue a s‖ (ε j)) ∂μT)) atTop (𝓝 num) :=
      Real.continuous_exp.continuousAt.tendsto.comp hlog_tendsto
    have hreal : Tendsto (fun j : ℕ ↦ num / Real.exp (∫ s : UnitAddCircle,
        Real.log (max ‖Complex.radialBoundaryValue a s‖ (ε j)) ∂μT)) atTop (𝓝 1) := by
      simpa only [← div_eq_mul_inv, div_self hnum_ne] using
        (hexp_lim.inv₀ hnum_ne).const_mul num
    simpa only [Function.comp_def, Complex.ofReal_one] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
  have hL2_tendsto : Tendsto (fun j : ℕ ↦
      ∫ t : UnitAddCircle, ‖Complex.radialBoundaryValue (u_seq j) t - 1‖ ^ 2 ∂μT) atTop (𝓝 0) := by
    have hre : Tendsto (fun j : ℕ ↦ (Complex.evalHInftyDisc (u_seq j) 0).re) atTop (𝓝 1) := by
      simpa only [Function.comp_def, Complex.one_re] using
        Complex.continuous_re.continuousAt.tendsto.comp hu0_tendsto
    have htop_lim : Tendsto (fun j : ℕ ↦ 2 - 2 * (Complex.evalHInftyDisc (u_seq j) 0).re)
        atTop (𝓝 0) := by
      simpa only [mul_one, sub_self] using
        (tendsto_const_nhds (x := (2 : ℝ))).sub ((tendsto_const_nhds (x := (2 : ℝ))).mul hre)
    refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun j ↦ ?_) htop_lim
    have hint_u : Integrable (Complex.radialBoundaryValue (u_seq j)) μT :=
      haar_vol ▸ Complex.integrable_radialBoundaryValue_hInfty (u_seq j)
    have hint_re : Integrable (fun t : UnitAddCircle ↦
        (Complex.radialBoundaryValue (u_seq j) t).re) μT := Complex.reCLM.integrable_comp hint_u
    have hint_u_sq : Integrable (fun t : UnitAddCircle ↦
        ‖Complex.radialBoundaryValue (u_seq j) t‖ ^ 2) μT :=
      Integrable.of_bound (hint_u.norm.aestronglyMeasurable.pow 2) 1
        (Filter.Eventually.of_forall fun t ↦ by
          have hle : ‖Complex.radialBoundaryValue (u_seq j) t‖ ≤ 1 :=
            (Complex.norm_radialBoundaryValue_le_norm (u_seq j) t).trans (hu_norm j)
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          nlinarith [norm_nonneg (Complex.radialBoundaryValue (u_seq j) t)])
    have h_int_re : ∫ t : UnitAddCircle, (Complex.radialBoundaryValue (u_seq j) t).re ∂μT =
        (Complex.evalHInftyDisc (u_seq j) 0).re := by
      simpa only [Complex.reCLM_apply] using (Complex.reCLM.integral_comp_comm hint_u).trans
        (congrArg Complex.re (integral_radialBoundaryValue_eq_eval_zero (u_seq j)))
    have h_exp : (fun t : UnitAddCircle ↦ ‖Complex.radialBoundaryValue (u_seq j) t - 1‖ ^ 2) =
        fun t ↦ (‖Complex.radialBoundaryValue (u_seq j) t‖ ^ 2 + 1) -
          2 * (Complex.radialBoundaryValue (u_seq j) t).re := by
      ext t
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
        Complex.normSq_one, map_one, mul_one]
    have hint_lhs : Integrable (fun t : UnitAddCircle ↦
        ‖Complex.radialBoundaryValue (u_seq j) t‖ ^ 2 + 1) μT :=
      hint_u_sq.add (integrable_const (1 : ℝ))
    have hint_rhs : Integrable (fun t : UnitAddCircle ↦
        2 * (Complex.radialBoundaryValue (u_seq j) t).re) μT := hint_re.const_mul 2
    have h_int_sub :
        (∫ t : UnitAddCircle, (‖Complex.radialBoundaryValue (u_seq j) t‖ ^ 2 + 1) -
            2 * (Complex.radialBoundaryValue (u_seq j) t).re ∂μT) =
          (∫ t : UnitAddCircle, ‖Complex.radialBoundaryValue (u_seq j) t‖ ^ 2 + 1 ∂μT) -
            ∫ t : UnitAddCircle, 2 * (Complex.radialBoundaryValue (u_seq j) t).re ∂μT :=
      integral_sub hint_lhs hint_rhs
    have h_int_add :
        (∫ t : UnitAddCircle, ‖Complex.radialBoundaryValue (u_seq j) t‖ ^ 2 + 1 ∂μT) =
          (∫ t : UnitAddCircle, ‖Complex.radialBoundaryValue (u_seq j) t‖ ^ 2 ∂μT) +
            ∫ _ : UnitAddCircle, (1 : ℝ) ∂μT :=
      integral_add hint_u_sq (integrable_const (1 : ℝ))
    rw [h_exp, h_int_sub, h_int_add, integral_const_mul, h_int_re]
    have h_sq_le1 :
        ∫ t : UnitAddCircle, ‖Complex.radialBoundaryValue (u_seq j) t‖ ^ 2 ∂μT ≤ 1 := by
      calc ∫ t : UnitAddCircle, ‖Complex.radialBoundaryValue (u_seq j) t‖ ^ 2 ∂μT
          ≤ ∫ _ : UnitAddCircle, (1 : ℝ) ∂μT :=
              integral_mono hint_u_sq (integrable_const 1) fun t ↦ by
                have hle := (Complex.norm_radialBoundaryValue_le_norm (u_seq j) t).trans (hu_norm j)
                nlinarith [norm_nonneg (Complex.radialBoundaryValue (u_seq j) t)]
        _ = 1 := by simp [μT]
    have h_one_int : ∫ _ : UnitAddCircle, (1 : ℝ) ∂μT = 1 := by simp [μT]
    linarith
  have heLp : Tendsto (fun j : ℕ ↦
      eLpNorm (Complex.radialBoundaryValue (u_seq j) - fun _ ↦ (1 : ℂ)) 2 μT) atTop (𝓝 0) := by
    have hnorm_eq : ∀ j : ℕ, eLpNorm (Complex.radialBoundaryValue (u_seq j) - fun _ ↦ (1 : ℂ))
        2 μT = ENNReal.ofReal (Real.sqrt (∫ t : UnitAddCircle,
          ‖Complex.radialBoundaryValue (u_seq j) t - 1‖ ^ 2 ∂μT)) := fun j ↦ by
      have hint_u := haar_vol ▸ Complex.integrable_radialBoundaryValue_hInfty (u_seq j)
      have hmem :
          MemLp (fun t : UnitAddCircle ↦ Complex.radialBoundaryValue (u_seq j) t - 1) 2 μT :=
        MemLp.of_bound ((hint_u.sub (integrable_const 1)).aestronglyMeasurable) 2
          (Filter.Eventually.of_forall fun t ↦ (norm_sub_le _ _).trans (by
            linarith [(Complex.norm_radialBoundaryValue_le_norm (u_seq j) t).trans (hu_norm j),
              show ‖(1 : ℂ)‖ = 1 by simp]))
      have hsq : ‖hmem.toLp (fun t : UnitAddCircle ↦
          Complex.radialBoundaryValue (u_seq j) t - 1)‖ ^ 2 =
          ∫ t : UnitAddCircle, ‖Complex.radialBoundaryValue (u_seq j) t - 1‖ ^ 2 ∂μT := by
        rw [← Lp.integral_norm_sq_eq_norm_sq]
        exact integral_congr_ae (hmem.coeFn_toLp.mono fun _ ht ↦ by dsimp only; rw [ht])
      change eLpNorm (fun t : UnitAddCircle ↦ Complex.radialBoundaryValue (u_seq j) t - 1) 2 μT = _
      rw [← ENNReal.ofReal_toReal hmem.eLpNorm_ne_top, ← Lp.norm_toLp _ hmem,
        ← Real.sqrt_sq (norm_nonneg _), hsq]
    have hsqrt : Tendsto (fun j : ℕ ↦ Real.sqrt (∫ t : UnitAddCircle,
        ‖Complex.radialBoundaryValue (u_seq j) t - 1‖ ^ 2 ∂μT)) atTop (𝓝 0) := by
      simpa only [Real.sqrt_zero] using hL2_tendsto.sqrt
    simpa only [hnorm_eq, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hsqrt
  obtain ⟨ns, -, hns_ae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero heLp).exists_seq_tendsto_ae
  exact ⟨a_seq, u_seq, ha_unit, hu_norm, hu_mul, ns, hns_ae⟩

private lemma cond_of_mem_range_toHardy
    {a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hab : Complex.IsPythagoreanPair a b)
    (hφ : Complex.MemDiskHardySpace (smirnovQuot a b) 2) {f : HardySpace}
    (hf_mem : f ∈ (DeBrangesRovnyakSpace.toHardy b).range) :
    Summable fun m : ℕ ↦ ‖∑' n : ℕ,
      starRingEnd ℂ (Complex.diskTaylorCoeff (smirnovQuot a b) n) *
        hardyBasis.repr f (m + n)‖ ^ 2 := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  obtain ⟨ha_le1, _, ha_out, ha0_pos, ha0_im, _⟩ := Complex.isPythagoreanPair_iff.mp hab
  obtain ⟨g, hg_adj⟩ := (sarason_tb_ta_iff hab f).mp hf_mem
  obtain ⟨Φ, ⟨_, hΦ_coeff, _, _, hae_Φ⟩, _⟩ :=
    exists_hardySpace_smirnovQuot_of_memDiskHardySpace_two hab hφ
  let q_bd : UnitAddCircle → ℂ := fun t ↦
    starRingEnd ℂ (starRingEnd ℂ ((Φ : L2T) t) * (f : L2T) t - (g : L2T) t)
  have hΦf_int : Integrable (fun t : UnitAddCircle ↦ starRingEnd ℂ ((Φ : L2T) t) * (f : L2T) t)
      μT := (fourierCoeff_conj_mul_hardySpace Φ f 0).2.2.1
  have hg_int : Integrable (g : L2T) μT := (Lp.memLp (g : L2T)).integrable one_le_two
  have hq_int : Integrable q_bd μT :=
    (Complex.conjCLE.toContinuousLinearMap.integrable_comp (hΦf_int.sub hg_int)).congr
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  let h_l2 : L2T := star ((star (Complex.hInftyBoundaryEquiv b : LinfT) • (f : L2T)) -
    (star (Complex.hInftyBoundaryEquiv a : LinfT) • (g : L2T)))
  have hw_coeff : ∀ m : ℕ,
      _root_.fourierCoeff (star (Complex.hInftyBoundaryEquiv b : LinfT) • (f : L2T) -
        star (Complex.hInftyBoundaryEquiv a : LinfT) • (g : L2T)) (m : ℤ) = 0 := fun m ↦ by
    have h1 : _root_.fourierCoeff (star (Complex.hInftyBoundaryEquiv b : LinfT) • (f : L2T))
        (m : ℤ) = hardyBasis.repr (((analyticToeplitz b)†) f) m := by
      rw [analyticToeplitz_def, TauCeti.adjoint_toeplitz, TauCeti.hardyBasis_repr_toeplitz_apply]
    have h2 : _root_.fourierCoeff (star (Complex.hInftyBoundaryEquiv a : LinfT) • (g : L2T))
        (m : ℤ) = hardyBasis.repr (((analyticToeplitz a)†) g) m := by
      rw [analyticToeplitz_def, TauCeti.adjoint_toeplitz, TauCeti.hardyBasis_repr_toeplitz_apply]
    have hsub : _root_.fourierCoeff (star (Complex.hInftyBoundaryEquiv b : LinfT) • (f : L2T) -
        star (Complex.hInftyBoundaryEquiv a : LinfT) • (g : L2T)) (m : ℤ) =
        _root_.fourierCoeff (star (Complex.hInftyBoundaryEquiv b : LinfT) • (f : L2T)) (m : ℤ) -
        _root_.fourierCoeff
          (star (Complex.hInftyBoundaryEquiv a : LinfT) • (g : L2T)) (m : ℤ) := by
      rw [fourierCoeff_congr_ae (Lp.coeFn_sub _ _)]
      simp only [_root_.fourierCoeff, Pi.sub_apply, smul_sub]
      exact integral_sub (((Lp.memLp _).integrable one_le_two).fourier_smul _)
        (((Lp.memLp _).integrable one_le_two).fourier_smul _)
    rw [hsub, h1, h2, hg_adj, sub_self]
  have hh_coeff : ∀ k : ℤ, k ≤ 0 → _root_.fourierCoeff h_l2 k = 0 := fun k hk ↦ by
    dsimp only [h_l2]
    rw [Lp.fourierCoeff_star]
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -k by omega)
    rw [hm, hw_coeff m, star_zero]
  let h : HardySpace := ⟨h_l2, (mem_hardySubmodule_iff h_l2).mpr fun n hn ↦ hh_coeff n hn.le⟩
  have hh_ae : (h : L2T) =ᵐ[μT] fun t ↦ Complex.radialBoundaryValue a t * q_bd t := by
    have h_bd_ae (ψ : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) (u : HardySpace) :
        (star (Complex.hInftyBoundaryEquiv ψ : LinfT) • (u : L2T) : L2T) =ᵐ[μT]
          fun t ↦ starRingEnd ℂ (Complex.radialBoundaryValue ψ t) * (u : L2T) t := by
      filter_upwards [Lp.coeFn_lpSMul (r := 2) (star (Complex.hInftyBoundaryEquiv ψ : LinfT))
        (u : L2T), Lp.coeFn_star (Complex.hInftyBoundaryEquiv ψ : LinfT),
        Complex.ae_hInftyBoundaryEquiv ψ] with t hs hst hbd
      rw [hs, Pi.smul_apply', hst, Pi.star_apply, RCLike.star_def, hbd, smul_eq_mul]
    filter_upwards [Lp.coeFn_star ((star (Complex.hInftyBoundaryEquiv b : LinfT) • (f : L2T)) -
        (star (Complex.hInftyBoundaryEquiv a : LinfT) • (g : L2T))),
      Lp.coeFn_sub (star (Complex.hInftyBoundaryEquiv b : LinfT) • (f : L2T))
        (star (Complex.hInftyBoundaryEquiv a : LinfT) • (g : L2T)),
      h_bd_ae b f, h_bd_ae a g, hae_Φ] with t hst hsub hbt hat hΦt
    change h_l2 t = _
    rw [hst, Pi.star_apply, RCLike.star_def, hsub, Pi.sub_apply, hbt, hat, ← hΦt]
    dsimp only [q_bd]
    simp only [map_sub, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]; ring
  obtain ⟨a_seq, u_seq, ha_unit, hu_norm, hu_mul, ns, hns_ae⟩ :=
    exists_outer_truncation_seq ha_le1 ha_out ha0_pos ha0_im
  have hq_coeff : ∀ k : ℤ, k ≤ 0 → _root_.fourierCoeff q_bd k = 0 := fun k hk ↦ by
    have ha_seq_coeff : ∀ j : ℕ, _root_.fourierCoeff (fun t : UnitAddCircle ↦
        Complex.radialBoundaryValue (u_seq j) t * q_bd t) k = 0 := fun j ↦ by
      let u_inv : (Complex.HInftyBanachAlg (ball (0 : ℂ) 1))ˣ := (ha_unit j).unit
      let a_inv : Complex.HInftyBanachAlg (ball (0 : ℂ) 1) := ((u_inv⁻¹ : _ˣ) : _)
      have h_u_eq : u_seq j = a_inv * a := by
        calc u_seq j = u_seq j * 1 := (mul_one _).symm
          _ = u_seq j * (a_seq j * a_inv) := by
              rw [mul_comm (a_seq j) a_inv]
              exact congrArg (u_seq j * ·) (Units.inv_mul u_inv).symm
          _ = (u_seq j * a_seq j) * a_inv := (mul_assoc _ _ _).symm
          _ = a_inv * a := by rw [hu_mul j, mul_comm]
      have hmul_ae : (fun t : UnitAddCircle ↦
          Complex.radialBoundaryValue (u_seq j) t * q_bd t) =ᵐ[μT]
          fun t : UnitAddCircle ↦ ((analyticToeplitz a_inv h : HardySpace) : L2T) t := by
        filter_upwards [ae_analyticToeplitz_eq_radialBoundaryValue_mul a_inv h, hh_ae,
          ae_radialBoundaryValue_mul a_inv a] with t ht_T ht_h ht_mul
        rw [ht_T, ht_h, h_u_eq, ht_mul, mul_assoc]
      rw [fourierCoeff_congr_ae hmul_ae]
      rcases lt_or_eq_of_le hk with hk_lt | rfl
      · exact HardySpace.fourierCoeff_eq_zero (analyticToeplitz a_inv h) hk_lt
      · have h0 : (analyticToeplitz a_inv h).diskFunction 0 = 0 := by
          rw [diskFunction_analyticToeplitz a_inv h (by norm_num),
            HardySpace.diskFunction_apply_zero,
            show fourierCoeff (h : L2T) 0 = 0 from hh_coeff 0 le_rfl, mul_zero]
        simpa only [HardySpace.diskFunction_apply_zero] using h0
    have htend := tendsto_integral_of_dominated_convergence (fun t ↦ ‖q_bd t‖)
      (fun i ↦ (fourier (T := 1) (-k)).continuous.aestronglyMeasurable.smul
        ((haar_vol ▸ (Complex.integrable_radialBoundaryValue_hInfty
          (u_seq (ns i))).aestronglyMeasurable).mul hq_int.aestronglyMeasurable))
      hq_int.norm (fun i ↦ Filter.Eventually.of_forall fun t ↦ by
        change ‖fourier (T := 1) (-k) t •
            (Complex.radialBoundaryValue (u_seq (ns i)) t * q_bd t)‖ ≤ ‖q_bd t‖
        rw [norm_smul, fourier_apply, Circle.norm_coe, one_mul, norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _)
          ((Complex.norm_radialBoundaryValue_le_norm (u_seq (ns i)) t).trans (hu_norm (ns i))))
      (hns_ae.mono fun t ht ↦ by
        change Tendsto (fun i : ℕ ↦ fourier (T := 1) (-k) t •
          (Complex.radialBoundaryValue (u_seq (ns i)) t * q_bd t)) atTop
          (𝓝 (fourier (T := 1) (-k) t • q_bd t))
        simpa only [one_mul] using tendsto_const_nhds.smul (ht.mul tendsto_const_nhds))
    have htend' : Tendsto (fun _ : ℕ ↦ (0 : ℂ)) atTop
        (𝓝 (∫ t : UnitAddCircle, fourier (T := 1) (-k) t • q_bd t ∂μT)) :=
      htend.congr fun i ↦ ha_seq_coeff (ns i)
    change ∫ t : UnitAddCircle, fourier (T := 1) (-k) t • q_bd t ∂μT = 0
    exact tendsto_nhds_unique htend' tendsto_const_nhds
  have hg_coeff : ∀ m : ℕ, hardyBasis.repr g m =
      ∑' n : ℕ, starRingEnd ℂ (Complex.diskTaylorCoeff (smirnovQuot a b) n) *
        hardyBasis.repr f (m + n) := fun m ↦ by
    have hconj0 : _root_.fourierCoeff (fun t : UnitAddCircle ↦
        starRingEnd ℂ ((Φ : L2T) t) * (f : L2T) t - (g : L2T) t) (m : ℤ) = 0 := by
      have hconj_eq : _root_.fourierCoeff (fun t : UnitAddCircle ↦
          starRingEnd ℂ ((Φ : L2T) t) * (f : L2T) t - (g : L2T) t) (m : ℤ) =
          starRingEnd ℂ (_root_.fourierCoeff q_bd (-(m : ℤ))) := by
        rw [_root_.fourierCoeff, _root_.fourierCoeff, ← integral_conj]
        refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
        dsimp only [q_bd]
        rw [smul_eq_mul, smul_eq_mul, map_mul, map_sub, map_mul, RingHomCompTriple.comp_apply,
          RingHom.id_apply, neg_neg]
        have hf_conj : starRingEnd ℂ (fourier (T := 1) (m : ℤ) t) =
            fourier (T := 1) (-(m : ℤ)) t :=
          (fourier_neg (T := 1) (n := (m : ℤ)) (x := t)).symm
        rw [hf_conj]
        simp only [map_sub, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
      rw [hconj_eq, hq_coeff (-(m : ℤ)) (by omega), map_zero]
    have hsub : _root_.fourierCoeff (fun t : UnitAddCircle ↦
        starRingEnd ℂ ((Φ : L2T) t) * (f : L2T) t) (m : ℤ) -
        _root_.fourierCoeff (g : L2T) (m : ℤ) = 0 := by
      rw [← hconj0]; simp only [_root_.fourierCoeff, smul_sub]
      exact (integral_sub (hΦf_int.fourier_smul _) (hg_int.fourier_smul _)).symm
    rw [TauCeti.hardyBasis_repr g m, (sub_eq_zero.mp hsub).symm,
      (fourierCoeff_conj_mul_hardySpace Φ f (m : ℤ)).2.2.2]
    exact tsum_congr fun n ↦ by
      rw [hardyCoeff_natCast, hΦ_coeff n,
        show (m : ℤ) + (n : ℤ) = ((m + n : ℕ) : ℤ) by push_cast; rfl, hardyCoeff_natCast]
  exact (summable_norm_sq_hardyBasis_repr g).congr fun m ↦ by rw [hg_coeff m]

/-- **Theorem `\label{T:H2}` part (ii)** (`arXiv:2605.30114v3`):
if $(a, b)$ is a Pythagorean pair with $\phi = b / a \in H^2(\mathbb{D})$ and $f \in H^2$, then
$f \in \mathcal{H}(b)$ if and only if
$\sum_{m \ge 0} \bigl|\sum_{n \ge 0} \overline{\hat{\phi}(n)} \hat{f}(m + n)\bigr|^2 < \infty$,
in which case
$\|f\|_{\mathcal{H}(b)}^2 = \sum_{m \ge 0} |\hat{f}(m)|^2 +
\sum_{m \ge 0} \bigl|\sum_{n \ge 0} \overline{\hat{\phi}(n)} \hat{f}(m + n)\bigr|^2$. -/
theorem h2_case_mem_iff_and_norm_sq {a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hab : Complex.IsPythagoreanPair a b)
    (hφ : Complex.MemDiskHardySpace (smirnovQuot a b) 2) (f : HardySpace) :
    (f ∈ (DeBrangesRovnyakSpace.toHardy b).range ↔
      Summable fun m : ℕ ↦ ‖∑' n : ℕ,
        starRingEnd ℂ (Complex.diskTaylorCoeff (smirnovQuot a b) n) *
          hardyBasis.repr f (m + n)‖ ^ 2) ∧
    (∀ F : DeBrangesRovnyakSpace b, DeBrangesRovnyakSpace.toHardy b F = f →
      ‖F‖ ^ 2 = (∑' m : ℕ, ‖hardyBasis.repr f m‖ ^ 2) +
        ∑' m : ℕ, ‖∑' n : ℕ,
          starRingEnd ℂ (Complex.diskTaylorCoeff (smirnovQuot a b) n) *
            hardyBasis.repr f (m + n)‖ ^ 2) := by
  have hiff : f ∈ (DeBrangesRovnyakSpace.toHardy b).range ↔
      Summable fun m : ℕ ↦ ‖∑' n : ℕ,
        starRingEnd ℂ (Complex.diskTaylorCoeff (smirnovQuot a b) n) *
          hardyBasis.repr f (m + n)‖ ^ 2 :=
    ⟨cond_of_mem_range_toHardy hab hφ, fun hcond ↦
      (sarason_tb_ta_iff hab f).mpr
        ⟨hardySpaceOfSummable hcond, ae_star_smul_sub_eq_zero_of_cond hab hφ hcond⟩⟩
  refine ⟨hiff, fun F hF ↦ ?_⟩
  have hcond := hiff.mp ⟨F, hF⟩
  obtain ⟨_, F', ⟨hF'_hardy, hF'_norm⟩, _⟩ :=
    sarason_tb_ta_unique_norm_sq hab (ae_star_smul_sub_eq_zero_of_cond hab hφ hcond)
  rw [DeBrangesRovnyakSpace.injective_toHardy b (hF.trans hF'_hardy.symm), hF'_norm,
    norm_sq_eq_tsum_hardyBasis_repr f, norm_sq_hardySpaceOfSummable hcond]

end Papers.arxiv_2605_30114

end

