module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksii Kachaiev, Luc Brogat-Motte, Silvia
   Villa, Lorenzo Rosasco, "Markov Chain Convergence in Kernel-Induced Geometry",
   arXiv:2610.13916 (v1), https://arxiv.org/abs/2610.13916. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13916.SobolevKernel
public import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Eigenvector
import TauCeti.Analysis.Normed.Lp.Diagonal.Positive
import TauCeti.Analysis.Normed.Lp.Diagonal.Spectrum
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Diagonal
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Isometry
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt

/-!
# Periodic Sobolev Covariance Spectrum, Squared-Kernel Contraction, and RKHS Source Vectors

This module formalizes the spectral theory of the population covariance operator on
`PeriodicSobolevRKHS`, the squared covariance kernel partial-fraction expansion and Hilbert-scale
contraction factor, positive operator powers with the KRR source-bias resolvent bound, and the
well-specified RKHS target and source vectors for the noisy doubling map from Appendix B.4
(`expanding_map.tex`) of Kachaiev, Brogat-Motte, Villa, and Rosasco (`arXiv:2610.13916v1`).

## Main declarations

- `periodicSobolevCovOp`, `periodicSobolevCovOp_rkhsSobolevBasis`,
  `singularValue_periodicSobolevCovOp`,
  `singularValue_periodicSobolevCovOp_le`,
  `effectiveDim_periodicSobolevCovOp`,
  `effectiveDim_periodicSobolevCovOp_bounds`: population covariance operator $\Sigma$,
  diagonal action on `rkhsSobolevBasis`, exact eigenvalues
  $\lambda_j(\Sigma) = (1 + \lfloor j / 2 \rfloor^2)^{-1} \le 5 j^{-2}$, and two-sided
  $\Theta(\lambda^{-1/2})$ effective dimension bounds.
- `covKernelWeight`, `periodicSobolevKernel_sq`,
  `covKernelWeight_eq_of_ne_zero`, `summable_covKernelWeight_rpow_iff`,
  `iSup_covKernelScaleRatio`, `covKernelScaleRatio_le_inv_sqrt_ten`:
  squared-kernel Fourier weights $c_m = 2\kappa^2 / (m^2 + 4)$ ($m \ne 0$), Hilbert-scale
  threshold $\alpha > 1/2$, and exact contraction factor $\frac{1}{4}(8 / 5)^{\alpha / 2}$.
- `posOpPow`, `mul_norm_resolvent_inv_sqrt_posOpPow_le`,
  `doublingTargetRKHS`, `doublingSourceRKHS`,
  `doublingTargetRKHS_eq_doublingRegression`,
  `norm_doublingTargetRKHS_sq`, `norm_doublingSourceRKHS_sq`,
  `posOpPow_periodicSobolevCovOp_doublingSourceRKHS`: positive operator powers, KRR
  source-bias resolvent bound, RKHS target $w_\star$ realizing `doublingRegression`, and source
  vectors $g_\star(r)$ satisfying $\Sigma^{r - 1/2} g_\star(r) = w_\star$.

## Source correspondence

- `expanding_map.tex`:
  - `\label{eq:nd-capacity}` (`expanding_map.tex:137-183`): `periodicSobolevCovOp`,
    `inner_periodicSobolevCovOp`,
    `periodicSobolevCovOp_rkhsSobolevBasis`,
    `singularValue_periodicSobolevCovOp`,
    `singularValue_periodicSobolevCovOp_le`,
    `effectiveDim_periodicSobolevCovOp`,
    `effectiveDim_periodicSobolevCovOp_bounds`.
  - `\label{eq:nd-covariance-kernel}`, `\label{eq:nd-tensor-coefficients}`,
    `\label{eq:nd-scale-bound}`, `\label{eq:nd-scale-contraction}`
    (`expanding_map.tex:184-233, 310-343`): `covKernelWeight`,
    `periodicSobolevKernel_sq`, `covKernelWeight_zero`,
    `tsum_covKernelWeight`, `covKernelWeight_eq_of_ne_zero`,
    `summable_covKernelWeight_rpow_iff`, `tsum_covKernelWeight_rpow`,
    `tsum_covKernelWeight_ne_zero`, `iSup_covKernelScaleRatio`,
    `covKernelScaleRatio_le_inv_sqrt_ten`.
  - `\label{eq:nd-regression}`, `\label{eq:nd-target-parameter}`, `\label{eq:nd-source-constant}`
    (`expanding_map.tex:358-430`): `posOpPow`,
    `mul_norm_resolvent_inv_sqrt_posOpPow_le`, `doublingTargetRKHS`,
    `doublingSourceRKHS`, `doublingTargetRKHS_apply`,
    `doublingTargetRKHS_eq_doublingRegression`,
    `inner_doublingTargetRKHS_periodicSobolevFeature`,
    `norm_doublingTargetRKHS_sq`, `norm_doublingSourceRKHS_sq`,
    `posOpPow_periodicSobolevCovOp_doublingSourceRKHS`.

-/

@[expose] public section

noncomputable section

open ContinuousLinearMap Filter InnerProductSpace Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2610_13916

open MeasureTheory

/-! ### 1. Population covariance operator, eigenvalues, and effective dimension -/

/-- Population covariance operator $\Sigma = \int \phi(x) \otimes \phi(x)\,dx$ on
`PeriodicSobolevRKHS` with respect to `volume` on `Set.Ico (0 : ℝ) 1`. -/
def periodicSobolevCovOp : PeriodicSobolevRKHS →L[ℝ] PeriodicSobolevRKHS :=
  RKHS.covOp PeriodicSobolevRKHS (volume : Measure (Set.Ico (0 : ℝ) 1))

/-- Definitional unfolding of `periodicSobolevCovOp`. -/
theorem periodicSobolevCovOp_def :
    periodicSobolevCovOp =
      RKHS.covOp PeriodicSobolevRKHS (volume : Measure (Set.Ico (0 : ℝ) 1)) :=
  rfl

private lemma integrable_periodicSobolevRankOne :
    Integrable
      (fun x : Set.Ico (0 : ℝ) 1 ↦
        (RKHS.kerFun PeriodicSobolevRKHS x).comp (RKHS.eval PeriodicSobolevRKHS x))
      (volume : Measure (Set.Ico (0 : ℝ) 1)) := by
  let F : Set.Ico (0 : ℝ) 1 → PeriodicSobolevRKHS →L[ℝ] PeriodicSobolevRKHS := fun x ↦
    (innerSL ℝ (periodicSobolevFeature x)).smulRight (periodicSobolevFeature x)
  have heq :
      (fun x : Set.Ico (0 : ℝ) 1 ↦
        (RKHS.kerFun PeriodicSobolevRKHS x).comp (RKHS.eval PeriodicSobolevRKHS x)) = F := by
    ext1 x
    refine ContinuousLinearMap.ext fun f ↦ ?_
    dsimp only [F, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply]
    have hfx : (f x : ℝ) = f x • (1 : ℝ) := (mul_one _).symm
    rw [RKHS.eval_apply, hfx, map_smul, inner_periodicSobolevFeature_left,
      periodicSobolevFeature_def]
  rw [heq]
  have hnorm_sub (x y : Set.Ico (0 : ℝ) 1) :
      ‖F x - F y‖ ≤ 2 * sobolevFeatureBound * ‖periodicSobolevFeature x - periodicSobolevFeature y‖
      := by
    have hsplit : F x - F y =
        (innerSL ℝ (periodicSobolevFeature x - periodicSobolevFeature y)).smulRight
          (periodicSobolevFeature x) +
        (innerSL ℝ (periodicSobolevFeature y)).smulRight
          (periodicSobolevFeature x - periodicSobolevFeature y) := by
      refine ContinuousLinearMap.ext fun f ↦ ?_
      simp [F, sub_smul, smul_sub]
    rw [hsplit]
    refine (norm_add_le
      ((innerSL ℝ (periodicSobolevFeature x - periodicSobolevFeature y)).smulRight
        (periodicSobolevFeature x))
      ((innerSL ℝ (periodicSobolevFeature y)).smulRight
        (periodicSobolevFeature x - periodicSobolevFeature y))).trans ?_
    rw [norm_smulRight_apply, norm_smulRight_apply, innerSL_apply_norm, innerSL_apply_norm,
      norm_periodicSobolevFeature, norm_periodicSobolevFeature]
    linarith
  have hcont : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro x
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hC : 0 < 2 * sobolevFeatureBound := mul_pos two_pos sobolevFeatureBound_pos
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp
      continuous_periodicSobolevFeature.continuousAt (ε / (2 * sobolevFeatureBound)) (div_pos hε hC)
    refine ⟨δ, hδ, fun {y} hy ↦ ?_⟩
    rw [dist_eq_norm]
    refine (hnorm_sub y x).trans_lt ?_
    rw [← dist_eq_norm]
    exact (lt_div_iff₀' hC).mp (hball hy)
  refine Integrable.of_bound hcont.aestronglyMeasurable (sobolevFeatureBound ^ 2)
    (Eventually.of_forall fun x ↦ ?_)
  dsimp only [F]; rw [norm_smulRight_apply, innerSL_apply_norm, norm_periodicSobolevFeature, sq]

/-- Positivity of `periodicSobolevCovOp`. -/
theorem isPositive_periodicSobolevCovOp : periodicSobolevCovOp.IsPositive :=
  RKHS.isPositive_covOp PeriodicSobolevRKHS integrable_periodicSobolevRankOne

/-- Self-adjointness of `periodicSobolevCovOp`. -/
theorem isSelfAdjoint_periodicSobolevCovOp : IsSelfAdjoint periodicSobolevCovOp :=
  RKHS.isSelfAdjoint_covOp PeriodicSobolevRKHS integrable_periodicSobolevRankOne

/-- Quadratic-form identity
$\langle \Sigma h, h' \rangle_{\mathcal{H}} = \int_0^1 h(x) h'(x)\,dx$. -/
theorem inner_periodicSobolevCovOp (h h' : PeriodicSobolevRKHS) :
    ⟪periodicSobolevCovOp h, h'⟫_ℝ = ∫ x : Set.Ico (0 : ℝ) 1, h x * h' x ∂volume := by
  rw [periodicSobolevCovOp_def,
    RKHS.inner_covOp_eq_integral PeriodicSobolevRKHS integrable_periodicSobolevRankOne h h']
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp [RCLike.inner_apply, mul_comm]

/-- Diagonal action $\Sigma h_m = a_m h_m$ of `periodicSobolevCovOp` on `rkhsSobolevBasis`. -/
@[simp, grind =]
theorem periodicSobolevCovOp_rkhsSobolevBasis (m : ℤ) :
    periodicSobolevCovOp (rkhsSobolevBasis m) = sobolevModeWeight m • rkhsSobolevBasis m := by
  apply rkhsSobolevBasis.repr.injective
  ext n
  rw [rkhsSobolevBasis.repr_apply_apply, rkhsSobolevBasis.repr_apply_apply, real_inner_comm,
    inner_periodicSobolevCovOp, real_inner_smul_right,
    orthonormal_iff_ite.mp rkhsSobolevBasis.orthonormal]
  have hfun : (fun x : Set.Ico (0 : ℝ) 1 ↦ rkhsSobolevBasis m x * rkhsSobolevBasis n x) =
      fun x : Set.Ico (0 : ℝ) 1 ↦
        (Real.sqrt (sobolevModeWeight m) * Real.sqrt (sobolevModeWeight n)) *
          (realTrigFun m (x : ℝ) * realTrigFun n (x : ℝ)) := by
    ext x; rw [rkhsSobolevBasis_apply, rkhsSobolevBasis_apply]; ring
  rw [hfun, integral_const_mul, integral_icoZeroOne_eq_intervalIntegral
    (fun t ↦ realTrigFun m t * realTrigFun n t), integral_realTrigFun_mul]
  by_cases hmn : m = n <;> simp [hmn, eq_comm, Real.mul_self_sqrt (sobolevModeWeight_nonneg _)]

/-- Enumeration of `ℤ` ordered by `|m|`: `0, 1, -1, 2, -2, ...`. -/
def natEquivIntMode : ℕ ≃ ℤ where
  toFun
    | 0 => 0
    | n + 1 => if n % 2 = 0 then ((n / 2 + 1 : ℕ) : ℤ) else -((n / 2 + 1 : ℕ) : ℤ)
  invFun
    | Int.ofNat 0 => 0
    | Int.ofNat (k + 1) => 2 * k + 1
    | Int.negSucc k => 2 * k + 2
  left_inv
    | 0 => rfl
    | n + 1 => by
      by_cases heven : n % 2 = 0
      · simp only [heven, ↓reduceIte]; omega
      · have hneg : -((n / 2 + 1 : ℕ) : ℤ) = Int.negSucc (n / 2) := rfl
        simp only [heven, ↓reduceIte, hneg]; omega
  right_inv
    | Int.ofNat 0 => rfl
    | Int.ofNat (k + 1) => by
      simp [show (2 * k) % 2 = 0 by omega, show (2 * k) / 2 = k by omega]
    | Int.negSucc k => by
      simp only [show (2 * k + 1) % 2 ≠ 0 by omega, ↓reduceIte, show (2 * k + 1) / 2 = k by omega]
      rfl

private lemma natAbs_natEquivIntMode (n : ℕ) : (natEquivIntMode n).natAbs = (n + 1) / 2 := by
  cases n with
  | zero => rfl
  | succ k => by_cases heven : k % 2 = 0 <;> simp [natEquivIntMode, heven] <;> omega

private lemma sobolevModeWeight_natEquivIntMode (n : ℕ) :
    sobolevModeWeight (natEquivIntMode n) = 1 / (1 + (((n + 1) / 2 : ℕ) : ℝ) ^ 2) := by
  rw [sobolevModeWeight_def, ← sq_abs ((natEquivIntMode n : ℤ) : ℝ), ← Int.cast_abs,
    Int.abs_eq_natAbs, Int.cast_natCast, natAbs_natEquivIntMode]

private def sobolevCovDiagSeq (n : ℕ) : ℝ≥0 :=
  Real.toNNReal (sobolevModeWeight (natEquivIntMode n))

private lemma antitone_sobolevCovDiagSeq : Antitone sobolevCovDiagSeq := fun i j hij ↦
  Real.toNNReal_le_toNNReal <| by
    rw [sobolevModeWeight_natEquivIntMode, sobolevModeWeight_natEquivIntMode]
    have hcast : (((i + 1) / 2 : ℕ) : ℝ) ≤ (((j + 1) / 2 : ℕ) : ℝ) :=
      Nat.cast_le.mpr (Nat.div_le_div_right (Nat.add_le_add_right hij 1))
    exact one_div_le_one_div_of_le (by positivity)
      (by linarith [pow_le_pow_left₀ (Nat.cast_nonneg _) hcast 2])

private def lpNatEquivInt : lp (fun _ : ℤ ↦ ℝ) 2 ≃ₗᵢ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 where
  toFun u := ⟨fun n ↦ u (natEquivIntMode n), by
    change Memℓp (fun n : ℕ ↦ u (natEquivIntMode n)) 2
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    exact (u.2.summable (by norm_num)).comp_injective natEquivIntMode.injective⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := ⟨fun m ↦ v (natEquivIntMode.symm m), by
    change Memℓp (fun m : ℤ ↦ v (natEquivIntMode.symm m)) 2
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    exact (v.2.summable (by norm_num)).comp_injective natEquivIntMode.symm.injective⟩
  left_inv u := by ext m; simp
  right_inv v := by ext n; simp
  norm_map' u := by
    have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    rw [lp.norm_eq_tsum_rpow hp, lp.norm_eq_tsum_rpow hp]
    exact congrArg (fun s : ℝ ↦ s ^ (1 / (2 : ℝ≥0∞).toReal))
      (natEquivIntMode.tsum_eq fun m : ℤ ↦ ‖u m‖ ^ (2 : ℝ≥0∞).toReal)

private def rkhsNatBasis : HilbertBasis ℕ ℝ PeriodicSobolevRKHS :=
  HilbertBasis.ofRepr (rkhsSobolevBasis.repr.trans lpNatEquivInt)

private lemma rkhsNatBasis_apply (n : ℕ) :
    rkhsNatBasis n = rkhsSobolevBasis (natEquivIntMode n) := by
  rw [← rkhsNatBasis.repr_symm_single, ← rkhsSobolevBasis.repr_symm_single]
  change rkhsSobolevBasis.repr.symm (lpNatEquivInt.symm (lp.single 2 n 1)) =
    rkhsSobolevBasis.repr.symm (lp.single 2 (natEquivIntMode n) 1)
  congr 1; ext m
  change (lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ)) (natEquivIntMode.symm m) =
    (lp.single (E := fun _ : ℤ ↦ ℝ) 2 (natEquivIntMode n) (1 : ℝ)) m
  simp only [lp.coeFn_single, Pi.single_apply]
  by_cases h : natEquivIntMode.symm m = n
  · simp [natEquivIntMode.symm_apply_eq.mp h]
  · simp [h, show m ≠ natEquivIntMode n from fun h' ↦ h (by subst h'; simp)]

private lemma conj_eq_diagonalCLM {T : PeriodicSobolevRKHS →L[ℝ] PeriodicSobolevRKHS} {c : ℕ → ℝ≥0}
    (hc : Antitone c) (hT : ∀ n : ℕ, T (rkhsNatBasis n) = (c n : ℝ) • rkhsNatBasis n) :
    rkhsNatBasis.repr.toLinearIsometry.toContinuousLinearMap ∘L T ∘L
      rkhsNatBasis.repr.symm.toLinearIsometry.toContinuousLinearMap =
      lp.diagonalCLM (p := 2) (lp.ofAntitone ℝ hc) := by
  set L := rkhsNatBasis.repr.toLinearIsometry.toContinuousLinearMap ∘L T ∘L
    rkhsNatBasis.repr.symm.toLinearIsometry.toContinuousLinearMap
  set D := lp.diagonalCLM (p := 2) (lp.ofAntitone ℝ hc)
  have hsingle (n : ℕ) (a : ℝ) : L (lp.single 2 n a) = D (lp.single 2 n a) := by
    have hsa : lp.single (E := fun _ : ℕ ↦ ℝ) 2 n a = a • lp.single 2 n (1 : ℝ) := by
      ext k; simp [lp.coeFn_single, Pi.single_apply]
    rw [hsa, map_smul, map_smul]; congr 1; ext k
    change (rkhsNatBasis.repr (T (rkhsNatBasis.repr.symm (lp.single 2 n (1 : ℝ))))) k =
      (D (lp.single 2 n (1 : ℝ))) k
    rw [rkhsNatBasis.repr_symm_single, hT n, map_smul, rkhsNatBasis.repr_self]
    simp only [D, lp.diagonalCLM_single, lp.ofAntitone_apply, mul_one, lp.coeFn_smul,
      Pi.smul_apply, smul_eq_mul, lp.coeFn_single, Pi.single_apply, RCLike.ofReal_real_eq_id, id_eq]
    split_ifs <;> ring
  ext x k
  exact congrArg (fun v : lp (fun _ : ℕ ↦ ℝ) 2 ↦ v k)
    (((L.hasSum (lp.hasSum_single ENNReal.ofNat_ne_top x)).congr_fun fun b ↦
      (hsingle b (x b)).symm).unique (D.hasSum (lp.hasSum_single ENNReal.ofNat_ne_top x)))

/-- Exact non-increasing eigenvalue sequence of `periodicSobolevCovOp`: for zero-based `n : ℕ`
(corresponding to $j = n + 1 \ge 1$),
$\lambda_{n+1}(\Sigma) = (1 + \lfloor (n + 1)/2 \rfloor^2)^{-1}$. -/
theorem singularValue_periodicSobolevCovOp (n : ℕ) :
    (periodicSobolevCovOp.singularValue n : ℝ) = 1 / (1 + (((n + 1) / 2 : ℕ) : ℝ) ^ 2) := by
  have hdiag := conj_eq_diagonalCLM antitone_sobolevCovDiagSeq fun k ↦ by
    rw [rkhsNatBasis_apply, periodicSobolevCovOp_rkhsSobolevBasis, sobolevCovDiagSeq,
      Real.coe_toNNReal _ (sobolevModeWeight_nonneg _)]
  have hsv := congrArg (fun S : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 ↦
    S.singularValue n) hdiag
  rw [ContinuousLinearMap.singularValue_comp_linearIsometryEquiv,
    lp.singularValue_diagonalCLM_ofAntitone] at hsv
  rw [hsv, sobolevCovDiagSeq, Real.coe_toNNReal _ (sobolevModeWeight_nonneg _),
    sobolevModeWeight_natEquivIntMode]

/-- Polynomial eigenvalue-decay bound $\lambda_j(\Sigma) \le 5 j^{-2}$ (`B = 5`, `b = 2`) for every
$j = n + 1 \ge 1$. -/
theorem singularValue_periodicSobolevCovOp_le (n : ℕ) :
    (periodicSobolevCovOp.singularValue n : ℝ) ≤ 5 * ((n + 1 : ℕ) : ℝ) ^ (-2 : ℝ) := by
  rw [singularValue_periodicSobolevCovOp]
  set m : ℕ := (n + 1) / 2
  have hnm : ((n + 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) + 1 := by
    exact_mod_cast (by omega : n + 1 ≤ 2 * m + 1)
  have hsq : ((n + 1 : ℕ) : ℝ) ^ 2 ≤ 5 * (1 + (m : ℝ) ^ 2) :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hnm 2).trans (by linarith [sq_nonneg ((m : ℝ) - 2)])
  have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hn_pos.le, Real.rpow_natCast,
    ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

private lemma summable_effectiveDimTerm {lam : ℝ} (hlam : 0 < lam) :
    Summable fun m : ℤ ↦ 1 / (1 + lam * (1 + (m : ℝ) ^ 2)) := by
  refine Summable.of_nonneg_of_le (fun m ↦ by positivity) (fun m ↦ ?_)
    (summable_sobolevModeWeight.mul_left lam⁻¹)
  rw [sobolevModeWeight_def, inv_eq_one_div, one_div_mul_one_div]
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

/-- Exact effective-dimension series identity
$\mathcal{N}(\lambda) = \sum_{m \in \mathbb{Z}} \frac{1}{1 + \lambda(1 + m^2)}$ for
$\lambda > 0$. -/
theorem effectiveDim_periodicSobolevCovOp {lam : ℝ} (hlam : 0 < lam) :
    periodicSobolevCovOp.effectiveDim isPositive_periodicSobolevCovOp hlam =
      ∑' m : ℤ, 1 / (1 + lam * (1 + (m : ℝ) ^ 2)) := by
  let c : ℕ → ℝ≥0 := fun n ↦ Real.toNNReal
    (sobolevModeWeight (natEquivIntMode n) / (sobolevModeWeight (natEquivIntMode n) + lam))
  have hc_val (k : ℕ) : (c k : ℝ) =
      sobolevModeWeight (natEquivIntMode k) / (sobolevModeWeight (natEquivIntMode k) + lam) :=
    Real.coe_toNNReal _ (div_nonneg (sobolevModeWeight_nonneg _)
      (add_nonneg (sobolevModeWeight_nonneg _) hlam.le))
  have hc : Antitone c := fun i j hij ↦ Real.toNNReal_le_toNNReal <| by
    have hij_w : sobolevModeWeight (natEquivIntMode j) ≤ sobolevModeWeight (natEquivIntMode i) := by
      have h := antitone_sobolevCovDiagSeq hij
      rwa [← NNReal.coe_le_coe, sobolevCovDiagSeq, sobolevCovDiagSeq,
        Real.coe_toNNReal _ (sobolevModeWeight_nonneg _),
        Real.coe_toNNReal _ (sobolevModeWeight_nonneg _)] at h
    rw [div_le_div_iff₀ (add_pos_of_nonneg_of_pos (sobolevModeWeight_nonneg _) hlam)
      (add_pos_of_nonneg_of_pos (sobolevModeWeight_nonneg _) hlam)]
    nlinarith
  set R := ContinuousLinearMap.posAddSmulEquiv periodicSobolevCovOp isPositive_periodicSobolevCovOp
    hlam
  have hR_basis (m : ℤ) :
      R.symm (rkhsSobolevBasis m) = (sobolevModeWeight m + lam)⁻¹ • rkhsSobolevBasis m := by
    apply R.injective
    rw [R.apply_symm_apply, map_smul, posAddSmulEquiv_apply, periodicSobolevCovOp_rkhsSobolevBasis,
      ← add_smul, smul_smul, inv_mul_cancel₀
        (ne_of_gt (add_pos_of_nonneg_of_pos (sobolevModeWeight_nonneg m) hlam)), one_smul]
  have hdiag := conj_eq_diagonalCLM (T := periodicSobolevCovOp.comp R.symm.toContinuousLinearMap)
    hc fun k ↦ by
      rw [rkhsNatBasis_apply]
      change periodicSobolevCovOp (R.symm (rkhsSobolevBasis (natEquivIntMode k))) = _
      rw [hR_basis, map_smul, periodicSobolevCovOp_rkhsSobolevBasis, smul_smul]
      exact congrArg (· • rkhsSobolevBasis (natEquivIntMode k))
        (by rw [hc_val, div_eq_mul_inv, mul_comm])
  have hsv (n : ℕ) :
      ((periodicSobolevCovOp.comp R.symm.toContinuousLinearMap).singularValue n : ℝ≥0) = c n := by
    have h := congrArg (fun S : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 ↦
      S.singularValue n) hdiag
    rwa [ContinuousLinearMap.singularValue_comp_linearIsometryEquiv,
      lp.singularValue_diagonalCLM_ofAntitone] at h
  have hterm_eq (m : ℤ) :
      sobolevModeWeight m / (sobolevModeWeight m + lam) = 1 / (1 + lam * (1 + (m : ℝ) ^ 2)) := by
    have : (0 : ℝ) < 1 + (m : ℝ) ^ 2 := by positivity
    rw [sobolevModeWeight_def]; field_simp
  have hsum_nat : Summable fun n : ℕ ↦ (c n : ℝ) := by
    rw [show (fun n : ℕ ↦ (c n : ℝ)) =
        fun n ↦ 1 / (1 + lam * (1 + (natEquivIntMode n : ℝ) ^ 2)) from
      funext fun n ↦ (hc_val n).trans (hterm_eq (natEquivIntMode n))]
    exact (summable_effectiveDimTerm hlam).comp_injective natEquivIntMode.injective
  rw [ContinuousLinearMap.effectiveDim_def, ContinuousLinearMap.nuclearENorm_def,
    tsum_congr fun n ↦ show
      ((periodicSobolevCovOp.comp R.symm.toContinuousLinearMap).singularValue n : ℝ≥0∞) =
        ENNReal.ofReal (c n : ℝ) by rw [hsv, ENNReal.ofReal_coe_nnreal],
    ← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ NNReal.coe_nonneg _) hsum_nat,
    ENNReal.toReal_ofReal (tsum_nonneg fun n ↦ NNReal.coe_nonneg _)]
  exact (tsum_congr fun n ↦ (hc_val n).trans (hterm_eq (natEquivIntMode n))).trans
    (natEquivIntMode.tsum_eq fun m : ℤ ↦ 1 / (1 + lam * (1 + (m : ℝ) ^ 2)))

/-- Explicit two-sided $\Theta(\lambda^{-1/2})$ bounds on the effective dimension of
`periodicSobolevCovOp` for $\lambda \in (0, 1]$:
$\frac{1}{3} \lambda^{-1/2} \le \mathcal{N}(\lambda) \le (1 + \pi) \lambda^{-1/2}$. -/
theorem effectiveDim_periodicSobolevCovOp_bounds {lam : ℝ} (hlam : 0 < lam) (hlam1 : lam ≤ 1) :
    (1 / 3 : ℝ) * lam ^ (-(1 / 2 : ℝ)) ≤
        periodicSobolevCovOp.effectiveDim isPositive_periodicSobolevCovOp hlam ∧
      periodicSobolevCovOp.effectiveDim isPositive_periodicSobolevCovOp hlam ≤
        (1 + Real.pi) * lam ^ (-(1 / 2 : ℝ)) := by
  rw [effectiveDim_periodicSobolevCovOp hlam]
  set f : ℤ → ℝ := fun m ↦ 1 / (1 + lam * (1 + (m : ℝ) ^ 2))
  have hf_nonneg (m : ℤ) : 0 ≤ f m := by dsimp only [f]; positivity
  have hf_sum : Summable f := summable_effectiveDimTerm hlam
  rw [show lam ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt lam by
    rw [Real.rpow_neg hlam.le, ← Real.sqrt_eq_rpow, one_div]]
  constructor
  · set K : ℕ := ⌊1 / Real.sqrt lam⌋₊
    let s : Finset ℤ := (Finset.range (K + 1)).map ⟨Nat.cast, Nat.cast_injective⟩
    have hterm_ge (m : ℤ) (hm : m ∈ s) : (1 / 3 : ℝ) ≤ f m := by
      rcases Finset.mem_map.mp hm with ⟨k, hk, rfl⟩
      simp only [Function.Embedding.coeFn_mk]
      have hkK : (k : ℝ) ≤ 1 / Real.sqrt lam :=
        (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).trans
          (Nat.floor_le (by positivity))
      have hk2 := pow_le_pow_left₀ (Nat.cast_nonneg k) hkK 2
      rw [div_pow, one_pow, Real.sq_sqrt hlam.le, le_div_iff₀ hlam] at hk2
      dsimp only [f]; push_cast
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    calc
      (1 / 3 : ℝ) * (1 / Real.sqrt lam)
          ≤ (1 / 3 : ℝ) * ((K : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one _).le (by norm_num)
      _ = ∑ _m ∈ s, (1 / 3 : ℝ) := by simp [s, mul_comm, add_comm]
      _ ≤ ∑ m ∈ s, f m := Finset.sum_le_sum hterm_ge
      _ ≤ ∑' m : ℤ, f m := hf_sum.sum_le_tsum s fun m _ ↦ hf_nonneg m
  · have hsplit : (∑' m : ℤ, f m) = f 0 + 2 * ∑' k : ℕ, f ((k + 1 : ℕ) : ℤ) := by
      rw [tsum_int_eq_zero_add_tsum_pnat hf_sum]
      have hpn : (∑' m : ℕ+, f (-m)) = ∑' m : ℕ+, f m := tsum_congr fun m ↦ by dsimp only [f]; simp
      have hpnat : (∑' m : ℕ+, f m) = ∑' k : ℕ, f ((k + 1 : ℕ) : ℤ) := by
        simpa using (Equiv.pnatEquivNat.symm.tsum_eq fun m : ℕ+ ↦ f m).symm
      rw [hpn, hpnat]; ring
    have htail_le : (∑' k : ℕ, f ((k + 1 : ℕ) : ℤ)) ≤ (Real.pi / 2) * (1 / Real.sqrt lam) := by
      refine Real.tsum_le_of_sum_range_le (fun k ↦ hf_nonneg _) fun N ↦ ?_
      set g : ℝ → ℝ := fun x ↦ 1 / (1 + lam * x ^ 2)
      have hg_cont : Continuous g := continuous_const.div (by fun_prop) fun x ↦ by positivity
      have hstep (k : ℕ) : f ((k + 1 : ℕ) : ℤ) ≤ ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), g x := by
        have h1 : f ((k + 1 : ℕ) : ℤ) ≤ g ((k + 1 : ℕ) : ℝ) := by
          dsimp only [f, g]; push_cast
          exact one_div_le_one_div_of_le (by positivity) (by linarith)
        have hconst : g ((k + 1 : ℕ) : ℝ) =
            ∫ _x in (k : ℝ)..((k + 1 : ℕ) : ℝ), g ((k + 1 : ℕ) : ℝ) := by simp
        refine h1.trans (hconst.trans_le (intervalIntegral.integral_mono_on
          (by exact_mod_cast Nat.le_succ k) intervalIntegrable_const
          (hg_cont.intervalIntegrable _ _) fun x hx ↦ ?_))
        dsimp only [g]
        exact one_div_le_one_div_of_le (by positivity) (by
          linarith [mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ ((Nat.cast_nonneg k).trans hx.1) hx.2 2) hlam.le])
      have hadj : (∑ k ∈ Finset.range N, ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), g x) =
          ∫ x in (0 : ℝ)..(N : ℝ), g x := by
        simpa using intervalIntegral.sum_integral_adjacent_intervals (f := g) fun k _ ↦
          hg_cont.intervalIntegrable (k : ℝ) ((k + 1 : ℕ) : ℝ)
      have hc_ne : (Real.sqrt lam)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.mpr hlam)
      have hint_eq : (∫ x in (0 : ℝ)..(N : ℝ), g x) =
          (Real.sqrt lam)⁻¹ * Real.arctan ((N : ℝ) * Real.sqrt lam) := by
        have hrew : g = fun x : ℝ ↦ lam⁻¹ * (((Real.sqrt lam)⁻¹) ^ 2 + x ^ 2)⁻¹ := by
          ext x; dsimp only [g]; rw [inv_pow, Real.sq_sqrt hlam.le]; field_simp
        rw [hrew, intervalIntegral.integral_const_mul, integral_inv_sq_add_sq hc_ne, inv_inv,
          zero_div, Real.arctan_zero, sub_zero, div_inv_eq_mul, ← mul_assoc]
        have hcancel : lam⁻¹ * Real.sqrt lam = (Real.sqrt lam)⁻¹ := by
          nth_rw 1 [← Real.mul_self_sqrt hlam.le]
          rw [mul_inv, mul_assoc, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr hlam), mul_one]
        rw [hcancel]
      calc
        ∑ k ∈ Finset.range N, f ((k + 1 : ℕ) : ℤ)
            ≤ ∑ k ∈ Finset.range N, ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), g x :=
              Finset.sum_le_sum fun k _ ↦ hstep k
        _ = (Real.sqrt lam)⁻¹ * Real.arctan ((N : ℝ) * Real.sqrt lam) := hadj.trans hint_eq
        _ ≤ (Real.pi / 2) * (1 / Real.sqrt lam) := by
              rw [one_div, mul_comm]
              exact mul_le_mul_of_nonneg_right (Real.arctan_lt_pi_div_two _).le (by positivity)
    have hf0 : f 0 ≤ 1 / Real.sqrt lam := by
      have h1 : f 0 ≤ 1 := by
        dsimp only [f]; simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, add_zero, mul_one]
        exact div_le_one_of_le₀ (by linarith) (by positivity)
      exact h1.trans (one_le_one_div (Real.sqrt_pos.mpr hlam) (Real.sqrt_le_one.mpr hlam1))
    linarith

/-! ### 2. Squared covariance kernel, Fourier convolution weights, and scale contraction -/

/-- Fourier convolution coefficients $c_m = \sum_{j \in \mathbb{Z}} a_j a_{m - j}$ of the squared
periodic Sobolev kernel $K(x, y) = k(x, y)^2$. -/
def covKernelWeight (m : ℤ) : ℝ :=
  ∑' j : ℤ, sobolevModeWeight j * sobolevModeWeight (m - j)

/-- Definitional unfolding of `covKernelWeight`. -/
theorem covKernelWeight_def (m : ℤ) :
    covKernelWeight m = ∑' j : ℤ, sobolevModeWeight j * sobolevModeWeight (m - j) := rfl

private lemma summable_sobolevModeWeight_mul_sub (m : ℤ) :
    Summable fun j : ℤ ↦ sobolevModeWeight j * sobolevModeWeight (m - j) :=
  Summable.of_nonneg_of_le
    (fun _ ↦ mul_nonneg (sobolevModeWeight_nonneg _) (sobolevModeWeight_nonneg _))
    (fun _ ↦ mul_le_of_le_one_right (sobolevModeWeight_nonneg _) (sobolevModeWeight_le_one _))
    summable_sobolevModeWeight

/-- Strict positivity of every squared-kernel Fourier weight $c_m > 0$. -/
theorem covKernelWeight_pos (m : ℤ) : 0 < covKernelWeight m :=
  lt_of_lt_of_le (mul_pos (sobolevModeWeight_pos 0) (sobolevModeWeight_pos (m - 0)))
    ((summable_sobolevModeWeight_mul_sub m).le_tsum 0 fun _ _ ↦
      mul_nonneg (sobolevModeWeight_nonneg _) (sobolevModeWeight_nonneg _))

/-- Nonnegativity of `covKernelWeight m`. -/
theorem covKernelWeight_nonneg (m : ℤ) : 0 ≤ covKernelWeight m := (covKernelWeight_pos m).le

@[simp, grind =]
theorem covKernelWeight_neg (m : ℤ) : covKernelWeight (-m) = covKernelWeight m := by
  rw [covKernelWeight_def, covKernelWeight_def, ← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun j ↦ ?_
  change sobolevModeWeight (-j) * sobolevModeWeight (-m - -j) =
    sobolevModeWeight j * sobolevModeWeight (m - j)
  rw [sobolevModeWeight_neg, show -m - -j = -(m - j) by omega, sobolevModeWeight_neg]

/-- Zero-frequency squared-kernel weight $c_0 = \sum_{j \in \mathbb{Z}} (1 + j^2)^{-2}$. -/
theorem covKernelWeight_zero : covKernelWeight 0 = ∑' j : ℤ, (1 + (j : ℝ) ^ 2)⁻¹ ^ 2 := by
  rw [covKernelWeight_def]
  refine tsum_congr fun j ↦ ?_
  rw [zero_sub, sobolevModeWeight_neg, sobolevModeWeight_def, one_div, ← sq]

private def intConvEquiv : ℤ × ℤ ≃ ℤ × ℤ where
  toFun p := (p.2, p.1 - p.2)
  invFun q := (q.1 + q.2, q.1)
  left_inv p := by ext <;> simp
  right_inv q := by ext <;> simp

/-- Summability of `covKernelWeight` over `ℤ`. -/
theorem summable_covKernelWeight : Summable covKernelWeight := by
  have hnorm : Summable fun m : ℤ ↦ ‖sobolevModeWeight m‖ := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sobolevModeWeight_nonneg _)] using
      summable_sobolevModeWeight
  have hprod : Summable fun p : ℤ × ℤ ↦ sobolevModeWeight p.2 * sobolevModeWeight (p.1 - p.2) :=
    intConvEquiv.summable_iff.mpr (summable_mul_of_summable_norm hnorm hnorm)
  exact hprod.prod

/-- Total sum identity $\sum_{m \in \mathbb{Z}} c_m = \kappa^4$. -/
theorem tsum_covKernelWeight : (∑' m : ℤ, covKernelWeight m) = sobolevFeatureBound ^ 4 := by
  have hnorm : Summable fun m : ℤ ↦ ‖sobolevModeWeight m‖ := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sobolevModeWeight_nonneg _)] using
      summable_sobolevModeWeight
  have hprod : Summable fun p : ℤ × ℤ ↦ sobolevModeWeight p.2 * sobolevModeWeight (p.1 - p.2) :=
    intConvEquiv.summable_iff.mpr (summable_mul_of_summable_norm hnorm hnorm)
  calc
    (∑' m : ℤ, covKernelWeight m)
        = ∑' p : ℤ × ℤ, sobolevModeWeight p.2 * sobolevModeWeight (p.1 - p.2) :=
          hprod.tsum_prod.symm
    _ = ∑' q : ℤ × ℤ, sobolevModeWeight q.1 * sobolevModeWeight q.2 :=
          intConvEquiv.tsum_eq fun q : ℤ × ℤ ↦ sobolevModeWeight q.1 * sobolevModeWeight q.2
    _ = (∑' j : ℤ, sobolevModeWeight j) * ∑' k : ℤ, sobolevModeWeight k :=
          (tsum_mul_tsum_of_summable_norm hnorm hnorm).symm
    _ = sobolevFeatureBound ^ 4 := by rw [← sobolevFeatureBound_sq]; ring

/-- Fourier series expansion of the squared periodic Sobolev kernel
$K(x, y) = k(x, y)^2 = \sum_{m \in \mathbb{Z}} c_m \cos(2\pi m (x - y))$. -/
theorem periodicSobolevKernel_sq (x y : Set.Ico (0 : ℝ) 1) :
    periodicSobolevKernel x y ^ 2 =
      ∑' m : ℤ, covKernelWeight m * Real.cos (2 * Real.pi * (m : ℝ) * ((x : ℝ) - (y : ℝ))) := by
  set u : ℝ := (x : ℝ) - (y : ℝ)
  set F : ℤ → ℂ := fun j ↦
    (sobolevModeWeight j : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((j : ℝ) : ℂ) * (u : ℂ))
  have hF_norm : Summable fun j : ℤ ↦ ‖F j‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_) summable_sobolevModeWeight
    rw [norm_mul, show 2 * (Real.pi : ℂ) * Complex.I * ((j : ℝ) : ℂ) * (u : ℂ) =
        ((2 * Real.pi * (j : ℝ) * u : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sobolevModeWeight_nonneg j)]
  have hprod : Summable fun p : ℤ × ℤ ↦ F p.2 * F (p.1 - p.2) :=
    intConvEquiv.summable_iff.mpr (summable_mul_of_summable_norm hF_norm hF_norm)
  have hterm (m j : ℤ) : F j * F (m - j) =
      ((sobolevModeWeight j * sobolevModeWeight (m - j) : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((m : ℝ) : ℂ) * (u : ℂ)) := by
    dsimp only [F]
    rw [mul_mul_mul_comm, ← Complex.ofReal_mul, ← Complex.exp_add]
    congr 2; push_cast; ring
  have hC : ((periodicSobolevKernel x y ^ 2 : ℝ) : ℂ) =
      ∑' m : ℤ, (covKernelWeight m : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((m : ℝ) : ℂ) * (u : ℂ)) := by
    have hkC : (periodicSobolevKernel x y : ℂ) = ∑' j : ℤ, F j := by
      rw [periodicSobolevKernel_eq_complex_tsum]
      exact tsum_congr fun j ↦ by dsimp only [F, u]; push_cast; rfl
    calc
      ((periodicSobolevKernel x y ^ 2 : ℝ) : ℂ)
          = (∑' j : ℤ, F j) * ∑' k : ℤ, F k := by rw [Complex.ofReal_pow, sq, hkC]
      _ = ∑' q : ℤ × ℤ, F q.1 * F q.2 := tsum_mul_tsum_of_summable_norm hF_norm hF_norm
      _ = ∑' p : ℤ × ℤ, F p.2 * F (p.1 - p.2) :=
            (intConvEquiv.tsum_eq fun q : ℤ × ℤ ↦ F q.1 * F q.2).symm
      _ = ∑' m : ℤ, ∑' j : ℤ, F j * F (m - j) := hprod.tsum_prod
      _ = ∑' m : ℤ, (covKernelWeight m : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * ((m : ℝ) : ℂ) * (u : ℂ)) := by
            refine tsum_congr fun m ↦ ?_
            simp_rw [hterm m]
            rw [tsum_mul_right, ← Complex.ofReal_tsum, covKernelWeight_def]
  have hG_sum : Summable fun m : ℤ ↦
      (covKernelWeight m : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((m : ℝ) : ℂ) * (u : ℂ))
      := by
    refine Summable.of_norm_bounded summable_covKernelWeight fun m ↦ ?_
    rw [norm_mul, show 2 * (Real.pi : ℂ) * Complex.I * ((m : ℝ) : ℂ) * (u : ℂ) =
        ((2 * Real.pi * (m : ℝ) * u : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (covKernelWeight_nonneg m)]
  have hre := congrArg Complex.reCLM hC
  rw [Complex.reCLM_apply, Complex.ofReal_re,
    ← (hG_sum.hasSum.mapL Complex.reCLM).tsum_eq] at hre
  refine hre.trans (tsum_congr fun m ↦ ?_)
  set θ : ℝ := 2 * Real.pi * (m : ℝ) * u
  rw [Complex.reCLM_apply, show 2 * (Real.pi : ℂ) * Complex.I * ((m : ℝ) : ℂ) * (u : ℂ) =
      (θ : ℂ) * Complex.I by dsimp only [θ]; push_cast; ring,
    Complex.exp_ofReal_mul_I, mul_add, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero]

private lemma tendsto_Icc_neg_atTop :
    Tendsto (fun N : ℕ ↦ Finset.Icc (-(N : ℤ)) (N : ℤ)) atTop atTop := by
  rw [tendsto_atTop_atTop]
  exact fun s ↦ ⟨s.sup Int.natAbs, fun N hN j hj ↦ Finset.mem_Icc.mpr <| by
    have := (Finset.le_sup hj).trans hN; omega⟩

private lemma sum_Icc_odd_div_eq_zero (M : ℕ) :
    (∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (k : ℝ) / (1 + (k : ℝ) ^ 2)) = 0 := by
  set S := ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (k : ℝ) / (1 + (k : ℝ) ^ 2)
  have hneg : S = -S := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun k _ ↦ -k) (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ neg_inj.mp h)
      (fun k hk ↦ ⟨-k, ?_, neg_neg k⟩) (fun k _ ↦ by push_cast; ring) <;>
      (rw [Finset.mem_Icc] at *; omega)
  linarith

/-- Exact partial-fraction formula $c_m = \frac{2\kappa^2}{m^2 + 4}$ for every nonzero integer
frequency $m \ne 0$. -/
theorem covKernelWeight_eq_of_ne_zero {m : ℤ} (hm : m ≠ 0) :
    covKernelWeight m = 2 * sobolevFeatureBound ^ 2 / ((m : ℝ) ^ 2 + 4) := by
  wlog hm_pos : 0 < m generalizing m
  · rw [← covKernelWeight_neg, this (neg_ne_zero.mpr hm) (by omega), Int.cast_neg, neg_sq]
  set g : ℤ → ℝ := fun k ↦ (k : ℝ) / (1 + (k : ℝ) ^ 2)
  have hpf (j : ℤ) : sobolevModeWeight j * sobolevModeWeight (m - j) =
      (1 / ((m : ℝ) ^ 2 + 4)) * (sobolevModeWeight j + sobolevModeWeight (m - j) +
        (2 / (m : ℝ)) * (g j + g (m - j))) := by
    have hmR : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
    have h1 : (0 : ℝ) < 1 + (j : ℝ) ^ 2 := by positivity
    have h2 : (0 : ℝ) < 1 + ((m : ℝ) - (j : ℝ)) ^ 2 := by positivity
    have h3 : (0 : ℝ) < (m : ℝ) ^ 2 + 4 := by positivity
    rw [sobolevModeWeight_def, sobolevModeWeight_def]; dsimp only [g]; push_cast; field_simp; ring
  have hIcc_conv : Tendsto
      (fun N : ℕ ↦ ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        sobolevModeWeight j * sobolevModeWeight (m - j)) atTop (𝓝 (covKernelWeight m)) :=
    (summable_sobolevModeWeight_mul_sub m).hasSum.comp tendsto_Icc_neg_atTop
  have hIcc_a : Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), sobolevModeWeight j)
      atTop (𝓝 (sobolevFeatureBound ^ 2)) :=
    sobolevFeatureBound_sq.symm ▸ summable_sobolevModeWeight.hasSum.comp tendsto_Icc_neg_atTop
  have hIcc_ashift : Tendsto
      (fun N : ℕ ↦ ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), sobolevModeWeight (m - j))
      atTop (𝓝 (sobolevFeatureBound ^ 2)) := by
    have hsum_s : Summable fun j : ℤ ↦ sobolevModeWeight (m - j) :=
      (Equiv.subLeft m).summable_iff.mpr summable_sobolevModeWeight
    have htsum_s : (∑' j : ℤ, sobolevModeWeight (m - j)) = sobolevFeatureBound ^ 2 :=
      ((Equiv.subLeft m).tsum_eq sobolevModeWeight).trans sobolevFeatureBound_sq.symm
    exact htsum_s ▸ hsum_s.hasSum.comp tendsto_Icc_neg_atTop
  have hIcc_gshift : Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), g (m - j))
      atTop (𝓝 0) := by
    set M : ℕ := m.natAbs
    have hmM : (M : ℤ) = m := Int.natAbs_of_nonneg hm_pos.le
    refine squeeze_zero_norm'
      (a := fun N : ℕ ↦ (2 * M : ℝ) * ((N : ℝ) + (1 - (m : ℝ)))⁻¹) ?_ ?_
    · filter_upwards [eventually_ge_atTop M] with N hNM
      let A := Finset.Icc (m - (N : ℤ)) (m + (N : ℤ))
      let B := Finset.Icc (-(((N - M : ℕ) : ℤ))) (((N - M : ℕ) : ℤ))
      have hBA : B ⊆ A := fun k hk ↦ by simp only [A, B, Finset.mem_Icc] at hk ⊢; omega
      have hbij : (∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), g (m - j)) = ∑ k ∈ A, g k :=
        Finset.sum_bij (fun j _ ↦ m - j) (fun j hj ↦ by simp only [A, Finset.mem_Icc] at *; omega)
          (fun _ _ _ _ h ↦ by omega)
          (fun k hk ↦ ⟨m - k, by simp only [A, Finset.mem_Icc] at hk; rw [Finset.mem_Icc]; omega,
            by omega⟩) (fun _ _ ↦ rfl)
      rw [hbij, ← Finset.sum_sdiff hBA, sum_Icc_odd_div_eq_zero (N - M), add_zero]
      have hNm_pos : 0 < (N : ℝ) + (1 - (m : ℝ)) := by
        have : (m : ℝ) ≤ (N : ℝ) := by rw [← hmM]; exact_mod_cast hNM
        linarith
      have hcard : ((A \ B).card : ℝ) ≤ 2 * M := by
        have hc : (A \ B).card ≤ 2 * M := by
          rw [Finset.card_sdiff_of_subset hBA]; simp only [A, B, Int.card_Icc]; omega
        exact_mod_cast hc
      refine (norm_sum_le _ _).trans
        ((Finset.sum_le_sum (g := fun _ : ℤ ↦ ((N : ℝ) + (1 - (m : ℝ)))⁻¹) fun k hk ↦ ?_).trans ?_)
      · simp only [A, B, Finset.mem_sdiff, Finset.mem_Icc] at hk
        have hk_ge : (N : ℝ) + (1 - (m : ℝ)) ≤ (k : ℝ) := by
          have : (N : ℤ) + 1 - m ≤ k := by omega
          have hcast : (((N : ℤ) + 1 - m : ℤ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast this
          push_cast at hcast; linarith
        have hk_pos : 0 < (k : ℝ) := hNm_pos.trans_le hk_ge
        dsimp only [g]
        rw [Real.norm_eq_abs, abs_of_pos (div_pos hk_pos (by positivity))]
        have hle1 : (k : ℝ) / (1 + (k : ℝ) ^ 2) ≤ (k : ℝ)⁻¹ := by
          rw [← one_div, div_le_div_iff₀ (by positivity) hk_pos]; linarith
        exact hle1.trans (inv_anti₀ hNm_pos hk_ge)
      · rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcard (by positivity)
    · have hinv : Tendsto (fun N : ℕ ↦ ((N : ℝ) + (1 - (m : ℝ)))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa only [mul_zero] using hinv.const_mul (2 * M : ℝ)
  have hsum_pf (N : ℕ) :
      (∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), sobolevModeWeight j * sobolevModeWeight (m - j)) =
        (1 / ((m : ℝ) ^ 2 + 4)) *
          ((∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), sobolevModeWeight j) +
            (∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), sobolevModeWeight (m - j)) +
            (2 / (m : ℝ)) * ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), g (m - j)) := by
    rw [Finset.sum_congr rfl fun j _ ↦ hpf j, ← Finset.mul_sum, Finset.sum_add_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
      sum_Icc_odd_div_eq_zero N, zero_add]
  have hIcc_rhs : Tendsto
      (fun N : ℕ ↦ ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        sobolevModeWeight j * sobolevModeWeight (m - j)) atTop
      (𝓝 ((1 / ((m : ℝ) ^ 2 + 4)) *
        (sobolevFeatureBound ^ 2 + sobolevFeatureBound ^ 2 + (2 / (m : ℝ)) * 0))) := by
    rw [funext hsum_pf]
    exact ((hIcc_a.add hIcc_ashift).add (hIcc_gshift.const_mul _)).const_mul _
  exact (tendsto_nhds_unique hIcc_conv hIcc_rhs).trans (by ring)

/-- Hilbert-scale summability threshold $\sum_{m \ne 0} c_m^\alpha < \infty \iff \alpha > 1/2$. -/
theorem summable_covKernelWeight_rpow_iff (α : ℝ) :
    Summable (fun m : {m : ℤ // m ≠ 0} ↦ covKernelWeight m.1 ^ α) ↔ 1 / 2 < α := by
  have hc_pos : 0 < 2 * sobolevFeatureBound ^ 2 :=
    mul_pos two_pos (pow_pos sobolevFeatureBound_pos 2)
  have hrew : (fun m : {m : ℤ // m ≠ 0} ↦ covKernelWeight m.1 ^ α) =
      fun m ↦ (2 * sobolevFeatureBound ^ 2) ^ α * (((m.1 : ℝ) ^ 2 + 4) ^ (-α)) := by
    ext m
    rw [covKernelWeight_eq_of_ne_zero m.2, Real.div_rpow hc_pos.le (by positivity) α,
      div_eq_mul_inv, ← Real.rpow_neg (by positivity)]
  rw [hrew, summable_mul_left_iff (Real.rpow_pos_of_pos hc_pos α).ne']
  constructor
  · intro hs
    have hinj : Function.Injective
        (fun n : ℕ ↦ (⟨((n + 1 : ℕ) : ℤ), by positivity⟩ : {m : ℤ // m ≠ 0})) :=
      fun i j h ↦ Nat.succ_injective (Int.ofNat.inj (congrArg Subtype.val h))
    have hnat : Summable fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ) ^ 2 + 4) ^ (-α)) := by
      simpa only [Function.comp_def, Int.cast_natCast] using hs.comp_injective hinj
    have hα_pos : 0 < α := by
      by_contra hle; push Not at hle
      have h1 : Summable fun _ : ℕ ↦ (1 : ℝ) :=
        Summable.of_nonneg_of_le (fun _ ↦ zero_le_one)
          (fun n ↦ Real.one_le_rpow
            (by linarith [sq_nonneg ((n + 1 : ℕ) : ℝ)]) (by linarith)) hnat
      exact one_ne_zero (tendsto_const_nhds_iff.mp h1.tendsto_atTop_zero)
    have hcomp : Summable fun n : ℕ ↦ 5 ^ (-α) * (1 / ((n + 1 : ℕ) : ℝ) ^ (2 * α)) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hnat
      set x : ℝ := ((n + 1 : ℕ) : ℝ)
      have hx : 1 ≤ x := by dsimp [x]; exact_mod_cast Nat.succ_pos n
      have hx0 : 0 ≤ x := by linarith
      have h5 : x ^ 2 + 4 ≤ 5 * x ^ 2 := by nlinarith
      have hr := Real.rpow_le_rpow_of_nonpos (by positivity) h5 (by linarith : -α ≤ 0)
      have h2a : (x ^ 2) ^ (-α) = 1 / x ^ (2 * α) := by
        rw [← Real.rpow_two x, ← Real.rpow_mul hx0, show (2 : ℝ) * -α = -(2 * α) by ring,
          Real.rpow_neg hx0, one_div]
      rwa [Real.mul_rpow (by norm_num) (by positivity), h2a] at hr
    have hp : Summable fun n : ℕ ↦ 1 / (n : ℝ) ^ (2 * α) :=
      (summable_nat_add_iff 1).mp ((summable_mul_left_iff (by positivity)).mp hcomp)
    linarith [Real.summable_one_div_nat_rpow.mp hp]
  · intro hα
    have hp : Summable fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) ^ (2 * α) :=
      (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr (by linarith))
    have hhalf : Summable fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ) ^ 2 + 4) ^ (-α)) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hp
      set x : ℝ := ((n + 1 : ℕ) : ℝ)
      have hx_pos : 0 < x := by dsimp [x]; positivity
      have hpos : 0 < x ^ 2 := pow_pos hx_pos 2
      have hle_b : x ^ 2 ≤ x ^ 2 + 4 := by linarith
      have hr := Real.rpow_le_rpow_of_nonpos hpos hle_b (by linarith : -α ≤ 0)
      have h2a : (x ^ 2) ^ (-α) = 1 / x ^ (2 * α) := by
        rw [← Real.rpow_two x, ← Real.rpow_mul hx_pos.le, show (2 : ℝ) * -α = -(2 * α) by ring,
          Real.rpow_neg hx_pos.le, one_div]
      rwa [h2a] at hr
    have hnat0 : Summable fun n : ℕ ↦ (((n : ℝ) ^ 2 + 4) ^ (-α)) :=
      (summable_nat_add_iff 1).mp hhalf
    have hint : Summable fun m : ℤ ↦ (((m : ℝ) ^ 2 + 4) ^ (-α)) :=
      summable_int_iff_summable_nat_and_neg.mpr
        ⟨by simpa only [Int.cast_natCast] using hnat0,
          by simpa only [Int.cast_neg, Int.cast_natCast, neg_sq] using hnat0⟩
    exact hint.subtype (· ≠ 0)

/-- Closed-form series identity
$\sum_{m \ne 0} c_m^\alpha = (2\kappa^2)^\alpha \sum_{m \ne 0} (m^2 + 4)^{-\alpha}$. -/
theorem tsum_covKernelWeight_rpow (α : ℝ) :
    (∑' m : {m : ℤ // m ≠ 0}, covKernelWeight m.1 ^ α) =
      (2 * sobolevFeatureBound ^ 2) ^ α * ∑' m : {m : ℤ // m ≠ 0}, ((m.1 : ℝ) ^ 2 + 4) ^ (-α) := by
  have hc_pos : 0 < 2 * sobolevFeatureBound ^ 2 :=
    mul_pos two_pos (pow_pos sobolevFeatureBound_pos 2)
  rw [← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  rw [covKernelWeight_eq_of_ne_zero m.2, Real.div_rpow hc_pos.le (by positivity) α,
    div_eq_mul_inv, ← Real.rpow_neg (by positivity)]

/-- Nonzero-mode sum $\sum_{m \ne 0} c_m = \kappa^4 - c_0$. -/
theorem tsum_covKernelWeight_ne_zero :
    (∑' m : {m : ℤ // m ≠ 0}, covKernelWeight m.1) =
      sobolevFeatureBound ^ 4 - covKernelWeight 0 := by
  have h1 : (∑' m : {m : ℤ // m ≠ 0}, covKernelWeight m.1) =
      ∑' m : ℤ, if m = 0 then 0 else covKernelWeight m :=
    (tsum_subtype ({0}ᶜ : Set ℤ) covKernelWeight).trans <|
      tsum_congr fun m ↦ by by_cases hm : m = 0 <;> simp [Set.indicator, hm]
  linarith [h1, summable_covKernelWeight.tsum_eq_add_tsum_ite 0, tsum_covKernelWeight]

/-- Exact Hilbert-scale contraction factor for the doubling map on `PeriodicSobolevRKHS`: for
$\alpha \in [0, 1]$,
$\sup_{m \ne 0} 4^{-m^2} (c_m / c_{2m})^{\alpha / 2} = \frac{1}{4}(8 / 5)^{\alpha / 2}$, attained at
$|m| = 1$. -/
theorem iSup_covKernelScaleRatio {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    (⨆ m : {m : ℤ // m ≠ 0},
        (4 : ℝ) ^ (-(m.1 ^ 2)) * (covKernelWeight m.1 / covKernelWeight (2 * m.1)) ^ (α / 2)) =
      (1 / 4 : ℝ) * (8 / 5 : ℝ) ^ (α / 2) := by
  have : Nonempty {m : ℤ // m ≠ 0} := ⟨⟨1, one_ne_zero⟩⟩
  set Φ : {m : ℤ // m ≠ 0} → ℝ := fun m ↦
    (4 : ℝ) ^ (-(m.1 ^ 2)) * (covKernelWeight m.1 / covKernelWeight (2 * m.1)) ^ (α / 2)
  have hrat (m : {m : ℤ // m ≠ 0}) : covKernelWeight m.1 / covKernelWeight (2 * m.1) =
      (4 * (m.1 : ℝ) ^ 2 + 4) / ((m.1 : ℝ) ^ 2 + 4) := by
    have h2m : 2 * m.1 ≠ 0 := mul_ne_zero two_ne_zero m.2
    have hκ : sobolevFeatureBound ≠ 0 := sobolevFeatureBound_pos.ne'
    have hd1 : (m.1 : ℝ) ^ 2 + 4 ≠ 0 := by positivity
    have hd2 : ((2 * m.1 : ℤ) : ℝ) ^ 2 + 4 ≠ 0 := by positivity
    rw [covKernelWeight_eq_of_ne_zero m.2, covKernelWeight_eq_of_ne_zero h2m]
    push_cast; field_simp [hκ, hd1, hd2]; ring
  have h1_eq : Φ ⟨1, one_ne_zero⟩ = (1 / 4 : ℝ) * (8 / 5 : ℝ) ^ (α / 2) := by
    dsimp only [Φ]; rw [hrat ⟨1, one_ne_zero⟩]; norm_num
  have hle_all (m : {m : ℤ // m ≠ 0}) : Φ m ≤ (1 / 4 : ℝ) * (8 / 5 : ℝ) ^ (α / 2) := by
    dsimp only [Φ]; rw [hrat m]
    by_cases h1 : m.1.natAbs = 1
    · have hm_sq : m.1 ^ 2 = 1 := by
        rcases Int.natAbs_eq m.1 with h | h <;> (rw [h, h1]; norm_num)
      have hmR_sq : (m.1 : ℝ) ^ 2 = 1 := by exact_mod_cast hm_sq
      rw [hm_sq, hmR_sq]; norm_num
    · have hm_ge2 : 2 ≤ m.1.natAbs := by have := Int.natAbs_pos.mpr m.2; omega
      have hm_sq4 : 4 ≤ m.1 ^ 2 := by
        have hle2 : (2 : ℤ) ^ 2 ≤ (m.1.natAbs : ℤ) ^ 2 :=
          pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hm_ge2) 2
        rwa [Int.natAbs_sq, show (2 : ℤ) ^ 2 = 4 by norm_num] at hle2
      have hzpow : (4 : ℝ) ^ (-(m.1 ^ 2)) ≤ 1 / 256 :=
        (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 4) (by omega : -(m.1 ^ 2) ≤ -4)).trans_eq
          (by norm_num)
      have hfrac_le4 : (4 * (m.1 : ℝ) ^ 2 + 4) / ((m.1 : ℝ) ^ 2 + 4) ≤ 4 := by
        rw [div_le_iff₀ (by positivity)]; linarith
      have hrpow_le2 : ((4 * (m.1 : ℝ) ^ 2 + 4) / ((m.1 : ℝ) ^ 2 + 4)) ^ (α / 2) ≤ 2 :=
        (Real.rpow_le_rpow (by positivity) hfrac_le4 (by linarith)).trans <|
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith : α / 2 ≤ 1 / 2)).trans_eq <|
            by rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num,
                  Real.sqrt_sq (by norm_num)]
      calc
        (4 : ℝ) ^ (-(m.1 ^ 2)) * ((4 * (m.1 : ℝ) ^ 2 + 4) / ((m.1 : ℝ) ^ 2 + 4)) ^ (α / 2)
            ≤ (1 / 256 : ℝ) * 2 := mul_le_mul hzpow hrpow_le2 (by positivity) (by norm_num)
        _ ≤ (1 / 4 : ℝ) * 1 := by norm_num
        _ ≤ (1 / 4 : ℝ) * (8 / 5 : ℝ) ^ (α / 2) :=
              mul_le_mul_of_nonneg_left (Real.one_le_rpow (by norm_num) (by linarith)) (by norm_num)
  have hbdd : BddAbove (Set.range Φ) := ⟨(1 / 4 : ℝ) * (8 / 5 : ℝ) ^ (α / 2), by
    rintro _ ⟨m, rfl⟩; exact hle_all m⟩
  exact le_antisymm (ciSup_le hle_all) (h1_eq ▸ le_ciSup hbdd ⟨1, one_ne_zero⟩)

/-- Uniform upper bound $\frac{1}{4}(8 / 5)^{\alpha / 2} \le \frac{1}{\sqrt{10}} < 1$ for
$\alpha \in [0, 1]$, with equality at $\alpha = 1$. -/
theorem covKernelScaleRatio_le_inv_sqrt_ten {α : ℝ} (hα1 : α ≤ 1) :
    (1 / 4 : ℝ) * (8 / 5 : ℝ) ^ (α / 2) ≤ 1 / Real.sqrt 10 ∧ 1 / Real.sqrt 10 < 1 := by
  have hsq10 : (1 / 4 : ℝ) * (8 / 5 : ℝ) ^ (1 / 2 : ℝ) = 1 / Real.sqrt 10 := by
    rw [← Real.sqrt_eq_rpow]
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [mul_pow, div_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8 / 5),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10)]
    norm_num
  exact ⟨hsq10 ▸ mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) (by norm_num),
    (div_lt_one (Real.sqrt_pos.mpr (by norm_num))).mpr (Real.lt_sqrt_of_sq_lt (by norm_num))⟩

/-! ### 3. Positive operator powers, KRR source-bias bound, and RKHS target/source vectors -/

/-- Nonnegative real power $T^p$ of a continuous linear operator via the real continuous
functional calculus (`cfc (· ^ p) T`). -/
abbrev posOpPow {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : H →L[ℝ] H) (p : ℝ) : H →L[ℝ] H :=
  cfc (fun t : ℝ ↦ t ^ p) T

/-- Definitional unfolding of `posOpPow`. -/
theorem posOpPow_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : H →L[ℝ] H) (p : ℝ) : posOpPow T p = cfc (fun t : ℝ ↦ t ^ p) T := rfl

/-- Spectral source-bias estimate for kernel ridge regression on a real Hilbert space: for any
positive operator $T \ge 0$, $\lambda > 0$, $r \in [1/2, 1]$, and $g \in H$,
$\lambda \|(T + \lambda I)^{-1} T^{1/2} T^{r - 1/2} g\| \le \lambda^r \|g\|$. -/
theorem mul_norm_resolvent_inv_sqrt_posOpPow_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {T : H →L[ℝ] H} (hT : T.IsPositive) {lam : ℝ}
    (hlam : 0 < lam) {r : ℝ} (hr_lo : 1 / 2 ≤ r) (hr_hi : r ≤ 1) (g : H) :
    lam * ‖(T.posAddSmulEquiv hT hlam).symm (CFC.sqrt (T : H →L[ℝ] H) (posOpPow T (r - 1 / 2) g))‖
      ≤ lam ^ r * ‖g‖ := by
  have hnn : (0 : H →L[ℝ] H) ≤ T := ContinuousLinearMap.nonneg_iff_isPositive.mpr hT
  have hsa : IsSelfAdjoint T := hT.isSelfAdjoint
  have hspec (t : ℝ) (ht : t ∈ spectrum ℝ T) : 0 ≤ t := spectrum_nonneg_of_nonneg hnn ht
  have hr0 : 0 ≤ r - 1 / 2 := by linarith
  let B : H →L[ℝ] H := cfc (fun t : ℝ ↦ (t + lam)⁻¹) T
  have hB_cont : ContinuousOn (fun t : ℝ ↦ (t + lam)⁻¹) (spectrum ℝ T) :=
    (continuousOn_id.add continuousOn_const).inv₀ fun t ht ↦
      ne_of_gt (add_pos_of_nonneg_of_pos (hspec t ht) hlam)
  have hR_eq (y : H) : (T.posAddSmulEquiv hT hlam).symm y = B y := by
    apply (T.posAddSmulEquiv hT hlam).injective
    rw [(T.posAddSmulEquiv hT hlam).apply_symm_apply, posAddSmulEquiv_apply]
    have hTB : (T + lam • (1 : H →L[ℝ] H)) * B = 1 := by
      have hadd : T + lam • (1 : H →L[ℝ] H) = cfc (fun t : ℝ ↦ t + lam) T := by
        rw [cfc_add_const lam (fun t : ℝ ↦ t) T continuousOn_id hsa, cfc_id' ℝ T hsa,
          Algebra.algebraMap_eq_smul_one]
      rw [hadd, show B = cfc (fun t : ℝ ↦ (t + lam)⁻¹) T from rfl,
        ← cfc_mul (fun t : ℝ ↦ t + lam) (fun t : ℝ ↦ (t + lam)⁻¹) T
          (continuousOn_id.add continuousOn_const) hB_cont, ← cfc_one ℝ T hsa]
      exact cfc_congr fun t ht ↦
        mul_inv_cancel₀ (ne_of_gt (add_pos_of_nonneg_of_pos (hspec t ht) hlam))
    simpa [ContinuousLinearMap.mul_def] using (congrArg (fun L : H →L[ℝ] H ↦ L y) hTB).symm
  let S : H →L[ℝ] H := cfc (fun t : ℝ ↦ (t + lam)⁻¹ * (Real.sqrt t * t ^ (r - 1 / 2))) T
  have hS_eq : B * (CFC.sqrt T * posOpPow T (r - 1 / 2)) = S := by
    rw [show B = cfc (fun t : ℝ ↦ (t + lam)⁻¹) T from rfl,
      CFC.sqrt_eq_real_sqrt T hnn, cfcₙ_eq_cfc, posOpPow_def,
      ← cfc_mul Real.sqrt (fun t : ℝ ↦ t ^ (r - 1 / 2)) T
        Real.continuous_sqrt.continuousOn (Real.continuous_rpow_const hr0).continuousOn,
      ← cfc_mul (fun t : ℝ ↦ (t + lam)⁻¹) (fun t : ℝ ↦ Real.sqrt t * t ^ (r - 1 / 2)) T hB_cont
        (Real.continuous_sqrt.continuousOn.mul (Real.continuous_rpow_const hr0).continuousOn)]
  have hnorm_S : ‖S‖ ≤ lam ^ (r - 1) := by
    refine norm_cfc_le (by positivity) fun t ht ↦ ?_
    rcases eq_or_lt_of_le (hspec t ht) with rfl | ht_pos
    · simp only [zero_add, Real.sqrt_zero, one_div, zero_mul, mul_zero, norm_zero]
      positivity
    · rw [show Real.sqrt t * t ^ (r - 1 / 2) = t ^ r by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add ht_pos]; ring_nf,
        Real.norm_eq_abs, abs_of_pos (by positivity)]
      set u : ℝ := t / lam
      have hu_pos : 0 < u := div_pos ht_pos hlam
      have hu_le : u ^ r ≤ u + 1 := by
        by_cases hu1 : u ≤ 1
        · exact (Real.rpow_le_one hu_pos.le hu1 (by linarith)).trans (by linarith)
        · exact ((Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hu1) hr_hi).trans_eq
            (Real.rpow_one u)).trans (by linarith)
      have ht_eq : t = u * lam := (div_mul_cancel₀ t hlam.ne').symm
      rw [inv_mul_le_iff₀ (by positivity)]
      calc
        t ^ r = u ^ r * lam ^ r := by rw [ht_eq, Real.mul_rpow hu_pos.le hlam.le]
        _ ≤ (u + 1) * lam ^ r := mul_le_mul_of_nonneg_right hu_le (by positivity)
        _ = (t + lam) * (lam⁻¹ * lam ^ r) := by rw [ht_eq]; field_simp
        _ = (t + lam) * lam ^ (r - 1) := by
              rw [← Real.rpow_neg_one, ← Real.rpow_add hlam]; ring_nf
  have happ : (T.posAddSmulEquiv hT hlam).symm (CFC.sqrt T (posOpPow T (r - 1 / 2) g)) = S g := by
    rw [hR_eq, ← hS_eq]; rfl
  rw [happ]
  calc
    lam * ‖S g‖ ≤ lam * (‖S‖ * ‖g‖) := mul_le_mul_of_nonneg_left (S.le_opNorm g) hlam.le
    _ ≤ lam * (lam ^ (r - 1) * ‖g‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hnorm_S (norm_nonneg g)) hlam.le
    _ = (lam ^ (1 : ℝ) * lam ^ (r - 1)) * ‖g‖ := by rw [Real.rpow_one, mul_assoc]
    _ = lam ^ r * ‖g‖ := by rw [← Real.rpow_add hlam]; ring_nf

private lemma cfc_apply_of_hasDerivAt {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {T : H →L[ℝ] H} (hT : IsSelfAdjoint T) {f : ℝ → ℝ} (hf : Continuous f)
    {μ d : ℝ} (hd : HasDerivAt f d μ) {v : H} (hv : T v = μ • v) :
    cfc f T v = f μ • v := by
  set h : ℝ → ℝ := fun t ↦ f t - d * (t - μ)
  have hhμ : h μ = f μ := by simp [h]
  have hh_cont : Continuous h := hf.sub (continuous_const.mul (continuous_id.sub continuous_const))
  have hh_deriv : HasDerivAt h 0 μ := by
    have hsub := hd.sub (((hasDerivAt_id μ).sub_const μ).const_mul d)
    rw [mul_one, sub_self] at hsub
    exact hsub
  have hq_cont : Continuous fun t : ℝ ↦ (h t - h μ) / (t - μ) := by
    rw [continuous_iff_continuousAt]
    intro t
    by_cases ht : t = μ
    · subst ht
      have hupd : Function.update (fun x : ℝ ↦ (h x - h t) / (x - t)) t 0 =
          fun x ↦ (h x - h t) / (x - t) := by
        ext x; by_cases hx : x = t <;> simp [hx]
      simpa only [hupd] using hh_deriv.continuousAt_div
    · exact (hh_cont.continuousAt.sub continuousAt_const).div
        (continuousAt_id.sub continuousAt_const) (sub_ne_zero.mpr ht)
  have hcfc_h : cfc h T v = f μ • v := by
    have hfac := congrArg (fun L : H →L[ℝ] H ↦ L v)
      (TauCeti.cfc_sub_algebraMap_eq_mul h T μ hq_cont.continuousOn hT)
    simp only [sub_apply, ContinuousLinearMap.mul_def, comp_apply,
      Algebra.algebraMap_eq_smul_one, smul_apply, one_def, id_apply, hv, sub_self, map_zero,
      hhμ] at hfac
    exact sub_eq_zero.mp hfac
  have hf_eq : f = fun t : ℝ ↦ h t + d * (t + -μ) := by ext t; dsimp [h]; ring
  have hcfc_f : cfc f T = cfc h T + d • (T + (-μ) • 1) := by
    conv_lhs => rw [hf_eq]
    rw [cfc_add T h (fun t : ℝ ↦ d * (t + -μ)) hh_cont.continuousOn
        (continuous_const.mul (continuous_id.add continuous_const)).continuousOn,
      cfc_const_mul d (fun t : ℝ ↦ t + -μ) T (continuousOn_id.add continuousOn_const),
      cfc_add_const (-μ) (fun t : ℝ ↦ t) T continuousOn_id hT,
      cfc_id' ℝ T hT, Algebra.algebraMap_eq_smul_one]
  rw [hcfc_f, add_apply, smul_apply, add_apply, smul_apply, one_def, id_apply, hcfc_h, hv,
    neg_smul, add_neg_cancel, smul_zero, add_zero]

/-- Diagonal action $\Sigma^p h_m = a_m^p h_m$ of `posOpPow periodicSobolevCovOp p` on
`rkhsSobolevBasis` for $p \ge 0$. -/
@[simp]
theorem posOpPow_periodicSobolevCovOp_rkhsSobolevBasis {p : ℝ} (hp : 0 ≤ p) (m : ℤ) :
    posOpPow periodicSobolevCovOp p (rkhsSobolevBasis m) =
      (sobolevModeWeight m ^ p) • rkhsSobolevBasis m :=
  cfc_apply_of_hasDerivAt isSelfAdjoint_periodicSobolevCovOp (Real.continuous_rpow_const hp)
    (Real.hasDerivAt_rpow_const (p := p) (Or.inl (sobolevModeWeight_pos m).ne'))
    (periodicSobolevCovOp_rkhsSobolevBasis m)

/-- Coefficient of $h_{-2m}$ in the RKHS source vector $g_\star(r)$ for $m \in \mathbb{N}_+$:
$\frac{1}{\sqrt{2}\pi} \frac{4^{-m^2}}{m a_{2m}^r}$. -/
def doublingSourceCoeff (r : ℝ) (m : ℕ+) : ℝ :=
  1 / (Real.sqrt 2 * Real.pi) *
    ((4 : ℝ) ^ (-((m : ℤ) ^ 2)) / ((m : ℝ) * sobolevModeWeight (2 * (m : ℤ)) ^ r))

private lemma summable_doublingSourceCoeff (r : ℝ) :
    Summable fun m : ℕ+ ↦ |doublingSourceCoeff r m| := by
  rw [← Equiv.pnatEquivNat.symm.summable_iff]
  set k : ℕ := ⌈max r 0⌉₊
  have hrk : r ≤ (k : ℝ) := (le_max_left r 0).trans (Nat.le_ceil _)
  have hgeom0 : Summable fun m : ℕ ↦ (m : ℝ) ^ (2 * k) * (1 / 4 : ℝ) ^ m :=
    summable_pow_mul_geometric_of_norm_lt_one (2 * k) (by rw [Real.norm_eq_abs]; norm_num)
  have hgeom1 : Summable fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (2 * k) * (1 / 4 : ℝ) ^ (n + 1) :=
    (summable_nat_add_iff (f := fun m : ℕ ↦ (m : ℝ) ^ (2 * k) * (1 / 4 : ℝ) ^ m) 1).mpr hgeom0
  have hpg := hgeom1.mul_left (1 / (Real.sqrt 2 * Real.pi) * (5 : ℝ) ^ k)
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun n ↦ ?_) hpg
  set m : ℕ := n + 1
  have hm1 : 1 ≤ m := Nat.succ_pos n
  have ha_inv : 1 / sobolevModeWeight (2 * (m : ℤ)) ^ r ≤ (5 : ℝ) ^ k * (m : ℝ) ^ (2 * k) := by
    have ha_eq : sobolevModeWeight (2 * (m : ℤ)) = (1 + 4 * (m : ℝ) ^ 2)⁻¹ := by
      rw [sobolevModeWeight_def, one_div]; push_cast; ring_nf
    rw [ha_eq, one_div, Real.inv_rpow (by positivity), inv_inv]
    have h5m : 1 + 4 * (m : ℝ) ^ 2 ≤ 5 * (m : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      nlinarith
    exact (Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg (m : ℝ)]) hrk).trans <|
      (Real.rpow_natCast _ k).trans_le <|
        (pow_le_pow_left₀ (by positivity) h5m k).trans_eq (by rw [mul_pow, ← pow_mul])
  have hzpow : (4 : ℝ) ^ (-((m : ℤ) ^ 2)) ≤ (1 / 4 : ℝ) ^ m := by
    have hz : -((m : ℤ) ^ 2) ≤ -(m : ℤ) := by
      have : m ≤ m * m := Nat.le_mul_self m
      have hc : (m : ℤ) ≤ (m : ℤ) ^ 2 := by rw [sq]; exact_mod_cast this
      omega
    exact (zpow_le_zpow_right₀ (by norm_num) hz).trans_eq
      (by rw [zpow_neg, zpow_natCast, one_div, inv_pow])
  have hm_div : 1 / (m : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hm1) (by positivity)
  have ha_pos : 0 < sobolevModeWeight (2 * (m : ℤ)) := sobolevModeWeight_pos _
  have har_pos : 0 < sobolevModeWeight (2 * (m : ℤ)) ^ r := Real.rpow_pos_of_pos ha_pos r
  have hval_nn : 0 ≤ doublingSourceCoeff r ⟨m, hm1⟩ := by
    unfold doublingSourceCoeff
    change 0 ≤ 1 / (Real.sqrt 2 * Real.pi) *
      ((4 : ℝ) ^ (-((m : ℤ) ^ 2)) / ((m : ℝ) * sobolevModeWeight (2 * (m : ℤ)) ^ r))
    positivity
  have heq : Equiv.pnatEquivNat.symm n = ⟨m, hm1⟩ := PNat.eq rfl
  dsimp only [Function.comp_def]
  rw [heq, abs_of_nonneg hval_nn]
  change 1 / (Real.sqrt 2 * Real.pi) *
      ((4 : ℝ) ^ (-((m : ℤ) ^ 2)) / ((m : ℝ) * sobolevModeWeight (2 * (m : ℤ)) ^ r)) ≤
    (1 / (Real.sqrt 2 * Real.pi) * (5 : ℝ) ^ k) * ((m : ℝ) ^ (2 * k) * (1 / 4 : ℝ) ^ m)
  rw [show (4 : ℝ) ^ (-((m : ℤ) ^ 2)) / ((m : ℝ) * sobolevModeWeight (2 * (m : ℤ)) ^ r) =
      (4 : ℝ) ^ (-((m : ℤ) ^ 2)) * (1 / sobolevModeWeight (2 * (m : ℤ)) ^ r) * (1 / (m : ℝ)) by
    ring, mul_assoc (1 / (Real.sqrt 2 * Real.pi)) ((5 : ℝ) ^ k)]
  have hc_nn : 0 ≤ 1 / (Real.sqrt 2 * Real.pi) := by positivity
  refine mul_le_mul_of_nonneg_left ?_ hc_nn
  exact (mul_le_mul (mul_le_mul hzpow ha_inv (by positivity) (by positivity))
    hm_div (by positivity) (by positivity)).trans_eq (by ring)

private lemma summable_doublingSourceTerm (r : ℝ) :
    Summable fun m : ℕ+ ↦ doublingSourceCoeff r m • rkhsSobolevBasis (-(2 * (m : ℤ))) :=
  Summable.of_norm <| by
    simpa only [norm_smul, Real.norm_eq_abs, rkhsSobolevBasis.orthonormal.1, mul_one] using
      summable_doublingSourceCoeff r

/-- RKHS source vector
$g_\star(r) := \frac{1}{2} h_0 - \frac{1}{\sqrt{2}\pi} \sum_{m \ge 1}
\frac{4^{-m^2}}{m a_{2m}^r} h_{-2m}$ in `PeriodicSobolevRKHS`. -/
def doublingSourceRKHS (r : ℝ) : PeriodicSobolevRKHS :=
  (1 / 2 : ℝ) • rkhsSobolevBasis 0 -
    ∑' m : ℕ+, doublingSourceCoeff r m • rkhsSobolevBasis (-(2 * (m : ℤ)))

/-- Definitional unfolding of `doublingSourceRKHS`. -/
theorem doublingSourceRKHS_def (r : ℝ) :
    doublingSourceRKHS r =
      (1 / 2 : ℝ) • rkhsSobolevBasis 0 -
        ∑' m : ℕ+, doublingSourceCoeff r m • rkhsSobolevBasis (-(2 * (m : ℤ))) := rfl

/-- RKHS regression target parameter
$w_\star := \frac{1}{2} h_0 - \frac{1}{\sqrt{2}\pi} \sum_{m \ge 1}
\frac{4^{-m^2}}{m \sqrt{a_{2m}}} h_{-2m}$ for the noisy doubling map on `[0, 1)`. -/
def doublingTargetRKHS : PeriodicSobolevRKHS :=
  (1 / 2 : ℝ) • rkhsSobolevBasis 0 -
    ∑' m : ℕ+,
      (1 / (Real.sqrt 2 * Real.pi) *
          ((4 : ℝ) ^ (-((m : ℤ) ^ 2)) /
            ((m : ℝ) * Real.sqrt (sobolevModeWeight (2 * (m : ℤ)))))) •
        rkhsSobolevBasis (-(2 * (m : ℤ)))

/-- Definitional unfolding of `doublingTargetRKHS`. -/
theorem doublingTargetRKHS_def :
    doublingTargetRKHS =
      (1 / 2 : ℝ) • rkhsSobolevBasis 0 -
        ∑' m : ℕ+,
          (1 / (Real.sqrt 2 * Real.pi) *
              ((4 : ℝ) ^ (-((m : ℤ) ^ 2)) /
                ((m : ℝ) * Real.sqrt (sobolevModeWeight (2 * (m : ℤ)))))) •
            rkhsSobolevBasis (-(2 * (m : ℤ))) := rfl

/-- Agreement `doublingTargetRKHS = doublingSourceRKHS (1 / 2)`. -/
theorem doublingTargetRKHS_eq_doublingSourceRKHS_half :
    doublingTargetRKHS = doublingSourceRKHS (1 / 2) := by
  rw [doublingTargetRKHS_def, doublingSourceRKHS_def]
  congr 1; refine tsum_congr fun m ↦ ?_
  rw [doublingSourceCoeff, ← Real.sqrt_eq_rpow]

/-- Pointwise realization of `doublingTargetRKHS`:
$w_\star(x) = \frac{1}{2} - \frac{1}{\pi} \sum_{m \ge 1} \frac{4^{-m^2}}{m} \sin(4\pi m x)$. -/
theorem doublingTargetRKHS_apply (x : Set.Ico (0 : ℝ) 1) :
    doublingTargetRKHS x =
      1 / 2 - (1 / Real.pi) *
        ∑' m : ℕ+, (4 : ℝ) ^ (-((m : ℤ) ^ 2)) / (m : ℝ) *
          Real.sin (4 * Real.pi * (m : ℝ) * (x : ℝ)) := by
  let ev : PeriodicSobolevRKHS →L[ℝ] ℝ := innerSL ℝ (periodicSobolevFeature x)
  have hev (v : PeriodicSobolevRKHS) : v x = ev v := (inner_periodicSobolevFeature_left x v).symm
  rw [doublingTargetRKHS_eq_doublingSourceRKHS_half, hev, doublingSourceRKHS_def, map_sub,
    map_smul, ← hev, rkhsSobolevBasis_zero_apply, smul_eq_mul, mul_one,
    ← ((summable_doublingSourceTerm (1 / 2)).hasSum.mapL ev).tsum_eq, ← tsum_mul_left]
  congr 1
  refine tsum_congr fun m ↦ ?_
  have hm2 : (0 : ℤ) < 2 * (m : ℤ) := mul_pos two_pos (Int.natCast_pos.mpr m.pos)
  rw [map_smul, ← hev, rkhsSobolevBasis_neg_apply hm2, smul_eq_mul, doublingSourceCoeff,
    ← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hsq2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
  have hsqa : Real.sqrt (sobolevModeWeight (2 * (m : ℤ))) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (sobolevModeWeight_pos _)
  rw [show Real.sin (2 * Real.pi * ((2 * (m : ℤ) : ℤ) : ℝ) * (x : ℝ)) =
      Real.sin (4 * Real.pi * (m : ℝ) * (x : ℝ)) by congr 1; push_cast; ring]
  field_simp [hsq2, hsqa]

/-- Well-specifiedness identity `w_★(x) = f_★(x)` identifying `doublingTargetRKHS` pointwise with
`doublingRegression` on `[0, 1)`. -/
theorem doublingTargetRKHS_eq_doublingRegression (x : Set.Ico (0 : ℝ) 1) :
    doublingTargetRKHS x = doublingRegression x := by
  rw [doublingTargetRKHS_apply, doublingRegression_eq_tsum]
  congr 2
  have hsub : (∑' m : ℕ+, (4 : ℝ) ^ (-((m : ℤ) ^ 2)) / (m : ℝ) *
      Real.sin (4 * Real.pi * (m : ℝ) * (x : ℝ))) =
      ∑' m : ↑({0}ᶜ : Set ℕ), (4 : ℝ) ^ (-(m.1 ^ 2 : ℤ)) / (m.1 : ℝ) *
        Real.sin (4 * Real.pi * (m.1 : ℝ) * (x : ℝ)) := by
    let e : ℕ+ ≃ ↑({0}ᶜ : Set ℕ) :=
      { toFun m := ⟨m.1, Set.mem_compl_singleton_iff.mpr m.ne_zero⟩
        invFun m := ⟨m.1, Nat.pos_of_ne_zero (Set.mem_compl_singleton_iff.mp m.2)⟩
        left_inv _ := rfl
        right_inv _ := rfl }
    exact e.tsum_eq fun m : ↑({0}ᶜ : Set ℕ) ↦
      (4 : ℝ) ^ (-(m.1 ^ 2 : ℤ)) / (m.1 : ℝ) * Real.sin (4 * Real.pi * (m.1 : ℝ) * (x : ℝ))
  rw [hsub, tsum_subtype ({0}ᶜ : Set ℕ) (fun m : ℕ ↦
    (4 : ℝ) ^ (-(m ^ 2 : ℤ)) / (m : ℝ) * Real.sin (4 * Real.pi * (m : ℝ) * (x : ℝ)))]
  refine tsum_congr fun m ↦ ?_
  by_cases hm : m = 0 <;> simp [Set.indicator, hm]

/-- Reproducing-property form of well-specifiedness:
$\langle w_\star, \phi(x) \rangle_{\mathcal{H}} = f_\star(x)$ for every $x \in [0, 1)$. -/
theorem inner_doublingTargetRKHS_periodicSobolevFeature (x : Set.Ico (0 : ℝ) 1) :
    ⟪doublingTargetRKHS, periodicSobolevFeature x⟫_ℝ = doublingRegression x := by
  rw [inner_periodicSobolevFeature_right, doublingTargetRKHS_eq_doublingRegression]

/-- Exact squared RKHS norm formula for `doublingSourceRKHS r`:
$\|g_\star(r)\|_{\mathcal{H}}^2 = \frac{1}{4} + \frac{1}{2\pi^2} \sum_{m \ge 1}
\frac{16^{-m^2} (1 + 4 m^2)^{2r}}{m^2}$. -/
theorem norm_doublingSourceRKHS_sq (r : ℝ) :
    ‖doublingSourceRKHS r‖ ^ 2 =
      1 / 4 + 1 / (2 * Real.pi ^ 2) *
        ∑' m : ℕ+,
          (16 : ℝ) ^ (-((m : ℤ) ^ 2)) * (1 + 4 * (m : ℝ) ^ 2) ^ (2 * r) / (m : ℝ) ^ 2 := by
  set s : PeriodicSobolevRKHS :=
    ∑' m : ℕ+, doublingSourceCoeff r m • rkhsSobolevBasis (-(2 * (m : ℤ)))
  have hs_sum := summable_doublingSourceTerm r
  have h0_s : ⟪rkhsSobolevBasis 0, s⟫_ℝ = 0 := by
    change innerSL ℝ (rkhsSobolevBasis 0) s = 0
    rw [← (hs_sum.hasSum.mapL (innerSL ℝ (rkhsSobolevBasis 0))).tsum_eq]
    have hzero (m : ℕ+) :
        innerSL ℝ (rkhsSobolevBasis 0)
          (doublingSourceCoeff r m • rkhsSobolevBasis (-(2 * (m : ℤ)))) = 0 := by
      have hne : (0 : ℤ) ≠ -(2 * (m : ℤ)) := by have := m.pos; omega
      simp [innerSL_apply_apply, orthonormal_iff_ite.mp rkhsSobolevBasis.orthonormal, hne]
    simp_rw [hzero, tsum_zero]
  have hs_s : ⟪s, s⟫_ℝ = ∑' m : ℕ+, doublingSourceCoeff r m ^ 2 := by
    have hrow (m : ℕ+) : ⟪doublingSourceCoeff r m • rkhsSobolevBasis (-(2 * (m : ℤ))), s⟫_ℝ =
        doublingSourceCoeff r m ^ 2 := by
      rw [real_inner_smul_left]
      change doublingSourceCoeff r m * innerSL ℝ (rkhsSobolevBasis (-(2 * (m : ℤ)))) s = _
      rw [← (hs_sum.hasSum.mapL (innerSL ℝ (rkhsSobolevBasis (-(2 * (m : ℤ)))))).tsum_eq]
      have hterm (k : ℕ+) :
          innerSL ℝ (rkhsSobolevBasis (-(2 * (m : ℤ))))
            (doublingSourceCoeff r k • rkhsSobolevBasis (-(2 * (k : ℤ)))) =
          if k = m then doublingSourceCoeff r m else 0 := by
        simp only [map_smul, innerSL_apply_apply,
          orthonormal_iff_ite.mp rkhsSobolevBasis.orthonormal, smul_eq_mul]
        by_cases hkm : k = m
        · subst hkm; simp
        · have hne : -(2 * (m : ℤ)) ≠ -(2 * (k : ℤ)) := fun h ↦ hkm <|
            PNat.eq (Nat.cast_injective (R := ℤ) (by omega : ((k : ℕ) : ℤ) = ((m : ℕ) : ℤ)))
          simp [hkm, hne]
      simp_rw [hterm]; rw [tsum_ite_eq, sq]
    have hL : ⟪s, s⟫_ℝ = innerSL ℝ s s := real_inner_comm s s
    rw [hL, ← (hs_sum.hasSum.mapL (innerSL ℝ s)).tsum_eq]
    exact tsum_congr fun m ↦ by rw [innerSL_apply_apply, real_inner_comm]; exact hrow m
  have hexp : ‖doublingSourceRKHS r‖ ^ 2 = 1 / 4 + ⟪s, s⟫_ℝ := by
    change ‖(1 / 2 : ℝ) • rkhsSobolevBasis 0 - s‖ ^ 2 = 1 / 4 + ⟪s, s⟫_ℝ
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm (rkhsSobolevBasis 0) s, h0_s,
      orthonormal_iff_ite.mp rkhsSobolevBasis.orthonormal]
    norm_num
  rw [hexp, hs_s, ← tsum_mul_left]
  congr 1; refine tsum_congr fun m ↦ ?_
  unfold doublingSourceCoeff
  have ha_eq : sobolevModeWeight (2 * (m : ℤ)) = (1 + 4 * (m : ℝ) ^ 2)⁻¹ := by
    rw [sobolevModeWeight_def, one_div]; push_cast; ring_nf
  have h16 : ((4 : ℝ) ^ (-((m : ℤ) ^ 2))) ^ 2 = (16 : ℝ) ^ (-((m : ℤ) ^ 2)) := by
    rw [← zpow_natCast _ 2, ← zpow_mul,
      show -((m : ℤ) ^ 2) * ((2 : ℕ) : ℤ) = (2 : ℤ) * -((m : ℤ) ^ 2) by omega, zpow_mul]
    norm_num
  have har : (sobolevModeWeight (2 * (m : ℤ)) ^ r) ^ 2 =
      ((1 + 4 * (m : ℝ) ^ 2) ^ (2 * r))⁻¹ := by
    rw [ha_eq, Real.inv_rpow (by positivity), inv_pow, ← Real.rpow_natCast _ 2,
      ← Real.rpow_mul (by positivity), mul_comm r]
    norm_num
  rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num), div_pow, mul_pow, h16, har]
  field_simp

/-- Exact squared RKHS norm formula for `doublingTargetRKHS`:
$\|w_\star\|_{\mathcal{H}}^2 = \frac{1}{4} + \frac{1}{2\pi^2} \sum_{m \ge 1}
\frac{16^{-m^2} (1 + 4 m^2)}{m^2}$. -/
theorem norm_doublingTargetRKHS_sq :
    ‖doublingTargetRKHS‖ ^ 2 =
      1 / 4 + 1 / (2 * Real.pi ^ 2) *
        ∑' m : ℕ+, (16 : ℝ) ^ (-((m : ℤ) ^ 2)) * (1 + 4 * (m : ℝ) ^ 2) / (m : ℝ) ^ 2 := by
  rw [doublingTargetRKHS_eq_doublingSourceRKHS_half, norm_doublingSourceRKHS_sq]
  congr 2; refine tsum_congr fun m ↦ ?_
  rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one]

/-- Exact source-condition identity $\Sigma^{r - 1/2} g_\star(r) = w_\star$ for every
$r \ge 1 / 2$. -/
theorem posOpPow_periodicSobolevCovOp_doublingSourceRKHS {r : ℝ} (hr : 1 / 2 ≤ r) :
    posOpPow periodicSobolevCovOp (r - 1 / 2) (doublingSourceRKHS r) = doublingTargetRKHS := by
  have hp : 0 ≤ r - 1 / 2 := by linarith
  rw [doublingTargetRKHS_eq_doublingSourceRKHS_half, doublingSourceRKHS_def,
    doublingSourceRKHS_def, map_sub, map_smul,
    posOpPow_periodicSobolevCovOp_rkhsSobolevBasis hp 0, sobolevModeWeight_zero,
    Real.one_rpow, one_smul,
    ← ((summable_doublingSourceTerm r).hasSum.mapL
      (posOpPow periodicSobolevCovOp (r - 1 / 2))).tsum_eq]
  congr 1
  refine tsum_congr fun m ↦ ?_
  rw [map_smul, posOpPow_periodicSobolevCovOp_rkhsSobolevBasis hp, smul_smul]
  congr 1
  unfold doublingSourceCoeff
  have ha_pos : 0 < sobolevModeWeight (2 * (m : ℤ)) := sobolevModeWeight_pos _
  have hpow : sobolevModeWeight (2 * (m : ℤ)) ^ (r - 1 / 2) =
      (sobolevModeWeight (2 * (m : ℤ)) ^ (1 / 2 : ℝ))⁻¹ * sobolevModeWeight (2 * (m : ℤ)) ^ r := by
    rw [← Real.rpow_neg ha_pos.le, ← Real.rpow_add ha_pos]
    congr 1; ring
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.ne_zero
  have hr_ne : sobolevModeWeight (2 * (m : ℤ)) ^ r ≠ 0 := (Real.rpow_pos_of_pos ha_pos r).ne'
  have h12_ne : sobolevModeWeight (2 * (m : ℤ)) ^ (1 / 2 : ℝ) ≠ 0 :=
    (Real.rpow_pos_of_pos ha_pos _).ne'
  rw [sobolevModeWeight_neg, hpow]
  field_simp [hm_ne, hr_ne, h12_ne]

end Papers.arxiv_2610_13916
