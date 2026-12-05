module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfredo Alegría, John Gómez, Jorge Mateu,
   Ronny Vallejos, "Effective Sample Size for Functional Spatial Data", arXiv:2601.20812 (v1),
   https://arxiv.org/abs/2601.20812. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_20812.EffectiveSampleSize

import Mathlib.Analysis.Normed.Group.Tannery

/-!
# FAR(1) Autoregressive Operator, Mercer Kernel Realization, and Stationary Process

Formalization of the Hilbert-space Functional Autoregressive operator $\Psi$, its Mercer integral
kernel realization $\Psi(\chi)(t) = \int_0^1 \psi(t, s) \chi(s)\,\mathrm{d}s$, and the modal
variance and lag-$h$ trace-covariogram identities for stationary $\mathrm{FAR}(1)$ processes from
Section 3 (`sec:results`, Subsection 3.3) of:

- Alfredo Alegría, John Gómez, Jorge Mateu, and Ronny Vallejos,
  *Effective Sample Size for Functional Spatial Data*, `arXiv:2601.20812v1` (2026).

## Main declarations (in `Papers.arxiv_2601_20812`)

- `memℓp_mul_bounded`, `lpDiagCLM`, `lpDiagCLM_apply`, `far1Operator`, `far1Operator_apply`,
  `far1Operator_apply_basis`, `inner_far1Operator_eq_tsum`, `inner_far1Operator_self`,
  `far1Operator_inner_nonneg`, `far1Operator_isSelfAdjoint`, `norm_far1Operator_le`,
  `norm_far1Operator_lt_one`, `iterate_far1Operator_apply_basis`:
  bounded self-adjoint positive autoregressive operator $\Psi : \mathcal{H} \to_L \mathcal{H}$ on
  `FunctionalSpace = Lp ℝ 2 unitIntervalMeas` diagonalized by an orthonormal eigenbasis
  $\{\varphi_k\}_{k \in \mathbb{N}}$ with $0 \le \lambda_k \le M < 1$.
- `mercerKernel`, `mercerKernel_apply`, `mercerKernel_symm`,
  `kernelIntegralCLM_mercerKernel_eq_far1Operator`:
  continuous symmetric positive Mercer kernel
  $\psi(t, s) = \sum_{k=0}^\infty \lambda_k \varphi_k(t) \varphi_k(s)$ and identification of its
  Hilbert–Schmidt integral operator `kernelIntegralCLM (mercerKernel ...)` with `far1Operator`.
- `FAR1Process`, `FAR1Process.modal_ar1_recursion`, `FAR1Process.modal_second_moment`,
  `FAR1Process.modal_lag_cov`, `FAR1Process.expected_inner_operator_self`,
  `FAR1Process.traceCov_eq_tsum`, `FAR1Process.traceCov_one_eq_tsum`:
  stationary `FunctionalSpace`-valued $\mathrm{FAR}(1)$ process $\chi_{n+1} = \Psi(\chi_n) +
  \epsilon_{n+1}$, proving modal AR(1) variance $\eta_k^2 / (1 - \lambda_k^2)$ and geometric
  trace-covariogram decay $\sigma_{\mathrm{tr}}(h) = \sum_{k=0}^\infty \lambda_k^h
  \frac{\eta_k^2}{1 - \lambda_k^2}$.

## Source correspondence (`main.tex`, lines 440–497)

- Subsection 3.3 (lines 447–497): `far1Operator`, `mercerKernel`,
  `kernelIntegralCLM_mercerKernel_eq_far1Operator`, `FAR1Process`,
  `FAR1Process.modal_second_moment`, `FAR1Process.modal_lag_cov`,
  `FAR1Process.expected_inner_operator_self`, `FAR1Process.traceCov_eq_tsum`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_20812

open MeasureTheory Filter Topology Finset
open scoped ENNReal InnerProductSpace BigOperators

/-! ### Hilbert-space FAR(1) operator and Mercer integral kernel realization -/

section FAR1OperatorAndMercer

/-- Bounded coordinatewise multiplication preserves $\ell^2(\mathbb{N}, \mathbb{R})$ membership. -/
theorem memℓp_mul_bounded (lam : ℕ → ℝ) {M : ℝ} (hlam : ∀ k, |lam k| ≤ M)
    (x : lp (fun _ : ℕ ↦ ℝ) 2) : Memℓp (fun k ↦ lam k * x k) 2 := by
  have h2pos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  rw [memℓp_gen_iff h2pos]
  have hx : Summable (fun k : ℕ ↦ ‖x k‖ ^ (2 : ℝ≥0∞).toReal) :=
    (memℓp_gen_iff h2pos).1 (lp.memℓp x)
  have hx2 : Summable (fun k : ℕ ↦ x k ^ 2) := by
    simpa [Real.norm_eq_abs, sq_abs] using hx
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) (hx2.mul_left (M ^ 2))
  simp only [Real.norm_eq_abs, ENNReal.toReal_ofNat]
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
  have hmul : (lam k * x k) ^ 2 = lam k ^ 2 * x k ^ 2 := mul_pow (lam k) (x k) 2
  rw [hmul]
  exact mul_le_mul_of_nonneg_right (by nlinarith [abs_le.1 (hlam k)]) (sq_nonneg _)

/-- Bounded diagonal multiplication operator on $\ell^2(\mathbb{N}, \mathbb{R})$ with multipliers
`lam : ℕ → ℝ` uniformly bounded by `|lam k| ≤ M`. -/
noncomputable def lpDiagCLM (lam : ℕ → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hlam : ∀ k, |lam k| ≤ M) :
    lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun k ↦ lam k * x k, memℓp_mul_bounded lam hlam x⟩
      map_add' := fun x y ↦ by ext k; exact mul_add (lam k) (x k) (y k)
      map_smul' := fun c x ↦ by ext k; simp; ring }
    M
    (fun x ↦ by
      rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (mul_nonneg hM (norm_nonneg x))]
      refine Real.sqrt_le_sqrt ?_
      let y : lp (fun _ : ℕ ↦ ℝ) 2 := ⟨fun k ↦ lam k * x k, memℓp_mul_bounded lam hlam x⟩
      change ‖y‖ ^ 2 ≤ (M * ‖x‖) ^ 2
      rw [mul_pow, ← real_inner_self_eq_norm_sq y, ← real_inner_self_eq_norm_sq x,
        lp.inner_eq_tsum, lp.inner_eq_tsum, ← tsum_mul_left]
      have hy : Summable (fun k : ℕ ↦ ⟪y k, y k⟫_ℝ) := lp.summable_inner y y
      have hx : Summable (fun k : ℕ ↦ M ^ 2 * ⟪x k, x k⟫_ℝ) :=
        (lp.summable_inner x x).mul_left (M ^ 2)
      refine Summable.tsum_le_tsum (fun k ↦ ?_) hy hx
      simp only [RCLike.inner_apply, conj_trivial, y]
      have hlam2 : lam k ^ 2 ≤ M ^ 2 := by nlinarith [abs_le.1 (hlam k)]
      calc lam k * x k * (lam k * x k)
          = lam k ^ 2 * (x k * x k) := by ring
        _ ≤ M ^ 2 * (x k * x k) :=
            mul_le_mul_of_nonneg_right hlam2 (mul_self_nonneg (x k)))

/-- Entrywise evaluation of `lpDiagCLM`. -/
@[simp, grind =]
theorem lpDiagCLM_apply (lam : ℕ → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hlam : ∀ k, |lam k| ≤ M) (x : lp (fun _ : ℕ ↦ ℝ) 2) (k : ℕ) :
    lpDiagCLM lam hM hlam x k = lam k * x k := by
  simp [lpDiagCLM]

/-- Bounded self-adjoint positive linear operator $\Psi : \mathcal{H} \to_L \mathcal{H}$ on
`FunctionalSpace = Lp ℝ 2 unitIntervalMeas` diagonalized by an orthonormal basis
$\{\varphi_k\}_{k \in \mathbb{N}}$ with eigenvalues $\lambda_k$ satisfying
$0 \le \lambda_k \le M$. -/
noncomputable def far1Operator (φ : HilbertBasis ℕ ℝ FunctionalSpace) (lam : ℕ → ℝ)
    {M : ℝ} (hlam_nn : ∀ k, 0 ≤ lam k) (hlam_le : ∀ k, lam k ≤ M) :
    FunctionalSpace →L[ℝ] FunctionalSpace :=
  (φ.repr.symm : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] FunctionalSpace).comp
    ((lpDiagCLM lam ((hlam_nn 0).trans (hlam_le 0)) fun k ↦
      (abs_of_nonneg (hlam_nn k)).symm ▸ hlam_le k).comp
      (φ.repr : FunctionalSpace →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2))

/-- Application formula for `far1Operator`. -/
theorem far1Operator_apply (φ : HilbertBasis ℕ ℝ FunctionalSpace) (lam : ℕ → ℝ)
    {M : ℝ} (hlam_nn : ∀ k, 0 ≤ lam k) (hlam_le : ∀ k, lam k ≤ M)
    (f : FunctionalSpace) :
    far1Operator φ lam hlam_nn hlam_le f =
      φ.repr.symm ((lpDiagCLM lam ((hlam_nn 0).trans (hlam_le 0)) fun j ↦
        (abs_of_nonneg (hlam_nn j)).symm ▸ hlam_le j) (φ.repr f)) := rfl

/-- Eigenvalue action of `far1Operator` on the orthonormal eigenbasis:
$\Psi(\varphi_k) = \lambda_k \varphi_k$. -/
theorem far1Operator_apply_basis (φ : HilbertBasis ℕ ℝ FunctionalSpace) (lam : ℕ → ℝ)
    {M : ℝ} (hlam_nn : ∀ k, 0 ≤ lam k) (hlam_le : ∀ k, lam k ≤ M) (k : ℕ) :
    far1Operator φ lam hlam_nn hlam_le (φ k) = lam k • φ k := by
  have hcoord : (lpDiagCLM lam ((hlam_nn 0).trans (hlam_le 0)) fun j ↦
      (abs_of_nonneg (hlam_nn j)).symm ▸ hlam_le j) (φ.repr (φ k)) =
      lam k • φ.repr (φ k) := by
    ext j
    simp only [lpDiagCLM_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      HilbertBasis.repr_self, lp.single_apply]
    by_cases hj : j = k
    · subst hj; simp
    · simp [hj]
  rw [far1Operator_apply, hcoord, map_smul, φ.repr.symm_apply_apply]

/-- Inner-product spectral series for `far1Operator`:
$\langle \Psi f, g \rangle = \sum_{k=0}^\infty \lambda_k \langle f, \varphi_k \rangle
\langle g, \varphi_k \rangle$. -/
theorem inner_far1Operator_eq_tsum (φ : HilbertBasis ℕ ℝ FunctionalSpace) (lam : ℕ → ℝ)
    {M : ℝ} (hlam_nn : ∀ k, 0 ≤ lam k) (hlam_le : ∀ k, lam k ≤ M)
    (f g : FunctionalSpace) :
    ⟪far1Operator φ lam hlam_nn hlam_le f, g⟫_ℝ =
      ∑' k : ℕ, lam k * ⟪f, φ k⟫_ℝ * ⟪g, φ k⟫_ℝ := by
  have hinner : ⟪far1Operator φ lam hlam_nn hlam_le f, g⟫_ℝ =
      ⟪(lpDiagCLM lam ((hlam_nn 0).trans (hlam_le 0)) fun j ↦
        (abs_of_nonneg (hlam_nn j)).symm ▸ hlam_le j) (φ.repr f), φ.repr g⟫_ℝ := by
    rw [far1Operator_apply, ← φ.repr.inner_map_map, φ.repr.apply_symm_apply]
  rw [hinner, lp.inner_eq_tsum]
  refine tsum_congr fun k ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, lpDiagCLM_apply, φ.repr_apply_apply]
  rw [real_inner_comm (φ k) f, real_inner_comm (φ k) g]
  ring

/-- Quadratic-form spectral series for `far1Operator`:
$\langle \Psi f, f \rangle = \sum_{k=0}^\infty \lambda_k \langle f, \varphi_k \rangle^2$. -/
theorem inner_far1Operator_self (φ : HilbertBasis ℕ ℝ FunctionalSpace) (lam : ℕ → ℝ)
    {M : ℝ} (hlam_nn : ∀ k, 0 ≤ lam k) (hlam_le : ∀ k, lam k ≤ M)
    (f : FunctionalSpace) :
    ⟪far1Operator φ lam hlam_nn hlam_le f, f⟫_ℝ =
      ∑' k : ℕ, lam k * ⟪f, φ k⟫_ℝ ^ 2 := by
  rw [inner_far1Operator_eq_tsum]
  refine tsum_congr fun k ↦ ?_
  ring

/-- Positivity of `far1Operator`: $\langle \Psi f, f \rangle \ge 0$ for all $f \in \mathcal{H}$. -/
theorem far1Operator_inner_nonneg (φ : HilbertBasis ℕ ℝ FunctionalSpace) (lam : ℕ → ℝ)
    {M : ℝ} (hlam_nn : ∀ k, 0 ≤ lam k) (hlam_le : ∀ k, lam k ≤ M)
    (f : FunctionalSpace) :
    0 ≤ ⟪far1Operator φ lam hlam_nn hlam_le f, f⟫_ℝ := by
  rw [inner_far1Operator_self]
  exact tsum_nonneg fun k ↦ mul_nonneg (hlam_nn k) (sq_nonneg _)

/-- Self-adjointness of `far1Operator`: $\Psi^* = \Psi$. -/
theorem far1Operator_isSelfAdjoint (φ : HilbertBasis ℕ ℝ FunctionalSpace) (lam : ℕ → ℝ)
    {M : ℝ} (hlam_nn : ∀ k, 0 ≤ lam k) (hlam_le : ∀ k, lam k ≤ M) :
    (far1Operator φ lam hlam_nn hlam_le).adjoint = far1Operator φ lam hlam_nn hlam_le := by
  refine ((ContinuousLinearMap.eq_adjoint_iff
    (far1Operator φ lam hlam_nn hlam_le) (far1Operator φ lam hlam_nn hlam_le)).2 fun f g ↦ ?_).symm
  rw [inner_far1Operator_eq_tsum,
    show ⟪f, far1Operator φ lam hlam_nn hlam_le g⟫_ℝ =
      ⟪far1Operator φ lam hlam_nn hlam_le g, f⟫_ℝ from real_inner_comm _ _,
    inner_far1Operator_eq_tsum]
  refine tsum_congr fun k ↦ ?_
  ring

/-- Operator norm bound $\|\Psi\| \le M$ for `far1Operator`. -/
theorem norm_far1Operator_le (φ : HilbertBasis ℕ ℝ FunctionalSpace) (lam : ℕ → ℝ)
    {M : ℝ} (hlam_nn : ∀ k, 0 ≤ lam k) (hlam_le : ∀ k, lam k ≤ M) :
    ‖far1Operator φ lam hlam_nn hlam_le‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound _ ((hlam_nn 0).trans (hlam_le 0)) fun f ↦ ?_
  rw [far1Operator_apply, φ.repr.symm.norm_map]
  calc ‖(lpDiagCLM lam _ _) (φ.repr f)‖
      ≤ ‖lpDiagCLM lam ((hlam_nn 0).trans (hlam_le 0))
          (fun k ↦ (abs_of_nonneg (hlam_nn k)).symm ▸ hlam_le k)‖ * ‖φ.repr f‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ M * ‖φ.repr f‖ :=
        mul_le_mul_of_nonneg_right
          (LinearMap.mkContinuous_norm_le _ ((hlam_nn 0).trans (hlam_le 0)) _)
          (norm_nonneg _)
    _ = M * ‖f‖ := by rw [φ.repr.norm_map]

/-- Strict contraction property $\|\Psi\| < 1$ whenever $M < 1$. -/
theorem norm_far1Operator_lt_one (φ : HilbertBasis ℕ ℝ FunctionalSpace) (lam : ℕ → ℝ)
    {M : ℝ} (hlam_nn : ∀ k, 0 ≤ lam k) (hlam_le : ∀ k, lam k ≤ M) (hM : M < 1) :
    ‖far1Operator φ lam hlam_nn hlam_le‖ < 1 :=
  (norm_far1Operator_le φ lam hlam_nn hlam_le).trans_lt hM

/-- Iterates of `far1Operator` on basis functions:
$\Psi^h(\varphi_k) = \lambda_k^h \varphi_k$ for all $h, k \in \mathbb{N}$. -/
theorem iterate_far1Operator_apply_basis (φ : HilbertBasis ℕ ℝ FunctionalSpace) (lam : ℕ → ℝ)
    {M : ℝ} (hlam_nn : ∀ k, 0 ≤ lam k) (hlam_le : ∀ k, lam k ≤ M) (h k : ℕ) :
    ((far1Operator φ lam hlam_nn hlam_le)^[h]) (φ k) = (lam k ^ h) • φ k := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Function.iterate_succ_apply', ih, map_smul, far1Operator_apply_basis, ← mul_smul,
      pow_succ]

/-- Continuous symmetric Mercer kernel
$\psi(t, s) = \sum_{k=0}^\infty \lambda_k \varphi_k(t) \varphi_k(s)$ on $[0, 1] \times [0, 1]$
generated by uniformly bounded continuous eigenfunctions $\varphi_k \in C([0, 1], \mathbb{R})$
and summable eigenvalues $\lambda_k \ge 0$. -/
noncomputable def mercerKernel (φC : ℕ → C(Set.Icc (0 : ℝ) 1, ℝ)) (lam : ℕ → ℝ)
    {B : ℝ} (hB : 0 ≤ B) (hφ_bd : ∀ k t, |φC k t| ≤ B)
    (hlam_nn : ∀ k, 0 ≤ lam k) (hlam_sum : Summable lam) :
    C(Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, ℝ) where
  toFun p := ∑' k : ℕ, lam k * φC k p.1 * φC k p.2
  continuous_toFun := by
    refine continuous_tsum (fun k ↦ by fun_prop) (hlam_sum.mul_right (B ^ 2)) fun k p ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hlam_nn k)]
    have hprod : |φC k p.1| * |φC k p.2| ≤ B ^ 2 := by
      rw [sq]
      exact mul_le_mul (hφ_bd k p.1) (hφ_bd k p.2) (abs_nonneg _) hB
    calc lam k * |φC k p.1| * |φC k p.2|
        = lam k * (|φC k p.1| * |φC k p.2|) := by ring
      _ ≤ lam k * B ^ 2 := mul_le_mul_of_nonneg_left hprod (hlam_nn k)

/-- Pointwise evaluation of `mercerKernel`. -/
@[simp, grind =]
theorem mercerKernel_apply (φC : ℕ → C(Set.Icc (0 : ℝ) 1, ℝ)) (lam : ℕ → ℝ)
    {B : ℝ} (hB : 0 ≤ B) (hφ_bd : ∀ k t, |φC k t| ≤ B)
    (hlam_nn : ∀ k, 0 ≤ lam k) (hlam_sum : Summable lam)
    (t s : Set.Icc (0 : ℝ) 1) :
    mercerKernel φC lam hB hφ_bd hlam_nn hlam_sum (t, s) =
      ∑' k : ℕ, lam k * φC k t * φC k s := rfl

/-- Symmetry $\psi(t, s) = \psi(s, t)$ of `mercerKernel`. -/
theorem mercerKernel_symm (φC : ℕ → C(Set.Icc (0 : ℝ) 1, ℝ)) (lam : ℕ → ℝ)
    {B : ℝ} (hB : 0 ≤ B) (hφ_bd : ∀ k t, |φC k t| ≤ B)
    (hlam_nn : ∀ k, 0 ≤ lam k) (hlam_sum : Summable lam)
    (t s : Set.Icc (0 : ℝ) 1) :
    mercerKernel φC lam hB hφ_bd hlam_nn hlam_sum (t, s) =
      mercerKernel φC lam hB hφ_bd hlam_nn hlam_sum (s, t) := by
  simp only [mercerKernel_apply]
  refine tsum_congr fun k ↦ ?_
  ring

/-- Mercer integral operator realization: when the continuous eigenfunctions $\varphi_k$
represent the orthonormal Hilbert basis `φ` in $L^2([0, 1])$, the integral operator
$T_\psi(f)(t) = \int_0^1 \psi(t, s) f(s)\,\mathrm{d}s$ equals `far1Operator φ lam hlam_nn hlam_le`.
-/
theorem kernelIntegralCLM_mercerKernel_eq_far1Operator
    (φ : HilbertBasis ℕ ℝ FunctionalSpace)
    (φC : ℕ → C(Set.Icc (0 : ℝ) 1, ℝ)) (lam : ℕ → ℝ)
    {B M : ℝ} (hB : 0 ≤ B) (hφ_bd : ∀ k t, |φC k t| ≤ B)
    (hφ_rep : ∀ k : ℕ, (φ k : Set.Icc (0 : ℝ) 1 → ℝ) =ᵐ[unitIntervalMeas] φC k)
    (hlam_nn : ∀ k, 0 ≤ lam k) (hlam_le : ∀ k, lam k ≤ M) (hlam_sum : Summable lam) :
    kernelIntegralCLM (mercerKernel φC lam hB hφ_bd hlam_nn hlam_sum) =
      far1Operator φ lam hlam_nn hlam_le := by
  refine ContinuousLinearMap.ext fun f ↦ ext_inner_right ℝ fun g ↦ ?_
  rw [inner_kernelIntegralCLM_eq, inner_far1Operator_eq_tsum]
  let S : ℝ := (∑' k : ℕ, lam k) * B ^ 2
  have hS_nn : 0 ≤ S := mul_nonneg (tsum_nonneg hlam_nn) (sq_nonneg B)
  have hterm_summ : ∀ t s : Set.Icc (0 : ℝ) 1,
      Summable (fun k : ℕ ↦ lam k * φC k t * φC k s) := fun t s ↦
    Summable.of_norm_bounded (hlam_sum.mul_right (B ^ 2)) fun k ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hlam_nn k)]
      have hprod : |φC k t| * |φC k s| ≤ B ^ 2 := by
        rw [sq]
        exact mul_le_mul (hφ_bd k t) (hφ_bd k s) (abs_nonneg _) hB
      calc lam k * |φC k t| * |φC k s|
          = lam k * (|φC k t| * |φC k s|) := by ring
        _ ≤ lam k * B ^ 2 := mul_le_mul_of_nonneg_left hprod (hlam_nn k)
  have hkernel_bd : ∀ t s : Set.Icc (0 : ℝ) 1,
      |mercerKernel φC lam hB hφ_bd hlam_nn hlam_sum (t, s)| ≤ S := fun t s ↦ by
    rw [mercerKernel_apply]
    calc |∑' k : ℕ, lam k * φC k t * φC k s|
        ≤ ∑' k : ℕ, ‖lam k * φC k t * φC k s‖ := norm_tsum_le_tsum_norm (hterm_summ t s).norm
      _ ≤ ∑' k : ℕ, lam k * B ^ 2 :=
          Summable.tsum_le_tsum (fun k ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hlam_nn k)]
            have hprod : |φC k t| * |φC k s| ≤ B ^ 2 := by
              rw [sq]
              exact mul_le_mul (hφ_bd k t) (hφ_bd k s) (abs_nonneg _) hB
            calc lam k * |φC k t| * |φC k s|
                = lam k * (|φC k t| * |φC k s|) := by ring
              _ ≤ lam k * B ^ 2 := mul_le_mul_of_nonneg_left hprod (hlam_nn k))
            (hterm_summ t s).norm (hlam_sum.mul_right (B ^ 2))
      _ = S := tsum_mul_right
  have hf1 : Integrable (f : Set.Icc (0 : ℝ) 1 → ℝ) unitIntervalMeas :=
    (Lp.memLp f).integrable one_le_two
  have hg1 : Integrable (g : Set.Icc (0 : ℝ) 1 → ℝ) unitIntervalMeas :=
    (Lp.memLp g).integrable one_le_two
  have habs_inner : ∀ (h : FunctionalSpace) (k : ℕ), |⟪h, φ k⟫_ℝ| ≤ ‖h‖ := fun h k ↦ by
    have hb := norm_inner_le_norm (𝕜 := ℝ) h (φ k)
    rwa [Real.norm_eq_abs, φ.orthonormal.1 k, mul_one] at hb
  have hinner_prod : ∀ (h : FunctionalSpace) (k : ℕ),
      (∫ u : Set.Icc (0 : ℝ) 1, φC k u * h u ∂unitIntervalMeas) = ⟪h, φ k⟫_ℝ := fun h k ↦ by
    rw [real_inner_comm, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hφ_rep k] with u hu
    rw [hu, RCLike.inner_apply, conj_trivial, mul_comm]
  have hinner_u : ∀ t : Set.Icc (0 : ℝ) 1,
      (∫ u : Set.Icc (0 : ℝ) 1,
        mercerKernel φC lam hB hφ_bd hlam_nn hlam_sum (t, u) * f u ∂unitIntervalMeas) =
      ∑' k : ℕ, lam k * φC k t * ⟪f, φ k⟫_ℝ := fun t ↦ by
    let F : ℕ → Set.Icc (0 : ℝ) 1 → ℝ :=
      fun N u ↦ ∑ k ∈ Finset.range N, (lam k * φC k t) * (φC k u * f u)
    have hF_int : ∀ N, Integrable (F N) unitIntervalMeas ∧
        (∫ u, F N u ∂unitIntervalMeas) =
          ∑ k ∈ Finset.range N, (lam k * φC k t) * ⟪f, φ k⟫_ℝ := by
      intro N
      induction N with
      | zero => simp [F]
      | succ N ih =>
        have hk_int : Integrable (fun u ↦ (lam N * φC N t) * (φC N u * f u)) unitIntervalMeas :=
          (memLp_one_iff_integrable.1
            (((φC N).memLp (p := 2) (μ := unitIntervalMeas) ℝ).mul (Lp.memLp f))).const_mul _
        simp_rw [F, Finset.sum_range_succ]
        refine ⟨ih.1.add hk_int, ?_⟩
        rw [integral_add ih.1 hk_int, ih.2, integral_const_mul, hinner_prod f N]
    have hF_bd : ∀ N u, ‖F N u‖ ≤ S * |f u| := fun N u ↦ by
      rw [Real.norm_eq_abs]
      calc |F N u|
          ≤ ∑ k ∈ Finset.range N, |(lam k * φC k t) * (φC k u * f u)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.range N, (lam k * B ^ 2) * |f u| :=
            Finset.sum_le_sum fun k _ ↦ by
              rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (hlam_nn k)]
              have hprod : |φC k t| * |φC k u| ≤ B ^ 2 := by
                rw [sq]
                exact mul_le_mul (hφ_bd k t) (hφ_bd k u) (abs_nonneg _) hB
              calc lam k * |φC k t| * (|φC k u| * |f u|)
                  = (lam k * (|φC k t| * |φC k u|)) * |f u| := by ring
                _ ≤ (lam k * B ^ 2) * |f u| :=
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod (hlam_nn k))
                      (abs_nonneg _)
        _ = (∑ k ∈ Finset.range N, lam k * B ^ 2) * |f u| := (Finset.sum_mul _ _ _).symm
        _ ≤ S * |f u| :=
            mul_le_mul_of_nonneg_right
              ((Summable.sum_le_tsum (Finset.range N)
                (fun k _ ↦ mul_nonneg (hlam_nn k) (sq_nonneg B))
                (hlam_sum.mul_right (B ^ 2))).trans_eq tsum_mul_right)
              (abs_nonneg _)
    have hF_lim : ∀ᵐ u ∂unitIntervalMeas, Tendsto (fun N ↦ F N u) atTop
        (𝓝 (mercerKernel φC lam hB hφ_bd hlam_nn hlam_sum (t, u) * f u)) := by
      refine .of_forall fun u ↦ ?_
      rw [mercerKernel_apply, ← (hterm_summ t u).tsum_mul_right]
      have hterm_u : Summable (fun k : ℕ ↦ (lam k * φC k t) * (φC k u * f u)) :=
        ((hterm_summ t u).mul_right (f u)).congr fun k ↦ by ring
      rw [show (∑' k : ℕ, lam k * φC k t * φC k u * f u) =
          ∑' k : ℕ, (lam k * φC k t) * (φC k u * f u) from tsum_congr fun k ↦ by ring]
      exact hterm_u.hasSum.tendsto_sum_nat
    have htend := tendsto_integral_of_dominated_convergence (fun u ↦ S * |f u|)
      (fun N ↦ (hF_int N).1.aestronglyMeasurable) (hf1.abs.const_mul S)
      (fun N ↦ .of_forall (hF_bd N)) hF_lim
    simp_rw [(hF_int _).2] at htend
    have hsumm_out : Summable (fun k : ℕ ↦ (lam k * φC k t) * ⟪f, φ k⟫_ℝ) :=
      Summable.of_norm_bounded (hlam_sum.mul_right (B * ‖f‖)) fun k ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hlam_nn k)]
        calc lam k * |φC k t| * |⟪f, φ k⟫_ℝ|
            ≤ lam k * B * ‖f‖ :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hφ_bd k t) (hlam_nn k))
                (habs_inner f k) (abs_nonneg _) (mul_nonneg (hlam_nn k) hB)
          _ = lam k * (B * ‖f‖) := by ring
    exact tendsto_nhds_unique htend hsumm_out.hasSum.tendsto_sum_nat
  simp_rw [hinner_u]
  let G : ℕ → Set.Icc (0 : ℝ) 1 → ℝ :=
    fun N t ↦ ∑ k ∈ Finset.range N, (lam k * ⟪f, φ k⟫_ℝ) * (φC k t * g t)
  have hG_int : ∀ N, Integrable (G N) unitIntervalMeas ∧
      (∫ t, G N t ∂unitIntervalMeas) =
        ∑ k ∈ Finset.range N, lam k * ⟪f, φ k⟫_ℝ * ⟪g, φ k⟫_ℝ := by
    intro N
    induction N with
    | zero => simp [G]
    | succ N ih =>
      have hk_int : Integrable (fun t ↦ (lam N * ⟪f, φ N⟫_ℝ) * (φC N t * g t)) unitIntervalMeas :=
        (memLp_one_iff_integrable.1
          (((φC N).memLp (p := 2) (μ := unitIntervalMeas) ℝ).mul (Lp.memLp g))).const_mul _
      simp_rw [G, Finset.sum_range_succ]
      refine ⟨ih.1.add hk_int, ?_⟩
      rw [integral_add ih.1 hk_int, ih.2, integral_const_mul, hinner_prod g N, mul_assoc]
  have hG_bd : ∀ N t, ‖G N t‖ ≤ (S * ‖f‖) * |g t| := fun N t ↦ by
    rw [Real.norm_eq_abs]
    calc |G N t|
        ≤ ∑ k ∈ Finset.range N, |(lam k * ⟪f, φ k⟫_ℝ) * (φC k t * g t)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range N, ((lam k * B ^ 2) * ‖f‖) * |g t| :=
          Finset.sum_le_sum fun k _ ↦ by
            rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (hlam_nn k)]
            calc lam k * |⟪f, φ k⟫_ℝ| * (|φC k t| * |g t|)
                = lam k * |φC k t| * |⟪f, φ k⟫_ℝ| * |g t| := by ring
              _ ≤ lam k * B * ‖f‖ * |g t| :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul (mul_le_mul_of_nonneg_left (hφ_bd k t) (hlam_nn k))
                      (habs_inner f k) (abs_nonneg _) (mul_nonneg (hlam_nn k) hB))
                    (abs_nonneg _)
              _ ≤ ((lam k * B ^ 2) * ‖f‖) * |g t| := by
                  have hB1 : B ≤ B ^ 2 := by
                    by_cases hB1' : B ≤ 1
                    · have h1leB : 1 ≤ B := by
                        by_contra hlt; push Not at hlt
                        have hnorm1 : ‖φ 0‖ ^ 2 = 1 := by
                          rw [φ.orthonormal.1 0, one_pow]
                        have hleB2 : ‖φ 0‖ ^ 2 ≤ B ^ 2 := by
                          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
                          have hint_eq : (∫ u, ⟪(φ 0 : Set.Icc (0 : ℝ) 1 → ℝ) u,
                              (φ 0 : Set.Icc (0 : ℝ) 1 → ℝ) u⟫_ℝ ∂unitIntervalMeas) =
                              ∫ u, φC 0 u ^ 2 ∂unitIntervalMeas := by
                            refine integral_congr_ae ?_
                            filter_upwards [hφ_rep 0] with u hu
                            rw [hu, RCLike.inner_apply, conj_trivial, sq]
                          rw [hint_eq]
                          have huniv_real : unitIntervalMeas.real Set.univ = 1 := by
                            rw [measureReal_def, unitIntervalMeas_def,
                              comap_subtype_coe_apply measurableSet_Icc, Set.image_univ,
                              Subtype.range_coe_subtype, Set.ofPred_mem_eq, Real.volume_Icc]
                            norm_num
                          calc ∫ u, φC 0 u ^ 2 ∂unitIntervalMeas
                              ≤ ∫ _ : Set.Icc (0 : ℝ) 1, B ^ 2 ∂unitIntervalMeas :=
                                integral_mono
                                  (((φC 0).continuous.pow 2).integrable_of_hasCompactSupport
                                    (HasCompactSupport.of_compactSpace _))
                                  (integrable_const _) fun u ↦ by
                                    rw [← sq_abs]
                                    exact pow_le_pow_left₀ (abs_nonneg _) (hφ_bd 0 u) 2
                            _ = B ^ 2 := by
                                rw [integral_const, smul_eq_mul, huniv_real, one_mul]
                        nlinarith
                      nlinarith
                    · nlinarith
                  have hstep : lam k * B ≤ lam k * B ^ 2 :=
                    mul_le_mul_of_nonneg_left hB1 (hlam_nn k)
                  exact mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right hstep (norm_nonneg f)) (abs_nonneg _)
      _ = ((∑ k ∈ Finset.range N, lam k * B ^ 2) * ‖f‖) * |g t| := by
          rw [← Finset.sum_mul, ← Finset.sum_mul]
      _ ≤ (S * ‖f‖) * |g t| :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              ((Summable.sum_le_tsum (Finset.range N)
                (fun k _ ↦ mul_nonneg (hlam_nn k) (sq_nonneg B))
                (hlam_sum.mul_right (B ^ 2))).trans_eq tsum_mul_right)
              (norm_nonneg f))
            (abs_nonneg _)
  have hsumm_out_g : Summable (fun k : ℕ ↦ lam k * ⟪f, φ k⟫_ℝ * ⟪g, φ k⟫_ℝ) :=
    Summable.of_norm_bounded (hlam_sum.mul_right (‖f‖ * ‖g‖)) fun k ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hlam_nn k)]
      calc lam k * |⟪f, φ k⟫_ℝ| * |⟪g, φ k⟫_ℝ|
          ≤ lam k * ‖f‖ * ‖g‖ :=
            mul_le_mul (mul_le_mul_of_nonneg_left (habs_inner f k) (hlam_nn k))
              (habs_inner g k) (abs_nonneg _) (mul_nonneg (hlam_nn k) (norm_nonneg f))
        _ = lam k * (‖f‖ * ‖g‖) := by ring
  have hG_lim : ∀ᵐ t ∂unitIntervalMeas, Tendsto (fun N ↦ G N t) atTop
      (𝓝 ((∑' k : ℕ, lam k * φC k t * ⟪f, φ k⟫_ℝ) * g t)) := by
    refine .of_forall fun t ↦ ?_
    have hsumm_t : Summable (fun k : ℕ ↦ (lam k * ⟪f, φ k⟫_ℝ) * φC k t) :=
      Summable.of_norm_bounded (hlam_sum.mul_right (‖f‖ * B)) fun k ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hlam_nn k)]
        calc lam k * |⟪f, φ k⟫_ℝ| * |φC k t|
            ≤ lam k * ‖f‖ * B :=
              mul_le_mul (mul_le_mul_of_nonneg_left (habs_inner f k) (hlam_nn k)) (hφ_bd k t)
                (abs_nonneg _) (mul_nonneg (hlam_nn k) (norm_nonneg f))
          _ = lam k * (‖f‖ * B) := by ring
    have hts : (∑' k : ℕ, lam k * φC k t * ⟪f, φ k⟫_ℝ) * g t =
        ∑' k : ℕ, (lam k * ⟪f, φ k⟫_ℝ) * (φC k t * g t) := by
      rw [show (∑' k : ℕ, lam k * φC k t * ⟪f, φ k⟫_ℝ) =
          ∑' k : ℕ, (lam k * ⟪f, φ k⟫_ℝ) * φC k t from tsum_congr fun k ↦ by ring,
        ← hsumm_t.tsum_mul_right]
      exact tsum_congr fun k ↦ by ring
    rw [hts]
    exact (hsumm_t.mul_right (g t) |>.congr fun k ↦ by ring).hasSum.tendsto_sum_nat
  have htend := tendsto_integral_of_dominated_convergence (fun t ↦ (S * ‖f‖) * |g t|)
    (fun N ↦ (hG_int N).1.aestronglyMeasurable) (hg1.abs.const_mul (S * ‖f‖))
    (fun N ↦ .of_forall (hG_bd N)) hG_lim
  simp_rw [(hG_int _).2] at htend
  exact tendsto_nhds_unique htend hsumm_out_g.hasSum.tendsto_sum_nat

/-! ### Stationary FAR(1) process and modal trace-covariogram expansion -/

/-- Stationary Hilbert-space $\mathrm{FAR}(1)$ process $\chi_{n+1} = \Psi(\chi_n) + \epsilon_{n+1}$
on a probability space $(\Omega, P)$ driven by a bounded self-adjoint positive operator
`far1Operator φ lam hlam_nn hlam_le` with $\|\Psi\| \le M < 1$ and white-noise innovation sequence
$\{\epsilon_n\}_{n \in \mathbb{N}}$ having modal innovation variances $\eta_k^2$. -/
structure FAR1Process {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (φ : HilbertBasis ℕ ℝ FunctionalSpace) (lam eta : ℕ → ℝ) (M : ℝ) where
  /-- Nonnegativity of all autoregressive eigenvalues $\lambda_k \ge 0$. -/
  hlam_nn : ∀ k, 0 ≤ lam k
  /-- Uniform upper bound $\lambda_k \le M$ on all eigenvalues. -/
  hlam_le : ∀ k, lam k ≤ M
  /-- Strict contraction condition $M < 1$ ensuring stationarity. -/
  hM_lt : M < 1
  /-- State sequence $\{\chi_n\}_{n \in \mathbb{N}}$ taking values in `FunctionalSpace`. -/
  χ : ℕ → Ω → FunctionalSpace
  /-- Innovation white-noise sequence $\{\epsilon_n\}_{n \in \mathbb{N}}$ in `FunctionalSpace`. -/
  eps : ℕ → Ω → FunctionalSpace
  /-- Finite second moment ($\chi_n \in L^2(P; \mathcal{H})$) for all $n \in \mathbb{N}$. -/
  χ_memLp : ∀ n, MemLp (χ n) 2 P
  /-- Finite second moment ($\epsilon_n \in L^2(P; \mathcal{H})$) for all $n \in \mathbb{N}$. -/
  eps_memLp : ∀ n, MemLp (eps n) 2 P
  /-- First-order autoregressive recursion $\chi_{n+1} = \Psi(\chi_n) + \epsilon_{n+1}$. -/
  recursion : ∀ n ω, χ (n + 1) ω = far1Operator φ lam hlam_nn hlam_le (χ n ω) + eps (n + 1) ω
  /-- Modal innovation variances $\mathbb{E}[\langle \epsilon_{n+1}, \varphi_k \rangle^2] =
  \eta_k^2$. -/
  eps_modal_var : ∀ n k, ∫ ω, ⟪eps (n + 1) ω, φ k⟫_ℝ ^ 2 ∂P = eta k ^ 2
  /-- Uncorrelatedness of past states and future innovations along each eigenmode. -/
  eps_uncorr_past : ∀ j m, j < m → ∀ k, ∫ ω, ⟪χ j ω, φ k⟫_ℝ * ⟪eps m ω, φ k⟫_ℝ ∂P = 0
  /-- Stationarity of modal second moments along each eigenmode. -/
  stationary_modal_var : ∀ n k,
    ∫ ω, ⟪χ (n + 1) ω, φ k⟫_ℝ ^ 2 ∂P = ∫ ω, ⟪χ n ω, φ k⟫_ℝ ^ 2 ∂P

private lemma memLp_inner_basis {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → FunctionalSpace} (hY : MemLp Y 2 P) (f : FunctionalSpace) :
    MemLp (fun ω ↦ ⟪Y ω, f⟫_ℝ) 2 P :=
  MemLp.of_le_mul (c := ‖f‖) hY.norm
    (continuous_inner.comp_aestronglyMeasurable
      (hY.aestronglyMeasurable.prodMk aestronglyMeasurable_const))
    (.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg (Y ω)), mul_comm]
      exact norm_inner_le_norm (Y ω) f)

private lemma integrable_mul_of_memLp_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    Integrable (fun ω ↦ f ω * g ω) P :=
  memLp_one_iff_integrable.1 (hf.mul hg)

/-- Modal $\mathrm{AR}(1)$ recursion for a `FAR1Process`:
$\langle \chi_{n+1}(\omega), \varphi_k \rangle = \lambda_k \langle \chi_n(\omega), \varphi_k \rangle
+ \langle \epsilon_{n+1}(\omega), \varphi_k \rangle$. -/
theorem FAR1Process.modal_ar1_recursion {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {φ : HilbertBasis ℕ ℝ FunctionalSpace} {lam eta : ℕ → ℝ} {M : ℝ}
    (proc : FAR1Process P φ lam eta M) (n k : ℕ) (ω : Ω) :
    ⟪proc.χ (n + 1) ω, φ k⟫_ℝ = lam k * ⟪proc.χ n ω, φ k⟫_ℝ + ⟪proc.eps (n + 1) ω, φ k⟫_ℝ := by
  rw [proc.recursion, inner_add_left]
  congr 1
  rw [← ContinuousLinearMap.adjoint_inner_right,
    far1Operator_isSelfAdjoint φ lam proc.hlam_nn proc.hlam_le,
    far1Operator_apply_basis, inner_smul_right]

/-- Stationary modal variance of a `FAR1Process`:
$\mathbb{E}[\langle \chi_n, \varphi_k \rangle^2] = \frac{\eta_k^2}{1 - \lambda_k^2}$. -/
theorem FAR1Process.modal_second_moment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {φ : HilbertBasis ℕ ℝ FunctionalSpace} {lam eta : ℕ → ℝ} {M : ℝ}
    (proc : FAR1Process P φ lam eta M) (n k : ℕ) :
    ∫ ω, ⟪proc.χ n ω, φ k⟫_ℝ ^ 2 ∂P = eta k ^ 2 / (1 - lam k ^ 2) := by
  have hX : MemLp (fun ω ↦ ⟪proc.χ n ω, φ k⟫_ℝ) 2 P :=
    memLp_inner_basis (proc.χ_memLp n) (φ k)
  have hE : MemLp (fun ω ↦ ⟪proc.eps (n + 1) ω, φ k⟫_ℝ) 2 P :=
    memLp_inner_basis (proc.eps_memLp (n + 1)) (φ k)
  have hintX2 : Integrable (fun ω ↦ lam k ^ 2 * ⟪proc.χ n ω, φ k⟫_ℝ ^ 2) P :=
    hX.integrable_sq.const_mul (lam k ^ 2)
  have hintCross :
      Integrable (fun ω ↦ 2 * lam k * (⟪proc.χ n ω, φ k⟫_ℝ * ⟪proc.eps (n + 1) ω, φ k⟫_ℝ)) P :=
    (integrable_mul_of_memLp_two hX hE).const_mul (2 * lam k)
  have hintE2 : Integrable (fun ω ↦ ⟪proc.eps (n + 1) ω, φ k⟫_ℝ ^ 2) P := hE.integrable_sq
  let f1 : Ω → ℝ := fun ω ↦ lam k ^ 2 * ⟪proc.χ n ω, φ k⟫_ℝ ^ 2
  let f2 : Ω → ℝ := fun ω ↦ 2 * lam k * (⟪proc.χ n ω, φ k⟫_ℝ * ⟪proc.eps (n + 1) ω, φ k⟫_ℝ)
  let f3 : Ω → ℝ := fun ω ↦ ⟪proc.eps (n + 1) ω, φ k⟫_ℝ ^ 2
  have hexp : (fun ω ↦ ⟪proc.χ (n + 1) ω, φ k⟫_ℝ ^ 2) = fun ω ↦ (f1 ω + f2 ω) + f3 ω := by
    ext ω
    dsimp only [f1, f2, f3]
    rw [proc.modal_ar1_recursion]
    ring
  have hrec : ∫ ω, ⟪proc.χ (n + 1) ω, φ k⟫_ℝ ^ 2 ∂P =
      lam k ^ 2 * (∫ ω, ⟪proc.χ n ω, φ k⟫_ℝ ^ 2 ∂P) + eta k ^ 2 := by
    rw [hexp, integral_add (f := fun ω ↦ f1 ω + f2 ω) (g := f3) (hintX2.add hintCross) hintE2,
      integral_add (f := f1) (g := f2) hintX2 hintCross]
    dsimp only [f1, f2, f3]
    rw [integral_const_mul, integral_const_mul,
      proc.eps_uncorr_past n (n + 1) (Nat.lt_succ_self n) k, proc.eps_modal_var]
    ring
  rw [proc.stationary_modal_var] at hrec
  have hlam1 : 1 - lam k ^ 2 ≠ 0 := by
    have hnn := proc.hlam_nn k
    have hlt : lam k < 1 := (proc.hlam_le k).trans_lt proc.hM_lt
    nlinarith
  field_simp [hlam1]
  linarith

/-- General $h$-lag modal covariance for a `FAR1Process`:
$\mathbb{E}[\langle \chi_{n+h}, \varphi_k \rangle \langle \chi_n, \varphi_k \rangle] =
\lambda_k^h \frac{\eta_k^2}{1 - \lambda_k^2}$ for all $h \in \mathbb{N}$. -/
theorem FAR1Process.modal_lag_cov {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {φ : HilbertBasis ℕ ℝ FunctionalSpace} {lam eta : ℕ → ℝ} {M : ℝ}
    (proc : FAR1Process P φ lam eta M) (n h k : ℕ) :
    ∫ ω, ⟪proc.χ (n + h) ω, φ k⟫_ℝ * ⟪proc.χ n ω, φ k⟫_ℝ ∂P =
      lam k ^ h * (eta k ^ 2 / (1 - lam k ^ 2)) := by
  induction h with
  | zero =>
    simp only [Nat.add_zero, pow_zero, one_mul, ← sq]
    exact proc.modal_second_moment n k
  | succ h ih =>
    have hXn : MemLp (fun ω ↦ ⟪proc.χ n ω, φ k⟫_ℝ) 2 P :=
      memLp_inner_basis (proc.χ_memLp n) (φ k)
    have hXnh : MemLp (fun ω ↦ ⟪proc.χ (n + h) ω, φ k⟫_ℝ) 2 P :=
      memLp_inner_basis (proc.χ_memLp (n + h)) (φ k)
    have hE : MemLp (fun ω ↦ ⟪proc.eps (n + h + 1) ω, φ k⟫_ℝ) 2 P :=
      memLp_inner_basis (proc.eps_memLp (n + h + 1)) (φ k)
    have hint1 : Integrable
        (fun ω ↦ lam k * (⟪proc.χ (n + h) ω, φ k⟫_ℝ * ⟪proc.χ n ω, φ k⟫_ℝ)) P :=
      (integrable_mul_of_memLp_two hXnh hXn).const_mul (lam k)
    have hint2 : Integrable
        (fun ω ↦ ⟪proc.χ n ω, φ k⟫_ℝ * ⟪proc.eps (n + h + 1) ω, φ k⟫_ℝ) P :=
      integrable_mul_of_memLp_two hXn hE
    have hexp : ∀ ω, ⟪proc.χ (n + (h + 1)) ω, φ k⟫_ℝ * ⟪proc.χ n ω, φ k⟫_ℝ =
        lam k * (⟪proc.χ (n + h) ω, φ k⟫_ℝ * ⟪proc.χ n ω, φ k⟫_ℝ) +
          ⟪proc.χ n ω, φ k⟫_ℝ * ⟪proc.eps (n + h + 1) ω, φ k⟫_ℝ := fun ω ↦ by
      rw [show n + (h + 1) = (n + h) + 1 by omega, proc.modal_ar1_recursion]
      ring
    simp_rw [hexp]
    rw [integral_add hint1 hint2, integral_const_mul,
      proc.eps_uncorr_past n (n + h + 1) (by omega) k, add_zero, ih, ← mul_assoc, ← pow_succ']

private lemma integral_tsum_weighted_inner {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (φ : HilbertBasis ℕ ℝ FunctionalSpace) (X Y : Ω → FunctionalSpace)
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) (c : ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hc : ∀ k, |c k| ≤ C) :
    (∫ ω, (∑' k : ℕ, c k * ⟪X ω, φ k⟫_ℝ * ⟪Y ω, φ k⟫_ℝ) ∂P) =
      ∑' k : ℕ, c k * ∫ ω, ⟪X ω, φ k⟫_ℝ * ⟪Y ω, φ k⟫_ℝ ∂P := by
  have hterm_int : ∀ k : ℕ,
      Integrable (fun ω ↦ c k * ⟪X ω, φ k⟫_ℝ * ⟪Y ω, φ k⟫_ℝ) P := fun k ↦ by
    simpa [mul_assoc] using
      (integrable_mul_of_memLp_two (memLp_inner_basis hX (φ k))
        (memLp_inner_basis hY (φ k))).const_mul (c k)
  let dom : Ω → ℝ := fun ω ↦ C * ((1 / 2 : ℝ) * (‖X ω‖ ^ 2 + ‖Y ω‖ ^ 2))
  have hdom_int : Integrable dom P :=
    ((hX.norm.integrable_sq.add hY.norm.integrable_sq).const_mul (1 / 2 : ℝ)).const_mul C
  have hparseval_le : ∀ (Z : Ω → FunctionalSpace) (ω : Ω) (N : ℕ),
      (∑ k ∈ Finset.range N, ⟪Z ω, φ k⟫_ℝ ^ 2) ≤ ‖Z ω‖ ^ 2 := by
    intro Z ω N
    have hp : (∑' k : ℕ, ⟪Z ω, φ k⟫_ℝ ^ 2) = ‖Z ω‖ ^ 2 := by
      have h := φ.tsum_inner_mul_inner (Z ω) (Z ω)
      rw [real_inner_self_eq_norm_sq] at h
      simpa [sq, real_inner_comm (φ _)] using h
    rw [← hp]
    exact Summable.sum_le_tsum (Finset.range N) (fun _ _ ↦ sq_nonneg _)
      (by simpa [Real.norm_eq_abs, sq_abs, real_inner_comm] using
        φ.orthonormal.inner_products_summable (x := Z ω))
  have habs_bound : ∀ (N : ℕ) (ω : Ω),
      ∑ k ∈ Finset.range N, |c k * ⟪X ω, φ k⟫_ℝ * ⟪Y ω, φ k⟫_ℝ| ≤ dom ω := by
    intro N ω
    calc ∑ k ∈ Finset.range N, |c k * ⟪X ω, φ k⟫_ℝ * ⟪Y ω, φ k⟫_ℝ|
        ≤ ∑ k ∈ Finset.range N, C * ((1 / 2 : ℝ) * (⟪X ω, φ k⟫_ℝ ^ 2 + ⟪Y ω, φ k⟫_ℝ ^ 2)) :=
          Finset.sum_le_sum fun k _ ↦ by
            rw [abs_mul, abs_mul]
            have hyoung : |⟪X ω, φ k⟫_ℝ| * |⟪Y ω, φ k⟫_ℝ| ≤
                (1 / 2 : ℝ) * (⟪X ω, φ k⟫_ℝ ^ 2 + ⟪Y ω, φ k⟫_ℝ ^ 2) := by
              nlinarith [sq_nonneg (|⟪X ω, φ k⟫_ℝ| - |⟪Y ω, φ k⟫_ℝ|), sq_abs ⟪X ω, φ k⟫_ℝ,
                sq_abs ⟪Y ω, φ k⟫_ℝ]
            have h1 : |c k| * |⟪X ω, φ k⟫_ℝ| * |⟪Y ω, φ k⟫_ℝ| ≤
                C * (|⟪X ω, φ k⟫_ℝ| * |⟪Y ω, φ k⟫_ℝ|) := by
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_right (hc k) (by positivity)
            exact h1.trans (mul_le_mul_of_nonneg_left hyoung hC)
      _ = C * ((1 / 2 : ℝ) *
            ((∑ k ∈ Finset.range N, ⟪X ω, φ k⟫_ℝ ^ 2) +
              (∑ k ∈ Finset.range N, ⟪Y ω, φ k⟫_ℝ ^ 2))) := by
          simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ dom ω :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left
              (add_le_add (hparseval_le X ω N) (hparseval_le Y ω N)) (by positivity)) hC
  have hbound : ∀ (N : ℕ) (ω : Ω),
      ‖∑ k ∈ Finset.range N, c k * ⟪X ω, φ k⟫_ℝ * ⟪Y ω, φ k⟫_ℝ‖ ≤ dom ω := fun N ω ↦
    (Real.norm_eq_abs _).le.trans ((Finset.abs_sum_le_sum_abs _ _).trans (habs_bound N ω))
  have hsumm_ω : ∀ ω, Summable (fun k : ℕ ↦ c k * ⟪X ω, φ k⟫_ℝ * ⟪Y ω, φ k⟫_ℝ) := fun ω ↦ by
    have hx : Summable (fun k : ℕ ↦ ⟪X ω, φ k⟫_ℝ ^ 2) := by
      simpa [Real.norm_eq_abs, sq_abs, real_inner_comm] using
        φ.orthonormal.inner_products_summable (x := X ω)
    have hy : Summable (fun k : ℕ ↦ ⟪Y ω, φ k⟫_ℝ ^ 2) := by
      simpa [Real.norm_eq_abs, sq_abs, real_inner_comm] using
        φ.orthonormal.inner_products_summable (x := Y ω)
    refine .of_norm_bounded ((hx.add hy).mul_left (1 / 2 : ℝ) |>.mul_left C) fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have hyoung : |⟪X ω, φ k⟫_ℝ| * |⟪Y ω, φ k⟫_ℝ| ≤
        (1 / 2 : ℝ) * (⟪X ω, φ k⟫_ℝ ^ 2 + ⟪Y ω, φ k⟫_ℝ ^ 2) := by
      nlinarith [sq_nonneg (|⟪X ω, φ k⟫_ℝ| - |⟪Y ω, φ k⟫_ℝ|), sq_abs ⟪X ω, φ k⟫_ℝ,
        sq_abs ⟪Y ω, φ k⟫_ℝ]
    have h1 : |c k| * |⟪X ω, φ k⟫_ℝ| * |⟪Y ω, φ k⟫_ℝ| ≤
        C * (|⟪X ω, φ k⟫_ℝ| * |⟪Y ω, φ k⟫_ℝ|) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (hc k) (by positivity)
    exact h1.trans (mul_le_mul_of_nonneg_left hyoung hC)
  have hsum_int : ∀ (g : ℕ → Ω → ℝ), (∀ k, Integrable (g k) P) →
      ∀ N, Integrable (fun ω ↦ ∑ k ∈ Finset.range N, g k ω) P ∧
        (∫ ω, ∑ k ∈ Finset.range N, g k ω ∂P) = ∑ k ∈ Finset.range N, ∫ ω, g k ω ∂P := by
    intro g hg N
    induction N with
    | zero => simp
    | succ N ih =>
      simp_rw [Finset.sum_range_succ]
      exact ⟨ih.1.add (hg N), (integral_add ih.1 (hg N)).trans (by rw [ih.2])⟩
  have htend := tendsto_integral_of_dominated_convergence dom
    (F := fun N ω ↦ ∑ k ∈ Finset.range N, c k * ⟪X ω, φ k⟫_ℝ * ⟪Y ω, φ k⟫_ℝ)
    (fun N ↦ (hsum_int _ hterm_int N).1.aestronglyMeasurable)
    hdom_int (fun N ↦ .of_forall (hbound N))
    (.of_forall fun ω ↦ (hsumm_ω ω).hasSum.tendsto_sum_nat)
  have hpart : ∀ N : ℕ,
      (∫ ω, ∑ k ∈ Finset.range N, c k * ⟪X ω, φ k⟫_ℝ * ⟪Y ω, φ k⟫_ℝ ∂P) =
        ∑ k ∈ Finset.range N, c k * ∫ ω, ⟪X ω, φ k⟫_ℝ * ⟪Y ω, φ k⟫_ℝ ∂P := fun N ↦ by
    rw [(hsum_int _ hterm_int N).2]
    exact Finset.sum_congr rfl fun k _ ↦ by
      simp_rw [mul_assoc]
      exact integral_const_mul (c k) _
  simp_rw [hpart] at htend
  have hsumm_abs : Summable (fun k : ℕ ↦ |c k * ∫ ω, ⟪X ω, φ k⟫_ℝ * ⟪Y ω, φ k⟫_ℝ ∂P|) := by
    refine summable_of_sum_range_le (c := ∫ ω, dom ω ∂P) (fun _ ↦ abs_nonneg _) fun N ↦ ?_
    let absG : ℕ → Ω → ℝ := fun k ω ↦ |c k * ⟪X ω, φ k⟫_ℝ * ⟪Y ω, φ k⟫_ℝ|
    have habsG_int : ∀ k, Integrable (absG k) P := fun k ↦ (hterm_int k).abs
    calc ∑ k ∈ Finset.range N, |c k * ∫ ω, ⟪X ω, φ k⟫_ℝ * ⟪Y ω, φ k⟫_ℝ ∂P|
        = ∑ k ∈ Finset.range N, |∫ ω, c k * ⟪X ω, φ k⟫_ℝ * ⟪Y ω, φ k⟫_ℝ ∂P| :=
          Finset.sum_congr rfl fun k _ ↦ by
            simp_rw [mul_assoc, ← integral_const_mul]
      _ ≤ ∑ k ∈ Finset.range N, ∫ ω, absG k ω ∂P :=
          Finset.sum_le_sum fun k _ ↦ by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (fun ω ↦ c k * ⟪X ω, φ k⟫_ℝ * ⟪Y ω, φ k⟫_ℝ) (μ := P)
      _ = ∫ ω, ∑ k ∈ Finset.range N, absG k ω ∂P :=
          (hsum_int absG habsG_int N).2.symm
      _ ≤ ∫ ω, dom ω ∂P :=
          integral_mono (hsum_int absG habsG_int N).1 hdom_int fun ω ↦ habs_bound N ω
  exact tendsto_nhds_unique htend hsumm_abs.of_abs.hasSum.tendsto_sum_nat

/-- Expected quadratic form $\mathbb{E}[\langle \Psi(\chi_n), \chi_n \rangle] =
\sum_{k=0}^\infty \lambda_k \frac{\eta_k^2}{1 - \lambda_k^2}$ for a `FAR1Process`. -/
theorem FAR1Process.expected_inner_operator_self {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {φ : HilbertBasis ℕ ℝ FunctionalSpace} {lam eta : ℕ → ℝ} {M : ℝ}
    (proc : FAR1Process P φ lam eta M) (n : ℕ) :
    ∫ ω, ⟪far1Operator φ lam proc.hlam_nn proc.hlam_le (proc.χ n ω), proc.χ n ω⟫_ℝ ∂P =
      ∑' k : ℕ, lam k * (eta k ^ 2 / (1 - lam k ^ 2)) := by
  have hM_nn : 0 ≤ M := (proc.hlam_nn 0).trans (proc.hlam_le 0)
  have heq : (fun ω ↦ ⟪far1Operator φ lam proc.hlam_nn proc.hlam_le (proc.χ n ω), proc.χ n ω⟫_ℝ) =
      fun ω ↦ ∑' k : ℕ, lam k * ⟪proc.χ n ω, φ k⟫_ℝ * ⟪proc.χ n ω, φ k⟫_ℝ :=
    funext fun ω ↦ inner_far1Operator_eq_tsum φ lam proc.hlam_nn proc.hlam_le _ _
  rw [heq, integral_tsum_weighted_inner φ (proc.χ n) (proc.χ n) (proc.χ_memLp n) (proc.χ_memLp n)
    lam hM_nn fun k ↦ (abs_of_nonneg (proc.hlam_nn k)).symm ▸ proc.hlam_le k]
  refine tsum_congr fun k ↦ ?_
  simp_rw [← sq]
  rw [proc.modal_second_moment n k]

/-- General $h$-lag trace-covariogram expansion for a `FAR1Process`:
$\sigma_{\mathrm{tr}}(h) = \mathbb{E}[\langle \chi_{n+h}, \chi_n \rangle] =
\sum_{k=0}^\infty \lambda_k^h \frac{\eta_k^2}{1 - \lambda_k^2}$ for all $h \in \mathbb{N}$. -/
theorem FAR1Process.traceCov_eq_tsum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {φ : HilbertBasis ℕ ℝ FunctionalSpace} {lam eta : ℕ → ℝ} {M : ℝ}
    (proc : FAR1Process P φ lam eta M) (n h : ℕ) :
    ∫ ω, ⟪proc.χ (n + h) ω, proc.χ n ω⟫_ℝ ∂P =
      ∑' k : ℕ, lam k ^ h * (eta k ^ 2 / (1 - lam k ^ 2)) := by
  have hparseval : (fun ω ↦ ⟪proc.χ (n + h) ω, proc.χ n ω⟫_ℝ) =
      fun ω ↦ ∑' k : ℕ, (1 : ℝ) * ⟪proc.χ (n + h) ω, φ k⟫_ℝ * ⟪proc.χ n ω, φ k⟫_ℝ := by
    ext ω
    have hp := φ.tsum_inner_mul_inner (proc.χ (n + h) ω) (proc.χ n ω)
    simpa [real_inner_comm (φ _)] using hp.symm
  rw [hparseval, integral_tsum_weighted_inner φ (proc.χ (n + h)) (proc.χ n)
    (proc.χ_memLp (n + h)) (proc.χ_memLp n) (fun _ ↦ 1) zero_le_one (fun _ ↦ by simp)]
  refine tsum_congr fun k ↦ ?_
  rw [one_mul, proc.modal_lag_cov n h k]

/-- Lag-$1$ trace-covariogram identity for a `FAR1Process`:
$\sigma_{\mathrm{tr}}(1) = \mathbb{E}[\langle \chi_{n+1}, \chi_n \rangle] =
\sum_{k=0}^\infty \lambda_k \frac{\eta_k^2}{1 - \lambda_k^2}$. -/
theorem FAR1Process.traceCov_one_eq_tsum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {φ : HilbertBasis ℕ ℝ FunctionalSpace} {lam eta : ℕ → ℝ} {M : ℝ}
    (proc : FAR1Process P φ lam eta M) (n : ℕ) :
    ∫ ω, ⟪proc.χ (n + 1) ω, proc.χ n ω⟫_ℝ ∂P =
      ∑' k : ℕ, lam k * (eta k ^ 2 / (1 - lam k ^ 2)) := by
  simpa using proc.traceCov_eq_tsum n 1

end FAR1OperatorAndMercer

end Papers.arxiv_2601_20812
