module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanqing Liu, Jianjun Cao, Yuanze Li, Zijian
   Zhou, "Grokking or Glitching? How Low-Precision Drives Slingshot Loss Spikes",
   arXiv:2605.06152 (v5), https://arxiv.org/abs/2605.06152. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_06152.HessianSpectrum

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Label Smoothing Hessian Spectrum, Appendix C.4.3 Counterexamples, and Sharp Repair

This module formalizes Appendix C.4.3 (`\label{app:ls}`, Definition C.2, Eqs. (66)–(76)) of
"Grokking or Glitching? How Low-Precision Drives Slingshot Loss Spikes" (`arXiv:2605.06152v5`)
under standard Lean axioms:

1. **Label Smoothing soft target & logit-Hessian lower bound**:
   - Soft target `labelSmoothTarget` ($1 - \alpha$ on class $r$, $\alpha / (K - 1)$ on $k \ne r$),
     positive asymptotic trace constant
     $C_{\mathrm{LS}}(K, \alpha) = \alpha(2 - \alpha(1 + 1 / (K - 1))) > 0$,
     trace convergence $\mathrm{tr}(H_z(\hat{y}_t)) \to C_{\mathrm{LS}}$, and logit-Hessian bound
     $\lambda_{\max}(H_z(y^{\mathrm{LS}})) \ge C_{\mathrm{LS}} / K > 0$.
2. **Compiling counterexamples to Appendix C.4.3 Eq. (75)**:
   - Equation (75) (`my_nips.tex` line 1677) asserts
     $\|G(\theta)\|_2 = \|J^\top H_z J\|_2 \ge \|J\|_2^2 \cdot C_{\mathrm{LS}} / K > 0$ under
     only $\|J\|_2$ bounded away from zero.
   - `counterexample_labelSmooth_gn_eq_zero`: smooth affine network $z(\theta) = J\theta + b$
     with $\|J\|_2^2 = 2 > 0$ whose exact softmax equals $y^{\mathrm{LS}}$ yet whose full
     parameter Hessian and Gauss-Newton Hessian vanish identically ($\lambda_{\max} = 0$).
   - `counterexample_labelSmooth_gn_invertible`: invertible SPD $2 \times 2$ Jacobian with
     $\det J = 10$ and $\|J\|_2 = 10$ where $\lambda_{\max}(J^\top H_z J) \le 9/50 < 9 =
     \|J\|_2^2 \cdot C_{\mathrm{LS}} / 2$.
3. **Sharp repaired parameter-Hessian lower bounds**:
   - Under a centered-subspace minimum singular value condition
     $\forall w, (\sum_k w_k = 0) \to \sigma^2 \|w\|_2^2 \le \|J^\top w\|_2^2$,
     `maxEig_gaussNewtonHessian_ge_of_minSingVal` proves
     $\sigma^2 \lambda_{\max}(H_z(\hat{y})) \le \lambda_{\max}(J^\top H_z(\hat{y}) J)$ via PSD
     Cauchy-Schwarz on the top eigenvector of $H_z$.
   - Genuine asymptotic $t \to \infty$ non-vanishing lower bounds for both matrix trajectories
     (`eventually_maxEig_paramHessian_labelSmooth_ge`,
     `not_tendsto_maxEig_paramHessian_zero_of_labelSmooth`) and $C^2$ neural networks
     (`eventually_hessian_maxEig_ge_of_labelSmooth`).
4. **Concrete intended-domain benchmarks**:
   - $K = 3, \alpha = 1/10$ trace and eigenvalue lower bound (`maxEig_logitHessian_three_tenth_ge`)
     and a concrete $C^2$ identity-logit witness (`witness_labelSmooth_hessian_linear`) jointly
     inhabiting every hypothesis of `eventually_hessian_maxEig_ge_of_labelSmooth`.

## Main declarations

- `Papers.arxiv_2605_06152.labelSmoothTarget`,
  `Papers.arxiv_2605_06152.labelSmoothConst`,
  `Papers.arxiv_2605_06152.labelSmoothConst_pos`,
  `Papers.arxiv_2605_06152.trace_logitHessian_labelSmoothTarget`,
  `Papers.arxiv_2605_06152.tendsto_trace_logitHessian_labelSmoothTarget`,
  `Papers.arxiv_2605_06152.maxEig_logitHessian_labelSmoothTarget_ge`,
  `Papers.arxiv_2605_06152.maxEig_logitHessian_labelSmoothTarget_pos`.
- `Papers.arxiv_2605_06152.counterexample_labelSmooth_gn_eq_zero`,
  `Papers.arxiv_2605_06152.counterexample_labelSmooth_gn_invertible`.
- `Papers.arxiv_2605_06152.maxEig_gaussNewtonHessian_ge_of_minSingVal`,
  `Papers.arxiv_2605_06152.maxEig_gaussNewtonHessian_labelSmoothTarget_ge`,
  `Papers.arxiv_2605_06152.eventually_maxEig_paramHessian_labelSmooth_ge`,
  `Papers.arxiv_2605_06152.not_tendsto_maxEig_paramHessian_zero_of_labelSmooth`,
  `Papers.arxiv_2605_06152.eventually_hessian_maxEig_ge_of_labelSmooth`.
- `Papers.arxiv_2605_06152.labelSmoothConst_three_tenth`,
  `Papers.arxiv_2605_06152.maxEig_logitHessian_three_tenth_ge`,
  `Papers.arxiv_2605_06152.witness_labelSmooth_hessian_linear`.

## Source correspondence

- Appendix C.4.3 (`\label{app:ls}`, Definition C.2, Eqs. (66)–(76)): `labelSmoothTarget`,
  `labelSmoothConst`, `labelSmoothConst_pos`, `trace_logitHessian_labelSmoothTarget`,
  `maxEig_logitHessian_labelSmoothTarget_ge`, `counterexample_labelSmooth_gn_eq_zero`,
  `counterexample_labelSmooth_gn_invertible`, `maxEig_gaussNewtonHessian_ge_of_minSingVal`,
  `eventually_maxEig_paramHessian_labelSmooth_ge`,
  `eventually_hessian_maxEig_ge_of_labelSmooth`.

## Formalization notes

- Appendix C.4.3 Eq. (75) (`my_nips.tex` line 1677, `arXiv:2605.06152v5`) states
  $\|J^\top H_z J\|_2 \ge \|J\|_2^2 \cdot C_{\mathrm{LS}} / K > 0$ assuming only that $\|J\|_2$
  is bounded away from zero. `counterexample_labelSmooth_gn_eq_zero` and
  `counterexample_labelSmooth_gn_invertible` show that this lower bound requires a stronger
  conditioning hypothesis; the amended bounds in `maxEig_gaussNewtonHessian_ge_of_minSingVal` and
  `eventually_maxEig_paramHessian_labelSmooth_ge` use a centered-subspace minimum singular value
  lower bound $\sigma > 0$. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2605_06152

open scoped RealInnerProductSpace Matrix

/-! ### 1. Label Smoothing Soft Target and Logit-Hessian Trace Constant -/

/-- **Label Smoothing soft target** (Appendix C.4.3 Definition C.2): assigns `1 - α` to class `r`
and `α / (K - 1)` to every `k ≠ r`. -/
@[expose]
noncomputable def labelSmoothTarget {K : ℕ} (α : ℝ) (r k : Fin K) : ℝ :=
  if k = r then 1 - α else α / ((K : ℝ) - 1)

theorem labelSmoothTarget_def {K : ℕ} (α : ℝ) (r k : Fin K) :
    labelSmoothTarget α r k = if k = r then 1 - α else α / ((K : ℝ) - 1) := by rfl

@[simp, grind =]
theorem labelSmoothTarget_self {K : ℕ} (α : ℝ) (r : Fin K) :
    labelSmoothTarget α r r = 1 - α := by
  simp [labelSmoothTarget]

theorem labelSmoothTarget_of_ne {K : ℕ} (α : ℝ) {r k : Fin K} (h : k ≠ r) :
    labelSmoothTarget α r k = α / ((K : ℝ) - 1) := by
  simp [labelSmoothTarget, h]

private lemma cast_sub_one_pos {K : ℕ} (hK : 2 ≤ K) : (0 : ℝ) < (K : ℝ) - 1 := by
  have : (2 : ℝ) ≤ (K : ℝ) := Nat.ofNat_le_cast.mpr hK
  linarith

theorem labelSmoothTarget_pos {K : ℕ} (hK : 2 ≤ K) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (r k : Fin K) :
    0 < labelSmoothTarget α r k := by
  simp only [labelSmoothTarget]
  split_ifs
  · linarith
  · exact div_pos hα0 (cast_sub_one_pos hK)

theorem sum_labelSmoothTarget_eq_one {K : ℕ} (hK : 2 ≤ K) (α : ℝ) (r : Fin K) :
    ∑ k : Fin K, labelSmoothTarget α r k = 1 := by
  rw [← Finset.sum_erase_add Finset.univ (fun k ↦ labelSmoothTarget α r k) (Finset.mem_univ r),
    labelSmoothTarget_self]
  have herase : ∀ k ∈ Finset.univ.erase r, labelSmoothTarget α r k = α / ((K : ℝ) - 1) :=
    fun k hk ↦ labelSmoothTarget_of_ne α (Finset.mem_erase.mp hk).1
  rw [Finset.sum_congr rfl herase, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one,
    mul_div_cancel₀ _ (cast_sub_one_pos hK).ne']
  ring

theorem sum_sq_labelSmoothTarget {K : ℕ} (hK : 2 ≤ K) (α : ℝ) (r : Fin K) :
    ∑ k : Fin K, (labelSmoothTarget α r k) ^ 2 = (1 - α) ^ 2 + α ^ 2 / ((K : ℝ) - 1) := by
  rw [← Finset.sum_erase_add Finset.univ
    (fun k ↦ (labelSmoothTarget α r k) ^ 2) (Finset.mem_univ r), labelSmoothTarget_self]
  have herase : ∀ k ∈ Finset.univ.erase r,
      (labelSmoothTarget α r k) ^ 2 = (α / ((K : ℝ) - 1)) ^ 2 := fun k hk ↦ by
    rw [labelSmoothTarget_of_ne α (Finset.mem_erase.mp hk).1]
  rw [Finset.sum_congr rfl herase, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one]
  have hne : (K : ℝ) - 1 ≠ 0 := (cast_sub_one_pos hK).ne'
  field_simp [hne]
  ring

/-- Asymptotic trace constant under Label Smoothing:
$C_{\mathrm{LS}}(K, \alpha) = \alpha \left(2 - \alpha \left(1 + \frac{1}{K - 1}\right)\right)$. -/
@[expose]
noncomputable def labelSmoothConst (K : ℕ) (α : ℝ) : ℝ :=
  α * (2 - α * (1 + 1 / ((K : ℝ) - 1)))

theorem labelSmoothConst_def (K : ℕ) (α : ℝ) :
    labelSmoothConst K α = α * (2 - α * (1 + 1 / ((K : ℝ) - 1))) := by rfl

theorem labelSmoothConst_pos {K : ℕ} (hK : 2 ≤ K) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    0 < labelSmoothConst K α := by
  rw [labelSmoothConst]
  refine mul_pos hα0 ?_
  have hKm1_pos : (0 : ℝ) < (K : ℝ) - 1 := cast_sub_one_pos hK
  have hKm1 : (1 : ℝ) ≤ (K : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (K : ℝ) := Nat.ofNat_le_cast.mpr hK
    linarith
  have hinv : 1 / ((K : ℝ) - 1) ≤ 1 := div_le_one_of_le₀ hKm1 hKm1_pos.le
  have hfac : 0 < 1 + 1 / ((K : ℝ) - 1) := by positivity
  have hprod : α * (1 + 1 / ((K : ℝ) - 1)) < 1 * (1 + 1) :=
    (mul_lt_mul_of_pos_right hα1 hfac).trans_le (by linarith)
  linarith

theorem trace_logitHessian_labelSmoothTarget {K : ℕ} (hK : 2 ≤ K) (α : ℝ) (r : Fin K) :
    Matrix.trace (logitHessian (labelSmoothTarget α r)) = labelSmoothConst K α := by
  rw [trace_logitHessian_eq_one_sub_sum_sq (sum_labelSmoothTarget_eq_one hK α r),
    sum_sq_labelSmoothTarget hK α r, labelSmoothConst]
  ring

theorem tendsto_trace_logitHessian_labelSmoothTarget {K : ℕ} (hK : 2 ≤ K)
    (α : ℝ) (r : Fin K) {yHat : ℕ → Fin K → ℝ}
    (hlim : Filter.Tendsto yHat Filter.atTop (nhds (labelSmoothTarget α r))) :
    Filter.Tendsto (fun t ↦ Matrix.trace (logitHessian (yHat t)))
      Filter.atTop (nhds (labelSmoothConst K α)) := by
  rw [← trace_logitHessian_labelSmoothTarget hK α r, trace_logitHessian]
  exact tendsto_trace_logitHessian hlim

theorem maxEig_logitHessian_labelSmoothTarget_ge {K : ℕ} [NeZero K]
    (hK : 2 ≤ K) (α : ℝ) (r : Fin K) :
    labelSmoothConst K α / (K : ℝ) ≤
      maxEig (logitHessian_isHermitian (labelSmoothTarget α r)) := by
  rw [← trace_logitHessian_labelSmoothTarget hK α r]
  exact trace_div_le_maxEig_logitHessian (labelSmoothTarget α r)

theorem maxEig_logitHessian_labelSmoothTarget_pos {K : ℕ} [NeZero K]
    (hK : 2 ≤ K) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (r : Fin K) :
    0 < maxEig (logitHessian_isHermitian (labelSmoothTarget α r)) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (NeZero.pos K)
  exact (div_pos (labelSmoothConst_pos hK hα0 hα1) hK_pos).trans_le
    (maxEig_logitHessian_labelSmoothTarget_ge hK α r)

/-! ### 2. Counterexamples to Appendix C.4.3 Eq. (75) -/

/-- **Counterexample 1 to Appendix C.4.3 Eq. (75) (`my_nips.tex` line 1677)**:
consider the smooth affine network $z(\theta) = J \theta + b$ on $\mathbb{R}^2 \to \mathbb{R}^2$
with $J = \begin{pmatrix} 1 & 0 \\ 1 & 0 \end{pmatrix}$ and $b = (\log 9, 0)$, targeting the
label-smoothed distribution $y^{\mathrm{LS}} = (9/10, 1/10)$ ($\alpha = 1/10, K = 2, r = 0$).
At $\theta = 0$:
1. $\mathrm{softmax}(z(0)) = y^{\mathrm{LS}}$ exactly, and $C_{\mathrm{LS}}(2, 1/10) = 9/50 > 0$.
2. The Jacobian has squared operator norm $\|J\|_2^2 = 2 > 0$ (bounded away from zero).
3. Yet the Gauss-Newton Hessian vanishes identically:
   $G(0) = J^\top H_z(y^{\mathrm{LS}}) J = 0$, so
   $\lambda_{\max}(G(0)) = 0 < \|J\|_2^2 \cdot C_{\mathrm{LS}} / 2 = 9/50$. -/
theorem counterexample_labelSmooth_gn_eq_zero :
    let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
    let b : Fin 2 → ℝ := fun k ↦ if k = 0 then Real.log 9 else 0
    let z : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun θ ↦ J *ᵥ θ + b
    let yLS : Fin 2 → ℝ := labelSmoothTarget (1 / 10 : ℝ) 0
    Finset.univ.softmax (z 0) = yLS ∧
      (J *ᵥ (Pi.single 0 (1 : ℝ))) ⬝ᵥ (J *ᵥ (Pi.single 0 (1 : ℝ))) = 2 ∧
      gaussNewtonHessian J yLS = 0 ∧
      maxEig (gaussNewtonHessian_isHermitian J yLS) = 0 ∧
      maxEig (gaussNewtonHessian_isHermitian J yLS) <
        2 * (labelSmoothConst 2 (1 / 10 : ℝ) / 2) := by
  intro J b z yLS
  have hsoft : Finset.univ.softmax (z 0) = yLS := by
    ext k
    fin_cases k
    · simp [Finset.softmax_apply, Fin.sum_univ_two, z, b, yLS,
        Real.exp_log (by norm_num : (0 : ℝ) < 9)]
      norm_num
    · simp [Finset.softmax_apply, Fin.sum_univ_two, z, b, yLS, labelSmoothTarget,
        Real.exp_log (by norm_num : (0 : ℝ) < 9)]
      norm_num
  have hJnorm : (J *ᵥ (Pi.single 0 (1 : ℝ))) ⬝ᵥ (J *ᵥ (Pi.single 0 (1 : ℝ))) = 2 := by
    simp [J, dotProduct, Matrix.mulVec, Pi.single_apply]
  have hGzero : gaussNewtonHessian J yLS = 0 := by
    ext i j
    simp only [gaussNewtonHessian_def, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.zero_apply, Fin.sum_univ_two, J, logitHessian_apply, yLS, labelSmoothTarget]
    fin_cases i <;> fin_cases j <;> norm_num
  have hmax : maxEig (gaussNewtonHessian_isHermitian J yLS) = 0 := by
    rw [maxEig_congr hGzero _ Matrix.isHermitian_zero, maxEig_zero]
  refine ⟨hsoft, hJnorm, hGzero, hmax, ?_⟩
  rw [hmax, labelSmoothConst_def]
  norm_num

/-- **Counterexample 2 to Appendix C.4.3 Eq. (75) (even for an invertible SPD Jacobian)**:
for $K = 2, d = 2, \alpha = 1/10, r = 0$, take the invertible symmetric positive-definite matrix
$J = \frac{1}{2}\begin{pmatrix} 11 & 9 \\ 9 & 11 \end{pmatrix}$ ($\det J = 10 > 0$).
Its largest singular value is $\|J\|_2 = 10$ (attained on $(1/\sqrt{2}, 1/\sqrt{2})$), so
$\|J\|_2^2 \cdot C_{\mathrm{LS}} / 2 = 100 \cdot (9/100) = 9$, yet
$G(\theta) = J^\top H_z(y^{\mathrm{LS}}) J = H_z(y^{\mathrm{LS}})$ has
$\lambda_{\max}(G(\theta)) \le 9/50 < 9$. -/
theorem counterexample_labelSmooth_gn_invertible :
    let J : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = j then (11 / 2 : ℝ) else (9 / 2 : ℝ)
    let yLS : Fin 2 → ℝ := labelSmoothTarget (1 / 10 : ℝ) 0
    let u : Fin 2 → ℝ := fun _ ↦ 1 / Real.sqrt 2
    J.det = 10 ∧
      u ⬝ᵥ u = 1 ∧
      (J *ᵥ u) ⬝ᵥ (J *ᵥ u) = 100 ∧
      gaussNewtonHessian J yLS = logitHessian yLS ∧
      maxEig (gaussNewtonHessian_isHermitian J yLS) ≤ 9 / 50 ∧
      maxEig (gaussNewtonHessian_isHermitian J yLS) <
        100 * (labelSmoothConst 2 (1 / 10 : ℝ) / 2) := by
  intro J yLS u
  have hdet : J.det = 10 := by
    simp [Matrix.det_fin_two, J]
    norm_num
  have hu : u ⬝ᵥ u = 1 := by
    simp only [dotProduct, Fin.sum_univ_two, u]
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hJu : (J *ᵥ u) ⬝ᵥ (J *ᵥ u) = 100 := by
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, J, u, Matrix.of_apply,
      Fin.reduceEq, ↓reduceIte]
    field_simp [hne]
    nlinarith [hsq]
  have hGeq : gaussNewtonHessian J yLS = logitHessian yLS := by
    ext i j
    simp only [gaussNewtonHessian_def, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
      J, logitHessian_apply, yLS, labelSmoothTarget]
    fin_cases i <;> fin_cases j <;> norm_num
  have hle : maxEig (gaussNewtonHessian_isHermitian J yLS) ≤ 9 / 50 := by
    rw [maxEig_congr hGeq _ (logitHessian_isHermitian yLS)]
    have htr := maxEig_logitHessian_le_trace
      (fun k ↦ (labelSmoothTarget_pos (K := 2) (by decide) (α := 1 / 10)
        (by norm_num) (by norm_num) 0 k).le)
      (sum_labelSmoothTarget_eq_one (K := 2) (by decide) (1 / 10 : ℝ) 0)
    rw [trace_logitHessian_labelSmoothTarget (by decide)] at htr
    exact htr.trans_eq (by rw [labelSmoothConst_def]; norm_num)
  refine ⟨hdet, hu, hJu, hGeq, hle, ?_⟩
  rw [labelSmoothConst_def]
  linarith [show (100 : ℝ) * ((1 / 10 : ℝ) * (2 - 1 / 10 * (1 + 1 / ((2 : ℝ) - 1))) / 2) = 9 by
    norm_num]

/-! ### 3. Sharp Repaired Lower Bounds under Centered-Subspace Minimum Singular Value -/

/-- PSD Cauchy-Schwarz inequality for a real symmetric positive semi-definite matrix `H`:
if `H *ᵥ w = lam • w` with `lam > 0` and `w ⬝ᵥ w = 1`, then for every `x`,
`(w ⬝ᵥ H *ᵥ x) ^ 2 ≤ lam * (x ⬝ᵥ H *ᵥ x)`. -/
private lemma psd_cauchy_schwarz_eigenvector {K : ℕ} {H : Matrix (Fin K) (Fin K) ℝ}
    (hH : H.PosSemidef) {w : Fin K → ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hw_unit : w ⬝ᵥ w = 1) (hw_eig : H *ᵥ w = lam • w) (x : Fin K → ℝ) :
    (w ⬝ᵥ (H *ᵥ x)) ^ 2 ≤ lam * (x ⬝ᵥ (H *ᵥ x)) := by
  set t : ℝ := (w ⬝ᵥ (H *ᵥ x)) / lam
  have hquad : 0 ≤ (x - t • w) ⬝ᵥ (H *ᵥ (x - t • w)) := by
    simpa [star_trivial] using hH.dotProduct_mulVec_nonneg (x - t • w)
  have hH_sym : Hᵀ = H := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hH.isHermitian.eq
  have hsym : x ⬝ᵥ (H *ᵥ w) = w ⬝ᵥ (H *ᵥ x) := by
    calc
      x ⬝ᵥ (H *ᵥ w) = (x ᵥ* H) ⬝ᵥ w := Matrix.dotProduct_mulVec x H w
      _ = (x ᵥ* Hᵀ) ⬝ᵥ w := by rw [hH_sym]
      _ = (H *ᵥ x) ⬝ᵥ w := by rw [Matrix.vecMul_transpose]
      _ = w ⬝ᵥ (H *ᵥ x) := dotProduct_comm _ _
  have hww : w ⬝ᵥ (H *ᵥ w) = lam := by
    rw [hw_eig, dotProduct_smul, hw_unit, smul_eq_mul, mul_one]
  have hexp : (x - t • w) ⬝ᵥ (H *ᵥ (x - t • w)) =
      x ⬝ᵥ (H *ᵥ x) - 2 * t * (w ⬝ᵥ (H *ᵥ x)) + t ^ 2 * lam := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, sub_dotProduct, sub_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, hsym, hww]
    ring
  rw [hexp] at hquad
  have hsimp : x ⬝ᵥ (H *ᵥ x) - 2 * t * (w ⬝ᵥ (H *ᵥ x)) + t ^ 2 * lam =
      x ⬝ᵥ (H *ᵥ x) - (w ⬝ᵥ (H *ᵥ x)) ^ 2 / lam := by
    dsimp only [t]
    field_simp [hlam.ne']
    ring
  rw [hsimp] at hquad
  have hdiv : (w ⬝ᵥ (H *ᵥ x)) ^ 2 / lam ≤ x ⬝ᵥ (H *ᵥ x) := by linarith
  exact (div_le_iff₀ hlam).mp hdiv |> fun h ↦ by linarith

/-- **Sharp Repaired Gauss-Newton Eigenvalue Lower Bound**:
if `yHat` is a probability vector (`∀ k, 0 ≤ yHat k` and `∑ k, yHat k = 1`) and the transpose
Jacobian `Jᵀ` has minimum singular value at least `σ` on the centered logit subspace
`{w : ∑ k, w k = 0}`, i.e., `∀ w, (∑ k, w k = 0) → σ ^ 2 * (w ⬝ᵥ w) ≤ (Jᵀ *ᵥ w) ⬝ᵥ (Jᵀ *ᵥ w)`,
then `σ ^ 2 * λ_max(H_z(yHat)) ≤ λ_max(Jᵀ H_z(yHat) J)`. -/
theorem maxEig_gaussNewtonHessian_ge_of_minSingVal {K d : ℕ} [NeZero K] [NeZero d]
    (J : Matrix (Fin K) (Fin d) ℝ) {yHat : Fin K → ℝ}
    (hy_nonneg : ∀ k : Fin K, 0 ≤ yHat k) (hy_sum : ∑ k : Fin K, yHat k = 1) {σ : ℝ}
    (hJ : ∀ w : Fin K → ℝ, (∑ k : Fin K, w k = 0) →
      σ ^ 2 * (w ⬝ᵥ w) ≤ (Jᵀ *ᵥ w) ⬝ᵥ (Jᵀ *ᵥ w)) :
    σ ^ 2 * maxEig (logitHessian_isHermitian yHat) ≤
      maxEig (gaussNewtonHessian_isHermitian J yHat) := by
  set lam : ℝ := maxEig (logitHessian_isHermitian yHat)
  have hlam_nn : 0 ≤ lam := maxEig_logitHessian_nonneg hy_nonneg hy_sum
  rcases eq_or_lt_of_le hlam_nn with hlam0 | hlam_pos
  · rw [← hlam0, mul_zero]
    exact maxEig_gaussNewtonHessian_nonneg J hy_nonneg hy_sum
  · rcases exists_unit_eigenvector_maxEig (logitHessian_isHermitian yHat) with ⟨w, hw_unit, hw_eig⟩
    have hHz_sym : (logitHessian yHat)ᵀ = logitHessian yHat := (logitHessian_isSymm yHat).eq
    have hw_sum : ∑ k : Fin K, w k = 0 := by
      have h1 : (fun _ : Fin K ↦ (1 : ℝ)) ⬝ᵥ (logitHessian yHat *ᵥ w) = 0 := by
        calc
          (fun _ : Fin K ↦ (1 : ℝ)) ⬝ᵥ (logitHessian yHat *ᵥ w)
            = ((fun _ : Fin K ↦ (1 : ℝ)) ᵥ* (logitHessian yHat)ᵀ) ⬝ᵥ w := by
                rw [hHz_sym, Matrix.dotProduct_mulVec]
          _ = (logitHessian yHat *ᵥ (fun _ : Fin K ↦ (1 : ℝ))) ⬝ᵥ w := by
                rw [Matrix.vecMul_transpose]
          _ = 0 := by rw [logitHessian_mulVec_const hy_sum 1, zero_dotProduct]
      rw [hw_eig, dotProduct_smul, smul_eq_mul] at h1
      have hsum_eq : (fun _ : Fin K ↦ (1 : ℝ)) ⬝ᵥ w = ∑ k : Fin K, w k := by
        simp [dotProduct]
      rw [hsum_eq] at h1
      exact (mul_eq_zero.mp h1).resolve_left hlam_pos.ne'
    set u : Fin d → ℝ := Jᵀ *ᵥ w
    have hu_ge : σ ^ 2 ≤ u ⬝ᵥ u := by
      simpa [hw_unit] using hJ w hw_sum
    have hcs := psd_cauchy_schwarz_eigenvector (logitHessian_posSemidef hy_nonneg hy_sum)
      hlam_pos hw_unit hw_eig (J *ᵥ u)
    have hlhs : w ⬝ᵥ (logitHessian yHat *ᵥ (J *ᵥ u)) = lam * (u ⬝ᵥ u) := by
      calc
        w ⬝ᵥ (logitHessian yHat *ᵥ (J *ᵥ u))
          = (w ᵥ* (logitHessian yHat)ᵀ) ⬝ᵥ (J *ᵥ u) := by
              rw [hHz_sym, Matrix.dotProduct_mulVec]
        _ = (logitHessian yHat *ᵥ w) ⬝ᵥ (J *ᵥ u) := by rw [Matrix.vecMul_transpose]
        _ = lam * (w ⬝ᵥ (J *ᵥ u)) := by rw [hw_eig, smul_dotProduct, smul_eq_mul]
        _ = lam * ((w ᵥ* (Jᵀ)ᵀ) ⬝ᵥ u) := by
              rw [Matrix.transpose_transpose, Matrix.dotProduct_mulVec]
        _ = lam * (u ⬝ᵥ u) := by rw [Matrix.vecMul_transpose]
    have hrhs : (J *ᵥ u) ⬝ᵥ (logitHessian yHat *ᵥ (J *ᵥ u)) =
        u ⬝ᵥ (gaussNewtonHessian J yHat *ᵥ u) :=
      (dotProduct_gaussNewtonHessian_eq J yHat u).symm
    rw [hlhs, hrhs] at hcs
    have hray := dotProduct_mulVec_le_maxEig (gaussNewtonHessian_isHermitian J yHat) u
    have hcomb : lam ^ 2 * (u ⬝ᵥ u) ^ 2 ≤
        lam * (maxEig (gaussNewtonHessian_isHermitian J yHat) * (u ⬝ᵥ u)) := by
      calc
        lam ^ 2 * (u ⬝ᵥ u) ^ 2 = (lam * (u ⬝ᵥ u)) ^ 2 := by ring
        _ ≤ lam * (u ⬝ᵥ (gaussNewtonHessian J yHat *ᵥ u)) := hcs
        _ ≤ lam * (maxEig (gaussNewtonHessian_isHermitian J yHat) * (u ⬝ᵥ u)) :=
          mul_le_mul_of_nonneg_left hray hlam_pos.le
    have hu_nn : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (u i)
    rcases eq_or_lt_of_le hu_nn with hu0 | hu_pos
    · have hσ0 : σ ^ 2 = 0 := le_antisymm (hu_ge.trans_eq hu0.symm) (sq_nonneg σ)
      rw [hσ0, zero_mul]
      exact maxEig_gaussNewtonHessian_nonneg J hy_nonneg hy_sum
    · have hcancel : lam * (u ⬝ᵥ u) ≤ maxEig (gaussNewtonHessian_isHermitian J yHat) := by
        have hpos : 0 < lam * (u ⬝ᵥ u) := mul_pos hlam_pos hu_pos
        nlinarith
      exact (mul_le_mul_of_nonneg_right hu_ge hlam_pos.le).trans (by linarith)

/-- Corollary for Label Smoothing: under the centered-subspace minimum singular value bound `σ`,
`σ ^ 2 * (C_LS(K, α) / K) ≤ λ_max(G(θ))`. -/
theorem maxEig_gaussNewtonHessian_labelSmoothTarget_ge {K d : ℕ} [NeZero K] [NeZero d]
    (hK : 2 ≤ K) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (r : Fin K)
    (J : Matrix (Fin K) (Fin d) ℝ) {σ : ℝ}
    (hJ : ∀ w : Fin K → ℝ, (∑ k : Fin K, w k = 0) →
      σ ^ 2 * (w ⬝ᵥ w) ≤ (Jᵀ *ᵥ w) ⬝ᵥ (Jᵀ *ᵥ w)) :
    σ ^ 2 * (labelSmoothConst K α / (K : ℝ)) ≤
      maxEig (gaussNewtonHessian_isHermitian J (labelSmoothTarget α r)) := by
  exact (mul_le_mul_of_nonneg_left (maxEig_logitHessian_labelSmoothTarget_ge hK α r)
    (sq_nonneg σ)).trans
    (maxEig_gaussNewtonHessian_ge_of_minSingVal J
      (fun k ↦ (labelSmoothTarget_pos hK hα0 hα1 r k).le)
      (sum_labelSmoothTarget_eq_one hK α r) hJ)

/-- **Asymptotic Non-Vanishing Hessian under Label Smoothing (Appendix C.4.3 repaired)**:
as probability vectors `yHat t` converge to `labelSmoothTarget α r` (`2 ≤ K`),
with uniform centered-subspace Jacobian lower bound `σ` and uniformly bounded second
derivatives `H2 t`, for every threshold `c < σ ^ 2 * (C_LS(K, α) / K)` the canonical maximum
eigenvalue of the full parameter Hessian satisfies `c ≤ λ_max(H_θ^{(t)})` for all sufficiently
large `t`. -/
theorem eventually_maxEig_paramHessian_labelSmooth_ge {K d : ℕ} [NeZero K] [NeZero d]
    (hK : 2 ≤ K) (α : ℝ) (r : Fin K)
    {J : ℕ → Matrix (Fin K) (Fin d) ℝ}
    {yHat : ℕ → Fin K → ℝ}
    {H2 : ℕ → Fin K → Matrix (Fin d) (Fin d) ℝ}
    (hy_nonneg : ∀ t k, 0 ≤ yHat t k)
    (hy_sum : ∀ t, ∑ k : Fin K, yHat t k = 1)
    (hH2_sym : ∀ t k, (H2 t k).IsHermitian)
    {σ M₂ : ℝ}
    (hJ : ∀ t, ∀ w : Fin K → ℝ, (∑ k : Fin K, w k = 0) →
      σ ^ 2 * (w ⬝ᵥ w) ≤ ((J t)ᵀ *ᵥ w) ⬝ᵥ ((J t)ᵀ *ᵥ w))
    (hH2 : ∀ t k, ∀ u : Fin d → ℝ, u ⬝ᵥ u = 1 → |u ⬝ᵥ (H2 t k *ᵥ u)| ≤ M₂)
    (hlim : Filter.Tendsto yHat Filter.atTop (nhds (labelSmoothTarget α r)))
    {c : ℝ} (hc : c < σ ^ 2 * (labelSmoothConst K α / (K : ℝ))) :
    ∀ᶠ t in Filter.atTop,
      c ≤ maxEig (paramHessian_isHermitian (J t) (yHat t) (labelSmoothTarget α r) (hH2_sym t)) := by
  have hlower_lim : Filter.Tendsto
      (fun t ↦ σ ^ 2 * (Matrix.trace (logitHessian (yHat t)) / (K : ℝ)) -
        M₂ * ∑ k : Fin K, |yHat t k - labelSmoothTarget α r k|)
      Filter.atTop (nhds (σ ^ 2 * (labelSmoothConst K α / (K : ℝ)))) := by
    have htr : Filter.Tendsto
        (fun t ↦ σ ^ 2 * (Matrix.trace (logitHessian (yHat t)) / (K : ℝ)))
        Filter.atTop (nhds (σ ^ 2 * (labelSmoothConst K α / (K : ℝ)))) :=
      ((tendsto_trace_logitHessian_labelSmoothTarget hK α r hlim).div_const (K : ℝ)).const_mul
        (σ ^ 2)
    have herr : Filter.Tendsto
        (fun t ↦ M₂ * ∑ k : Fin K, |yHat t k - labelSmoothTarget α r k|)
        Filter.atTop (nhds 0) := by
      have h0 : (0 : ℝ) = M₂ * ∑ k : Fin K,
          |labelSmoothTarget α r k - labelSmoothTarget α r k| := by simp
      rw [h0]
      have hcont : Continuous
          (fun v : Fin K → ℝ ↦ M₂ * ∑ k : Fin K, |v k - labelSmoothTarget α r k|) := by
        fun_prop
      exact (hcont.tendsto (labelSmoothTarget α r)).comp hlim
    simpa using htr.sub herr
  filter_upwards [hlower_lim.eventually (lt_mem_nhds hc)] with t ht
  have hG_ge : σ ^ 2 * (Matrix.trace (logitHessian (yHat t)) / (K : ℝ)) ≤
      maxEig (gaussNewtonHessian_isHermitian (J t) (yHat t)) :=
    (mul_le_mul_of_nonneg_left (trace_div_le_maxEig_logitHessian (yHat t)) (sq_nonneg σ)).trans
      (maxEig_gaussNewtonHessian_ge_of_minSingVal (J t) (hy_nonneg t) (hy_sum t) (hJ t))
  have hpert := maxEig_sub_le_maxEig_add (gaussNewtonHessian_isHermitian (J t) (yHat t))
    (residualHessian_isHermitian (yHat t) (labelSmoothTarget α r) (hH2_sym t))
    (fun u hu ↦ abs_dotProduct_residualHessian_le (yHat t) (labelSmoothTarget α r) (H2 t) hu
      (hH2 t))
  exact ht.le.trans ((sub_le_sub_right hG_ge _).trans hpert)

/-- Under Label Smoothing (`2 ≤ K`, `α ∈ (0, 1)`, `σ > 0`), the parameter Hessian maximum
eigenvalue does NOT converge to `0`. -/
theorem not_tendsto_maxEig_paramHessian_zero_of_labelSmooth {K d : ℕ} [NeZero K] [NeZero d]
    (hK : 2 ≤ K) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (r : Fin K)
    {J : ℕ → Matrix (Fin K) (Fin d) ℝ}
    {yHat : ℕ → Fin K → ℝ}
    {H2 : ℕ → Fin K → Matrix (Fin d) (Fin d) ℝ}
    (hy_nonneg : ∀ t k, 0 ≤ yHat t k)
    (hy_sum : ∀ t, ∑ k : Fin K, yHat t k = 1)
    (hH2_sym : ∀ t k, (H2 t k).IsHermitian)
    {σ M₂ : ℝ} (hσ : 0 < σ)
    (hJ : ∀ t, ∀ w : Fin K → ℝ, (∑ k : Fin K, w k = 0) →
      σ ^ 2 * (w ⬝ᵥ w) ≤ ((J t)ᵀ *ᵥ w) ⬝ᵥ ((J t)ᵀ *ᵥ w))
    (hH2 : ∀ t k, ∀ u : Fin d → ℝ, u ⬝ᵥ u = 1 → |u ⬝ᵥ (H2 t k *ᵥ u)| ≤ M₂)
    (hlim : Filter.Tendsto yHat Filter.atTop (nhds (labelSmoothTarget α r))) :
    ¬ Filter.Tendsto
      (fun t ↦ maxEig (paramHessian_isHermitian (J t) (yHat t) (labelSmoothTarget α r) (hH2_sym t)))
      Filter.atTop (nhds 0) := by
  intro hzero
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (NeZero.pos K)
  have hpos : 0 < σ ^ 2 * (labelSmoothConst K α / (K : ℝ)) :=
    mul_pos (sq_pos_of_pos hσ) (div_pos (labelSmoothConst_pos hK hα0 hα1) hK_pos)
  set c : ℝ := σ ^ 2 * (labelSmoothConst K α / (K : ℝ)) / 2
  have hc_pos : 0 < c := half_pos hpos
  have hc_lt : c < σ ^ 2 * (labelSmoothConst K α / (K : ℝ)) := by
    dsimp only [c]
    linarith
  have hev_ge := eventually_maxEig_paramHessian_labelSmooth_ge hK α r hy_nonneg hy_sum
    hH2_sym hJ hH2 hlim hc_lt
  have hev_lt := hzero.eventually (gt_mem_nhds hc_pos)
  obtain ⟨t, ht1, ht2⟩ := (hev_ge.and hev_lt).exists
  linarith

/-- **$C^2$ Network Non-Vanishing Hessian under Label Smoothing**:
for a genuine $C^2$ logit map `z : (Fin d → ℝ) → (Fin K → ℝ)` along `θ : ℕ → Fin d → ℝ` whose
softmax predictions converge to `labelSmoothTarget α r`, with uniform centered-subspace minimum
singular value `σ` and uniformly bounded second derivatives, the canonical maximum eigenvalue
of `hessianMatrix (fun θ' ↦ crossEntropyLoss (labelSmoothTarget α r) (z θ')) (θ t)` eventually
exceeds any `c < σ ^ 2 * (C_LS(K, α) / K)`. -/
theorem eventually_hessian_maxEig_ge_of_labelSmooth {K d : ℕ} [NeZero K] [NeZero d]
    (hK : 2 ≤ K) (α : ℝ) (r : Fin K)
    {z : (Fin d → ℝ) → (Fin K → ℝ)} {θ : ℕ → Fin d → ℝ}
    (hz : ∀ t, ContDiffAt ℝ 2 z (θ t))
    {σ M₂ : ℝ}
    (hJ : ∀ t, ∀ w : Fin K → ℝ, (∑ k : Fin K, w k = 0) →
      σ ^ 2 * (w ⬝ᵥ w) ≤ ((jacobianMatrix z (θ t))ᵀ *ᵥ w) ⬝ᵥ ((jacobianMatrix z (θ t))ᵀ *ᵥ w))
    (hH2 : ∀ t k, ∀ u : Fin d → ℝ, u ⬝ᵥ u = 1 →
      |u ⬝ᵥ (hessianMatrix (fun θ' ↦ z θ' k) (θ t) *ᵥ u)| ≤ M₂)
    (hlim : Filter.Tendsto (fun t ↦ Finset.univ.softmax (z (θ t)))
      Filter.atTop (nhds (labelSmoothTarget α r)))
    {c : ℝ} (hc : c < σ ^ 2 * (labelSmoothConst K α / (K : ℝ))) :
    ∀ᶠ t in Filter.atTop,
      c ≤ maxEig (hessianMatrix_isHermitian_of_contDiffAt
        (f := fun θ' ↦ crossEntropyLoss (labelSmoothTarget α r) (z θ')) (θ := θ t)
        ((contDiff_crossEntropyLoss (labelSmoothTarget α r)).contDiffAt.comp (θ t) (hz t))) := by
  have hy_nonneg : ∀ t k, 0 ≤ Finset.univ.softmax (z (θ t)) k := fun t k ↦
    Finset.softmax_nonneg Finset.univ (z (θ t)) k
  have hy_sum : ∀ t, ∑ k : Fin K, Finset.univ.softmax (z (θ t)) k = 1 := fun t ↦
    Finset.sum_softmax Finset.univ_nonempty (z (θ t))
  have hH2_sym : ∀ t k, (hessianMatrix (fun θ' ↦ z θ' k) (θ t)).IsHermitian := fun t k ↦
    hessianMatrix_isHermitian_of_contDiffAt
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) k).contDiff.contDiffAt.comp
        (θ t) (hz t))
  have hev := eventually_maxEig_paramHessian_labelSmooth_ge hK α r hy_nonneg hy_sum hH2_sym
    hJ hH2 hlim hc
  filter_upwards [hev] with t ht
  rwa [maxEig_congr
    (hessianMatrix_crossEntropyLoss_comp_eq_paramHessian (hz t) (labelSmoothTarget α r)) _ _]

/-- For a genuine $C^2$ network under Label Smoothing (`2 ≤ K`, `α ∈ (0, 1)`, `σ > 0`), the
canonical maximum eigenvalue of the actual parameter Hessian does NOT converge to `0`. -/
theorem not_tendsto_hessian_maxEig_zero_of_labelSmooth {K d : ℕ} [NeZero K] [NeZero d]
    (hK : 2 ≤ K) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (r : Fin K)
    {z : (Fin d → ℝ) → (Fin K → ℝ)} {θ : ℕ → Fin d → ℝ}
    (hz : ∀ t, ContDiffAt ℝ 2 z (θ t))
    {σ M₂ : ℝ} (hσ : 0 < σ)
    (hJ : ∀ t, ∀ w : Fin K → ℝ, (∑ k : Fin K, w k = 0) →
      σ ^ 2 * (w ⬝ᵥ w) ≤ ((jacobianMatrix z (θ t))ᵀ *ᵥ w) ⬝ᵥ ((jacobianMatrix z (θ t))ᵀ *ᵥ w))
    (hH2 : ∀ t k, ∀ u : Fin d → ℝ, u ⬝ᵥ u = 1 →
      |u ⬝ᵥ (hessianMatrix (fun θ' ↦ z θ' k) (θ t) *ᵥ u)| ≤ M₂)
    (hlim : Filter.Tendsto (fun t ↦ Finset.univ.softmax (z (θ t)))
      Filter.atTop (nhds (labelSmoothTarget α r))) :
    ¬ Filter.Tendsto
      (fun t ↦ maxEig (hessianMatrix_isHermitian_of_contDiffAt
        (f := fun θ' ↦ crossEntropyLoss (labelSmoothTarget α r) (z θ')) (θ := θ t)
        ((contDiff_crossEntropyLoss (labelSmoothTarget α r)).contDiffAt.comp (θ t) (hz t))))
      Filter.atTop (nhds 0) := by
  intro hzero
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (NeZero.pos K)
  have hpos : 0 < σ ^ 2 * (labelSmoothConst K α / (K : ℝ)) :=
    mul_pos (sq_pos_of_pos hσ) (div_pos (labelSmoothConst_pos hK hα0 hα1) hK_pos)
  set c : ℝ := σ ^ 2 * (labelSmoothConst K α / (K : ℝ)) / 2
  have hc_pos : 0 < c := half_pos hpos
  have hc_lt : c < σ ^ 2 * (labelSmoothConst K α / (K : ℝ)) := by
    dsimp only [c]
    linarith
  have hev_ge := eventually_hessian_maxEig_ge_of_labelSmooth hK α r hz hJ hH2 hlim hc_lt
  have hev_lt := hzero.eventually (gt_mem_nhds hc_pos)
  obtain ⟨t, ht1, ht2⟩ := (hev_ge.and hev_lt).exists
  linarith

/-! ### 4. Concrete Intended-Domain Non-Vacuity Benchmarks -/

theorem labelSmoothConst_three_tenth :
    labelSmoothConst 3 (1 / 10 : ℝ) = 37 / 200 := by
  norm_num [labelSmoothConst]

/-- For `K = 3` and `α = 1/10`, `λ_max(H_z(y^LS)) ≥ 37 / 600 > 0`, contrasted against
`λ_max(H_z(e_r)) = 0`. -/
theorem maxEig_logitHessian_three_tenth_ge (r : Fin 3) :
    (37 / 600 : ℝ) ≤ maxEig (logitHessian_isHermitian (labelSmoothTarget (1 / 10 : ℝ) r)) ∧
      maxEig (logitHessian_isHermitian (Pi.single r (1 : ℝ) : Fin 3 → ℝ)) = 0 := by
  refine ⟨?_, maxEig_logitHessian_oneHot r⟩
  have h := maxEig_logitHessian_labelSmoothTarget_ge (K := 3) (by decide) (1 / 10 : ℝ) r
  rw [labelSmoothConst_three_tenth] at h
  norm_num at h
  exact h

/-- Concrete intended-domain $C^2$ witness for `eventually_hessian_maxEig_ge_of_labelSmooth`:
for `z = id : (Fin 3 → ℝ) → (Fin 3 → ℝ)` at constant logit `θ_* = (log 18, 0, 0)`,
`softmax(θ_*) = labelSmoothTarget (1/10) 0`, `σ = 1`, `M₂ = 0`, and the actual second-order
Fréchet Hessian satisfies `λ_max(H_θ) ≥ 1 / 20` eventually (and in fact at every `t`). -/
theorem witness_labelSmooth_hessian_linear :
    let θ : ℕ → Fin 3 → ℝ := fun _ k ↦ if k = 0 then Real.log 18 else 0
    ∀ᶠ t in Filter.atTop,
      (1 / 20 : ℝ) ≤ maxEig (hessianMatrix_isHermitian_of_contDiffAt
        (f := fun θ' : Fin 3 → ℝ ↦ crossEntropyLoss (labelSmoothTarget (1 / 10 : ℝ) 0) θ')
        (θ := θ t)
        ((contDiff_crossEntropyLoss (labelSmoothTarget (1 / 10 : ℝ) 0)).contDiffAt.comp (θ t)
          contDiffAt_id)) := by
  intro θ
  have hJ : ∀ t, ∀ w : Fin 3 → ℝ, (∑ k : Fin 3, w k = 0) →
      (1 : ℝ) ^ 2 * (w ⬝ᵥ w) ≤
        ((jacobianMatrix (id : (Fin 3 → ℝ) → Fin 3 → ℝ) (θ t))ᵀ *ᵥ w) ⬝ᵥ
          ((jacobianMatrix (id : (Fin 3 → ℝ) → Fin 3 → ℝ) (θ t))ᵀ *ᵥ w) := by
    intro t w _
    have hid : jacobianMatrix (id : (Fin 3 → ℝ) → Fin 3 → ℝ) (θ t) = 1 := by
      ext i j
      rw [jacobianMatrix_def, Matrix.one_apply]
      have hfd : fderiv ℝ (fun θ' : Fin 3 → ℝ ↦ θ' i) (θ t) =
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).hasFDerivAt.fderiv
      rw [show (fun θ' : Fin 3 → ℝ ↦ id θ' i) = (fun θ' : Fin 3 → ℝ ↦ θ' i) from rfl, hfd]
      simp [Pi.single_apply]
    rw [hid, Matrix.transpose_one, Matrix.one_mulVec, one_pow, one_mul]
  have hH2 : ∀ t (k : Fin 3), ∀ u : Fin 3 → ℝ, u ⬝ᵥ u = 1 →
      |u ⬝ᵥ (hessianMatrix (fun θ' : Fin 3 → ℝ ↦ θ' k) (θ t) *ᵥ u)| ≤ (0 : ℝ) := by
    intro t k u _
    have hzero : hessianMatrix (fun θ' : Fin 3 → ℝ ↦ θ' k) (θ t) = 0 := by
      ext i j
      rw [hessianMatrix_def, Matrix.zero_apply]
      have hfd : ∀ θ' : Fin 3 → ℝ, fderiv ℝ (fun x : Fin 3 → ℝ ↦ x k) θ' =
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k := fun θ' ↦
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k).hasFDerivAt.fderiv
      simp_rw [hfd]
      simp
    simp [hzero]
  have hsoft : ∀ t, Finset.univ.softmax (θ t) = labelSmoothTarget (1 / 10 : ℝ) 0 := by
    intro t
    ext k
    fin_cases k
    · simp [Finset.softmax_apply, Fin.sum_univ_three, θ, Real.exp_log (by norm_num : (0 : ℝ) < 18)]
      norm_num
    · simp [Finset.softmax_apply, Fin.sum_univ_three, θ, labelSmoothTarget,
        Real.exp_log (by norm_num : (0 : ℝ) < 18)]
      norm_num
    · simp [Finset.softmax_apply, Fin.sum_univ_three, θ, labelSmoothTarget,
        Real.exp_log (by norm_num : (0 : ℝ) < 18)]
      norm_num
  have hlim : Filter.Tendsto (fun t ↦ Finset.univ.softmax (θ t))
      Filter.atTop (nhds (labelSmoothTarget (1 / 10 : ℝ) 0)) := by
    simp_rw [hsoft]
    exact tendsto_const_nhds
  have hc : (1 / 20 : ℝ) < (1 : ℝ) ^ 2 * (labelSmoothConst 3 (1 / 10 : ℝ) / (3 : ℝ)) := by
    rw [labelSmoothConst_three_tenth]
    norm_num
  exact eventually_hessian_maxEig_ge_of_labelSmooth (K := 3) (by decide)
    (1 / 10 : ℝ) (0 : Fin 3) (fun _ ↦ contDiffAt_id) hJ hH2 hlim hc

end Papers.arxiv_2605_06152
