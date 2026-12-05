module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anik Kumar Paul, Nibedita Roy, Nagesh
   Talagani, Swetha Ganesh, Gugan Thoppe, Alexandre Reiffers-Masson, "Adversary-Robust Learning
   from Fully Asynchronous Directional Derivative Estimates", arXiv:2605.09337 (v1),
   https://arxiv.org/abs/2605.09337. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_09337.FirstOrderOracle

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Zeroth-Order Finite-Difference Oracle Model, Lemma B.2, and Remark B.1

This module formalizes the zeroth-order two-point finite-difference oracle model, deterministic
Taylor bias bounds, repaired conditional second-moment bounds (Lemma B.2), and coupled-noise
specialization (Remark B.1) from Appendix B.1 of `arXiv:2605.09337v1`:

1. **Zeroth-order finite-difference response and Taylor bias vector** (`zerothOrderResponse`,
   `zerothOrderBiasVec`, `zerothOrderResponse_eq`, `zerothOrderBiasVec_quadratic_eq_zero`,
   `abs_zerothOrderBiasVec_apply_le`, `norm_sq_zerothOrderBiasVec_le`, `norm_zerothOrderBiasVec_le`,
   `continuous_zerothOrderBiasVec`): exact decomposition into directional gradient, Taylor bias
   $\mathrm{B}(n)$ with $\|\mathrm{B}(n)\|_\infty \le L \lambda_n \bar{A}^2$, and finite-difference
   evaluation noise.
2. **Zeroth-order oracle model, Lemma B.2, and Remark B.1** (`IsZerothOrderOracleNoise`,
   `condExp_asyncFastDrift_zerothOrder`, `condExp_norm_sq_asyncFastDrift_zerothOrder`,
   `condExp_norm_sq_asyncFastDrift_zerothOrder_of_bias_eq_zero`,
   `condExp_norm_sq_asyncFastDrift_zerothOrder_coupled`): conditional expectation
   $\mathbb{E}[\widetilde{h}^{(w)}(n) \mid \mathcal{F}_n] =
   (A^{(w)})^\top \nabla f(x_{n-\tau_n^{(w)}}) - y_n^{(w)} + \mathrm{B}(n)$, repaired general
   second-moment bound $4 m N \|\cdot\|^2 + 4 m^2 N L^2 \bar{A}^4 \lambda_n^2 +
   \frac{2 K m^2 N}{\lambda_n^2}$, and coupled-noise bound ($K_3 = 0$).

## Main declarations

* `Papers.arxiv_2605_09337.zerothOrderResponse`, `Papers.arxiv_2605_09337.zerothOrderBiasVec`,
  `Papers.arxiv_2605_09337.zerothOrderResponse_eq`,
  `Papers.arxiv_2605_09337.abs_zerothOrderBiasVec_apply_le`,
  `Papers.arxiv_2605_09337.norm_sq_zerothOrderBiasVec_le`,
  `Papers.arxiv_2605_09337.norm_zerothOrderBiasVec_le`,
  `Papers.arxiv_2605_09337.continuous_zerothOrderBiasVec`.
* `Papers.arxiv_2605_09337.IsZerothOrderOracleNoise`,
  `Papers.arxiv_2605_09337.condExp_asyncFastDrift_zerothOrder`,
  `Papers.arxiv_2605_09337.condExp_norm_sq_asyncFastDrift_zerothOrder`,
  `Papers.arxiv_2605_09337.condExp_norm_sq_asyncFastDrift_zerothOrder_of_bias_eq_zero`,
  `Papers.arxiv_2605_09337.condExp_norm_sq_asyncFastDrift_zerothOrder_coupled`.

## Source correspondence

* `neurips_2026.tex` (`arXiv:2605.09337v1`):
  * Assumption 3 (`\label{noise-assump}`, lines 586–604) and (`\label{AZOSJDr}`, lines 3148–3164):
    `zerothOrderResponse`, `IsZerothOrderOracleNoise`.
  * Lemma B.2 (`\label{lem:approximated gradient}`, lines 3263–3492) and Remark B.1 (line 3494):
    `zerothOrderBiasVec`, `abs_zerothOrderBiasVec_apply_le`, `norm_zerothOrderBiasVec_le`,
    `condExp_asyncFastDrift_zerothOrder`, `condExp_norm_sq_asyncFastDrift_zerothOrder`,
    `condExp_norm_sq_asyncFastDrift_zerothOrder_of_bias_eq_zero`,
    `condExp_norm_sq_asyncFastDrift_zerothOrder_coupled`.

## Formalization Notes

* In Lemma B.2(b) (`\label{lem:approximated gradient}`, line 3282 of `arXiv:2605.09337v1`), the
  printed bound omits the factor $N$ (and $m$) on the $\frac{K m}{\lambda_n^2}$ variance term as
  well as the $+\,\mathcal{O}(\lambda_n^2)$ Taylor bias term from equation (`\label{first}`, line
  3476). `condExp_norm_sq_asyncFastDrift_zerothOrder` establishes the repaired bound; a concrete
  counterexample to the printed statement is given in
  `Papers.arxiv_2605_09337.ErrataCounterexamples`.
-/

public section

open Filter Finset Function MeasureTheory Metric Set
open scoped Topology InnerProductSpace NNReal ENNReal ProbabilityTheory

namespace Papers.arxiv_2605_09337

private theorem euclideanSpace_eq_sum_single {k : ℕ} (v : EuclideanSpace ℝ (Fin k)) :
    v = ∑ j : Fin k, v j • EuclideanSpace.single j (1 : ℝ) := by
  ext i
  simp [Finset.sum_apply, Pi.single_apply]

private theorem norm_add_sq_le_two_mul_add_two_mul {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u v : E) :
    ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have hdiff : 0 ≤ ‖u - v‖ ^ 2 := sq_nonneg _
  linarith [norm_add_sq_real u v, norm_sub_sq_real u v]

private theorem condExp_le_of_le_measurable_add_const_mul
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (ℱ : Filtration ℕ mΩ) (n : ℕ)
    {X D Z : Ω → ℝ} {c B : ℝ} (hc : 0 ≤ c)
    (hX_int : Integrable X μ)
    (hD_meas : StronglyMeasurable[ℱ n] D) (hD_int : Integrable D μ)
    (hZ_int : Integrable Z μ)
    (hZ_ce : μ[Z | ℱ n] ≤ᵐ[μ] fun _ ↦ B)
    (hpt : ∀ ω, X ω ≤ D ω + c * Z ω) :
    μ[X | ℱ n] ≤ᵐ[μ] fun ω ↦ D ω + c * B := by
  have hcZ_int : Integrable (c • Z) μ := hZ_int.smul c
  have hmono : μ[X | ℱ n] ≤ᵐ[μ] μ[D + c • Z | ℱ n] :=
    condExp_mono hX_int (hD_int.add hcZ_int) (ae_of_all _ fun ω ↦ hpt ω)
  have hD_ce : μ[D | ℱ n] = D := condExp_of_stronglyMeasurable (ℱ.le n) hD_meas hD_int
  filter_upwards [hmono, condExp_add hD_int hcZ_int (ℱ n),
    condExp_smul (μ := μ) c Z (ℱ n), hZ_ce] with ω hle hadd hsmul hZ
  have h1 : μ[D + c • Z | ℱ n] ω = D ω + c * μ[Z | ℱ n] ω := by
    rw [hadd, Pi.add_apply, hD_ce, hsmul, Pi.smul_apply, smul_eq_mul]
  have h2 : c * μ[Z | ℱ n] ω ≤ c * B := mul_le_mul_of_nonneg_left hZ hc
  linarith

private theorem condExp_smul_const {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} (ℱ : Filtration ℕ mΩ) (n : ℕ)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {φ : Ω → ℝ} (hφ : Integrable φ μ) (v₀ : E) :
    μ[fun ω ↦ φ ω • v₀ | ℱ n] =ᵐ[μ] fun ω ↦ μ[φ | ℱ n] ω • v₀ := by
  let T : ℝ →L[ℝ] E := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) v₀
  exact (T.comp_condExp_comm hφ).symm

private theorem condExp_euclideanSpace {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    (ℱ : Filtration ℕ mΩ) (n : ℕ)
    {k : ℕ} {V : Ω → EuclideanSpace ℝ (Fin k)}
    (hV : ∀ j : Fin k, Integrable (fun ω ↦ V ω j) μ) :
    μ[V | ℱ n] =ᵐ[μ] fun ω ↦ WithLp.toLp 2 (fun j ↦ μ[fun ω' ↦ V ω' j | ℱ n] ω) := by
  have hV_sum : V = ∑ j : Fin k, fun ω ↦ V ω j • EuclideanSpace.single j (1 : ℝ) := by
    ext ω i
    simpa [Finset.sum_apply] using congr_arg (fun v ↦ v i) (euclideanSpace_eq_sum_single (V ω))
  have hsum := condExp_finsetSum (s := Finset.univ)
    (f := fun j ω ↦ V ω j • EuclideanSpace.single j (1 : ℝ))
    (fun j _ ↦ (hV j).smul_const _) (ℱ n)
  have hall : (∑ j : Fin k, μ[fun ω ↦ V ω j • EuclideanSpace.single j (1 : ℝ) | ℱ n]) =ᵐ[μ]
      ∑ j : Fin k, fun ω ↦ μ[fun ω' ↦ V ω' j | ℱ n] ω • EuclideanSpace.single j (1 : ℝ) :=
    eventuallyEq_sum fun j _ ↦ condExp_smul_const ℱ n (hV j) (EuclideanSpace.single j (1 : ℝ))
  have hsum' : μ[V | ℱ n] =ᵐ[μ]
      ∑ j : Fin k, fun ω ↦ μ[fun ω' ↦ V ω' j | ℱ n] ω • EuclideanSpace.single j (1 : ℝ) := by
    conv_lhs => rw [hV_sum]
    exact hsum.trans hall
  filter_upwards [hsum'] with ω hω
  rw [hω]; ext i; simp [Finset.sum_apply, Pi.single_apply]

/-! ### 1. Zeroth-Order Response and Finite-Difference Taylor Bias -/

/-- Zeroth-order two-point finite-difference directional derivative estimate (`\label{AZOSJDr}`,
lines 3148–3164):
$Y_{n+1}^{(w)}(j) = \frac{f(x_{\mathrm{del}} + \lambda a_j^{(w)}) + \zeta^{(1)}(j) -
(f(x_{\mathrm{del}} - \lambda a_j^{(w)}) + \zeta^{(2)}(j))}{2 \lambda}$. -/
noncomputable def zerothOrderResponse {d N m : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (A : WorkerDictionary d N m)
    (x_del : EuclideanSpace ℝ (Fin d)) (lam : ℝ)
    (ζ₁ ζ₂ : Fin m → ℝ) (w : Fin N) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun j ↦
    (f (x_del + lam • A w j) + ζ₁ j - (f (x_del - lam • A w j) + ζ₂ j)) / (2 * lam))

/-- Definitional expansion of `zerothOrderResponse`. -/
theorem zerothOrderResponse_def {d N m : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (A : WorkerDictionary d N m)
    (x_del : EuclideanSpace ℝ (Fin d)) (lam : ℝ)
    (ζ₁ ζ₂ : Fin m → ℝ) (w : Fin N) :
    zerothOrderResponse f A x_del lam ζ₁ ζ₂ w =
      WithLp.toLp 2 (fun j ↦
        (f (x_del + lam • A w j) + ζ₁ j - (f (x_del - lam • A w j) + ζ₂ j)) / (2 * lam)) := by
  rfl

@[simp, grind =]
theorem zerothOrderResponse_apply {d N m : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (A : WorkerDictionary d N m)
    (x_del : EuclideanSpace ℝ (Fin d)) (lam : ℝ)
    (ζ₁ ζ₂ : Fin m → ℝ) (w : Fin N) (j : Fin m) :
    zerothOrderResponse f A x_del lam ζ₁ ζ₂ w j =
      (f (x_del + lam • A w j) + ζ₁ j - (f (x_del - lam • A w j) + ζ₂ j)) / (2 * lam) := by
  rfl

/-- Deterministic central finite-difference bias vector $\mathrm{B}(n) \in \mathbb{R}^m$ from
Lemma B.2(a) (`\label{lem:approximated gradient}`, lines 3270–3275 and 3389–3409). -/
noncomputable def zerothOrderBiasVec {d N m : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (A : WorkerDictionary d N m) (x_del : EuclideanSpace ℝ (Fin d))
    (lam : ℝ) (w : Fin N) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun j ↦ centralDiffBias f gradf x_del (A w j) lam)

/-- Definitional expansion of `zerothOrderBiasVec`. -/
theorem zerothOrderBiasVec_def {d N m : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (A : WorkerDictionary d N m) (x_del : EuclideanSpace ℝ (Fin d))
    (lam : ℝ) (w : Fin N) :
    zerothOrderBiasVec f gradf A x_del lam w =
      WithLp.toLp 2 (fun j ↦ centralDiffBias f gradf x_del (A w j) lam) := by
  rfl

@[simp, grind =]
theorem zerothOrderBiasVec_apply {d N m : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (A : WorkerDictionary d N m) (x_del : EuclideanSpace ℝ (Fin d))
    (lam : ℝ) (w : Fin N) (j : Fin m) :
    zerothOrderBiasVec f gradf A x_del lam w j =
      centralDiffBias f gradf x_del (A w j) lam := by
  rfl

/-- Exact decomposition of `zerothOrderResponse` into the true directional gradient
$(A^{(w)})^\top \nabla f(x_{\mathrm{del}})$, the deterministic Taylor bias vector
$\mathrm{B}(n)$, and the finite-difference evaluation noise
$\frac{\zeta^{(1)} - \zeta^{(2)}}{2 \lambda}$. -/
theorem zerothOrderResponse_eq {d N m : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (A : WorkerDictionary d N m) (x_del : EuclideanSpace ℝ (Fin d))
    (lam : ℝ) (ζ₁ ζ₂ : Fin m → ℝ) (w : Fin N) :
    zerothOrderResponse f A x_del lam ζ₁ ζ₂ w =
      dictTranspose A w (gradf x_del) + zerothOrderBiasVec f gradf A x_del lam w +
        WithLp.toLp 2 (fun j ↦ (ζ₁ j - ζ₂ j) / (2 * lam)) := by
  ext j
  simp only [zerothOrderResponse_apply, PiLp.add_apply, dictTranspose_apply,
    zerothOrderBiasVec_apply, centralDiffBias_def]
  ring

/-- For the quadratic objective $f(x) = \frac{L}{2}\|x\|^2$ with $\nabla f(x) = L x$ and any
$\lambda \ne 0$, the central finite-difference bias vector `zerothOrderBiasVec` vanishes
identically. -/
theorem zerothOrderBiasVec_quadratic_eq_zero {d N m : ℕ} (L : ℝ)
    (A : WorkerDictionary d N m) (x_del : EuclideanSpace ℝ (Fin d))
    {lam : ℝ} (hlam : lam ≠ 0) (w : Fin N) :
    zerothOrderBiasVec (fun x : EuclideanSpace ℝ (Fin d) ↦ (L / 2) * ‖x‖ ^ 2)
      (fun x : EuclideanSpace ℝ (Fin d) ↦ L • x) A x_del lam w = 0 := by
  ext j
  simp only [zerothOrderBiasVec_apply, centralDiffBias_def, PiLp.zero_apply]
  have hdiff : ‖x_del + lam • A w j‖ ^ 2 - ‖x_del - lam • A w j‖ ^ 2 =
      4 * lam * inner ℝ (A w j) x_del := by
    rw [norm_add_sq_real, norm_sub_sq_real, inner_smul_right, real_inner_comm x_del (A w j)]
    ring
  have h2 : 2 * lam ≠ 0 := mul_ne_zero two_ne_zero hlam
  rw [← mul_sub, hdiff, inner_smul_right]
  field_simp [h2]; ring

/-- **Lemma B.2(a), coordinatewise bias bound** (`\label{lem:approximated gradient}`,
lines 3273–3275 and 3408): under `IsSmoothCoerciveObjective f gradf L`, `IsDictionaryBound A A_bar`,
and `0 < lam`, every coordinate of $\mathrm{B}(n)$ satisfies
$|\mathrm{B}(n)(j)| \le L \lambda \bar{A}^2$. -/
theorem abs_zerothOrderBiasVec_apply_le {d N m : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L : ℝ}
    (hf : IsSmoothCoerciveObjective f gradf L)
    {A : WorkerDictionary d N m} {A_bar : ℝ} (hA : IsDictionaryBound A A_bar)
    (x_del : EuclideanSpace ℝ (Fin d)) {lam : ℝ} (hlam : 0 < lam)
    (w : Fin N) (j : Fin m) :
    |zerothOrderBiasVec f gradf A x_del lam w j| ≤ L * lam * A_bar ^ 2 := by
  rw [zerothOrderBiasVec_apply]
  refine (hf.abs_centralDiffBias_le x_del (A w j) hlam).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hf.L_pos.le hlam.le)
  exact pow_le_pow_left₀ (norm_nonneg _) (hA.norm_col_le w j) 2

/-- Squared Euclidean norm bound on `zerothOrderBiasVec`:
$\|\mathrm{B}(n)\|^2 \le m L^2 \bar{A}^4 \lambda^2$. -/
theorem norm_sq_zerothOrderBiasVec_le {d N m : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L : ℝ}
    (hf : IsSmoothCoerciveObjective f gradf L)
    {A : WorkerDictionary d N m} {A_bar : ℝ} (hA : IsDictionaryBound A A_bar)
    (x_del : EuclideanSpace ℝ (Fin d)) {lam : ℝ} (hlam : 0 < lam) (w : Fin N) :
    ‖zerothOrderBiasVec f gradf A x_del lam w‖ ^ 2 ≤
      (m : ℝ) * (L * lam * A_bar ^ 2) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  calc ∑ j : Fin m, ‖zerothOrderBiasVec f gradf A x_del lam w j‖ ^ 2
      ≤ ∑ _j : Fin m, (L * lam * A_bar ^ 2) ^ 2 := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _)
          (abs_zerothOrderBiasVec_apply_le hf hA x_del hlam w j) 2
    _ = (m : ℝ) * (L * lam * A_bar ^ 2) ^ 2 := by simp

/-- Euclidean norm bound on `zerothOrderBiasVec`:
$\|\mathrm{B}(n)\| \le \sqrt{m} L \lambda \bar{A}^2$. -/
theorem norm_zerothOrderBiasVec_le {d N m : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L : ℝ}
    (hf : IsSmoothCoerciveObjective f gradf L)
    {A : WorkerDictionary d N m} {A_bar : ℝ} (hA : IsDictionaryBound A A_bar)
    (x_del : EuclideanSpace ℝ (Fin d)) {lam : ℝ} (hlam : 0 < lam) (w : Fin N) :
    ‖zerothOrderBiasVec f gradf A x_del lam w‖ ≤
      Real.sqrt m * L * lam * A_bar ^ 2 := by
  have hnonneg : 0 ≤ Real.sqrt m * L * lam * A_bar ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hf.L_pos.le) hlam.le) (sq_nonneg _)
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hnonneg]
  refine Real.sqrt_le_sqrt ?_
  refine (norm_sq_zerothOrderBiasVec_le hf hA x_del hlam w).trans_eq ?_
  have hsq : Real.sqrt m ^ 2 = (m : ℝ) := Real.sq_sqrt (Nat.cast_nonneg m)
  calc (m : ℝ) * (L * lam * A_bar ^ 2) ^ 2
      = Real.sqrt m ^ 2 * (L * lam * A_bar ^ 2) ^ 2 := by rw [hsq]
    _ = (Real.sqrt m * L * lam * A_bar ^ 2) ^ 2 := by ring

/-- Continuity of `x_del ↦ zerothOrderBiasVec f gradf A x_del lam w` under continuity of `f` and
`gradf`. -/
theorem continuous_zerothOrderBiasVec {d N m : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf_cont : Continuous f) (hgrad_cont : Continuous gradf)
    (A : WorkerDictionary d N m) (lam : ℝ) (w : Fin N) :
    Continuous (fun x_del ↦ zerothOrderBiasVec f gradf A x_del lam w) := by
  have hrew : (fun x_del ↦ zerothOrderBiasVec f gradf A x_del lam w) =
      fun x_del ↦ ∑ j : Fin m,
        centralDiffBias f gradf x_del (A w j) lam • EuclideanSpace.single j (1 : ℝ) := by
    ext x_del i
    simpa [Finset.sum_apply] using
      congr_arg (fun v ↦ v i)
        (euclideanSpace_eq_sum_single (zerothOrderBiasVec f gradf A x_del lam w))
  rw [hrew]
  simp_rw [centralDiffBias_def]
  fun_prop

/-! ### 2. Zeroth-Order Oracle Noise (Assumption 3), Lemma B.2, and Remark B.1 -/

/-- Assumption 3 (`\label{noise-assump}`, lines 586–604 and 3156–3175): zeroth-order function
evaluation noise model at step $n$ for delayed iterate `x_del` and additive evaluation noises
$\zeta_{n+1}^{(1)}, \zeta_{n+1}^{(2)}$ with conditional variance bound $K > 0$. -/
structure IsZerothOrderOracleNoise {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) (ℱ 𝒢 : Filtration ℕ mΩ) (n : ℕ) {d m : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (A_w : Fin m → EuclideanSpace ℝ (Fin d))
    (x_del : Ω → EuclideanSpace ℝ (Fin d)) (lam : ℝ)
    (ζ₁ ζ₂ : Ω → Fin m → ℝ) (K : ℝ) : Prop where
  /-- Sub-$\sigma$-algebra inclusion $\mathcal{F}_n \le \mathcal{G}_n$. -/
  le_G : ℱ n ≤ 𝒢 n
  /-- Positivity of perturbation radius $\lambda_n > 0$. -/
  lam_pos : 0 < lam
  /-- Positivity of noise variance bound $K > 0$. -/
  K_pos : 0 < K
  /-- Strong $\mathcal{F}_n$-measurability of the true delayed directional gradient
  $j \mapsto \langle a_j^{(w)}, \nabla f(x_{\mathrm{del}}) \rangle$. -/
  stronglyMeasurable_dirGrad :
    StronglyMeasurable[ℱ n] (fun ω ↦ WithLp.toLp 2 (fun j ↦ inner ℝ (A_w j) (gradf (x_del ω))))
  /-- Square-integrability of the true delayed directional gradient. -/
  memLp_dirGrad :
    MemLp (fun ω ↦ WithLp.toLp 2 (fun j ↦ inner ℝ (A_w j) (gradf (x_del ω)))) 2 μ
  /-- Strong $\mathcal{F}_n$-measurability of the central finite-difference bias vector. -/
  stronglyMeasurable_bias :
    StronglyMeasurable[ℱ n]
      (fun ω ↦ WithLp.toLp 2 (fun j ↦ centralDiffBias f gradf (x_del ω) (A_w j) lam))
  /-- Square-integrability of the central finite-difference bias vector. -/
  memLp_bias :
    MemLp (fun ω ↦ WithLp.toLp 2 (fun j ↦ centralDiffBias f gradf (x_del ω) (A_w j) lam)) 2 μ
  /-- Strong $\mathcal{G}_n$-measurability of the positive-perturbation evaluation noise
  $\zeta_{n+1}^{(1)}$. -/
  stronglyMeasurable_ζ₁ : ∀ j, StronglyMeasurable[𝒢 n] (fun ω ↦ ζ₁ ω j)
  /-- Strong $\mathcal{G}_n$-measurability of the negative-perturbation evaluation noise
  $\zeta_{n+1}^{(2)}$. -/
  stronglyMeasurable_ζ₂ : ∀ j, StronglyMeasurable[𝒢 n] (fun ω ↦ ζ₂ ω j)
  /-- Square-integrability of $\zeta_{n+1}^{(1)}$. -/
  memLp_ζ₁ : ∀ j, MemLp (fun ω ↦ ζ₁ ω j) 2 μ
  /-- Square-integrability of $\zeta_{n+1}^{(2)}$. -/
  memLp_ζ₂ : ∀ j, MemLp (fun ω ↦ ζ₂ ω j) 2 μ
  /-- Zero conditional mean $\mathbb{E}[\zeta_{n+1}^{(1)}(j) \mid \mathcal{F}_n] = 0$. -/
  condExp_ζ₁ : ∀ j, μ[fun ω ↦ ζ₁ ω j | ℱ n] =ᵐ[μ] 0
  /-- Zero conditional mean $\mathbb{E}[\zeta_{n+1}^{(2)}(j) \mid \mathcal{F}_n] = 0$. -/
  condExp_ζ₂ : ∀ j, μ[fun ω ↦ ζ₂ ω j | ℱ n] =ᵐ[μ] 0
  /-- Conditional second-moment bound
  $\mathbb{E}[|\zeta_{n+1}^{(1)}(j)|^2 \mid \mathcal{F}_n] \le K$. -/
  condExp_sq_ζ₁_le : ∀ j, μ[fun ω ↦ (ζ₁ ω j) ^ 2 | ℱ n] ≤ᵐ[μ] fun _ ↦ K
  /-- Conditional second-moment bound
  $\mathbb{E}[|\zeta_{n+1}^{(2)}(j)|^2 \mid \mathcal{F}_n] \le K$. -/
  condExp_sq_ζ₂_le : ∀ j, μ[fun ω ↦ (ζ₂ ω j) ^ 2 | ℱ n] ≤ᵐ[μ] fun _ ↦ K

private theorem memLp_zerothOrderNoiseVec {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} {ℱ 𝒢 : Filtration ℕ mΩ} {n : ℕ} {d N m : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {A : WorkerDictionary d N m} {w : Fin N}
    {x_del : Ω → EuclideanSpace ℝ (Fin d)} {lam : ℝ}
    {ζ₁ ζ₂ : Ω → Fin m → ℝ} {K : ℝ}
    (horacle : IsZerothOrderOracleNoise μ ℱ 𝒢 n f gradf (A w) x_del lam ζ₁ ζ₂ K) :
    StronglyMeasurable[𝒢 n]
        (fun ω ↦ WithLp.toLp 2 (fun j ↦ (ζ₁ ω j - ζ₂ ω j) / (2 * lam))) ∧
      MemLp (fun ω ↦ WithLp.toLp 2 (fun j ↦ (ζ₁ ω j - ζ₂ ω j) / (2 * lam))) 2 μ := by
  have hsum1 : (fun ω ↦ (WithLp.toLp 2 (fun j ↦ (ζ₁ ω j - ζ₂ ω j) / (2 * lam)) :
      EuclideanSpace ℝ (Fin m))) = ∑ j : Fin m,
      fun ω ↦ ((ζ₁ ω j - ζ₂ ω j) / (2 * lam)) • EuclideanSpace.single j (1 : ℝ) := by
    ext ω i
    simpa [Finset.sum_apply] using congr_arg (fun v ↦ v i)
      (euclideanSpace_eq_sum_single (WithLp.toLp 2 (fun j ↦ (ζ₁ ω j - ζ₂ ω j) / (2 * lam))))
  have hsum2 : (fun ω ↦ (WithLp.toLp 2 (fun j ↦ (ζ₁ ω j - ζ₂ ω j) / (2 * lam)) :
      EuclideanSpace ℝ (Fin m))) = fun ω ↦ ∑ j : Fin m,
      ((ζ₁ ω j - ζ₂ ω j) / (2 * lam)) • EuclideanSpace.single j (1 : ℝ) := by
    ext ω i; simpa [Finset.sum_apply] using congr_arg (fun v ↦ v ω i) hsum1
  refine ⟨by
      rw [hsum1]
      exact Finset.stronglyMeasurable_sum (Finset.univ : Finset (Fin m)) fun j _ ↦ by
        simp_rw [div_eq_mul_inv]
        exact (((horacle.stronglyMeasurable_ζ₁ j).sub
          (horacle.stronglyMeasurable_ζ₂ j)).mul_const (2 * lam)⁻¹).smul stronglyMeasurable_const,
    by
      rw [hsum2]
      exact memLp_finsetSum (Finset.univ : Finset (Fin m)) fun j _ ↦ by
        simp_rw [div_eq_inv_mul]
        exact (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
          (EuclideanSpace.single j (1 : ℝ))).comp_memLp'
          (((horacle.memLp_ζ₁ j).sub (horacle.memLp_ζ₂ j)).const_mul (2 * lam)⁻¹)⟩

private theorem condExp_zerothOrderNoiseSum_le
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    {ℱ 𝒢 : Filtration ℕ mΩ} {n : ℕ} {d N m : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {A : WorkerDictionary d N m} {w : Fin N}
    {x_del : Ω → EuclideanSpace ℝ (Fin d)} {lam : ℝ}
    {ζ₁ ζ₂ : Ω → Fin m → ℝ} {K : ℝ}
    (horacle : IsZerothOrderOracleNoise μ ℱ 𝒢 n f gradf (A w) x_del lam ζ₁ ζ₂ K) :
    Integrable (fun ω ↦ ∑ j : Fin m, ((ζ₁ ω j) ^ 2 + (ζ₂ ω j) ^ 2)) μ ∧
      (∀ ω, 2 * ‖(WithLp.toLp 2 (fun j ↦ (ζ₁ ω j - ζ₂ ω j) / (2 * lam)) :
          EuclideanSpace ℝ (Fin m))‖ ^ 2 ≤
        (lam ^ 2)⁻¹ * ∑ j : Fin m, ((ζ₁ ω j) ^ 2 + (ζ₂ ω j) ^ 2)) ∧
      (μ[fun ω ↦ ∑ j : Fin m, ((ζ₁ ω j) ^ 2 + (ζ₂ ω j) ^ 2) | ℱ n] ≤ᵐ[μ]
        fun _ ↦ (m : ℝ) * (2 * K)) := by
  have hlam_pos : 0 < lam := horacle.lam_pos
  have hζ_int : ∀ j, Integrable (fun ω ↦ (ζ₁ ω j) ^ 2 + (ζ₂ ω j) ^ 2) μ := fun j ↦
    ((horacle.memLp_ζ₁ j).integrable_sq).add ((horacle.memLp_ζ₂ j).integrable_sq)
  refine ⟨integrable_finsetSum (Finset.univ : Finset (Fin m)) fun j _ ↦ hζ_int j,
    fun ω ↦ ?_, ?_⟩
  · rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    change 2 * ‖(ζ₁ ω j - ζ₂ ω j) / (2 * lam)‖ ^ 2 ≤ _
    rw [Real.norm_eq_abs, sq_abs, div_pow]
    have hsq : (ζ₁ ω j - ζ₂ ω j) ^ 2 ≤ 2 * (ζ₁ ω j) ^ 2 + 2 * (ζ₂ ω j) ^ 2 := by
      have : 0 ≤ (ζ₁ ω j + ζ₂ ω j) ^ 2 := sq_nonneg _
      linarith
    calc 2 * ((ζ₁ ω j - ζ₂ ω j) ^ 2 / (2 * lam) ^ 2)
        ≤ 2 * ((2 * (ζ₁ ω j) ^ 2 + 2 * (ζ₂ ω j) ^ 2) / (2 * lam) ^ 2) := by gcongr
      _ = (lam ^ 2)⁻¹ * ((ζ₁ ω j) ^ 2 + (ζ₂ ω j) ^ 2) := by
          have hlam_ne : lam ≠ 0 := hlam_pos.ne'
          field_simp [hlam_ne]
  · have hsum_eq : (fun ω ↦ ∑ j : Fin m, ((ζ₁ ω j) ^ 2 + (ζ₂ ω j) ^ 2)) =
        ∑ j : Fin m, fun ω ↦ (ζ₁ ω j) ^ 2 + (ζ₂ ω j) ^ 2 := by
      ext ω; simp [Finset.sum_apply]
    rw [hsum_eq]
    have hsum := condExp_finsetSum (s := Finset.univ)
      (f := fun j ω ↦ (ζ₁ ω j) ^ 2 + (ζ₂ ω j) ^ 2) (fun j _ ↦ hζ_int j) (ℱ n)
    have hterm_le : ∀ j : Fin m,
        μ[fun ω ↦ (ζ₁ ω j) ^ 2 + (ζ₂ ω j) ^ 2 | ℱ n] ≤ᵐ[μ] fun _ ↦ 2 * K := fun j ↦ by
      filter_upwards [condExp_add ((horacle.memLp_ζ₁ j).integrable_sq)
          ((horacle.memLp_ζ₂ j).integrable_sq) (ℱ n),
        horacle.condExp_sq_ζ₁_le j, horacle.condExp_sq_ζ₂_le j] with ω ha h1 h2
      change μ[(fun ω' ↦ (ζ₁ ω' j) ^ 2) + (fun ω' ↦ (ζ₂ ω' j) ^ 2) | ℱ n] ω ≤ 2 * K
      rw [ha, Pi.add_apply]
      linarith
    have hall : ∀ᵐ ω ∂μ, ∀ j : Fin m,
        μ[fun ω' ↦ (ζ₁ ω' j) ^ 2 + (ζ₂ ω' j) ^ 2 | ℱ n] ω ≤ 2 * K :=
      ae_all_iff.mpr hterm_le
    filter_upwards [hsum, hall] with ω hs ha
    rw [hs, Finset.sum_apply]
    calc ∑ j : Fin m, μ[fun ω' ↦ (ζ₁ ω' j) ^ 2 + (ζ₂ ω' j) ^ 2 | ℱ n] ω
        ≤ ∑ _j : Fin m, (2 * K) := Finset.sum_le_sum fun j _ ↦ ha j
      _ = (m : ℝ) * (2 * K) := by simp

/-- **Lemma B.2(a)** (`\label{lem:approximated gradient}`, lines 3267–3275): under Assumption 3,
for any honest worker $w$,
$\mathbb{E}[\widetilde{h}^{(w)}(n) \mid \mathcal{F}_n] =
(A^{(w)})^\top \nabla f(x_{n-\tau_n^{(w)}}) - y_n^{(w)} + \mathrm{B}(n)$ almost surely. -/
theorem condExp_asyncFastDrift_zerothOrder {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ 𝒢 : Filtration ℕ mΩ} {n : ℕ}
    {d N m : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (A : WorkerDictionary d N m) (w : Fin N)
    {x_del : Ω → EuclideanSpace ℝ (Fin d)} {lam : ℝ}
    {ζ₁ ζ₂ : Ω → Fin m → ℝ} {K : ℝ}
    (horacle : IsZerothOrderOracleNoise μ ℱ 𝒢 n f gradf (A w) x_del lam ζ₁ ζ₂ K)
    {l : ℕ → Ω → Fin N} {i : ℕ → Ω → Fin m}
    (hunif : HasUniformArrival μ 𝒢 l i)
    (y_n : Ω → Fin N → EuclideanSpace ℝ (Fin m))
    (hy_meas : StronglyMeasurable[ℱ n] (fun ω ↦ y_n ω w))
    (hy_int : Integrable (fun ω ↦ y_n ω w) μ) :
    μ[fun ω ↦ asyncFastDrift
        (fun u ↦ zerothOrderResponse f A (x_del ω) lam (ζ₁ ω) (ζ₂ ω) u)
        (y_n ω) (l n ω) (i n ω) w | ℱ n] =ᵐ[μ]
      fun ω ↦ dictTranspose A w (gradf (x_del ω)) - y_n ω w +
        zerothOrderBiasVec f gradf A (x_del ω) lam w := by
  obtain ⟨hnoise_meas, hnoise_L2⟩ := memLp_zerothOrderNoiseVec horacle
  let detPart : Ω → EuclideanSpace ℝ (Fin m) :=
    fun ω ↦ dictTranspose A w (gradf (x_del ω)) + zerothOrderBiasVec f gradf A (x_del ω) lam w
  let noiseVec : Ω → EuclideanSpace ℝ (Fin m) :=
    fun ω ↦ WithLp.toLp 2 (fun j ↦ (ζ₁ ω j - ζ₂ ω j) / (2 * lam))
  have hdet_meas : StronglyMeasurable[ℱ n] detPart := by
    have h1 : StronglyMeasurable[ℱ n] (fun ω ↦ dictTranspose A w (gradf (x_del ω))) := by
      simpa only [dictTranspose_def] using horacle.stronglyMeasurable_dirGrad
    have h2 : StronglyMeasurable[ℱ n] (fun ω ↦ zerothOrderBiasVec f gradf A (x_del ω) lam w) := by
      simpa only [zerothOrderBiasVec_def] using horacle.stronglyMeasurable_bias
    exact h1.add h2
  have hdet_int : Integrable detPart μ := by
    have h1 : MemLp (fun ω ↦ dictTranspose A w (gradf (x_del ω))) 2 μ := by
      simpa only [dictTranspose_def] using horacle.memLp_dirGrad
    have h2 : MemLp (fun ω ↦ zerothOrderBiasVec f gradf A (x_del ω) lam w) 2 μ := by
      simpa only [zerothOrderBiasVec_def] using horacle.memLp_bias
    exact (h1.add h2).integrable one_le_two
  have hnoise_int : Integrable noiseVec μ := hnoise_L2.integrable one_le_two
  have hY_eq : (fun ω ↦ zerothOrderResponse f A (x_del ω) lam (ζ₁ ω) (ζ₂ ω) w) =
      detPart + noiseVec := by
    ext ω j
    simpa [detPart, noiseVec] using
      congr_arg (fun v ↦ v j) (zerothOrderResponse_eq f gradf A (x_del ω) lam (ζ₁ ω) (ζ₂ ω) w)
  have hY_meas : StronglyMeasurable[𝒢 n]
      (fun ω ↦ zerothOrderResponse f A (x_del ω) lam (ζ₁ ω) (ζ₂ ω) w) := by
    rw [hY_eq]; exact (hdet_meas.mono horacle.le_G).add hnoise_meas
  have hY_int : Integrable (fun ω ↦ zerothOrderResponse f A (x_del ω) lam (ζ₁ ω) (ζ₂ ω) w) μ := by
    rw [hY_eq]; exact hdet_int.add hnoise_int
  have hred := condExp_asyncFastDrift_eq_sub ℱ 𝒢 n horacle.le_G hunif
    (fun ω u ↦ zerothOrderResponse f A (x_del ω) lam (ζ₁ ω) (ζ₂ ω) u)
    y_n w hY_meas hY_int hy_meas hy_int
  have hnoise_coord_int : ∀ j, Integrable (fun ω ↦ noiseVec ω j) μ := fun j ↦
    (((horacle.memLp_ζ₁ j).sub (horacle.memLp_ζ₂ j)).integrable one_le_two).div_const (2 * lam)
  have hnoise_coord_ce : ∀ j, μ[fun ω ↦ noiseVec ω j | ℱ n] =ᵐ[μ] 0 := fun j ↦ by
    have h1 : Integrable (fun ω ↦ ζ₁ ω j) μ := (horacle.memLp_ζ₁ j).integrable one_le_two
    have h2 : Integrable (fun ω ↦ ζ₂ ω j) μ := (horacle.memLp_ζ₂ j).integrable one_le_two
    have hnoise_eq : (fun ω ↦ noiseVec ω j) = fun ω ↦ (2 * lam)⁻¹ • (ζ₁ ω j - ζ₂ ω j) :=
      funext fun ω ↦ by simp [noiseVec, div_eq_inv_mul]
    rw [hnoise_eq]
    have hsub := condExp_sub h1 h2 (ℱ n)
    have hdiv := condExp_smul (μ := μ) (2 * lam)⁻¹ (fun ω ↦ ζ₁ ω j - ζ₂ ω j) (ℱ n)
    filter_upwards [hdiv, hsub, horacle.condExp_ζ₁ j, horacle.condExp_ζ₂ j] with ω hd hs hz1 hz2
    change μ[(2 * lam)⁻¹ • fun ω' ↦ ζ₁ ω' j - ζ₂ ω' j | ℱ n] ω = 0
    rw [hd, Pi.smul_apply]
    change (2 * lam)⁻¹ • μ[(fun ω' ↦ ζ₁ ω' j) - (fun ω' ↦ ζ₂ ω' j) | ℱ n] ω = 0
    rw [hs, Pi.sub_apply, hz1, hz2]; simp
  have hnoise_ce : μ[noiseVec | ℱ n] =ᵐ[μ] 0 := by
    refine (condExp_euclideanSpace ℱ n hnoise_coord_int).trans ?_
    have hall : (∀ᵐ ω ∂μ, ∀ j : Fin m, μ[fun ω' ↦ noiseVec ω' j | ℱ n] ω = 0) :=
      ae_all_iff.mpr hnoise_coord_ce
    filter_upwards [hall] with ω hω
    ext j; exact hω j
  have hdet_ce : μ[detPart | ℱ n] = detPart :=
    condExp_of_stronglyMeasurable (ℱ.le n) hdet_meas hdet_int
  have hY_ce : μ[fun ω ↦ zerothOrderResponse f A (x_del ω) lam (ζ₁ ω) (ζ₂ ω) w | ℱ n] =ᵐ[μ]
      detPart := by
    rw [hY_eq]
    filter_upwards [condExp_add hdet_int hnoise_int (ℱ n), hnoise_ce] with ω ha hn
    rw [ha, Pi.add_apply, hdet_ce, hn, Pi.zero_apply, add_zero]
  filter_upwards [hred, hY_ce] with ω hr hy
  rw [hr, hy]; dsimp [detPart]; abel

/-- **Lemma B.2(b) (Repaired general $C^2$ $L$-smooth bound)**
(`\label{lem:approximated gradient}`, lines 3277–3283 and 3414–3492): under Assumption 1,
Assumption 3, and `IsDictionaryBound A A_bar`, for any honest worker $w$,
$\mathbb{E}[\|\widetilde{h}^{(w)}(n)\|^2 \mid \mathcal{F}_n] \le
4 m N \|(A^{(w)})^\top \nabla f(x_{n-\tau_n^{(w)}}) - y_n^{(w)}\|^2 +
4 m^2 N L^2 \bar{A}^4 \lambda_n^2 + \frac{2 K m^2 N}{\lambda_n^2}$ almost surely. -/
theorem condExp_norm_sq_asyncFastDrift_zerothOrder {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ 𝒢 : Filtration ℕ mΩ} {n : ℕ}
    {d N m : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L : ℝ}
    (hf : IsSmoothCoerciveObjective f gradf L)
    {A : WorkerDictionary d N m} {A_bar : ℝ} (hA : IsDictionaryBound A A_bar)
    (w : Fin N) {x_del : Ω → EuclideanSpace ℝ (Fin d)} {lam : ℝ}
    {ζ₁ ζ₂ : Ω → Fin m → ℝ} {K : ℝ}
    (horacle : IsZerothOrderOracleNoise μ ℱ 𝒢 n f gradf (A w) x_del lam ζ₁ ζ₂ K)
    {l : ℕ → Ω → Fin N} {i : ℕ → Ω → Fin m}
    (hunif : HasUniformArrival μ 𝒢 l i)
    (y_n : Ω → Fin N → EuclideanSpace ℝ (Fin m))
    (hy_meas : StronglyMeasurable[ℱ n] (fun ω ↦ y_n ω w))
    (hy_L2 : MemLp (fun ω ↦ y_n ω w) 2 μ) :
    μ[fun ω ↦ ‖asyncFastDrift
        (fun u ↦ zerothOrderResponse f A (x_del ω) lam (ζ₁ ω) (ζ₂ ω) u)
        (y_n ω) (l n ω) (i n ω) w‖ ^ 2 | ℱ n] ≤ᵐ[μ]
      fun ω ↦ 4 * (m : ℝ) * (N : ℝ) *
          ‖dictTranspose A w (gradf (x_del ω)) - y_n ω w‖ ^ 2 +
        4 * (m : ℝ) ^ 2 * (N : ℝ) * L ^ 2 * A_bar ^ 4 * lam ^ 2 +
        2 * K * (m : ℝ) ^ 2 * (N : ℝ) / lam ^ 2 := by
  obtain ⟨hnoise_meas, hnoise_L2⟩ := memLp_zerothOrderNoiseVec horacle
  obtain ⟨hnoiseSum_int, hnoise_le, hce_noiseSum_le⟩ := condExp_zerothOrderNoiseSum_le horacle
  let detErr : Ω → EuclideanSpace ℝ (Fin m) :=
    fun ω ↦ dictTranspose A w (gradf (x_del ω)) - y_n ω w
  let biasVec : Ω → EuclideanSpace ℝ (Fin m) :=
    fun ω ↦ zerothOrderBiasVec f gradf A (x_del ω) lam w
  let noiseVec : Ω → EuclideanSpace ℝ (Fin m) :=
    fun ω ↦ WithLp.toLp 2 (fun j ↦ (ζ₁ ω j - ζ₂ ω j) / (2 * lam))
  have hdir_meas : StronglyMeasurable[ℱ n] (fun ω ↦ dictTranspose A w (gradf (x_del ω))) := by
    simpa only [dictTranspose_def] using horacle.stronglyMeasurable_dirGrad
  have hdir_L2 : MemLp (fun ω ↦ dictTranspose A w (gradf (x_del ω))) 2 μ := by
    simpa only [dictTranspose_def] using horacle.memLp_dirGrad
  have hbias_meas : StronglyMeasurable[ℱ n] biasVec := by
    simpa only [biasVec, zerothOrderBiasVec_def] using horacle.stronglyMeasurable_bias
  have hbias_L2 : MemLp biasVec 2 μ := by
    simpa only [biasVec, zerothOrderBiasVec_def] using horacle.memLp_bias
  have hY_eq : (fun ω ↦ zerothOrderResponse f A (x_del ω) lam (ζ₁ ω) (ζ₂ ω) w) =
      fun ω ↦ dictTranspose A w (gradf (x_del ω)) + biasVec ω + noiseVec ω := by
    ext ω j
    simpa [biasVec, noiseVec] using
      congr_arg (fun v ↦ v j) (zerothOrderResponse_eq f gradf A (x_del ω) lam (ζ₁ ω) (ζ₂ ω) w)
  have hY_meas : StronglyMeasurable[𝒢 n]
      (fun ω ↦ zerothOrderResponse f A (x_del ω) lam (ζ₁ ω) (ζ₂ ω) w) := by
    rw [hY_eq]; exact ((hdir_meas.add hbias_meas).mono horacle.le_G).add hnoise_meas
  have hY_L2 : MemLp (fun ω ↦ zerothOrderResponse f A (x_del ω) lam (ζ₁ ω) (ζ₂ ω) w) 2 μ := by
    rw [hY_eq]; exact (hdir_L2.add hbias_L2).add hnoise_L2
  have hred := condExp_norm_sq_asyncFastDrift_eq ℱ 𝒢 n horacle.le_G hunif
    (fun ω u ↦ zerothOrderResponse f A (x_del ω) lam (ζ₁ ω) (ζ₂ ω) u)
    y_n w hY_meas hY_L2 hy_meas hy_L2
  have hLHS_int : Integrable
      (fun ω ↦ ‖zerothOrderResponse f A (x_del ω) lam (ζ₁ ω) (ζ₂ ω) w - y_n ω w‖ ^ 2) μ :=
    (hY_L2.sub hy_L2).integrable_norm_pow (by norm_num)
  have hdet_meas : StronglyMeasurable[ℱ n]
      (fun ω ↦ 4 * ‖detErr ω‖ ^ 2 + 4 * (m : ℝ) * (L * lam * A_bar ^ 2) ^ 2) :=
    (((hdir_meas.sub hy_meas).norm.pow 2).const_mul 4).add stronglyMeasurable_const
  have hdet_int : Integrable
      (fun ω ↦ 4 * ‖detErr ω‖ ^ 2 + 4 * (m : ℝ) * (L * lam * A_bar ^ 2) ^ 2) μ :=
    (((hdir_L2.sub hy_L2).integrable_norm_pow (by norm_num)).const_mul 4).add (integrable_const _)
  have hpt_le : ∀ ω,
      ‖zerothOrderResponse f A (x_del ω) lam (ζ₁ ω) (ζ₂ ω) w - y_n ω w‖ ^ 2 ≤
        (4 * ‖detErr ω‖ ^ 2 + 4 * (m : ℝ) * (L * lam * A_bar ^ 2) ^ 2) +
          (lam ^ 2)⁻¹ * ∑ j : Fin m, ((ζ₁ ω j) ^ 2 + (ζ₂ ω j) ^ 2) := fun ω ↦ by
    have hsplit : zerothOrderResponse f A (x_del ω) lam (ζ₁ ω) (ζ₂ ω) w - y_n ω w =
        (detErr ω + biasVec ω) + noiseVec ω := by
      rw [congr_fun hY_eq ω]; dsimp [detErr]; abel
    have h1 := norm_add_sq_le_two_mul_add_two_mul (detErr ω + biasVec ω) (noiseVec ω)
    have h2 := norm_add_sq_le_two_mul_add_two_mul (detErr ω) (biasVec ω)
    have hbias := norm_sq_zerothOrderBiasVec_le hf hA (x_del ω) horacle.lam_pos w
    have hn := hnoise_le ω
    rw [hsplit]; linarith
  have hce_le := condExp_le_of_le_measurable_add_const_mul ℱ n
    (by positivity : 0 ≤ (lam ^ 2)⁻¹) hLHS_int hdet_meas hdet_int hnoiseSum_int
    hce_noiseSum_le hpt_le
  filter_upwards [hred, hce_le] with ω hred_ω hle_ω
  rw [hred_ω]
  calc (m : ℝ) * (N : ℝ) *
          μ[fun ω' ↦ ‖zerothOrderResponse f A (x_del ω') lam (ζ₁ ω') (ζ₂ ω') w - y_n ω' w‖ ^ 2 |
            ℱ n] ω
      ≤ (m : ℝ) * (N : ℝ) *
          ((4 * ‖detErr ω‖ ^ 2 + 4 * (m : ℝ) * (L * lam * A_bar ^ 2) ^ 2) +
            (lam ^ 2)⁻¹ * ((m : ℝ) * (2 * K))) :=
        mul_le_mul_of_nonneg_left hle_ω (by positivity)
    _ = 4 * (m : ℝ) * (N : ℝ) * ‖detErr ω‖ ^ 2 +
          4 * (m : ℝ) ^ 2 * (N : ℝ) * L ^ 2 * A_bar ^ 4 * lam ^ 2 +
          2 * K * (m : ℝ) ^ 2 * (N : ℝ) / lam ^ 2 := by ring

/-- **Lemma B.2(b) (Unbiased finite-difference specialization, e.g. quadratic objectives)**: when
the deterministic Taylor bias $\mathrm{B}(n)$ vanishes identically, the leading coefficient is
$2 m N$ and the $\lambda_n^2$ bias term vanishes:
$\mathbb{E}[\|\widetilde{h}^{(w)}(n)\|^2 \mid \mathcal{F}_n] \le
2 m N \|(A^{(w)})^\top \nabla f(x_{n-\tau_n^{(w)}}) - y_n^{(w)}\|^2 +
\frac{2 K m^2 N}{\lambda_n^2}$ almost surely. -/
theorem condExp_norm_sq_asyncFastDrift_zerothOrder_of_bias_eq_zero
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ 𝒢 : Filtration ℕ mΩ} {n : ℕ}
    {d N m : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (A : WorkerDictionary d N m) (w : Fin N)
    {x_del : Ω → EuclideanSpace ℝ (Fin d)} {lam : ℝ}
    {ζ₁ ζ₂ : Ω → Fin m → ℝ} {K : ℝ}
    (horacle : IsZerothOrderOracleNoise μ ℱ 𝒢 n f gradf (A w) x_del lam ζ₁ ζ₂ K)
    (hbias_zero : ∀ ω, zerothOrderBiasVec f gradf A (x_del ω) lam w = 0)
    {l : ℕ → Ω → Fin N} {i : ℕ → Ω → Fin m}
    (hunif : HasUniformArrival μ 𝒢 l i)
    (y_n : Ω → Fin N → EuclideanSpace ℝ (Fin m))
    (hy_meas : StronglyMeasurable[ℱ n] (fun ω ↦ y_n ω w))
    (hy_L2 : MemLp (fun ω ↦ y_n ω w) 2 μ) :
    μ[fun ω ↦ ‖asyncFastDrift
        (fun u ↦ zerothOrderResponse f A (x_del ω) lam (ζ₁ ω) (ζ₂ ω) u)
        (y_n ω) (l n ω) (i n ω) w‖ ^ 2 | ℱ n] ≤ᵐ[μ]
      fun ω ↦ 2 * (m : ℝ) * (N : ℝ) *
          ‖dictTranspose A w (gradf (x_del ω)) - y_n ω w‖ ^ 2 +
        2 * K * (m : ℝ) ^ 2 * (N : ℝ) / lam ^ 2 := by
  obtain ⟨hnoise_meas, hnoise_L2⟩ := memLp_zerothOrderNoiseVec horacle
  obtain ⟨hnoiseSum_int, hnoise_le, hce_noiseSum_le⟩ := condExp_zerothOrderNoiseSum_le horacle
  let detErr : Ω → EuclideanSpace ℝ (Fin m) :=
    fun ω ↦ dictTranspose A w (gradf (x_del ω)) - y_n ω w
  let noiseVec : Ω → EuclideanSpace ℝ (Fin m) :=
    fun ω ↦ WithLp.toLp 2 (fun j ↦ (ζ₁ ω j - ζ₂ ω j) / (2 * lam))
  have hdir_meas : StronglyMeasurable[ℱ n] (fun ω ↦ dictTranspose A w (gradf (x_del ω))) := by
    simpa only [dictTranspose_def] using horacle.stronglyMeasurable_dirGrad
  have hdir_L2 : MemLp (fun ω ↦ dictTranspose A w (gradf (x_del ω))) 2 μ := by
    simpa only [dictTranspose_def] using horacle.memLp_dirGrad
  have hY_eq : (fun ω ↦ zerothOrderResponse f A (x_del ω) lam (ζ₁ ω) (ζ₂ ω) w) =
      fun ω ↦ dictTranspose A w (gradf (x_del ω)) + noiseVec ω := by
    ext ω j
    have h := zerothOrderResponse_eq f gradf A (x_del ω) lam (ζ₁ ω) (ζ₂ ω) w
    rw [hbias_zero ω, add_zero] at h
    exact congr_arg (fun v ↦ v j) h
  have hY_meas : StronglyMeasurable[𝒢 n]
      (fun ω ↦ zerothOrderResponse f A (x_del ω) lam (ζ₁ ω) (ζ₂ ω) w) := by
    rw [hY_eq]; exact (hdir_meas.mono horacle.le_G).add hnoise_meas
  have hY_L2 : MemLp (fun ω ↦ zerothOrderResponse f A (x_del ω) lam (ζ₁ ω) (ζ₂ ω) w) 2 μ := by
    rw [hY_eq]; exact hdir_L2.add hnoise_L2
  have hred := condExp_norm_sq_asyncFastDrift_eq ℱ 𝒢 n horacle.le_G hunif
    (fun ω u ↦ zerothOrderResponse f A (x_del ω) lam (ζ₁ ω) (ζ₂ ω) u)
    y_n w hY_meas hY_L2 hy_meas hy_L2
  have hLHS_int : Integrable
      (fun ω ↦ ‖zerothOrderResponse f A (x_del ω) lam (ζ₁ ω) (ζ₂ ω) w - y_n ω w‖ ^ 2) μ :=
    (hY_L2.sub hy_L2).integrable_norm_pow (by norm_num)
  have hdet_meas : StronglyMeasurable[ℱ n] (fun ω ↦ 2 * ‖detErr ω‖ ^ 2) :=
    ((hdir_meas.sub hy_meas).norm.pow 2).const_mul 2
  have hdet_int : Integrable (fun ω ↦ 2 * ‖detErr ω‖ ^ 2) μ :=
    ((hdir_L2.sub hy_L2).integrable_norm_pow (by norm_num)).const_mul 2
  have hpt_le : ∀ ω,
      ‖zerothOrderResponse f A (x_del ω) lam (ζ₁ ω) (ζ₂ ω) w - y_n ω w‖ ^ 2 ≤
        2 * ‖detErr ω‖ ^ 2 + (lam ^ 2)⁻¹ * ∑ j : Fin m, ((ζ₁ ω j) ^ 2 + (ζ₂ ω j) ^ 2) :=
    fun ω ↦ by
      have hsplit : zerothOrderResponse f A (x_del ω) lam (ζ₁ ω) (ζ₂ ω) w - y_n ω w =
          detErr ω + noiseVec ω := by
        rw [congr_fun hY_eq ω]; dsimp [detErr]; abel
      have h1 := norm_add_sq_le_two_mul_add_two_mul (detErr ω) (noiseVec ω)
      have hn := hnoise_le ω
      rw [hsplit]; linarith
  have hce_le := condExp_le_of_le_measurable_add_const_mul ℱ n
    (by positivity : 0 ≤ (lam ^ 2)⁻¹) hLHS_int hdet_meas hdet_int hnoiseSum_int
    hce_noiseSum_le hpt_le
  filter_upwards [hred, hce_le] with ω hred_ω hle_ω
  rw [hred_ω]
  calc (m : ℝ) * (N : ℝ) *
          μ[fun ω' ↦ ‖zerothOrderResponse f A (x_del ω') lam (ζ₁ ω') (ζ₂ ω') w - y_n ω' w‖ ^ 2 |
            ℱ n] ω
      ≤ (m : ℝ) * (N : ℝ) * (2 * ‖detErr ω‖ ^ 2 + (lam ^ 2)⁻¹ * ((m : ℝ) * (2 * K))) :=
        mul_le_mul_of_nonneg_left hle_ω (by positivity)
    _ = 2 * (m : ℝ) * (N : ℝ) * ‖detErr ω‖ ^ 2 +
          2 * K * (m : ℝ) ^ 2 * (N : ℝ) / lam ^ 2 := by ring

/-- **Remark B.1** (`\label{lem:approximated gradient}`, lines 3494–3496): when the two function
evaluation noises are equal ($\zeta_{n+1}^{(1)} = \zeta_{n+1}^{(2)}$), the $\frac{1}{\lambda_n^2}$
variance term vanishes completely ($K_3 = 0$), yielding
$\mathbb{E}[\|\widetilde{h}^{(w)}(n)\|^2 \mid \mathcal{F}_n] \le
2 m N \|(A^{(w)})^\top \nabla f(x_{n-\tau_n^{(w)}}) - y_n^{(w)}\|^2 +
2 m^2 N L^2 \bar{A}^4 \lambda_n^2$ almost surely. -/
theorem condExp_norm_sq_asyncFastDrift_zerothOrder_coupled
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ 𝒢 : Filtration ℕ mΩ} {n : ℕ}
    {d N m : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L : ℝ}
    (hf : IsSmoothCoerciveObjective f gradf L)
    {A : WorkerDictionary d N m} {A_bar : ℝ} (hA : IsDictionaryBound A A_bar)
    (w : Fin N) {x_del : Ω → EuclideanSpace ℝ (Fin d)} {lam : ℝ}
    {ζ : Ω → Fin m → ℝ} {K : ℝ}
    (horacle : IsZerothOrderOracleNoise μ ℱ 𝒢 n f gradf (A w) x_del lam ζ ζ K)
    {l : ℕ → Ω → Fin N} {i : ℕ → Ω → Fin m}
    (hunif : HasUniformArrival μ 𝒢 l i)
    (y_n : Ω → Fin N → EuclideanSpace ℝ (Fin m))
    (hy_meas : StronglyMeasurable[ℱ n] (fun ω ↦ y_n ω w))
    (hy_L2 : MemLp (fun ω ↦ y_n ω w) 2 μ) :
    μ[fun ω ↦ ‖asyncFastDrift
        (fun u ↦ zerothOrderResponse f A (x_del ω) lam (ζ ω) (ζ ω) u)
        (y_n ω) (l n ω) (i n ω) w‖ ^ 2 | ℱ n] ≤ᵐ[μ]
      fun ω ↦ 2 * (m : ℝ) * (N : ℝ) *
          ‖dictTranspose A w (gradf (x_del ω)) - y_n ω w‖ ^ 2 +
        2 * (m : ℝ) ^ 2 * (N : ℝ) * L ^ 2 * A_bar ^ 4 * lam ^ 2 := by
  let detErr : Ω → EuclideanSpace ℝ (Fin m) :=
    fun ω ↦ dictTranspose A w (gradf (x_del ω)) - y_n ω w
  let biasVec : Ω → EuclideanSpace ℝ (Fin m) :=
    fun ω ↦ zerothOrderBiasVec f gradf A (x_del ω) lam w
  have hdir_meas : StronglyMeasurable[ℱ n] (fun ω ↦ dictTranspose A w (gradf (x_del ω))) := by
    simpa only [dictTranspose_def] using horacle.stronglyMeasurable_dirGrad
  have hdir_L2 : MemLp (fun ω ↦ dictTranspose A w (gradf (x_del ω))) 2 μ := by
    simpa only [dictTranspose_def] using horacle.memLp_dirGrad
  have hbias_meas : StronglyMeasurable[ℱ n] biasVec := by
    simpa only [biasVec, zerothOrderBiasVec_def] using horacle.stronglyMeasurable_bias
  have hbias_L2 : MemLp biasVec 2 μ := by
    simpa only [biasVec, zerothOrderBiasVec_def] using horacle.memLp_bias
  have hY_eq : (fun ω ↦ zerothOrderResponse f A (x_del ω) lam (ζ ω) (ζ ω) w) =
      fun ω ↦ dictTranspose A w (gradf (x_del ω)) + biasVec ω := by
    ext ω j
    have h := congr_arg (fun v ↦ v j) (zerothOrderResponse_eq f gradf A (x_del ω) lam (ζ ω) (ζ ω) w)
    simpa [biasVec] using h
  have hY_meas : StronglyMeasurable[𝒢 n]
      (fun ω ↦ zerothOrderResponse f A (x_del ω) lam (ζ ω) (ζ ω) w) := by
    rw [hY_eq]; exact (hdir_meas.add hbias_meas).mono horacle.le_G
  have hY_L2 : MemLp (fun ω ↦ zerothOrderResponse f A (x_del ω) lam (ζ ω) (ζ ω) w) 2 μ := by
    rw [hY_eq]; exact hdir_L2.add hbias_L2
  have hred := condExp_norm_sq_asyncFastDrift_eq ℱ 𝒢 n horacle.le_G hunif
    (fun ω u ↦ zerothOrderResponse f A (x_del ω) lam (ζ ω) (ζ ω) u)
    y_n w hY_meas hY_L2 hy_meas hy_L2
  have hLHS_int : Integrable
      (fun ω ↦ ‖zerothOrderResponse f A (x_del ω) lam (ζ ω) (ζ ω) w - y_n ω w‖ ^ 2) μ :=
    (hY_L2.sub hy_L2).integrable_norm_pow (by norm_num)
  have hdet_meas : StronglyMeasurable[ℱ n]
      (fun ω ↦ 2 * ‖detErr ω‖ ^ 2 + 2 * (m : ℝ) * (L * lam * A_bar ^ 2) ^ 2) :=
    (((hdir_meas.sub hy_meas).norm.pow 2).const_mul 2).add stronglyMeasurable_const
  have hdet_int : Integrable
      (fun ω ↦ 2 * ‖detErr ω‖ ^ 2 + 2 * (m : ℝ) * (L * lam * A_bar ^ 2) ^ 2) μ :=
    (((hdir_L2.sub hy_L2).integrable_norm_pow (by norm_num)).const_mul 2).add (integrable_const _)
  have hpt_le : ∀ ω,
      ‖zerothOrderResponse f A (x_del ω) lam (ζ ω) (ζ ω) w - y_n ω w‖ ^ 2 ≤
        2 * ‖detErr ω‖ ^ 2 + 2 * (m : ℝ) * (L * lam * A_bar ^ 2) ^ 2 :=
    fun ω ↦ by
      have hsplit : zerothOrderResponse f A (x_del ω) lam (ζ ω) (ζ ω) w - y_n ω w =
          detErr ω + biasVec ω := by
        rw [congr_fun hY_eq ω]; dsimp [detErr]; abel
      have h1 := norm_add_sq_le_two_mul_add_two_mul (detErr ω) (biasVec ω)
      have hbias := norm_sq_zerothOrderBiasVec_le hf hA (x_del ω) horacle.lam_pos w
      rw [hsplit]; linarith
  have hdet_ce :
      μ[fun ω ↦ 2 * ‖detErr ω‖ ^ 2 + 2 * (m : ℝ) * (L * lam * A_bar ^ 2) ^ 2 | ℱ n] =
        fun ω ↦ 2 * ‖detErr ω‖ ^ 2 + 2 * (m : ℝ) * (L * lam * A_bar ^ 2) ^ 2 :=
    condExp_of_stronglyMeasurable (ℱ.le n) hdet_meas hdet_int
  have hce_le :
      μ[fun ω ↦ ‖zerothOrderResponse f A (x_del ω) lam (ζ ω) (ζ ω) w - y_n ω w‖ ^ 2 | ℱ n] ≤ᵐ[μ]
        fun ω ↦ 2 * ‖detErr ω‖ ^ 2 + 2 * (m : ℝ) * (L * lam * A_bar ^ 2) ^ 2 := by
    refine (condExp_mono hLHS_int hdet_int (ae_of_all _ hpt_le)).trans_eq ?_
    rw [hdet_ce]
  filter_upwards [hred, hce_le] with ω hred_ω hle_ω
  rw [hred_ω]
  calc (m : ℝ) * (N : ℝ) *
          μ[fun ω' ↦ ‖zerothOrderResponse f A (x_del ω') lam (ζ ω') (ζ ω') w - y_n ω' w‖ ^ 2 |
            ℱ n] ω
      ≤ (m : ℝ) * (N : ℝ) * (2 * ‖detErr ω‖ ^ 2 + 2 * (m : ℝ) * (L * lam * A_bar ^ 2) ^ 2) :=
        mul_le_mul_of_nonneg_left hle_ω (by positivity)
    _ = 2 * (m : ℝ) * (N : ℝ) * ‖detErr ω‖ ^ 2 +
          2 * (m : ℝ) ^ 2 * (N : ℝ) * L ^ 2 * A_bar ^ 4 * lam ^ 2 := by ring

end Papers.arxiv_2605_09337
