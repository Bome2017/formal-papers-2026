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

public import Papers.arxiv_2605_09337.SlowDrifts

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# First-Order Asynchronous Oracle Model and Fast-Timescale Drift Bounds

This module formalizes the general fast-timescale conditional expectation and second-moment
reductions for `asyncFastDrift`, together with the first-order feedback noise model (Assumption 2)
and Lemma B.1 of `arXiv:2605.09337v1`:

1. **General asynchronous fast-drift conditional moments** (`sum_norm_sq_asyncFastDrift`,
   `condExp_asyncFastDrift_eq_sub`, `condExp_norm_sq_asyncFastDrift_eq`): under uniform worker
   and direction arrivals conditional on an intermediate filtration
   $\mathcal{G}_n \ge \mathcal{F}_n$,
   $\mathbb{E}[\widetilde{h}^{(w)}(n) \mid \mathcal{F}_n] =
   \mathbb{E}[Y_{n+1}^{(w)} \mid \mathcal{F}_n] - y_n^{(w)}$ and
   $\mathbb{E}[\|\widetilde{h}^{(w)}(n)\|^2 \mid \mathcal{F}_n] =
   m N \, \mathbb{E}[\|Y_{n+1}^{(w)} - y_n^{(w)}\|^2 \mid \mathcal{F}_n]$.
2. **First-order oracle model and Lemma B.1** (`firstOrderResponse`, `IsFirstOrderOracleNoise`,
   `condExp_asyncFastDrift_firstOrder`, `condExp_norm_sq_asyncFastDrift_firstOrder`): conditional
   unbiasedness $\mathbb{E}[\widetilde{h}^{(w)}(n) \mid \mathcal{F}_n] =
   (A^{(w)})^\top \nabla f(x_{n-\tau_n^{(w)}}) - y_n^{(w)}$ and conditional second-moment bound
   $\mathbb{E}[\|\widetilde{h}^{(w)}(n)\|^2 \mid \mathcal{F}_n] \le
   2 m N \|(A^{(w)})^\top \nabla f(x_{n-\tau_n^{(w)}}) - y_n^{(w)}\|^2 + 2 m N \bar{A}^2 \sigma^2$.

## Main declarations

* `Papers.arxiv_2605_09337.sum_norm_sq_asyncFastDrift`,
  `Papers.arxiv_2605_09337.condExp_asyncFastDrift_eq_sub`,
  `Papers.arxiv_2605_09337.condExp_norm_sq_asyncFastDrift_eq`.
* `Papers.arxiv_2605_09337.firstOrderResponse`,
  `Papers.arxiv_2605_09337.IsFirstOrderOracleNoise`,
  `Papers.arxiv_2605_09337.condExp_asyncFastDrift_firstOrder`,
  `Papers.arxiv_2605_09337.condExp_norm_sq_asyncFastDrift_firstOrder`.

## Source correspondence

* `neurips_2026.tex` (`arXiv:2605.09337v1`):
  * Assumption 2 (`\label{noise-first order}`, lines 574–584): `IsFirstOrderOracleNoise`.
  * Equation (`\label{AFOoravr}`, line 3139): `firstOrderResponse`.
  * Lemma B.1 (`\label{lem:approximated gradientf}`, lines 3181–3258):
    `condExp_asyncFastDrift_firstOrder`, `condExp_norm_sq_asyncFastDrift_firstOrder`.

## Formalization Notes

None.
-/

public section

open Filter Finset Function MeasureTheory Metric Set
open scoped Topology InnerProductSpace NNReal ENNReal ProbabilityTheory

namespace Papers.arxiv_2605_09337

private theorem stronglyMeasurable_eval_euclideanSpace {Ω : Type*} {m : MeasurableSpace Ω}
    {k : ℕ} {f : Ω → EuclideanSpace ℝ (Fin k)} (hf : StronglyMeasurable[m] f) (j : Fin k) :
    StronglyMeasurable[m] (fun ω ↦ f ω j) :=
  ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ).continuous).comp_stronglyMeasurable hf

private theorem integrable_eval_euclideanSpace {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {k : ℕ} {f : Ω → EuclideanSpace ℝ (Fin k)} (hf : Integrable f μ) (j : Fin k) :
    Integrable (fun ω ↦ f ω j) μ :=
  (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ).integrable_comp hf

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

private theorem norm_add_sq_le_two_mul_add_two_mul {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u v : E) :
    ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have hdiff : 0 ≤ ‖u - v‖ ^ 2 := sq_nonneg _
  linarith [norm_add_sq_real u v, norm_sub_sq_real u v]

/-! ### 1. General Conditional Moments for Asynchronous Fast Drift -/

/-- Exact sum of squared norms
`∑ l, ∑ i, ‖asyncFastDrift Y y l i w‖ ^ 2 = (m * N) ^ 2 * ‖Y w - y w‖ ^ 2`
used in equations and. -/
theorem sum_norm_sq_asyncFastDrift {N m : ℕ}
    (Y y : Fin N → EuclideanSpace ℝ (Fin m)) (w : Fin N) :
    (∑ l : Fin N, ∑ i : Fin m, ‖asyncFastDrift Y y l i w‖ ^ 2) =
      ((m : ℝ) * (N : ℝ)) ^ 2 * ‖Y w - y w‖ ^ 2 := by
  rw [Finset.sum_eq_single w]
  · simp_rw [EuclideanSpace.norm_sq_eq]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp only [asyncFastDrift_apply, true_and, ↓reduceIte, Real.norm_eq_abs, sq_abs,
        PiLp.sub_apply]
      ring
    · intro j _ hji; simp [hji]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  · intro l _ hlw
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_eq_zero fun j _ ↦ by simp [hlw.symm]
  · intro hw; exact False.elim (hw (Finset.mem_univ w))

/-- General conditional expectation reduction for `asyncFastDrift` via an intermediate filtration
$\mathcal{G}_n$ ($\mathcal{F}_n \le \mathcal{G}_n$) generated by the history and step-$n$ oracle
noise before the arrival pair $(l_n, i_n)$ is revealed (lines 3295–3358):
$\mathbb{E}[\widetilde{h}^{(w)}(n) \mid \mathcal{F}_n] =
\mathbb{E}[Y_{n+1}^{(w)} \mid \mathcal{F}_n] - y_n^{(w)}$. -/
theorem condExp_asyncFastDrift_eq_sub {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (ℱ 𝒢 : Filtration ℕ mΩ) (n : ℕ)
    (hFG : ℱ n ≤ 𝒢 n) {N m : ℕ} {l : ℕ → Ω → Fin N} {i : ℕ → Ω → Fin m}
    (hunif : HasUniformArrival μ 𝒢 l i)
    (Y_next y_n : Ω → Fin N → EuclideanSpace ℝ (Fin m)) (w : Fin N)
    (hY_meas : StronglyMeasurable[𝒢 n] (fun ω ↦ Y_next ω w))
    (hY_int : Integrable (fun ω ↦ Y_next ω w) μ)
    (hy_meas : StronglyMeasurable[ℱ n] (fun ω ↦ y_n ω w))
    (hy_int : Integrable (fun ω ↦ y_n ω w) μ) :
    μ[fun ω ↦ asyncFastDrift (Y_next ω) (y_n ω) (l n ω) (i n ω) w | ℱ n] =ᵐ[μ]
      fun ω ↦ μ[fun ω' ↦ Y_next ω' w | ℱ n] ω - y_n ω w := by
  let V : Ω → Fin N → Fin m → EuclideanSpace ℝ (Fin m) :=
    fun ω l₀ i₀ ↦ asyncFastDrift (Y_next ω) (y_n ω) l₀ i₀ w
  have hsub_meas_G : StronglyMeasurable[𝒢 n] (fun ω ↦ Y_next ω w - y_n ω w) :=
    hY_meas.sub (hy_meas.mono hFG)
  have hsub_int : Integrable (fun ω ↦ Y_next ω w - y_n ω w) μ := hY_int.sub hy_int
  have hV_eq : ∀ l₀ i₀ ω, V ω l₀ i₀ =
      if w = l₀ then
        (((m : ℝ) * (N : ℝ)) * ((Y_next ω w - y_n ω w) i₀)) •
          EuclideanSpace.single i₀ (1 : ℝ)
      else 0 := fun l₀ i₀ ω ↦ by
    ext j
    by_cases hwl : w = l₀ <;> by_cases hji : j = i₀ <;>
      simp [V, asyncFastDrift_apply, hwl, hji]
  have hV_meas : ∀ l₀ i₀, StronglyMeasurable[𝒢 n] (fun ω ↦ V ω l₀ i₀) := fun l₀ i₀ ↦ by
    simp_rw [hV_eq l₀ i₀]
    rcases eq_or_ne w l₀ with rfl | hwl
    · simp only [↓reduceIte]
      have hcoord : StronglyMeasurable[𝒢 n] (fun ω ↦ (Y_next ω w - y_n ω w) i₀) :=
        stronglyMeasurable_eval_euclideanSpace hsub_meas_G i₀
      exact (hcoord.const_mul ((m : ℝ) * (N : ℝ))).smul stronglyMeasurable_const
    · simp only [hwl, ↓reduceIte]; exact stronglyMeasurable_zero
  have hV_int : ∀ l₀ i₀, Integrable (fun ω ↦ V ω l₀ i₀) μ := fun l₀ i₀ ↦ by
    simp_rw [hV_eq l₀ i₀]
    rcases eq_or_ne w l₀ with rfl | hwl
    · simp only [↓reduceIte]
      have hcoord : Integrable (fun ω ↦ (Y_next ω w - y_n ω w) i₀) μ :=
        integrable_eval_euclideanSpace hsub_int i₀
      exact (hcoord.const_mul ((m : ℝ) * (N : ℝ))).smul_const _
    · simp only [hwl, ↓reduceIte]; exact integrable_zero _ _ _
  have hmN_ne : (m : ℝ) * (N : ℝ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hunif.m_pos.ne') (Nat.cast_ne_zero.mpr hunif.N_pos.ne')
  have hstepG :
      μ[fun ω ↦ asyncFastDrift (Y_next ω) (y_n ω) (l n ω) (i n ω) w | 𝒢 n] =ᵐ[μ]
        fun ω ↦ Y_next ω w - y_n ω w := by
    filter_upwards [hunif.condExp_pullOut n hV_meas hV_int] with ω hω
    rw [hω]; dsimp [V]
    rw [sum_asyncFastDrift (Y_next ω) (y_n ω) w, smul_smul, inv_mul_cancel₀ hmN_ne, one_smul]
  have htower :
      μ[fun ω ↦ asyncFastDrift (Y_next ω) (y_n ω) (l n ω) (i n ω) w | ℱ n] =ᵐ[μ]
        μ[fun ω ↦ Y_next ω w - y_n ω w | ℱ n] :=
    (condExp_condExp_of_le hFG (𝒢.le n)).symm.trans (condExp_congr_ae hstepG)
  have hce_sub :
      μ[fun ω ↦ Y_next ω w - y_n ω w | ℱ n] =ᵐ[μ]
        fun ω ↦ μ[fun ω' ↦ Y_next ω' w | ℱ n] ω - y_n ω w := by
    have hy_ce : μ[fun ω ↦ y_n ω w | ℱ n] = fun ω ↦ y_n ω w :=
      condExp_of_stronglyMeasurable (ℱ.le n) hy_meas hy_int
    filter_upwards [condExp_sub hY_int hy_int (ℱ n)] with ω hsub
    change μ[(fun ω' ↦ Y_next ω' w) - (fun ω' ↦ y_n ω' w) | ℱ n] ω = _
    rw [hsub, Pi.sub_apply, hy_ce]
  exact htower.trans hce_sub

/-- General conditional second-moment reduction for `asyncFastDrift`
(equations `\label{eq:afo_second_moment_step1}` and `\label{b prof}`, lines 3213 and 3434):
$\mathbb{E}[\|\widetilde{h}^{(w)}(n)\|^2 \mid \mathcal{F}_n] =
m N \, \mathbb{E}[\|Y_{n+1}^{(w)} - y_n^{(w)}\|^2 \mid \mathcal{F}_n]$. -/
theorem condExp_norm_sq_asyncFastDrift_eq {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (ℱ 𝒢 : Filtration ℕ mΩ) (n : ℕ)
    (hFG : ℱ n ≤ 𝒢 n) {N m : ℕ} {l : ℕ → Ω → Fin N} {i : ℕ → Ω → Fin m}
    (hunif : HasUniformArrival μ 𝒢 l i)
    (Y_next y_n : Ω → Fin N → EuclideanSpace ℝ (Fin m)) (w : Fin N)
    (hY_meas : StronglyMeasurable[𝒢 n] (fun ω ↦ Y_next ω w))
    (hY_L2 : MemLp (fun ω ↦ Y_next ω w) 2 μ)
    (hy_meas : StronglyMeasurable[ℱ n] (fun ω ↦ y_n ω w))
    (hy_L2 : MemLp (fun ω ↦ y_n ω w) 2 μ) :
    μ[fun ω ↦ ‖asyncFastDrift (Y_next ω) (y_n ω) (l n ω) (i n ω) w‖ ^ 2 | ℱ n] =ᵐ[μ]
      fun ω ↦ (m : ℝ) * (N : ℝ) *
        μ[fun ω' ↦ ‖Y_next ω' w - y_n ω' w‖ ^ 2 | ℱ n] ω := by
  let V : Ω → Fin N → Fin m → ℝ :=
    fun ω l₀ i₀ ↦ ‖asyncFastDrift (Y_next ω) (y_n ω) l₀ i₀ w‖ ^ 2
  have hsub_meas_G : StronglyMeasurable[𝒢 n] (fun ω ↦ Y_next ω w - y_n ω w) :=
    hY_meas.sub (hy_meas.mono hFG)
  have hsub_sq_int : Integrable (fun ω ↦ ‖Y_next ω w - y_n ω w‖ ^ 2) μ :=
    (hY_L2.sub hy_L2).integrable_norm_pow (by norm_num)
  have hV_eq : ∀ l₀ i₀ ω, V ω l₀ i₀ =
      if w = l₀ then ((m : ℝ) * (N : ℝ)) ^ 2 * ((Y_next ω w - y_n ω w) i₀) ^ 2 else 0 :=
    fun l₀ i₀ ω ↦ by
      dsimp [V]; rw [EuclideanSpace.norm_sq_eq]
      rcases eq_or_ne w l₀ with rfl | hwl
      · simp only [↓reduceIte]
        rw [Finset.sum_eq_single i₀]
        · simp only [asyncFastDrift_apply, true_and, ↓reduceIte, Real.norm_eq_abs, sq_abs]
          ring
        · intro j _ hj; simp [hj]
        · intro hi₀; exact False.elim (hi₀ (Finset.mem_univ i₀))
      · simp only [hwl, ↓reduceIte]
        exact Finset.sum_eq_zero fun j _ ↦ by simp [hwl]
  have hV_meas : ∀ l₀ i₀, StronglyMeasurable[𝒢 n] (fun ω ↦ V ω l₀ i₀) := fun l₀ i₀ ↦ by
    simp_rw [hV_eq l₀ i₀]
    rcases eq_or_ne w l₀ with rfl | hwl
    · simp only [↓reduceIte]
      have hcoord : StronglyMeasurable[𝒢 n] (fun ω ↦ (Y_next ω w - y_n ω w) i₀) :=
        stronglyMeasurable_eval_euclideanSpace hsub_meas_G i₀
      exact (hcoord.pow 2).const_mul (((m : ℝ) * (N : ℝ)) ^ 2)
    · simp only [hwl, ↓reduceIte]; exact stronglyMeasurable_zero
  have hV_int : ∀ l₀ i₀, Integrable (fun ω ↦ V ω l₀ i₀) μ := fun l₀ i₀ ↦ by
    simp_rw [hV_eq l₀ i₀]
    rcases eq_or_ne w l₀ with rfl | hwl
    · simp only [↓reduceIte]
      have hcoord_le : ∀ ω, ‖((Y_next ω w - y_n ω w) i₀) ^ 2‖ ≤ ‖Y_next ω w - y_n ω w‖ ^ 2 :=
        fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _), EuclideanSpace.norm_sq_eq]
          have hterm : ((Y_next ω w - y_n ω w) i₀) ^ 2 = ‖(Y_next ω w - y_n ω w) i₀‖ ^ 2 := by
            simp [Real.norm_eq_abs]
          rw [hterm]
          exact Finset.single_le_sum (f := fun j ↦ ‖(Y_next ω w - y_n ω w) j‖ ^ 2)
            (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i₀)
      have hcoord_meas : StronglyMeasurable (fun ω ↦ ((Y_next ω w - y_n ω w) i₀) ^ 2) :=
        ((stronglyMeasurable_eval_euclideanSpace hsub_meas_G i₀).pow 2).mono (𝒢.le n)
      have hcoord_int : Integrable (fun ω ↦ ((Y_next ω w - y_n ω w) i₀) ^ 2) μ :=
        hsub_sq_int.mono' hcoord_meas.aestronglyMeasurable (ae_of_all _ hcoord_le)
      exact hcoord_int.const_mul (((m : ℝ) * (N : ℝ)) ^ 2)
    · simp only [hwl, ↓reduceIte]; exact integrable_zero _ _ _
  have hmN_ne : (m : ℝ) * (N : ℝ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hunif.m_pos.ne') (Nat.cast_ne_zero.mpr hunif.N_pos.ne')
  have hstepG :
      μ[fun ω ↦ ‖asyncFastDrift (Y_next ω) (y_n ω) (l n ω) (i n ω) w‖ ^ 2 | 𝒢 n] =ᵐ[μ]
        fun ω ↦ ((m : ℝ) * (N : ℝ)) * ‖Y_next ω w - y_n ω w‖ ^ 2 := by
    filter_upwards [hunif.condExp_pullOut n hV_meas hV_int] with ω hω
    rw [hω]; dsimp [V]
    rw [sum_norm_sq_asyncFastDrift (Y_next ω) (y_n ω) w]
    field_simp [hmN_ne]
  have htower :
      μ[fun ω ↦ ‖asyncFastDrift (Y_next ω) (y_n ω) (l n ω) (i n ω) w‖ ^ 2 | ℱ n] =ᵐ[μ]
        μ[fun ω ↦ ((m : ℝ) * (N : ℝ)) • ‖Y_next ω w - y_n ω w‖ ^ 2 | ℱ n] :=
    (condExp_condExp_of_le hFG (𝒢.le n)).symm.trans (condExp_congr_ae hstepG)
  exact htower.trans (condExp_smul (μ := μ) ((m : ℝ) * (N : ℝ))
    (fun ω ↦ ‖Y_next ω w - y_n ω w‖ ^ 2) (ℱ n))

/-! ### 2. First-Order Oracle Model (Assumption 2) and Lemma B.1 -/

/-- First-order directional derivative response (`\label{AFOoravr}`, line 3139):
$Y_{n+1}^{(w)} = (A^{(w)})^\top \widetilde{\nabla} f(x_{n-\tau_n^{(w)}})$. -/
noncomputable def firstOrderResponse {d N m : ℕ} (A : WorkerDictionary d N m)
    (gradEst : EuclideanSpace ℝ (Fin d)) (w : Fin N) : EuclideanSpace ℝ (Fin m) :=
  dictTranspose A w gradEst

/-- Definitional expansion of `firstOrderResponse`. -/
theorem firstOrderResponse_def {d N m : ℕ} (A : WorkerDictionary d N m)
    (gradEst : EuclideanSpace ℝ (Fin d)) (w : Fin N) :
    firstOrderResponse A gradEst w = dictTranspose A w gradEst := by rfl

@[simp, grind =]
theorem firstOrderResponse_apply {d N m : ℕ} (A : WorkerDictionary d N m)
    (gradEst : EuclideanSpace ℝ (Fin d)) (w : Fin N) (j : Fin m) :
    firstOrderResponse A gradEst w j = inner ℝ (A w j) gradEst := by rfl

/-- Assumption 2 (`\label{noise-first order}`, lines 574–584): first-order feedback noise model at
step $n$ for delayed iterate `x_del` and noisy gradient estimate `gradEst`, with intermediate
filtration $\mathcal{G}_n$ ($\mathcal{F}_n \le \mathcal{G}_n$) with respect to which the fresh
gradient estimate is measurable and the worker-direction arrival $(l_n, i_n)$ is conditionally
uniform. -/
structure IsFirstOrderOracleNoise {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) (ℱ 𝒢 : Filtration ℕ mΩ) (n : ℕ) {d : ℕ}
    (gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x_del gradEst : Ω → EuclideanSpace ℝ (Fin d)) (σ : ℝ) : Prop where
  /-- Sub-$\sigma$-algebra inclusion $\mathcal{F}_n \le \mathcal{G}_n$. -/
  le_G : ℱ n ≤ 𝒢 n
  /-- Positivity of noise standard deviation $\sigma > 0$. -/
  σ_pos : 0 < σ
  /-- Strong $\mathcal{F}_n$-measurability of the true delayed gradient $\nabla f(x_{n-\tau})$. -/
  stronglyMeasurable_gradf : StronglyMeasurable[ℱ n] (fun ω ↦ gradf (x_del ω))
  /-- Square-integrability of the true delayed gradient $\nabla f(x_{n-\tau})$. -/
  memLp_gradf : MemLp (fun ω ↦ gradf (x_del ω)) 2 μ
  /-- Strong $\mathcal{G}_n$-measurability of the noisy gradient estimate
  $\widetilde{\nabla} f(x_{n-\tau})$. -/
  stronglyMeasurable_gradEst : StronglyMeasurable[𝒢 n] gradEst
  /-- Square-integrability of the noisy gradient estimate $\widetilde{\nabla} f(x_{n-\tau})$. -/
  memLp_gradEst : MemLp gradEst 2 μ
  /-- Conditional unbiasedness
  $\mathbb{E}[\widetilde{\nabla} f(x_{n-\tau}) \mid \mathcal{F}_n] = \nabla f(x_{n-\tau})$. -/
  condExp_gradEst : μ[gradEst | ℱ n] =ᵐ[μ] fun ω ↦ gradf (x_del ω)
  /-- Conditional variance bound
  $\mathbb{E}[\|\widetilde{\nabla} f(x_{n-\tau}) - \nabla f(x_{n-\tau})\|^2 \mid \mathcal{F}_n]
  \le \sigma^2$. -/
  condExp_norm_sq_err_le :
    μ[fun ω ↦ ‖gradEst ω - gradf (x_del ω)‖ ^ 2 | ℱ n] ≤ᵐ[μ] fun _ ↦ σ ^ 2

/-- **Lemma B.1(a)** (`\label{lem:approximated gradientf}`, lines 3185–3189): under Assumption 2,
for any honest worker $w$,
$\mathbb{E}[\widetilde{h}^{(w)}(n) \mid \mathcal{F}_n] =
(A^{(w)})^\top \nabla f(x_{n-\tau_n^{(w)}}) - y_n^{(w)}$ almost surely. -/
theorem condExp_asyncFastDrift_firstOrder {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ 𝒢 : Filtration ℕ mΩ} {n : ℕ}
    {d N m : ℕ} (A : WorkerDictionary d N m)
    (gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {x_del gradEst : Ω → EuclideanSpace ℝ (Fin d)} {σ : ℝ}
    (horacle : IsFirstOrderOracleNoise μ ℱ 𝒢 n gradf x_del gradEst σ)
    {l : ℕ → Ω → Fin N} {i : ℕ → Ω → Fin m}
    (hunif : HasUniformArrival μ 𝒢 l i)
    (y_n : Ω → Fin N → EuclideanSpace ℝ (Fin m)) (w : Fin N)
    (hy_meas : StronglyMeasurable[ℱ n] (fun ω ↦ y_n ω w))
    (hy_int : Integrable (fun ω ↦ y_n ω w) μ) :
    μ[fun ω ↦ asyncFastDrift (fun u ↦ firstOrderResponse A (gradEst ω) u)
        (y_n ω) (l n ω) (i n ω) w | ℱ n] =ᵐ[μ]
      fun ω ↦ dictTranspose A w (gradf (x_del ω)) - y_n ω w := by
  have hgradEst_int : Integrable gradEst μ := horacle.memLp_gradEst.integrable one_le_two
  have hY_meas : StronglyMeasurable[𝒢 n] (fun ω ↦ firstOrderResponse A (gradEst ω) w) := by
    rw [show (fun ω ↦ firstOrderResponse A (gradEst ω) w) = fun ω ↦ dictTransposeCLM A w (gradEst ω)
      from funext fun ω ↦ firstOrderResponse_def A (gradEst ω) w]
    exact (dictTransposeCLM A w).continuous.comp_stronglyMeasurable
      horacle.stronglyMeasurable_gradEst
  have hY_int : Integrable (fun ω ↦ firstOrderResponse A (gradEst ω) w) μ := by
    rw [show (fun ω ↦ firstOrderResponse A (gradEst ω) w) = fun ω ↦ dictTransposeCLM A w (gradEst ω)
      from funext fun ω ↦ firstOrderResponse_def A (gradEst ω) w]
    exact (dictTransposeCLM A w).integrable_comp hgradEst_int
  have hred := condExp_asyncFastDrift_eq_sub ℱ 𝒢 n horacle.le_G hunif
    (fun ω u ↦ firstOrderResponse A (gradEst ω) u) y_n w hY_meas hY_int hy_meas hy_int
  have hclm : μ[fun ω ↦ dictTransposeCLM A w (gradEst ω) | ℱ n] =ᵐ[μ]
      fun ω ↦ dictTransposeCLM A w (μ[gradEst | ℱ n] ω) :=
    ((dictTransposeCLM A w).comp_condExp_comm hgradEst_int).symm
  filter_upwards [hred, hclm, horacle.condExp_gradEst] with ω hr hc hg
  rw [hr]
  change μ[fun ω' ↦ dictTransposeCLM A w (gradEst ω') | ℱ n] ω - y_n ω w = _
  rw [hc, hg, dictTransposeCLM_apply]

/-- **Lemma B.1(b)** (`\label{lem:approximated gradientf}`, lines 3191–3258): under Assumption 2
and `IsDictionaryBound A A_bar`, for any honest worker $w$,
$\mathbb{E}[\|\widetilde{h}^{(w)}(n)\|^2 \mid \mathcal{F}_n] \le
2 m N \|(A^{(w)})^\top \nabla f(x_{n-\tau_n^{(w)}}) - y_n^{(w)}\|^2 + 2 m N \bar{A}^2 \sigma^2$
almost surely. -/
theorem condExp_norm_sq_asyncFastDrift_firstOrder {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ 𝒢 : Filtration ℕ mΩ} {n : ℕ}
    {d N m : ℕ} {A : WorkerDictionary d N m} {A_bar : ℝ}
    (hA : IsDictionaryBound A A_bar)
    (gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {x_del gradEst : Ω → EuclideanSpace ℝ (Fin d)} {σ : ℝ}
    (horacle : IsFirstOrderOracleNoise μ ℱ 𝒢 n gradf x_del gradEst σ)
    {l : ℕ → Ω → Fin N} {i : ℕ → Ω → Fin m}
    (hunif : HasUniformArrival μ 𝒢 l i)
    (y_n : Ω → Fin N → EuclideanSpace ℝ (Fin m)) (w : Fin N)
    (hy_meas : StronglyMeasurable[ℱ n] (fun ω ↦ y_n ω w))
    (hy_L2 : MemLp (fun ω ↦ y_n ω w) 2 μ) :
    μ[fun ω ↦ ‖asyncFastDrift (fun u ↦ firstOrderResponse A (gradEst ω) u)
        (y_n ω) (l n ω) (i n ω) w‖ ^ 2 | ℱ n] ≤ᵐ[μ]
      fun ω ↦ 2 * (m : ℝ) * (N : ℝ) * ‖dictTranspose A w (gradf (x_del ω)) - y_n ω w‖ ^ 2 +
        2 * (m : ℝ) * (N : ℝ) * A_bar ^ 2 * σ ^ 2 := by
  have hY_meas : StronglyMeasurable[𝒢 n] (fun ω ↦ firstOrderResponse A (gradEst ω) w) := by
    rw [show (fun ω ↦ firstOrderResponse A (gradEst ω) w) = fun ω ↦ dictTransposeCLM A w (gradEst ω)
      from funext fun ω ↦ firstOrderResponse_def A (gradEst ω) w]
    exact (dictTransposeCLM A w).continuous.comp_stronglyMeasurable
      horacle.stronglyMeasurable_gradEst
  have hY_L2 : MemLp (fun ω ↦ firstOrderResponse A (gradEst ω) w) 2 μ := by
    rw [show (fun ω ↦ firstOrderResponse A (gradEst ω) w) = fun ω ↦ dictTransposeCLM A w (gradEst ω)
      from funext fun ω ↦ firstOrderResponse_def A (gradEst ω) w]
    exact (dictTransposeCLM A w).comp_memLp' horacle.memLp_gradEst
  have hred := condExp_norm_sq_asyncFastDrift_eq ℱ 𝒢 n horacle.le_G hunif
    (fun ω u ↦ firstOrderResponse A (gradEst ω) u) y_n w hY_meas hY_L2 hy_meas hy_L2
  let detErr : Ω → EuclideanSpace ℝ (Fin m) :=
    fun ω ↦ dictTranspose A w (gradf (x_del ω)) - y_n ω w
  let noiseErr : Ω → ℝ := fun ω ↦ ‖gradEst ω - gradf (x_del ω)‖ ^ 2
  have hdet_meas : StronglyMeasurable[ℱ n] (fun ω ↦ 2 * ‖detErr ω‖ ^ 2) :=
    ((((dictTransposeCLM A w).continuous.comp_stronglyMeasurable
      horacle.stronglyMeasurable_gradf).sub hy_meas).norm.pow 2).const_mul 2
  have hdet_int : Integrable (fun ω ↦ 2 * ‖detErr ω‖ ^ 2) μ :=
    ((((dictTransposeCLM A w).comp_memLp' horacle.memLp_gradf).sub hy_L2).integrable_norm_pow
      (by norm_num)).const_mul 2
  have hnoise_int : Integrable noiseErr μ :=
    (horacle.memLp_gradEst.sub horacle.memLp_gradf).integrable_norm_pow (by norm_num)
  have hLHS_int : Integrable (fun ω ↦ ‖firstOrderResponse A (gradEst ω) w - y_n ω w‖ ^ 2) μ :=
    (hY_L2.sub hy_L2).integrable_norm_pow (by norm_num)
  have hpt_le : ∀ ω, ‖firstOrderResponse A (gradEst ω) w - y_n ω w‖ ^ 2 ≤
      2 * ‖detErr ω‖ ^ 2 + (2 * A_bar ^ 2) * noiseErr ω := fun ω ↦ by
    have hsplit : firstOrderResponse A (gradEst ω) w - y_n ω w =
        detErr ω + dictTranspose A w (gradEst ω - gradf (x_del ω)) := by
      rw [firstOrderResponse_def]; dsimp [detErr]; rw [dictTranspose_sub]; abel
    have h1 := norm_add_sq_le_two_mul_add_two_mul (detErr ω)
      (dictTranspose A w (gradEst ω - gradf (x_del ω)))
    rw [← hsplit] at h1
    have h2 : ‖dictTranspose A w (gradEst ω - gradf (x_del ω))‖ ^ 2 ≤
        A_bar ^ 2 * noiseErr ω := by
      have hmul := pow_le_pow_left₀ (norm_nonneg _)
        (hA.norm_dictTranspose_le w (gradEst ω - gradf (x_del ω))) 2
      simpa [noiseErr, mul_pow] using hmul
    linarith
  have hce_le := condExp_le_of_le_measurable_add_const_mul ℱ n
    (by positivity : 0 ≤ 2 * A_bar ^ 2) hLHS_int hdet_meas hdet_int hnoise_int
    horacle.condExp_norm_sq_err_le hpt_le
  filter_upwards [hred, hce_le] with ω hred_ω hle_ω
  rw [hred_ω]
  calc (m : ℝ) * (N : ℝ) *
          μ[fun ω' ↦ ‖firstOrderResponse A (gradEst ω') w - y_n ω' w‖ ^ 2 | ℱ n] ω
      ≤ (m : ℝ) * (N : ℝ) * (2 * ‖detErr ω‖ ^ 2 + (2 * A_bar ^ 2) * σ ^ 2) :=
        mul_le_mul_of_nonneg_left hle_ω (by positivity)
    _ = 2 * (m : ℝ) * (N : ℝ) * ‖detErr ω‖ ^ 2 +
          2 * (m : ℝ) * (N : ℝ) * A_bar ^ 2 * σ ^ 2 := by ring

end Papers.arxiv_2605_09337
