module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yao Ji, Guanghui Lan, "Stochastic
   Auto-conditioned Fast Gradient Methods with Optimal Rates", arXiv:2604.06525,
   https://arxiv.org/abs/2604.06525. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_06525.AnytimeStopped

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# In-Expectation Anytime and Variance-Adaptive Convergence (Theorems 2 and 3)

Formalizes the anytime (`γ_k = 1 / k`) and variance-adaptive in-expectation convergence analysis
of `arXiv:2604.06525` (`\label{cor:main}`, `\label{cor:remove variance}`, Section 4.2) on a real
Hilbert space `E` and probability space `(Ω, mΩ, μ)` with 3×-resolution filtration `ℱ`.

See `README.md#formalization-notes`: the anytime stepsize scales as `Θ(Γ_N N / L̂_{N-1})`,
giving an `(((N : ℝ) + 2) / 2) ^ β` factor in Theorems 2–3, and conditioning on `A_N` in Theorem 3
introduces the exact factor `(μ.real A_N)⁻¹`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Real Topology
open Set (Iic indicator indicator_of_mem indicator_of_notMem indicator_nonneg univ Subset
  empty_subset subset_univ eq_empty_of_isEmpty)
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2604_06525

section AnytimeBase

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
  {X : Set E} {f h : E → ℝ} {gradF : E → E} {x₀ xStar s₀ : E}
  {x y z g gBarCurr gBarPrev : ℕ → Ω → E} {tRem Ltilde Lpop barL v σ δ : ℕ → Ω → ℝ}
  {m n : ℕ → Ω → ℕ} {β η₁ v₀ tildeD : ℝ} {N : ℕ}
  (hX_ne : X.Nonempty) (hX_conv : Convex ℝ X) (hX_closed : IsClosed X)
  (hf_conv : ConvexOn ℝ X f) (hh_conv : ConvexOn ℝ X h) (hh_lsc : LowerSemicontinuousOn h X)
  (hgradF : ∀ u ∈ X, HasGradientAt f (gradF u) u)
  (hx0_mem : x₀ ∈ X) (hxStar : IsMinimizerOn X (compositeObj f h) xStar)
  (hs₀ : s₀ ∈ TauCeti.subdifferential (innerₗ E) (hExt X h) x₀)
  (hN : 1 ≤ N) (hβ0 : 0 < β) (hβ : β ≤ 1 / 8) (hη₁ : 0 < η₁) (hv₀ : 0 < v₀) (htildeD : 0 < tildeD)
  (hx0 : ∀ ω, x 0 ω = x₀) (hy0 : ∀ ω, y 0 ω = x₀) (hy1 : ∀ ω, y 1 ω = x₀)
  (hz_rec : ∀ k ∈ Icc 1 (N + 1), ∀ ω,
    z k ω = anchoredProxStep X h (y (k - 1) ω) x₀ (g k ω)
      (stepsizeAnytime β η₁ (fun j ↦ barL j ω) k) (k : ℝ)⁻¹)
  (hx_rec : ∀ k ∈ Icc 1 N, ∀ ω,
    x k ω = ((((k : ℝ) + 2 - β) / 2) / (1 + ((k : ℝ) + 2 - β) / 2)) • x (k - 1) ω +
      (1 / (1 + ((k : ℝ) + 2 - β) / 2)) • z k ω)
  (hy_rec : ∀ k ∈ Icc 2 (N + 1), ∀ ω, y k ω = (1 - β) • y (k - 1) ω + β • z k ω)
  (ht_nn : ∀ k ∈ Icc 1 N, ∀ ω, 0 ≤ tRem k ω)
  (ht_zero : ∀ k ∈ Icc 1 N, ∀ ω, tRem k ω = 0 → gBarCurr k ω - gBarPrev k ω = 0)
  (hbarL_eq : ∀ k ∈ Icc 1 N, ∀ ω,
    barL k ω = empLocalSmooth (gBarCurr k ω - gBarPrev k ω) (tRem k ω))
  (hLtilde : ∀ k ∈ Icc 1 N, ∀ ω, Ltilde k ω * ‖x k ω - x (k - 1) ω‖ ^ 2 = 2 * tRem k ω)
  (hLpop : ∀ k ∈ Icc 1 N, ∀ ω, Lpop k ω * ‖x k ω - x (k - 1) ω‖ ^ 2 =
    2 * (f (x (k - 1) ω) - f (x k ω) - ⟪gradF (x k ω), x (k - 1) ω - x k ω⟫))
  (hv0 : ∀ ω, v 0 ω = v₀) (hv_nn : ∀ k ∈ Icc 1 N, ∀ ω, 0 ≤ v k ω)
  (hz_meas : ∀ k ∈ Icc 1 (N + 1), StronglyMeasurable[fStep1 ℱ k] (z k))
  (hv_meas : ∀ k ∈ Icc 1 (N + 1), StronglyMeasurable[fStep1 ℱ k] (v k))
  (hσ_meas : ∀ k ≤ N, StronglyMeasurable[fFull ℱ k] (σ k))
  (hδ_meas : ∀ k ∈ Icc 1 N, StronglyMeasurable[fStep1 ℱ k] (δ k))
  (hbarL_meas : ∀ k ∈ Icc 1 N, StronglyMeasurable[fFull ℱ k] (barL k))
  (hm_meas : ∀ k ∈ Icc 1 (N + 1), Measurable[fFull ℱ (k - 1)] (m k))
  (hn_meas : ∀ k ∈ Icc 1 N, Measurable[fStep1 ℱ k] (n k))
  (hm_pos : ∀ k ∈ Icc 1 (N + 1), ∀ ω, 1 ≤ m k ω) (hn_pos : ∀ k ∈ Icc 1 N, ∀ ω, 1 ≤ n k ω)
  (hg_int : ∀ k ∈ Icc 1 (N + 1), Integrable (fun ω ↦ g k ω - gradF (x (k - 1) ω)) μ)
  (hg_unbiased : ∀ k ∈ Icc 1 (N + 1),
    μ[fun ω ↦ g k ω - gradF (x (k - 1) ω) | fFull ℱ (k - 1)] =ᵐ[μ] 0)
  (hg_sq_int : ∀ k ∈ Icc 1 (N + 1), Integrable (fun ω ↦ ‖g k ω - gradF (x (k - 1) ω)‖ ^ 2) μ)
  (hgBarCurr_sq_int : ∀ k ∈ Icc 1 N, Integrable (fun ω ↦ ‖gBarCurr k ω - gradF (x k ω)‖ ^ 2) μ)
  (hgBarPrev_sq_int : ∀ k ∈ Icc 1 N,
    Integrable (fun ω ↦ ‖gBarPrev k ω - gradF (x (k - 1) ω)‖ ^ 2) μ)
  (hg_var : ∀ k ∈ Icc 1 (N + 1),
    μ[fun ω ↦ ‖g k ω - gradF (x (k - 1) ω)‖ ^ 2 | fFull ℱ (k - 1)] ≤ᵐ[μ]
      fun ω ↦ σ (k - 1) ω ^ 2 / (m k ω : ℝ))
  (hgBarCurr_var : ∀ k ∈ Icc 1 N,
    μ[fun ω ↦ ‖gBarCurr k ω - gradF (x k ω)‖ ^ 2 | fStep1 ℱ k] ≤ᵐ[μ]
      fun ω ↦ δ k ω ^ 2 / (n k ω : ℝ))
  (hgBarPrev_var : ∀ k ∈ Icc 1 N,
    μ[fun ω ↦ ‖gBarPrev k ω - gradF (x (k - 1) ω)‖ ^ 2 | fStep1 ℱ k] ≤ᵐ[μ]
      fun ω ↦ σ (k - 1) ω ^ 2 / (n k ω : ℝ))
  (hL_sq_int : ∀ k ∈ Icc 1 N, Integrable (fun ω ↦ (Ltilde k ω - Lpop k ω) ^ 2) μ)
  (hL_var : ∀ k ∈ Icc 1 N,
    μ[fun ω ↦ (Ltilde k ω - Lpop k ω) ^ 2 | fStep1 ℱ k] ≤ᵐ[μ] fun ω ↦ v k ω / (n k ω : ℝ))

include hX_ne hX_conv hX_closed hf_conv hh_conv hh_lsc hgradF hx0_mem hxStar hs₀ hN hβ0 hβ hη₁ hv₀
  htildeD hx0 hy0 hy1 hz_rec hx_rec hy_rec ht_nn ht_zero hbarL_eq hLtilde hLpop hv0 hv_nn
  hz_meas hv_meas hσ_meas hδ_meas hbarL_meas hm_meas hn_meas hm_pos hn_pos hg_int hg_unbiased
  hg_sq_int hgBarCurr_sq_int hgBarPrev_sq_int hg_var hgBarCurr_var hgBarPrev_var hL_sq_int hL_var

section AnytimeStopped

variable {A_full A_step1 : ℕ → Set Ω} {vHat σHat δHat : ℕ → Ω → ℝ}
  (hA_full_meas : ∀ k ≤ N + 1, MeasurableSet[fFull ℱ k] (A_full k))
  (hA_step1_meas : ∀ k ∈ Icc 1 (N + 1), MeasurableSet[fStep1 ℱ k] (A_step1 k))
  (hA_fs : ∀ k ∈ Icc 1 (N + 1), A_full k ⊆ A_step1 k)
  (hA_sf : ∀ k ∈ Icc 1 (N + 1), A_step1 k ⊆ A_full (k - 1))
  (hv_le : ∀ k ≤ N + 1, ∀ ω ∈ A_full k, v k ω ≤ vHat k ω)
  (hσ_le : ∀ k ≤ N, ∀ ω ∈ A_full k, σ k ω ^ 2 ≤ σHat k ω ^ 2)
  (hδ_le : ∀ k ∈ Icc 1 N, ∀ ω ∈ A_step1 k, δ k ω ^ 2 ≤ δHat k ω ^ 2)
  (hm_ge : ∀ k ∈ Icc 1 (N + 1), ∀ ω,
    ((k : ℝ) + 2) * stepsizeAnytime β η₁ (fun j ↦ barL j ω) k ^ 2 *
      cAnytime * σHat (k - 1) ω ^ 2 / (β ^ 2 * tildeD ^ 2) ≤ (m k ω : ℝ))
  (hn_ge_var : ∀ k ∈ Icc 1 N, ∀ ω,
    ((k : ℝ) + 2) * stepsizeAnytime β η₁ (fun j ↦ barL j ω) k ^ 2 *
      cAnytime * (σHat (k - 1) ω ^ 2 + δHat k ω ^ 2) / (β ^ 2 * tildeD ^ 2) ≤ (n k ω : ℝ))
  (hn_ge_smooth : ∀ k ∈ Icc 1 N, ∀ ω,
    ctildeAnytime * ((k : ℝ) + 2) * stepsizeAnytime β η₁ (fun j ↦ barL j ω) k ^ 2 *
      vMax (fun i ↦ vHat i ω) (k - 1) / β ^ 4 ≤ (n k ω : ℝ))

include hA_full_meas hA_step1_meas hA_fs hA_sf hv_le hσ_le hδ_le hm_ge hn_ge_var hn_ge_smooth

omit [CompleteSpace E] hX_ne hX_conv hX_closed hf_conv hh_conv hh_lsc hgradF hx0_mem hxStar hs₀
  hN hη₁ htildeD hx0 hy0 hy1 hz_rec hx_rec hy_rec ht_nn ht_zero hbarL_eq hLtilde hLpop hv_nn
  hz_meas hσ_meas hδ_meas hbarL_meas hm_meas hn_meas hm_pos hn_pos hg_int hg_unbiased hg_sq_int
  hgBarCurr_sq_int hgBarPrev_sq_int hg_var hgBarCurr_var hgBarPrev_var hL_sq_int hL_var
  hA_full_meas hA_step1_meas hv_le hσ_le hδ_le hm_ge hn_ge_var hn_ge_smooth in
private theorem anytime_stopped_setup :
    (0 : ℝ) < ctildeAnytime ∧
    0 < ctildeAnytime / β * v₀ ∧
    (∀ k : ℕ, 0 < ((k : ℝ) + 2 - β) / 2) ∧
    (∀ k ≤ N, A_full (k + 1) ⊆ A_full k) ∧
    (∀ {i j : ℕ}, i ≤ j → j ≤ N + 1 → A_full j ⊆ A_full i) ∧
    (∀ ω, aSeq ctildeAnytime β (fun i ↦ v i ω) 0 = ctildeAnytime / β * v₀) ∧
    (∀ k ω, 0 < aSeq ctildeAnytime β (fun i ↦ v i ω) k) ∧
    (∀ k ω, ctildeAnytime / β * v₀ ≤ aSeq ctildeAnytime β (fun i ↦ v i ω) k) ∧
    (∀ ω, Monotone (fun k ↦ aSeq ctildeAnytime β (fun i ↦ v i ω) k)) ∧
    (∀ k ≤ N + 1, StronglyMeasurable[mΩ] (fun ω ↦ aSeq ctildeAnytime β (fun i ↦ v i ω) k)) := by
  have hctA : (0 : ℝ) < ctildeAnytime := by rw [ctildeAnytime_def]; norm_num
  have hA_step : ∀ k ≤ N, A_full (k + 1) ⊆ A_full k := fun k hk ↦
    (hA_fs (k + 1) (mem_Icc.mpr ⟨Nat.succ_pos k, by omega⟩)).trans
      (by simpa [Nat.add_sub_cancel] using hA_sf (k + 1) (mem_Icc.mpr ⟨Nat.succ_pos k, by omega⟩))
  have ha0 : ∀ ω, aSeq ctildeAnytime β (fun i ↦ v i ω) 0 = ctildeAnytime / β * v₀ :=
    fun ω ↦ by simp only [aSeq_def, vMax_zero, hv0]
  have ha_s1 := stronglyMeasurable_aSeq_from_one (ℱ := ℱ) (ctilde := ctildeAnytime) (β := β)
    hv0 hv_meas
  refine ⟨hctA, by positivity, fun k ↦ by linarith [Nat.cast_nonneg (α := ℝ) k], hA_step,
    fun {i j} hij hj ↦ by
      induction j with
      | zero => rw [Nat.le_zero.mp hij]
      | succ r ih =>
        rcases eq_or_lt_of_le hij with rfl | hlt
        · exact Subset.rfl
        · exact (hA_step r (by omega)).trans (ih (by omega) (by omega)),
    ha0, fun k ω ↦ aSeq_pos hctA hβ0 (v := fun i ↦ v i ω) (by rw [hv0]; exact hv₀) k,
    fun k ω ↦ mul_le_mul_of_nonneg_left
      (by rw [← hv0 ω]; exact le_vMax (v := fun i ↦ v i ω) (Nat.zero_le k)) (by positivity),
    fun ω ↦ monotone_aSeq (by positivity) (fun i ↦ v i ω), fun k hk ↦ by
      cases k with
      | zero =>
        rw [show (fun ω ↦ aSeq ctildeAnytime β (fun i ↦ v i ω) 0) =
          fun _ ↦ ctildeAnytime / β * v₀ from funext ha0]
        exact stronglyMeasurable_const
      | succ r =>
        exact (ha_s1 (r + 1) (mem_Icc.mpr ⟨Nat.succ_pos r, hk⟩)).mono (fStep1_le ℱ (r + 1))⟩

omit hX_ne hX_conv hX_closed hf_conv hh_conv hh_lsc hgradF hx0_mem hxStar hs₀
  hN htildeD hy0 hy1 hz_rec hy_rec ht_nn ht_zero hbarL_eq hLtilde hLpop hσ_meas hδ_meas hm_meas
  hm_pos hg_sq_int hgBarCurr_sq_int hgBarPrev_sq_int hg_var hgBarCurr_var hgBarPrev_var hσ_le hδ_le
  hm_ge hn_ge_var in
private theorem anytime_stopped_step_terms {K : ℕ} (hKN : K ≤ N)
    (hz_ih : ∀ j ∈ Icc 1 K,
      IntegrableOn (fun ω ↦ ‖z j ω - xStar‖ ^ 2 / aSeq ctildeAnytime β (fun i ↦ v i ω) (j - 1))
        (A_full (j - 1)) μ ∧
      ∫ ω in A_full (j - 1), ‖z j ω - xStar‖ ^ 2 / aSeq ctildeAnytime β (fun i ↦ v i ω) (j - 1) ∂μ ≤
        4 * D0SqAnytime η₁ (‖gradF x₀ + s₀‖ ^ 2) (‖xStar - x₀‖ ^ 2) tildeD /
          (β ^ 2 * (ctildeAnytime / β * v₀)))
    (hx_ih : ∀ r ≤ K,
      IntegrableOn (fun ω ↦ ‖x r ω - xStar‖ ^ 2 / aSeq ctildeAnytime β (fun i ↦ v i ω) (r - 1))
        (A_full r) μ ∧
      ∫ ω in A_full r, ‖x r ω - xStar‖ ^ 2 / aSeq ctildeAnytime β (fun i ↦ v i ω) (r - 1) ∂μ ≤
        4 * D0SqAnytime η₁ (‖gradF x₀ + s₀‖ ^ 2) (‖xStar - x₀‖ ^ 2) tildeD /
          (β ^ 2 * (ctildeAnytime / β * v₀)))
    (hd1_K : ∀ k ∈ Icc 1 (K + 1),
      IntegrableOn (fun ω ↦ stepsizeAnytime β η₁ (fun j ↦ barL j ω) k ^ 2 *
          ‖g k ω - gradF (x (k - 1) ω)‖ ^ 2) (A_full (k - 1)) μ ∧
      ∫ ω in A_full (k - 1), stepsizeAnytime β η₁ (fun j ↦ barL j ω) k ^ 2 *
          ‖g k ω - gradF (x (k - 1) ω)‖ ^ 2 ∂μ ≤ β ^ 2 * tildeD ^ 2 / (((k : ℝ) + 2) * cAnytime)) :
    (∀ k ∈ Icc 2 (K + 1),
      IntegrableOn (fun ω ↦ β * stepsizeAnytime β η₁ (fun j ↦ barL j ω) k *
        ⟪g k ω - gradF (x (k - 1) ω), xStar - z (k - 1) ω⟫ /
        (aSeq ctildeAnytime β (fun i ↦ v i ω) (k - 1) *
          gammaProd (fun _ ↦ β) (fun j ↦ (j : ℝ)⁻¹) k * (1 + (k : ℝ)⁻¹))) (A_full (k - 1)) μ ∧
      ∫ ω in A_full (k - 1), β * stepsizeAnytime β η₁ (fun j ↦ barL j ω) k *
        ⟪g k ω - gradF (x (k - 1) ω), xStar - z (k - 1) ω⟫ /
        (aSeq ctildeAnytime β (fun i ↦ v i ω) (k - 1) *
          gammaProd (fun _ ↦ β) (fun j ↦ (j : ℝ)⁻¹) k * (1 + (k : ℝ)⁻¹)) ∂μ = 0) ∧
    (∀ k ∈ Icc 2 (K + 1),
      IntegrableOn (fun ω ↦
        (1 / (gammaProd (fun _ ↦ β) (fun j ↦ (j : ℝ)⁻¹) k * (1 + (k : ℝ)⁻¹))) *
        (9 * (n (k - 1) ω : ℝ) * β ^ 2 * 4 * (Ltilde (k - 1) ω - Lpop (k - 1) ω) ^ 2 /
          (aSeq ctildeAnytime β (fun i ↦ v i ω) (k - 1) * ((((k - 1 : ℕ) : ℝ) + 2 - β) / 2) ^ 2)) *
        (‖z (k - 1) ω - xStar‖ ^ 2 / aSeq ctildeAnytime β (fun i ↦ v i ω) (k - 2) +
          ‖xStar - x (k - 2) ω‖ ^ 2 / aSeq ctildeAnytime β (fun i ↦ v i ω) (k - 3)))
        (A_full (k - 1)) μ ∧
      ∫ ω in A_full (k - 1),
        (1 / (gammaProd (fun _ ↦ β) (fun j ↦ (j : ℝ)⁻¹) k * (1 + (k : ℝ)⁻¹))) *
        (9 * (n (k - 1) ω : ℝ) * β ^ 2 * 4 * (Ltilde (k - 1) ω - Lpop (k - 1) ω) ^ 2 /
          (aSeq ctildeAnytime β (fun i ↦ v i ω) (k - 1) * ((((k - 1 : ℕ) : ℝ) + 2 - β) / 2) ^ 2)) *
        (‖z (k - 1) ω - xStar‖ ^ 2 / aSeq ctildeAnytime β (fun i ↦ v i ω) (k - 2) +
          ‖xStar - x (k - 2) ω‖ ^ 2 / aSeq ctildeAnytime β (fun i ↦ v i ω) (k - 3)) ∂μ ≤
        (1152 * β / (2 ^ β * ctildeAnytime)) *
          (D0SqAnytime η₁ (‖gradF x₀ + s₀‖ ^ 2) (‖xStar - x₀‖ ^ 2) tildeD /
            (ctildeAnytime / β * v₀)) * (((k : ℝ) + 1) ^ β / (k : ℝ) ^ 2)) ∧
    (∀ k ∈ Icc 2 (K + 1),
      IntegrableOn (fun ω ↦
        (1 / (gammaProd (fun _ ↦ β) (fun j ↦ (j : ℝ)⁻¹) k * (1 + (k : ℝ)⁻¹))) *
        (stepsizeAnytime β η₁ (fun j ↦ barL j ω) k ^ 2 *
          aSeq ctildeAnytime β (fun i ↦ v i ω) (k - 2) / (36 * 4 * (n (k - 1) ω : ℝ))) *
        (‖z (k - 1) ω - xStar‖ ^ 2 / aSeq ctildeAnytime β (fun i ↦ v i ω) (k - 2) +
          ‖xStar - x (k - 2) ω‖ ^ 2 / aSeq ctildeAnytime β (fun i ↦ v i ω) (k - 3)))
        (A_full (k - 1)) μ ∧
      ∫ ω in A_full (k - 1),
        (1 / (gammaProd (fun _ ↦ β) (fun j ↦ (j : ℝ)⁻¹) k * (1 + (k : ℝ)⁻¹))) *
        (stepsizeAnytime β η₁ (fun j ↦ barL j ω) k ^ 2 *
          aSeq ctildeAnytime β (fun i ↦ v i ω) (k - 2) / (36 * 4 * (n (k - 1) ω : ℝ))) *
        (‖z (k - 1) ω - xStar‖ ^ 2 / aSeq ctildeAnytime β (fun i ↦ v i ω) (k - 2) +
          ‖xStar - x (k - 2) ω‖ ^ 2 / aSeq ctildeAnytime β (fun i ↦ v i ω) (k - 3)) ∂μ ≤
        (9 / (128 * 2 ^ β)) * β *
          (D0SqAnytime η₁ (‖gradF x₀ + s₀‖ ^ 2) (‖xStar - x₀‖ ^ 2) tildeD /
            (ctildeAnytime / β * v₀)) * ((k : ℝ) + 1) ^ (β - 1)) := by
  let γ : ℕ → ℝ := fun j ↦ (j : ℝ)⁻¹
  let Γ := gammaProd (fun _ ↦ β) γ
  let η : ℕ → Ω → ℝ := fun k ω ↦ stepsizeAnytime β η₁ (fun j ↦ barL j ω) k
  let a : ℕ → Ω → ℝ := fun k ω ↦ aSeq ctildeAnytime β (fun i ↦ v i ω) k
  let a₀ : ℝ := ctildeAnytime / β * v₀
  let D0Sq : ℝ := D0SqAnytime η₁ (‖gradF x₀ + s₀‖ ^ 2) (‖xStar - x₀‖ ^ 2) tildeD
  let τ : ℕ → ℝ := fun j ↦ ((j : ℝ) + 2 - β) / 2
  have hβ1 : β < 1 := by linarith
  obtain ⟨hctA, ha₀, hτ_pos, _, hA_sub, ha0, ha_pos, ha_ge0, ha_mono, ha_meas⟩ :=
    anytime_stopped_setup (ℱ := ℱ) (v := v) (β := β) (v₀ := v₀) (N := N) (A_full := A_full)
      (A_step1 := A_step1) hβ0 hβ hv₀ hv0 hv_meas hA_fs hA_sf
  change ∀ k, 0 < τ k at hτ_pos; change ∀ ω, a 0 ω = a₀ at ha0; change 0 < a₀ at ha₀
  have hx_s1 := iterate_x_meas_s1 hx0 hx_rec hz_meas
  have hη_meas := stronglyMeasurable_stepsizeAnytime (ℱ := ℱ) (β := β) (η₁ := η₁) hbarL_meas
  have ha_s1 := stronglyMeasurable_aSeq_from_one (ℱ := ℱ) (ctilde := ctildeAnytime) (β := β)
    hv0 hv_meas
  let Z : ℕ → Ω → ℝ := fun k ω ↦ ‖z (k - 1) ω - xStar‖ ^ 2 / a (k - 2) ω +
    ‖xStar - x (k - 2) ω‖ ^ 2 / a (k - 3) ω
  let Mterm : ℕ → Ω → ℝ := fun k ω ↦ β * η k ω *
    ⟪g k ω - gradF (x (k - 1) ω), xStar - z (k - 1) ω⟫ / (a (k - 1) ω * Γ k * (1 + γ k))
  let E1 : ℕ → Ω → ℝ := fun k ω ↦ (1 / (Γ k * (1 + γ k))) *
    (9 * (n (k - 1) ω : ℝ) * β ^ 2 * 4 * (Ltilde (k - 1) ω - Lpop (k - 1) ω) ^ 2 /
      (a (k - 1) ω * τ (k - 1) ^ 2)) * Z k ω
  let E2 : ℕ → Ω → ℝ := fun k ω ↦ (1 / (Γ k * (1 + γ k))) *
    (η k ω ^ 2 * a (k - 2) ω / (36 * 4 * (n (k - 1) ω : ℝ))) * Z k ω
  have hZ_info : ∀ k ∈ Icc 2 (K + 1), StronglyMeasurable[fStep1 ℱ (k - 1)] (Z k) ∧
      (∀ ω, 0 ≤ Z k ω) ∧ IntegrableOn (Z k) (A_full (k - 2)) μ ∧
      ∫ ω in A_full (k - 2), Z k ω ∂μ ≤ 8 * D0Sq / (β ^ 2 * a₀) := by
    intro k hk
    rcases mem_Icc.mp hk with ⟨hk2, hkK⟩
    have hz_k := hz_ih (k - 1) (mem_Icc.mpr ⟨by omega, by omega⟩)
    rw [show k - 1 - 1 = k - 2 by omega] at hz_k; have hx_k := hx_ih (k - 2) (by omega)
    have hx_eq : (fun ω ↦ ‖xStar - x (k - 2) ω‖ ^ 2 / a (k - 3) ω) =
        fun ω ↦ ‖x (k - 2) ω - xStar‖ ^ 2 / a (k - 2 - 1) ω :=
      funext fun ω ↦ by rw [norm_sub_rev, show k - 2 - 1 = k - 3 by omega]
    have ha_s1' : ∀ j : ℕ, j ≤ k - 2 → StronglyMeasurable[fStep1 ℱ (k - 1)] (a j) := by
      intro j hj
      cases j with
      | zero => rw [show a 0 = fun _ ↦ a₀ from funext ha0]; exact stronglyMeasurable_const
      | succ r =>
        exact (ha_s1 (r + 1) (mem_Icc.mpr ⟨Nat.succ_pos r, by omega⟩)).mono
          (fStep1_mono ℱ (by omega))
    have hx_s1' : StronglyMeasurable[fStep1 ℱ (k - 1)] (x (k - 2)) := by
      rcases Nat.eq_zero_or_pos (k - 2) with h0 | hp
      · rw [h0, show x 0 = fun _ ↦ x₀ from funext hx0]; exact stronglyMeasurable_const
      · exact ((hx_s1 (k - 2) (by omega)).2 hp).mono (fStep1_mono ℱ (by omega))
    refine ⟨((((hz_meas (k - 1) (mem_Icc.mpr ⟨by omega, by omega⟩)).sub
        stronglyMeasurable_const).norm.pow 2).div (ha_s1' (k - 2) le_rfl)).add
        (((stronglyMeasurable_const.sub hx_s1').norm.pow 2).div (ha_s1' (k - 3) (by omega))),
      fun ω ↦ add_nonneg (div_nonneg (sq_nonneg _) (ha_pos _ ω).le)
        (div_nonneg (sq_nonneg _) (ha_pos _ ω).le), hz_k.1.add (hx_eq.symm ▸ hx_k.1), ?_⟩
    rw [integral_add hz_k.1 (hx_eq.symm ▸ hx_k.1), hx_eq]
    have h1 : ∫ ω in A_full (k - 2), ‖z (k - 1) ω - xStar‖ ^ 2 / a (k - 2) ω ∂μ ≤
        4 * D0Sq / (β ^ 2 * a₀) := hz_k.2
    have h2 : ∫ ω in A_full (k - 2), ‖x (k - 2) ω - xStar‖ ^ 2 / a (k - 2 - 1) ω ∂μ ≤
        4 * D0Sq / (β ^ 2 * a₀) := hx_k.2
    have hsum : 4 * D0Sq / (β ^ 2 * a₀) + 4 * D0Sq / (β ^ 2 * a₀) = 8 * D0Sq / (β ^ 2 * a₀) := by
      ring
    linarith only [h1, h2, hsum]
  have hM_step : ∀ k ∈ Icc 2 (K + 1), IntegrableOn (Mterm k) (A_full (k - 1)) μ ∧
      ∫ ω in A_full (k - 1), Mterm k ω ∂μ = 0 := fun k hk ↦ by
    rcases mem_Icc.mp hk with ⟨hk2, hkK⟩
    have hz_k := hz_ih (k - 1) (mem_Icc.mpr ⟨by omega, by omega⟩)
    rw [show k - 1 - 1 = k - 2 by omega] at hz_k
    have hGk : 0 < Γ k := gammaProd_pos (fun _ ↦ hβ1) (fun _ ↦ by positivity) k
    have h1γk : 0 < 1 + γ k := by dsimp only [γ]; positivity
    let Xk : Ω → E := fun ω ↦ (β * η k ω / (a (k - 1) ω * Γ k * (1 + γ k))) •
      (xStar - z (k - 1) ω)
    have hXk_sm : StronglyMeasurable[fFull ℱ (k - 1)] Xk :=
      (((hη_meas k (mem_Icc.mpr ⟨by omega, by omega⟩)).const_mul β).div
        ((((ha_s1 (k - 1) (mem_Icc.mpr ⟨by omega, by omega⟩)).mono
          (fStep1_le_fFull ℱ (k - 1))).mul_const (Γ k)).mul_const (1 + γ k))).smul
        (stronglyMeasurable_const.sub
          ((hz_meas (k - 1) (mem_Icc.mpr ⟨by omega, by omega⟩)).mono (fStep1_le_fFull ℱ (k - 1))))
    have hMeq : Mterm k = fun ω ↦ ⟪g k ω - gradF (x (k - 1) ω), Xk ω⟫ := by
      ext ω; dsimp only [Mterm, Xk]; rw [real_inner_smul_right]; ring
    have hdom : IntegrableOn (fun ω ↦ (β / (Γ k * (1 + γ k))) *
        (η k ω ^ 2 * ‖g k ω - gradF (x (k - 1) ω)‖ ^ 2 / (2 * a₀) +
          ‖z (k - 1) ω - xStar‖ ^ 2 / a (k - 2) ω / 2)) (A_full (k - 1)) μ :=
      (((hd1_K k (mem_Icc.mpr ⟨by omega, by omega⟩)).1.div_const (2 * a₀)).add
        ((hz_k.1.mono_set (hA_sub (by omega) (by omega))).div_const 2)).const_mul _
    have hM_i : IntegrableOn (Mterm k) (A_full (k - 1)) μ := by
      rw [hMeq]; refine hdom.mono' ((hg_int k (mem_Icc.mpr ⟨by omega, by omega⟩)
        ).aestronglyMeasurable.inner (hXk_sm.mono (fFull_le ℱ (k - 1))
        ).aestronglyMeasurable).restrict (Eventually.of_forall fun ω ↦ ?_)
      have hηp := stepsizeAnytime_pos (barL := fun j ↦ barL j ω) hβ1 hη₁ k
      have hp := ha_pos (k - 2) ω; have hq := ha_pos (k - 1) ω
      rw [Real.norm_eq_abs, real_inner_smul_right, abs_mul,
        abs_of_pos (div_pos (mul_pos hβ0 hηp) (mul_pos (mul_pos hq hGk) h1γk))]
      have hcs := abs_real_inner_le_norm (g k ω - gradF (x (k - 1) ω)) (xStar - z (k - 1) ω)
      rw [norm_sub_rev xStar (z (k - 1) ω)] at hcs
      set r := η k ω * ‖g k ω - gradF (x (k - 1) ω)‖; set s := ‖z (k - 1) ω - xStar‖
      have hamgm : r * s / a (k - 1) ω ≤ r ^ 2 / (2 * a₀) + s ^ 2 / (2 * a (k - 2) ω) := by
        rw [div_add_div _ _ (by positivity) (by positivity),
          div_le_div_iff₀ hq (by positivity)]
        nlinarith [mul_nonneg (sub_nonneg.mpr (ha_ge0 (k - 1) ω)) (mul_nonneg hp.le
            (sq_nonneg r)),
          mul_nonneg (sub_nonneg.mpr (ha_mono ω (by omega : k - 2 ≤ k - 1)))
            (mul_nonneg ha₀.le (sq_nonneg s)),
          mul_nonneg (mul_nonneg ha₀.le hp.le) (sq_nonneg (r - s))]
      have hstep1 : β * η k ω / (a (k - 1) ω * Γ k * (1 + γ k)) *
            |⟪g k ω - gradF (x (k - 1) ω), xStar - z (k - 1) ω⟫| ≤
          (β / (Γ k * (1 + γ k))) * (r * s / a (k - 1) ω) :=
        (mul_le_mul_of_nonneg_left hcs (by positivity)).trans_eq (by
          dsimp only [r, η]; field_simp [hq.ne', hGk.ne', h1γk.ne'])
      exact (hstep1.trans (mul_le_mul_of_nonneg_left hamgm (by positivity))).trans_eq
        (by dsimp only [r, s]; ring)
    exact ⟨hM_i, hMeq ▸ integral_indicator_inner_eq_zero_of_condExp_eq_zero
      (fFull_le ℱ (k - 1)) (hA_full_meas (k - 1) (by omega)) hXk_sm
      (hg_int k (mem_Icc.mpr ⟨by omega, by omega⟩))
      (hg_unbiased k (mem_Icc.mpr ⟨by omega, by omega⟩)) (hMeq ▸ hM_i)⟩
  have hE1_step : ∀ k ∈ Icc 2 (K + 1), IntegrableOn (E1 k) (A_full (k - 1)) μ ∧
      ∫ ω in A_full (k - 1), E1 k ω ∂μ ≤ (1152 * β / (2 ^ β * ctildeAnytime)) * (D0Sq / a₀) *
        (((k : ℝ) + 1) ^ β / (k : ℝ) ^ 2) := fun k hk ↦ by
    rcases mem_Icc.mp hk with ⟨hk2, hkK⟩
    have hk1N : k - 1 ∈ Icc 1 N := mem_Icc.mpr ⟨by omega, by omega⟩
    have hk1N1 : k - 1 ∈ Icc 1 (N + 1) := mem_Icc.mpr ⟨by omega, by omega⟩
    obtain ⟨hZ_sm, hZ_nn, hZ_int, hZ_le⟩ := hZ_info k hk
    have hGk : 0 < Γ k := gammaProd_pos (fun _ ↦ hβ1) (fun _ ↦ by positivity) k
    have h1γk : 0 < 1 + γ k := by dsimp only [γ]; positivity
    let w1 : Ω → ℝ := fun ω ↦ (1 / (Γ k * (1 + γ k))) *
      (9 * (n (k - 1) ω : ℝ) * β ^ 2 * 4 / (a (k - 1) ω * τ (k - 1) ^ 2)) * Z k ω
    let b1 : Ω → ℝ := fun ω ↦ v (k - 1) ω / (n (k - 1) ω : ℝ)
    have hw1_sm : StronglyMeasurable[fStep1 ℱ (k - 1)] w1 := (stronglyMeasurable_const.mul
      (((((measurable_from_top.comp (hn_meas (k - 1) hk1N)).stronglyMeasurable.const_mul
        9).mul_const (β ^ 2)).mul_const 4).div ((ha_s1 (k - 1) hk1N1).mul_const _))).mul hZ_sm
    have hb1_sm : StronglyMeasurable[fStep1 ℱ (k - 1)] b1 :=
      (hv_meas (k - 1) hk1N1).div (measurable_from_top.comp
        (hn_meas (k - 1) hk1N)).stronglyMeasurable
    set C1 : ℝ := (144 * β ^ 3 / (2 ^ β * ctildeAnytime)) * (((k : ℝ) + 1) ^ β / (k : ℝ) ^ 2)
    have hwb_pw : ∀ ω, w1 ω * b1 ω ≤ C1 * Z k ω := fun ω ↦ by
      have hn_p : (0 : ℝ) < (n (k - 1) ω : ℝ) := Nat.cast_pos.mpr (hn_pos (k - 1) hk1N ω)
      have hτ_p := hτ_pos (k - 1)
      have hτ_sq : 1 / τ (k - 1) ^ 2 ≤ 4 / (k : ℝ) ^ 2 :=
        (div_le_div_iff₀ (sq_pos_of_pos hτ_p) (by positivity)).mpr (by
          have hτg : (k : ℝ) / 2 ≤ τ (k - 1) := by
            dsimp only [τ]; rw [Nat.cast_sub (by omega : 1 ≤ k)]; push_cast; linarith
          nlinarith [show (0 : ℝ) ≤ k by positivity])
      have hva : v (k - 1) ω / a (k - 1) ω ≤ β / ctildeAnytime := by
        have hvm := le_vMax (v := fun i ↦ v i ω) (le_refl (k - 1))
        have hv_p : 0 < vMax (fun i ↦ v i ω) (k - 1) := lt_of_lt_of_le hv₀
          (by rw [← hv0 ω]; exact le_vMax (v := fun i ↦ v i ω) (Nat.zero_le _))
        rw [show a (k - 1) ω = ctildeAnytime / β * vMax (fun i ↦ v i ω) (k - 1) from rfl,
          div_le_div_iff₀ (by positivity) hctA]
        have heq : β * (ctildeAnytime / β * vMax (fun i ↦ v i ω) (k - 1)) =
            ctildeAnytime * vMax (fun i ↦ v i ω) (k - 1) := by field_simp [hβ0.ne']
        nlinarith
      rw [show w1 ω * b1 ω = (1 / (Γ k * (1 + γ k))) *
        (36 * β ^ 2 * (v (k - 1) ω / a (k - 1) ω) * (1 / τ (k - 1) ^ 2)) * Z k ω by
          dsimp only [w1, b1]; field_simp [hn_p.ne', (ha_pos (k - 1) ω).ne', hτ_p.ne']; ring]
      refine mul_le_mul_of_nonneg_right ((mul_le_mul (inv_gammaProd_mul_one_add_le hβ0 hβ1
        (by omega)) ((mul_le_mul (mul_le_mul_of_nonneg_left hva (by positivity)) hτ_sq
        (by positivity) (by positivity)).trans_eq (by ring :
          36 * β ^ 2 * (β / ctildeAnytime) * (4 / (k : ℝ) ^ 2) =
            144 * β ^ 3 / ctildeAnytime / (k : ℝ) ^ 2))
        (by have := hv_nn (k - 1) hk1N ω; have := ha_pos (k - 1) ω; positivity)
        (by positivity)).trans_eq (by dsimp only [C1]; ring)) (hZ_nn ω)
    have hAs1_sub : A_step1 (k - 1) ⊆ A_full (k - 2) := by
      simpa [show k - 1 - 1 = k - 2 by omega] using hA_sf (k - 1) hk1N1
    have hZ_i1 := hZ_int.mono_set hAs1_sub
    have hw1_nn : ∀ ω, 0 ≤ w1 ω := fun ω ↦ by
      have ha1 := ha_pos (k - 1) ω; have hZn := hZ_nn ω
      have hτp := hτ_pos (k - 1)
      have hfrac : 0 ≤ 9 * (n (k - 1) ω : ℝ) * β ^ 2 * 4 / (a (k - 1) ω * τ (k - 1) ^ 2) :=
        div_nonneg (by positivity) (mul_nonneg ha1.le (sq_nonneg _))
      exact mul_nonneg (mul_nonneg (div_nonneg zero_le_one (mul_nonneg hGk.le h1γk.le)) hfrac) hZn
    have hwb_i : IntegrableOn (fun ω ↦ w1 ω * b1 ω) (A_step1 (k - 1)) μ :=
      (hZ_i1.const_mul C1).mono'
        ((hw1_sm.mul hb1_sm).mono (fStep1_le ℱ (k - 1))).aestronglyMeasurable.restrict
        (Eventually.of_forall fun ω ↦ by
          have hb1_nn : 0 ≤ b1 ω := div_nonneg (hv_nn (k - 1) hk1N ω) (Nat.cast_nonneg _)
          rw [Real.norm_of_nonneg (mul_nonneg (hw1_nn ω) hb1_nn)]
          exact hwb_pw ω)
    obtain ⟨hE1_i0, hE1_le0⟩ := integrableOn_mul_and_setIntegral_le_of_condExp_le
      (fStep1_le ℱ (k - 1)) (hA_step1_meas (k - 1) hk1N1) hw1_sm
      (fun ω _ ↦ hw1_nn ω)
      (fun _ ↦ sq_nonneg _) (hL_sq_int (k - 1) hk1N)
      (fun ω _ ↦ div_nonneg (hv_nn (k - 1) hk1N ω) (Nat.cast_nonneg _)) hwb_i
      (hL_var (k - 1) hk1N)
    have hEq : E1 k = fun ω ↦ w1 ω * (Ltilde (k - 1) ω - Lpop (k - 1) ω) ^ 2 := by
      ext ω; dsimp only [E1, w1]; ring
    rw [← hEq] at hE1_i0 hE1_le0
    have h1 : ∫ ω in A_full (k - 1), E1 k ω ∂μ ≤ C1 * (8 * D0Sq / (β ^ 2 * a₀)) := by
      refine ((setIntegral_mono_set hE1_i0 (Eventually.of_forall fun ω ↦ by
        rw [hEq]; exact mul_nonneg (hw1_nn ω) (sq_nonneg _))
        (hA_fs (k - 1) hk1N1).eventuallySubset).trans hE1_le0).trans
        ((setIntegral_mono_on hwb_i (hZ_i1.const_mul C1) (fStep1_le ℱ (k - 1) _
          (hA_step1_meas (k - 1) hk1N1)) fun ω _ ↦ hwb_pw ω).trans ?_)
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left ((setIntegral_mono_set hZ_int
        (Eventually.of_forall hZ_nn) hAs1_sub.eventuallySubset).trans hZ_le) (by positivity)
    exact ⟨hE1_i0.mono_set (hA_fs (k - 1) hk1N1),
      h1.trans_eq (by
        have h2p : (2 : ℝ) ^ β ≠ 0 := (rpow_pos_of_pos two_pos β).ne'
        have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        dsimp only [C1]; field_simp [hβ0.ne', hctA.ne', ha₀.ne', h2p, hk0]; ring)⟩
  have hE2_step : ∀ k ∈ Icc 2 (K + 1), IntegrableOn (E2 k) (A_full (k - 1)) μ ∧
      ∫ ω in A_full (k - 1), E2 k ω ∂μ ≤
        (9 / (128 * 2 ^ β)) * β * (D0Sq / a₀) * ((k : ℝ) + 1) ^ (β - 1) := fun k hk ↦ by
    rcases mem_Icc.mp hk with ⟨hk2, hkK⟩
    have hk1N : k - 1 ∈ Icc 1 N := mem_Icc.mpr ⟨by omega, by omega⟩
    obtain ⟨hZ_sm, hZ_nn, hZ_int, hZ_le⟩ := hZ_info k hk
    have hGk : 0 < Γ k := gammaProd_pos (fun _ ↦ hβ1) (fun _ ↦ by positivity) k
    have h1γk : 0 < 1 + γ k := by dsimp only [γ]; positivity
    set C2 : ℝ := (9 / (1024 * 2 ^ β)) * β ^ 3 * ((k : ℝ) + 1) ^ (β - 1)
    have hpw : ∀ ω ∈ A_full (k - 1), E2 k ω ≤ C2 * Z k ω := fun ω hω ↦ by
      have hn_p : (0 : ℝ) < (n (k - 1) ω : ℝ) := Nat.cast_pos.mpr (hn_pos (k - 1) hk1N ω)
      have hη_sq : η k ω ^ 2 ≤ (81 / 64 : ℝ) * η (k - 1) ω ^ 2 := by
        have hpos := stepsizeAnytime_pos (barL := fun j ↦ barL j ω) hβ1 hη₁ k
        have hle := stepsizeAnytime_le_nine_eighths (barL := fun j ↦ barL j ω) hβ0 hβ1 hη₁ hk2
        have hsq := pow_le_pow_left₀ hpos.le hle 2
        simpa only [η, mul_pow, show (9 / 8 : ℝ) ^ 2 = 81 / 64 by norm_num] using hsq
      have ha_hat : a (k - 2) ω ≤ ctildeAnytime / β * vMax (fun i ↦ vHat i ω) (k - 2) :=
        mul_le_mul_of_nonneg_left (vMax_le fun i hi ↦ (hv_le i (by omega) ω
          (hA_sub (by omega) (by omega) hω)).trans (le_vMax (v := fun j ↦ vHat j ω) hi))
          (by positivity)
      have hc1 : η k ω ^ 2 * a (k - 2) ω / (36 * 4 * (n (k - 1) ω : ℝ)) ≤
          (9 / 1024 : ℝ) * β ^ 3 / ((k : ℝ) + 1) := by
        have hns := hn_ge_smooth (k - 1) hk1N ω
        have hksub : (((k - 1 : ℕ) : ℝ) + 2) = (k : ℝ) + 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]; ring
        rw [show k - 1 - 1 = k - 2 by omega, hksub] at hns
        have h1 : ctildeAnytime * ((k : ℝ) + 1) * η (k - 1) ω ^ 2 *
            vMax (fun i ↦ vHat i ω) (k - 2) ≤ (n (k - 1) ω : ℝ) * β ^ 4 :=
          (div_le_iff₀ (by positivity : (0 : ℝ) < β ^ 4)).mp hns
        have h2 : ((k : ℝ) + 1) * η (k - 1) ω ^ 2 * a (k - 2) ω ≤
            (n (k - 1) ω : ℝ) * β ^ 3 := by
          have hm := mul_le_mul_of_nonneg_left ha_hat
            (by positivity : 0 ≤ ((k : ℝ) + 1) * η (k - 1) ω ^ 2)
          have h3 : ((k : ℝ) + 1) * η (k - 1) ω ^ 2 *
              (ctildeAnytime / β * vMax (fun i ↦ vHat i ω) (k - 2)) ≤
              (n (k - 1) ω : ℝ) * β ^ 3 := by
            have h1' := div_le_div_of_nonneg_right h1 hβ0.le
            refine (le_of_eq ?_).trans (h1'.trans_eq ?_) <;> field_simp [hβ0.ne']
          exact hm.trans h3
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hmul := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hη_sq (ha_pos (k - 2) ω).le)
          (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)
        linarith only [hmul, h2]
      refine mul_le_mul_of_nonneg_right ((mul_le_mul (inv_gammaProd_mul_one_add_le hβ0 hβ1
        (by omega)) hc1 (by have := ha_pos (k - 2) ω; positivity)
        (by positivity)).trans_eq ?_) (hZ_nn ω)
      dsimp only [C2]; rw [rpow_sub (by positivity : (0 : ℝ) < (k : ℝ) + 1), rpow_one]; ring
    have hsub := hA_sub (i := k - 2) (j := k - 1) (by omega) (by omega)
    have hZ_i := hZ_int.mono_set hsub
    have hAk1_Ω := fFull_le ℱ (k - 1) _ (hA_full_meas (k - 1) (by omega))
    have hE2_i : IntegrableOn (E2 k) (A_full (k - 1)) μ := (hZ_i.const_mul C2).mono'
      ((stronglyMeasurable_const.mul (((((hη_meas k (mem_Icc.mpr ⟨by omega, by omega⟩)).mono
        (fFull_le ℱ (k - 1))).pow 2).mul (ha_meas (k - 2) (by omega))).div
        ((measurable_from_top.comp ((hn_meas (k - 1) hk1N).mono
          (fStep1_le ℱ (k - 1)) le_rfl)).stronglyMeasurable.const_mul _))).mul
        (hZ_sm.mono (fStep1_le ℱ (k - 1)))).aestronglyMeasurable.restrict
      ((ae_restrict_mem hAk1_Ω).mono fun ω hω ↦ by
        have hnn : 0 ≤ E2 k ω := mul_nonneg (mul_nonneg
          (div_nonneg zero_le_one (mul_nonneg hGk.le h1γk.le))
          (div_nonneg (mul_nonneg (sq_nonneg _) (ha_pos (k - 2) ω).le) (by positivity))) (hZ_nn ω)
        rw [Real.norm_of_nonneg hnn]; exact hpw ω hω)
    refine ⟨hE2_i, (setIntegral_mono_on hE2_i (hZ_i.const_mul C2) hAk1_Ω hpw).trans ?_⟩
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left ((setIntegral_mono_set hZ_int
      (Eventually.of_forall hZ_nn) hsub.eventuallySubset).trans hZ_le)
      (by dsimp only [C2]; positivity)).trans_eq
      (by
        have h2p : (2 : ℝ) ^ β ≠ 0 := (rpow_pos_of_pos two_pos β).ne'
        dsimp only [C2]; field_simp [hβ0.ne', ha₀.ne', h2p]; ring)
  exact ⟨hM_step, hE1_step, hE2_step⟩

private theorem anytime_stopped_step {K : ℕ} (hK1 : 1 ≤ K) (hKN : K ≤ N)
    (hz_ih : ∀ j ∈ Icc 1 K,
      IntegrableOn (fun ω ↦ ‖z j ω - xStar‖ ^ 2 / aSeq ctildeAnytime β (fun i ↦ v i ω) (j - 1))
        (A_full (j - 1)) μ ∧
      ∫ ω in A_full (j - 1), ‖z j ω - xStar‖ ^ 2 / aSeq ctildeAnytime β (fun i ↦ v i ω) (j - 1) ∂μ ≤
        4 * D0SqAnytime η₁ (‖gradF x₀ + s₀‖ ^ 2) (‖xStar - x₀‖ ^ 2) tildeD /
          (β ^ 2 * (ctildeAnytime / β * v₀)))
    (hx_ih : ∀ r ≤ K,
      IntegrableOn (fun ω ↦ ‖x r ω - xStar‖ ^ 2 / aSeq ctildeAnytime β (fun i ↦ v i ω) (r - 1))
        (A_full r) μ ∧
      ∫ ω in A_full r, ‖x r ω - xStar‖ ^ 2 / aSeq ctildeAnytime β (fun i ↦ v i ω) (r - 1) ∂μ ≤
        4 * D0SqAnytime η₁ (‖gradF x₀ + s₀‖ ^ 2) (‖xStar - x₀‖ ^ 2) tildeD /
          (β ^ 2 * (ctildeAnytime / β * v₀))) :
    (IntegrableOn (fun ω ↦ ‖y (K + 1) ω - xStar‖ ^ 2 / aSeq ctildeAnytime β (fun i ↦ v i ω) K)
        (A_full K) μ ∧
      ∫ ω in A_full K, ‖y (K + 1) ω - xStar‖ ^ 2 / aSeq ctildeAnytime β (fun i ↦ v i ω) K ∂μ ≤
        D0SqAnytime η₁ (‖gradF x₀ + s₀‖ ^ 2) (‖xStar - x₀‖ ^ 2) tildeD /
          (ctildeAnytime / β * v₀)) ∧
    (IntegrableOn (fun ω ↦ stepsizeAnytime β η₁ (fun j ↦ barL j ω) (K + 1) * β *
        ((((K : ℝ) + 2 - β) / 2) + 1) * (compositeObj f h (x K ω) - compositeObj f h xStar) /
        (aSeq ctildeAnytime β (fun i ↦ v i ω) (K + 1) * (1 + ((K + 1 : ℕ) : ℝ)⁻¹) *
          gammaProd (fun _ ↦ β) (fun j ↦ (j : ℝ)⁻¹) (K + 1))) (A_full K) μ ∧
      IntegrableOn (fun ω ↦ ‖y (K + 1) ω - xStar‖ ^ 2 /
        (2 * aSeq ctildeAnytime β (fun i ↦ v i ω) K *
          gammaProd (fun _ ↦ β) (fun j ↦ (j : ℝ)⁻¹) (K + 1))) (A_full K) μ ∧
      ∫ ω in A_full K, stepsizeAnytime β η₁ (fun j ↦ barL j ω) (K + 1) * β *
        ((((K : ℝ) + 2 - β) / 2) + 1) * (compositeObj f h (x K ω) - compositeObj f h xStar) /
        (aSeq ctildeAnytime β (fun i ↦ v i ω) (K + 1) * (1 + ((K + 1 : ℕ) : ℝ)⁻¹) *
          gammaProd (fun _ ↦ β) (fun j ↦ (j : ℝ)⁻¹) (K + 1)) ∂μ +
      ∫ ω in A_full K, ‖y (K + 1) ω - xStar‖ ^ 2 /
        (2 * aSeq ctildeAnytime β (fun i ↦ v i ω) K *
          gammaProd (fun _ ↦ β) (fun j ↦ (j : ℝ)⁻¹) (K + 1)) ∂μ ≤
        (1 / (2 * gammaProd (fun _ ↦ β) (fun j ↦ (j : ℝ)⁻¹) (K + 1))) *
          (D0SqAnytime η₁ (‖gradF x₀ + s₀‖ ^ 2) (‖xStar - x₀‖ ^ 2) tildeD /
            (ctildeAnytime / β * v₀))) := by
  let γ : ℕ → ℝ := fun j ↦ (j : ℝ)⁻¹
  let Γ := gammaProd (fun _ ↦ β) γ; let Ψ := compositeObj f h
  let η : ℕ → Ω → ℝ := fun k ω ↦ stepsizeAnytime β η₁ (fun j ↦ barL j ω) k
  let a : ℕ → Ω → ℝ := fun k ω ↦ aSeq ctildeAnytime β (fun i ↦ v i ω) k
  let a₀ : ℝ := ctildeAnytime / β * v₀
  let D0Sq : ℝ := D0SqAnytime η₁ (‖gradF x₀ + s₀‖ ^ 2) (‖xStar - x₀‖ ^ 2) tildeD
  let τ : ℕ → ℝ := fun j ↦ ((j : ℝ) + 2 - β) / 2
  let Δ : ℕ → Ω → ℝ := fun k ω ↦ gradNoiseSq (g k ω - gradF (x (k - 1) ω))
    (g (k - 1) ω - gradF (x (k - 2) ω)) (gBarCurr (k - 1) ω - gradF (x (k - 1) ω))
    (gBarPrev (k - 1) ω - gradF (x (k - 2) ω))
  have hβ1 : β < 1 := by linarith
  have hz_mem : ∀ k ∈ Icc 1 (N + 1), ∀ ω, z k ω ∈ X := fun k hk ω ↦
    hz_rec k hk ω ▸ anchoredProxStep_mem hX_ne hX_closed hX_conv hh_conv hh_lsc
      (stepsizeAnytime_pos hβ1 hη₁ k) (by positivity)
  have hz_opt : ∀ k ∈ Icc 1 (N + 1), ∀ ω, ∀ w ∈ X, h (z k ω) - h w ≤
      ⟪g k ω + (stepsizeAnytime β η₁ (fun j ↦ barL j ω) k)⁻¹ • (z k ω - y (k - 1) ω) +
        ((k : ℝ)⁻¹ / stepsizeAnytime β η₁ (fun j ↦ barL j ω) k) • (z k ω - y 0 ω), w - z k ω⟫ :=
    fun k hk ω w hw ↦ by
      rw [hy0 ω, hz_rec k hk ω]
      exact anchoredProxStep_optimality hX_ne hX_closed hX_conv hh_conv hh_lsc
        (stepsizeAnytime_pos hβ1 hη₁ k) (by positivity) hw
  obtain ⟨hctA, ha₀, hτ_pos, hA_step, hA_sub, ha0, ha_pos, ha_ge0, ha_mono, ha_meas⟩ :=
    anytime_stopped_setup (ℱ := ℱ) (v := v) (β := β) (v₀ := v₀) (N := N) (A_full := A_full)
      (A_step1 := A_step1) hβ0 hβ hv₀ hv0 hv_meas hA_fs hA_sf
  change ∀ k, 0 < τ k at hτ_pos; change ∀ ω, a 0 ω = a₀ at ha0; change 0 < a₀ at ha₀
  change ∀ k ω, a₀ ≤ a k ω at ha_ge0
  have hx_mem : ∀ k ≤ N, ∀ ω, x k ω ∈ X := fun k hk ω ↦ iterate_x_mem hX_conv
    (fun j _ ↦ hτ_pos j) (by rw [hx0]; exact hx0_mem)
    (fun j hj ↦ hz_mem j (Icc_subset_Icc_right (Nat.le_succ N) hj) ω)
    (fun j hj ↦ hx_rec j hj ω) k hk
  have hx_s1 := iterate_x_meas_s1 hx0 hx_rec hz_meas
  have hx_meas : ∀ k ≤ N, StronglyMeasurable[mΩ] (x k) := fun k hk ↦ by
    cases k with
    | zero => exact ((hx_s1 0 hk).1 rfl).mono (fFull_le ℱ 0)
    | succ r => exact ((hx_s1 (r + 1) hk).2 (Nat.succ_pos r)).mono (fStep1_le ℱ (r + 1))
  have hy_meas := iterate_y_meas hy0 hy1 hy_rec hz_meas
  have hη_meas := stronglyMeasurable_stepsizeAnytime (ℱ := ℱ) (β := β) (η₁ := η₁) hbarL_meas
  have ha_s1 := stronglyMeasurable_aSeq_from_one (ℱ := ℱ) (ctilde := ctildeAnytime) (β := β)
    hv0 hv_meas
  have hnoise_K := fun K (hK : K ∈ Icc 1 N) ↦ by
    have hK1 := (mem_Icc.mp hK).1; have hKN := (mem_Icc.mp hK).2
    have s1 := Icc_subset_Icc_right (a := 1) hKN
    have s1' := Icc_subset_Icc_right (a := 1) (by omega : K + 1 ≤ N + 1)
    have s1N := Icc_subset_Icc_right (a := 1) (by omega : K ≤ N + 1)
    exact anytime_noise_sum_bound_stopped_aux hK1 hβ0 hβ hη₁ hv₀ htildeD
      (fun k hk ↦ hA_full_meas k (by omega)) (fun k hk ↦ hA_step1_meas k (s1N hk))
      (fun k hk ↦ hA_fs k (s1N hk)) (fun k hk ↦ hA_sf k (s1N hk)) (fun k hk ↦ hσ_le k (by omega))
      (fun k hk ↦ hδ_le k (s1 hk)) hv0 (fun k hk ↦ hv_meas k (s1N hk))
      (fun k hk ↦ hσ_meas k (by omega)) (fun k hk ↦ hδ_meas k (s1 hk))
      (fun k hk ↦ hbarL_meas k (s1 hk)) (fun k hk ↦ hm_meas k (s1' hk))
      (fun k hk ↦ hn_meas k (s1 hk)) (fun k hk ↦ hm_pos k (s1' hk)) (fun k hk ↦ hn_pos k (s1 hk))
      (fun k hk ↦ hm_ge k (s1' hk)) (fun k hk ↦ hn_ge_var k (s1 hk))
      (fun k hk ↦ hg_sq_int k (s1' hk)) (fun k hk ↦ hgBarCurr_sq_int k (s1 hk))
      (fun k hk ↦ hgBarPrev_sq_int k (s1 hk)) (fun k hk ↦ hg_var k (s1' hk))
      (fun k hk ↦ hgBarCurr_var k (s1 hk)) (fun k hk ↦ hgBarPrev_var k (s1 hk))
  obtain ⟨hd1_1_int, hd1_1_le⟩ := (hnoise_K N (mem_Icc.mpr ⟨hN, le_rfl⟩)).1 1
    (mem_Icc.mpr ⟨le_rfl, by omega⟩)
  simp only [stepsizeAnytime_one, hx0, Nat.cast_one,
    show (1 : ℝ) + 2 = 3 by norm_num] at hd1_1_int hd1_1_le
  have h1N1 : 1 ∈ Icc 1 (N + 1) := mem_Icc.mpr ⟨le_rfl, by omega⟩
  obtain ⟨hz1_i0, hz1_le0, hU0_pw, hU0_int, hU0_le⟩ := initial_z1_U0_bound (fFull_le ℱ 0)
    (η2 := η 2) hβ0 hβ hη₁ ha₀ hf_conv (hgradF x₀ hx0_mem) hx0_mem hxStar hs₀
    (hA_full_meas 0 (Nat.zero_le _)) (hz_mem 1 h1N1) ((hz_meas 1 h1N1).mono (fStep1_le ℱ 1))
    (fun ω w hw ↦ by simpa [stepsizeAnytime_one, hy0, Nat.sub_self] using hz_opt 1 h1N1 ω w hw)
    (fun ω ↦ by simp only [η, stepsizeAnytime_two]; exact guardedMin_le_growth _ _ _)
    (by simpa [Nat.sub_self, hx0] using hg_int 1 h1N1)
    (by simpa [Nat.sub_self, hx0] using hg_unbiased 1 h1N1) hd1_1_int hd1_1_le
  have hz1 : IntegrableOn (fun ω ↦ ‖z 1 ω - xStar‖ ^ 2 / a 0 ω) (A_full 0) μ ∧
      ∫ ω in A_full 0, ‖z 1 ω - xStar‖ ^ 2 / a 0 ω ∂μ ≤ 4 * D0Sq / (β ^ 2 * a₀) := by
    simpa only [ha0] using And.intro hz1_i0 hz1_le0
  have hAK_Ω := fFull_le ℱ K _ (hA_full_meas K (by omega))
  have hA0_Ω := fFull_le ℱ 0 _ (hA_full_meas 0 (Nat.zero_le _))
  have hGK1 : 0 < Γ (K + 1) := gammaProd_pos (fun _ ↦ hβ1) (fun _ ↦ by positivity) (K + 1)
  obtain ⟨hd1_K, hΔ_int, hΔ_sum⟩ := hnoise_K K (mem_Icc.mpr ⟨hK1, hKN⟩)
  let Z : ℕ → Ω → ℝ := fun k ω ↦ ‖z (k - 1) ω - xStar‖ ^ 2 / a (k - 2) ω +
    ‖xStar - x (k - 2) ω‖ ^ 2 / a (k - 3) ω
  let Mterm : ℕ → Ω → ℝ := fun k ω ↦ β * η k ω *
    ⟪g k ω - gradF (x (k - 1) ω), xStar - z (k - 1) ω⟫ / (a (k - 1) ω * Γ k * (1 + γ k))
  let Nterm : ℕ → Ω → ℝ := fun k ω ↦ 16 * β * η k ω ^ 2 * Δ k ω /
    (a (k - 1) ω * zetaSeq β γ k * Γ k * (1 + γ k))
  let E1 : ℕ → Ω → ℝ := fun k ω ↦ (1 / (Γ k * (1 + γ k))) *
    (9 * (n (k - 1) ω : ℝ) * β ^ 2 * 4 * (Ltilde (k - 1) ω - Lpop (k - 1) ω) ^ 2 /
      (a (k - 1) ω * τ (k - 1) ^ 2)) * Z k ω
  let E2 : ℕ → Ω → ℝ := fun k ω ↦ (1 / (Γ k * (1 + γ k))) *
    (η k ω ^ 2 * a (k - 2) ω / (36 * 4 * (n (k - 1) ω : ℝ))) * Z k ω
  let Anc : ℕ → ℝ := fun k ↦ β * γ k * ‖x₀ - xStar‖ ^ 2 / (2 * a₀ * Γ k * (1 + γ k))
  obtain ⟨hM_step, hE1_step, hE2_step⟩ := anytime_stopped_step_terms (ℱ := ℱ) (gradF := gradF)
    (x₀ := x₀) (xStar := xStar) (s₀ := s₀) (x := x) (z := z) (g := g) (Ltilde := Ltilde)
    (Lpop := Lpop) (barL := barL) (v := v) (n := n) (β := β) (η₁ := η₁) (v₀ := v₀)
    (tildeD := tildeD) (N := N) (A_full := A_full) (A_step1 := A_step1) (vHat := vHat) (K := K)
    hβ0 hβ hη₁ hv₀ hx0 hx_rec hv0 hv_nn hz_meas hv_meas hbarL_meas hn_meas hn_pos hg_int
    hg_unbiased hL_sq_int hL_var hA_full_meas hA_step1_meas hA_fs hA_sf hv_le hn_ge_smooth hKN
    hz_ih hx_ih hd1_K
  let lhs1 : Ω → ℝ := fun ω ↦ η (K + 1) ω * β * (τ K + 1) * (Ψ (x K ω) - Ψ xStar) /
    (a (K + 1) ω * (1 + γ (K + 1)) * Γ (K + 1))
  let lhs2 : Ω → ℝ := fun ω ↦ ‖y (K + 1) ω - xStar‖ ^ 2 / (2 * a K ω * Γ (K + 1))
  let U0 : Ω → ℝ := fun ω ↦
    (‖xStar - x₀‖ ^ 2 / a₀ + η₁ ^ 2 * ‖gradF x₀ + s₀‖ ^ 2 / (4 * a₀)) +
    η₁ ^ 2 * ‖g 1 ω - gradF x₀‖ ^ 2 / (4 * a₀) +
    (η₁ / (4 * a₀)) * ⟪g 1 ω - gradF x₀, xStar - x₀⟫
  let S1 : Ω → ℝ := (A_full 0).indicator U0
  let S2 : Ω → ℝ := fun _ ↦ ∑ k ∈ Icc 2 (K + 1), Anc k
  let S3 : Ω → ℝ := fun ω ↦ ∑ k ∈ Icc 2 (K + 1), (A_full (k - 1)).indicator (Mterm k) ω
  let S4 : Ω → ℝ := fun ω ↦ ∑ k ∈ Icc 2 (K + 1), (A_full (k - 1)).indicator (Nterm k) ω
  let S5 : Ω → ℝ := fun ω ↦ ∑ k ∈ Icc 2 (K + 1), (A_full (k - 1)).indicator (E1 k) ω
  let S6 : Ω → ℝ := fun ω ↦ ∑ k ∈ Icc 2 (K + 1), (A_full (k - 1)).indicator (E2 k) ω
  let U : Ω → ℝ := fun ω ↦ S1 ω + S2 ω + S3 ω + S4 ω + S5 ω + S6 ω
  have hpw_traj : ∀ ω, (A_full K).indicator (fun ω' ↦ lhs1 ω' + lhs2 ω') ω ≤ U ω := fun ω ↦ by
    let A' : ℕ → Set Ω := fun k ↦ if k ≤ K then A_full k else ∅
    have hA'_dec : ∀ k, A' (k + 1) ⊆ A' k := fun k ↦ by
      dsimp only [A']
      split_ifs <;> first | exact hA_step k (by omega) | omega | exact empty_subset _
    let barL' : ℕ → ℝ := fun j ↦ max (barL j ω) 0
    have hbar_ag : ∀ k ≤ N + 1, stepsizeAnytime β η₁ barL' k = η k ω := fun k hk ↦ by
      induction k with
      | zero => rfl
      | succ r ih' => match r with
        | 0 => simp [η, stepsizeAnytime_one]
        | 1 =>
          change stepsizeAnytime β η₁ barL' 2 = stepsizeAnytime β η₁ (fun j ↦ barL j ω) 2
          simp only [stepsizeAnytime_two, barL', max_eq_left
            ((hbarL_eq 1 (mem_Icc.mpr ⟨le_rfl, hN⟩) ω).symm ▸
              empLocalSmooth_nonneg (ht_nn 1 (mem_Icc.mpr ⟨le_rfl, hN⟩) ω))]
        | p + 2 =>
          have hp : p + 2 ∈ Icc 1 N := mem_Icc.mpr ⟨by omega, by omega⟩
          simp only [η, stepsizeAnytime_succ_succ_succ, barL', max_eq_left
            ((hbarL_eq (p + 2) hp ω).symm ▸ empLocalSmooth_nonneg (ht_nn (p + 2) hp ω)),
            ih' (by omega)]
    have hadm :=
      stepsizeAnytime_admissible (barL := barL') hβ0 hβ hη₁ fun _ ↦ le_max_right _ _
    have sK := Icc_subset_Icc_right (a := 1) hKN
    have sK1 := Icc_subset_Icc_right (a := 1) (by omega : K + 1 ≤ N + 1)
    have sK2 := Icc_subset_Icc_right (a := 2) (by omega : K + 1 ≤ N + 1)
    have htr :=
      prop_main_trajectory_stopped (a := a) (γ := γ) hX_conv hf_conv hh_conv hgradF hA'_dec hK1
        hβ0 hβ1 (by norm_num : (0 : ℝ) < 4) (fun _ ↦ by dsimp only [γ]; positivity)
        (fun k _ ↦ hτ_pos k) ω (fun k _ ↦ stepsizeAnytime_pos hβ1 hη₁ k) (ha_pos 0 ω) (ha_mono ω)
      (fun k hk ↦ hn_pos k (sK hk) ω) (by rw [hx0]; exact hx0_mem) (by rw [hx0, hy0])
      (by rw [hy0, hy1]) (fun k hk ↦ hz_mem k (sK1 hk) ω) (fun k hk ↦ hx_rec k (sK hk) ω)
      (fun k hk ↦ hy_rec k (sK2 hk) ω) (fun k hk ↦ hz_opt k (sK1 hk) ω)
      (fun k hk ↦ ht_nn k (sK hk) ω) (fun k hk ↦ ht_zero k (sK hk) ω)
      (fun k hk ↦ hLtilde k (sK hk) ω) (fun k hk ↦ hLpop k (sK hk) ω)
      (fun k hk ↦ by
        have hk1 : k - 1 ∈ Icc 1 N := mem_Icc.mpr
          ⟨by have := (mem_Icc.mp hk).1; omega, by have := (mem_Icc.mp hk).2; omega⟩
        have h := hadm.1 k (mem_Icc.mp hk).1
        rwa [hbar_ag k (by have := (mem_Icc.mp hk).2; omega),
          show barL' (k - 1) = barL (k - 1) ω from max_eq_left
            ((hbarL_eq (k - 1) hk1 ω).symm ▸ empLocalSmooth_nonneg (ht_nn (k - 1) hk1 ω)),
          hbarL_eq (k - 1) hk1 ω] at h)
      (fun k hk ↦ by
        have h := hadm.2.1 k (mem_Icc.mp hk).1
        rwa [hbar_ag (k + 1) (by have := (mem_Icc.mp hk).2; omega),
          hbar_ag k (by have := (mem_Icc.mp hk).2; omega)] at h)
      (by have h := hadm.2.2.1 2 le_rfl; rw [hbar_ag 2 (by omega), hbar_ag 1 (by omega)] at h
          have := stepsizeAnytime_pos (barL := fun j ↦ barL j ω) hβ1 hη₁ 1
          nlinarith [show 2 * (1 - β) ^ 2 ≤ 2 * (1 - β) by nlinarith])
      (fun k hk ↦ by
        have h := hadm.2.2.1 k (by have := (mem_Icc.mp hk).1; omega)
        rwa [hbar_ag k (by have := (mem_Icc.mp hk).2; omega),
          hbar_ag (k - 1) (by have := (mem_Icc.mp hk).2; omega)] at h)
      (fun k hk ↦ by
        have h := hadm.2.2.2.1 k (mem_Icc.mp hk).1
        rwa [hbar_ag k (by have := (mem_Icc.mp hk).2; omega),
          hbar_ag (k - 1) (by have := (mem_Icc.mp hk).2; omega)] at h)
      hxStar (by rw [hx0]; exact hs₀)
    dsimp only at htr
    rw [show A' K = A_full K by dsimp only [A']; split_ifs <;> first | rfl | omega,
      show A' 0 = A_full 0 by dsimp only [A']; split_ifs <;> first | rfl | omega] at htr
    refine htr.trans (by
      dsimp only [U]
      rw [show S1 ω + S2 ω + S3 ω + S4 ω + S5 ω + S6 ω =
        S1 ω + (S2 ω + S3 ω + S4 ω + S5 ω + S6 ω) by ring]
      refine add_le_add ?_ ?_
      · by_cases hω : ω ∈ A_full 0
        · simp only [S1, indicator_of_mem hω, hx0, hy0, ha0, η, stepsizeAnytime_one]
          exact hU0_pw ω
        · simp [S1, indicator_of_notMem hω]
      · simp only [S2, S3, S4, S5, S6, ← sum_add_distrib]
        refine sum_le_sum fun k hk ↦ ?_
        rw [show A' (k - 1) = A_full (k - 1) by
          dsimp only [A']; split_ifs <;> first | rfl | (have := (mem_Icc.mp hk).2; omega)]
        have hGk : 0 < Γ k := gammaProd_pos (fun _ ↦ hβ1) (fun _ ↦ by positivity) k
        have h1γk : 0 < 1 + γ k := by dsimp only [γ]; positivity
        by_cases hω : ω ∈ A_full (k - 1)
        · simp only [indicator_of_mem hω, hy0]
          have hanc : β * γ k * ‖x₀ - xStar‖ ^ 2 / (2 * a (k - 1) ω * Γ k * (1 + γ k)) ≤
              β * γ k * ‖x₀ - xStar‖ ^ 2 / (2 * a₀ * Γ k * (1 + γ k)) :=
            div_le_div_of_nonneg_left (by dsimp only [γ]; positivity) (by positivity)
              (by have := ha_ge0 (k - 1) ω; nlinarith [mul_pos hGk h1γk])
          have hsplit : (1 / (Γ k * (1 + γ k))) *
              (9 * (n (k - 1) ω : ℝ) * β ^ 2 * 4 * (Ltilde (k - 1) ω - Lpop (k - 1) ω) ^ 2 /
                (a (k - 1) ω * τ (k - 1) ^ 2) +
                η k ω ^ 2 * a (k - 2) ω / (36 * 4 * (n (k - 1) ω : ℝ))) *
              (‖z (k - 1) ω - xStar‖ ^ 2 / a (k - 2) ω +
                ‖xStar - x (k - 2) ω‖ ^ 2 / a (k - 3) ω) = E1 k ω + E2 k ω := by
            dsimp only [E1, E2, Z]; ring
          dsimp only [Anc, Mterm, Nterm]; linarith
        · simp only [indicator_of_notMem hω, add_zero]; dsimp only [Anc, γ]; positivity)
  have hAk_Ω : ∀ k ∈ Icc 2 (K + 1), MeasurableSet[mΩ] (A_full (k - 1)) := fun k hk ↦
    fFull_le ℱ (k - 1) _ (hA_full_meas (k - 1) (by have := (mem_Icc.mp hk).2; omega))
  have hS1 : Integrable S1 μ := hU0_int.integrable_indicator hA0_Ω
  have hS2 : Integrable S2 μ := integrable_const _
  have hS3 : Integrable S3 μ := integrable_finsetSum _ fun k hk ↦
    (hM_step k hk).1.integrable_indicator (hAk_Ω k hk)
  have hS4 : Integrable S4 μ := integrable_finsetSum _ fun k hk ↦
    (hΔ_int k hk).integrable_indicator (hAk_Ω k hk)
  have hS5 : Integrable S5 μ := integrable_finsetSum _ fun k hk ↦
    (hE1_step k hk).1.integrable_indicator (hAk_Ω k hk)
  have hS6 : Integrable S6 μ := integrable_finsetSum _ fun k hk ↦
    (hE2_step k hk).1.integrable_indicator (hAk_Ω k hk)
  have h12 : Integrable (fun ω ↦ S1 ω + S2 ω) μ := hS1.add hS2
  have h123 : Integrable (fun ω ↦ S1 ω + S2 ω + S3 ω) μ := h12.add hS3
  have h1234 : Integrable (fun ω ↦ S1 ω + S2 ω + S3 ω + S4 ω) μ := h123.add hS4
  have h12345 : Integrable (fun ω ↦ S1 ω + S2 ω + S3 ω + S4 ω + S5 ω) μ := h1234.add hS5
  have hU_int : Integrable U μ := h12345.add hS6
  have hlhs1_nn : ∀ ω, 0 ≤ lhs1 ω := fun ω ↦ by
    have := stepsizeAnytime_pos (barL := fun j ↦ barL j ω) hβ1 hη₁ (K + 1)
    have := ha_pos (K + 1) ω; have := hτ_pos K
    have : 0 < 1 + γ (K + 1) := by dsimp [γ]; positivity
    exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hβ0.le)
      (by linarith)) (sub_nonneg.mpr (hxStar.2 (x K ω) (hx_mem K hKN ω)))) (by positivity)
  have hlhs2_nn : ∀ ω, 0 ≤ lhs2 ω :=
    fun ω ↦ div_nonneg (sq_nonneg _) (by have := ha_pos K ω; positivity)
  have hdom_lhs : ∀ {g' : Ω → ℝ}, StronglyMeasurable[mΩ] g' → (∀ ω, 0 ≤ g' ω) →
      (∀ ω ∈ A_full K, g' ω ≤ lhs1 ω + lhs2 ω) → IntegrableOn g' (A_full K) μ :=
    fun hsm hnn hle ↦ (integrable_indicator_iff hAK_Ω).mp <| hU_int.norm.mono'
      (hsm.indicator hAK_Ω).aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (indicator_nonneg (fun ω' _ ↦ hnn ω') ω)]
        by_cases hω : ω ∈ A_full K
        · rw [indicator_of_mem hω]
          have h := hpw_traj ω; rw [indicator_of_mem hω] at h
          exact (hle ω hω).trans (h.trans (le_abs_self _))
        · rw [indicator_of_notMem hω]; exact abs_nonneg _)
  have hlhs1_int : IntegrableOn lhs1 (A_full K) μ := hdom_lhs
    ((((((hη_meas (K + 1) (mem_Icc.mpr ⟨by omega, by omega⟩)).mono
      (fFull_le ℱ K)).mul_const
      β).mul_const (τ K + 1)).mul ((stronglyMeasurable_compositeObj_comp hX_closed hgradF
        hh_lsc (hx_meas K hKN) (hx_mem K hKN)).sub stronglyMeasurable_const)).div
      (((ha_meas (K + 1) (by omega)).mul_const (1 + γ (K + 1))).mul_const (Γ (K + 1))))
    hlhs1_nn fun ω _ ↦ le_add_of_nonneg_right (hlhs2_nn ω)
  have hlhs2_int : IntegrableOn lhs2 (A_full K) μ := hdom_lhs
    ((((hy_meas (K + 1) (by omega)).sub stronglyMeasurable_const).norm.pow 2).div
      (((ha_meas K (by omega)).const_mul 2).mul_const (Γ (K + 1))))
    hlhs2_nn fun ω _ ↦ le_add_of_nonneg_left (hlhs1_nn ω)
  have hAnc_sum : ∑ k ∈ Icc 2 (K + 1), Anc k =
      ‖xStar - x₀‖ ^ 2 / (2 * a₀) * ((Γ (K + 1))⁻¹ - 1) := by
    rw [← sum_gammaProd_telescoping (β := fun _ ↦ β) (γ := γ) (fun _ ↦ hβ1)
      (fun _ ↦ by dsimp only [γ]; positivity) K, mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    have hGk : 0 < Γ k := gammaProd_pos (fun _ ↦ hβ1) (fun _ ↦ by positivity) k
    have h1γk : 0 < 1 + γ k := by dsimp only [γ]; positivity
    rw [norm_sub_rev xStar x₀]; dsimp only [Anc, Γ] at hGk ⊢
    field_simp [ha₀.ne', hGk.ne', h1γk.ne']
  have hM_sum : ∫ ω, S3 ω ∂μ = 0 := by
    rw [integral_finsetSum _ fun k hk ↦ (hM_step k hk).1.integrable_indicator (hAk_Ω k hk)]
    exact sum_eq_zero fun k hk ↦ by
      rw [integral_indicator (hAk_Ω k hk)]; exact (hM_step k hk).2
  have hD0_nn : 0 ≤ D0Sq := by dsimp only [D0Sq]; rw [D0SqAnytime_def]; positivity
  have hE1_sum : ∫ ω, S5 ω ∂μ ≤
      (1152 * β / (2 ^ β * ctildeAnytime)) * (D0Sq / a₀) * ((3 / 2 : ℝ) ^ β / (1 - β)) := by
    rw [integral_finsetSum _ fun k hk ↦ (hE1_step k hk).1.integrable_indicator (hAk_Ω k hk)]
    calc _ = ∑ k ∈ Icc 2 (K + 1), ∫ ω in A_full (k - 1), E1 k ω ∂μ :=
          sum_congr rfl fun k hk ↦ integral_indicator (hAk_Ω k hk)
      _ ≤ _ * ∑ k ∈ Icc 2 (K + 1), ((k : ℝ) + 1) ^ β / (k : ℝ) ^ 2 := by
          rw [mul_sum]; exact sum_le_sum fun k hk ↦ (hE1_step k hk).2
      _ ≤ _ := mul_le_mul_of_nonneg_left (sum_Icc_succ_rpow_div_sq_le hβ0 hβ1 K)
          (by positivity)
  have hE2_sum : ∫ ω, S6 ω ∂μ ≤ (9 / 128 : ℝ) * (((K : ℝ) + 2) / 2) ^ β * (D0Sq / a₀) := by
    rw [integral_finsetSum _ fun k hk ↦ (hE2_step k hk).1.integrable_indicator (hAk_Ω k hk)]
    calc _ = ∑ k ∈ Icc 2 (K + 1), ∫ ω in A_full (k - 1), E2 k ω ∂μ :=
          sum_congr rfl fun k hk ↦ integral_indicator (hAk_Ω k hk)
      _ ≤ _ * ∑ k ∈ Icc 2 (K + 1), ((k : ℝ) + 1) ^ (β - 1) := by
          rw [mul_sum]; exact sum_le_sum fun k hk ↦ (hE2_step k hk).2
      _ ≤ _ * (((K + 2 : ℕ) : ℝ) ^ β / β) := mul_le_mul_of_nonneg_left
          (sum_Icc_succ_rpow_sub_one_le hβ0 hβ1.le K) (by positivity)
      _ = _ := by
          rw [div_rpow (by positivity) (by norm_num),
            show ((K + 2 : ℕ) : ℝ) = (K : ℝ) + 2 by push_cast; rfl]
          have h2 : (2 : ℝ) ^ β ≠ 0 := (rpow_pos_of_pos two_pos β).ne'
          dsimp only [D0Sq, a₀]; field_simp [hβ0.ne', h2, hctA.ne', hv₀.ne']
  have hmaster_K : ∫ ω in A_full K, lhs1 ω ∂μ + ∫ ω in A_full K, lhs2 ω ∂μ ≤
      (1 / (2 * Γ (K + 1))) * (D0Sq / a₀) := by
    rw [← integral_add hlhs1_int hlhs2_int, ← integral_indicator hAK_Ω]
    refine (integral_mono ((hlhs1_int.add hlhs2_int).integrable_indicator hAK_Ω)
      hU_int hpw_traj).trans ?_
    dsimp only [U]
    rw [integral_add h12345 hS6, integral_add h1234 hS5, integral_add h123 hS4,
      integral_add h12 hS3, integral_add hS1 hS2, integral_indicator hA0_Ω, integral_const,
      probReal_univ, one_smul, hM_sum, add_zero, hAnc_sum]
    exact anytime_budget_le_half hK1 hβ0 hβ ha₀ (sq_nonneg _) (sq_nonneg _) htildeD
      hU0_le hΔ_sum hE1_sum hE2_sum
  have hlhs1_int_nn := setIntegral_nonneg (μ := μ) hAK_Ω fun ω _ ↦ hlhs1_nn ω
  have hyK_eq : (fun ω ↦ ‖y (K + 1) ω - xStar‖ ^ 2 / a K ω) =
      fun ω ↦ (2 * Γ (K + 1)) * lhs2 ω := funext fun ω ↦ by
    dsimp only [lhs2]; field_simp [hGK1.ne']
  refine ⟨⟨hyK_eq ▸ hlhs2_int.const_mul (2 * Γ (K + 1)), ?_⟩,
    ⟨hlhs1_int, hlhs2_int, hmaster_K⟩⟩
  rw [hyK_eq, integral_const_mul]
  have hl2_le : ∫ ω in A_full K, lhs2 ω ∂μ ≤ (1 / (2 * Γ (K + 1))) * (D0Sq / a₀) := by
    linarith only [hmaster_K, hlhs1_int_nn]
  exact (mul_le_mul_of_nonneg_left hl2_le (by positivity)).trans_eq
    (by dsimp only [D0Sq, a₀]; field_simp [hGK1.ne', ha₀.ne'])

omit [CompleteSpace E] hX_ne hX_conv hX_closed hf_conv hh_conv hh_lsc hgradF hx0_mem hxStar hs₀
  hN hη₁ htildeD hy0 hy1 hz_rec ht_nn ht_zero hbarL_eq hLtilde hLpop hv_nn hσ_meas hδ_meas
  hbarL_meas hm_meas hn_meas hm_pos hn_pos hg_int hg_unbiased hg_sq_int hgBarCurr_sq_int
  hgBarPrev_sq_int hg_var hgBarCurr_var hgBarPrev_var hL_sq_int hL_var hA_step1_meas hv_le hσ_le
  hδ_le hm_ge hn_ge_var hn_ge_smooth in
private theorem anytime_stopped_iter_bounds {K : ℕ} (hK : K ≤ N)
    (hz1 : IntegrableOn (fun ω ↦ ‖z 1 ω - xStar‖ ^ 2 / aSeq ctildeAnytime β (fun i ↦ v i ω) 0)
        (A_full 0) μ ∧
      ∫ ω in A_full 0, ‖z 1 ω - xStar‖ ^ 2 / aSeq ctildeAnytime β (fun i ↦ v i ω) 0 ∂μ ≤
        4 * D0SqAnytime η₁ (‖gradF x₀ + s₀‖ ^ 2) (‖xStar - x₀‖ ^ 2) tildeD /
          (β ^ 2 * (ctildeAnytime / β * v₀)))
    (hy_ih : ∀ j ≤ K - 1,
      IntegrableOn (fun ω ↦ ‖y (j + 1) ω - xStar‖ ^ 2 / aSeq ctildeAnytime β (fun i ↦ v i ω) j)
        (A_full j) μ ∧
      ∫ ω in A_full j, ‖y (j + 1) ω - xStar‖ ^ 2 / aSeq ctildeAnytime β (fun i ↦ v i ω) j ∂μ ≤
        D0SqAnytime η₁ (‖gradF x₀ + s₀‖ ^ 2) (‖xStar - x₀‖ ^ 2) tildeD /
          (ctildeAnytime / β * v₀)) :
    (∀ j ∈ Icc 1 K,
      IntegrableOn (fun ω ↦ ‖z j ω - xStar‖ ^ 2 / aSeq ctildeAnytime β (fun i ↦ v i ω) (j - 1))
        (A_full (j - 1)) μ ∧
      ∫ ω in A_full (j - 1), ‖z j ω - xStar‖ ^ 2 / aSeq ctildeAnytime β (fun i ↦ v i ω) (j - 1) ∂μ ≤
        4 * D0SqAnytime η₁ (‖gradF x₀ + s₀‖ ^ 2) (‖xStar - x₀‖ ^ 2) tildeD /
          (β ^ 2 * (ctildeAnytime / β * v₀))) ∧
    (∀ r ≤ K,
      IntegrableOn (fun ω ↦ ‖x r ω - xStar‖ ^ 2 / aSeq ctildeAnytime β (fun i ↦ v i ω) (r - 1))
        (A_full r) μ ∧
      ∫ ω in A_full r, ‖x r ω - xStar‖ ^ 2 / aSeq ctildeAnytime β (fun i ↦ v i ω) (r - 1) ∂μ ≤
        4 * D0SqAnytime η₁ (‖gradF x₀ + s₀‖ ^ 2) (‖xStar - x₀‖ ^ 2) tildeD /
          (β ^ 2 * (ctildeAnytime / β * v₀))) := by
  let a : ℕ → Ω → ℝ := fun k ω ↦ aSeq ctildeAnytime β (fun i ↦ v i ω) k
  let a₀ : ℝ := ctildeAnytime / β * v₀
  let D0Sq : ℝ := D0SqAnytime η₁ (‖gradF x₀ + s₀‖ ^ 2) (‖xStar - x₀‖ ^ 2) tildeD
  let τ : ℕ → ℝ := fun j ↦ ((j : ℝ) + 2 - β) / 2
  obtain ⟨_, ha₀, hτ_pos, hA_step, hA_sub, ha0, ha_pos, _, ha_mono, ha_meas⟩ :=
    anytime_stopped_setup (ℱ := ℱ) (v := v) (β := β) (v₀ := v₀) (N := N) (A_full := A_full)
      (A_step1 := A_step1) hβ0 hβ hv₀ hv0 hv_meas hA_fs hA_sf
  change ∀ k, 0 < τ k at hτ_pos; change ∀ ω, a 0 ω = a₀ at ha0; change 0 < a₀ at ha₀
  have hx_s1 := iterate_x_meas_s1 hx0 hx_rec hz_meas
  have hx_meas : ∀ k ≤ N, StronglyMeasurable[mΩ] (x k) := fun k hk ↦ by
    cases k with
    | zero => exact ((hx_s1 0 hk).1 rfl).mono (fFull_le ℱ 0)
    | succ r => exact ((hx_s1 (r + 1) hk).2 (Nat.succ_pos r)).mono (fStep1_le ℱ (r + 1))
  have hz_out : ∀ j ∈ Icc 1 K,
      IntegrableOn (fun ω ↦ ‖z j ω - xStar‖ ^ 2 / a (j - 1) ω) (A_full (j - 1)) μ ∧
      ∫ ω in A_full (j - 1), ‖z j ω - xStar‖ ^ 2 / a (j - 1) ω ∂μ ≤ 4 * D0Sq / (β ^ 2 * a₀) := by
    intro j hj; rcases eq_or_lt_of_le (mem_Icc.mp hj).1 with rfl | hj2
    · exact hz1
    · have hjK := (mem_Icc.mp hj).2; have h1 := hy_ih (j - 1) (by omega)
      have h2 := hy_ih (j - 2) (by omega); have hsub := hA_sub (i := j - 2) (j := j - 1)
        (by omega) (by omega)
      rw [show j - 1 + 1 = j by omega] at h1; rw [show j - 2 + 1 = j - 1 by omega] at h2
      have h2_le : ∫ ω in A_full (j - 1), ‖y (j - 1) ω - xStar‖ ^ 2 / a (j - 2) ω ∂μ ≤
          D0Sq / a₀ := (setIntegral_mono_set h2.1 (Eventually.of_forall fun ω ↦
        div_nonneg (sq_nonneg _) (ha_pos _ ω).le) hsub.eventuallySubset).trans h2.2
      have hpw : ∀ ω, ‖z j ω - xStar‖ ^ 2 / a (j - 1) ω ≤
          (2 / β ^ 2) * (‖y j ω - xStar‖ ^ 2 / a (j - 1) ω) +
          (2 / β ^ 2) * (‖y (j - 1) ω - xStar‖ ^ 2 / a (j - 2) ω) := fun ω ↦ by
        have hns := norm_sub_sq_le_two_mul (y j ω - xStar) ((1 - β) • (y (j - 1) ω - xStar))
        rw [show y j ω - xStar - (1 - β) • (y (j - 1) ω - xStar) = β • (z j ω - xStar) by
          rw [hy_rec j (mem_Icc.mpr ⟨by omega, by omega⟩) ω]; module, norm_smul, norm_smul,
          Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs] at hns
        have hsq : ‖z j ω - xStar‖ ^ 2 ≤
            (2 / β ^ 2) * ‖y j ω - xStar‖ ^ 2 + (2 / β ^ 2) * ‖y (j - 1) ω - xStar‖ ^ 2 := by
          rw [← mul_add, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
          nlinarith [show (1 - β) ^ 2 ≤ 1 by nlinarith, sq_nonneg ‖y (j - 1) ω - xStar‖]
        have hm := div_le_div_of_nonneg_left (sq_nonneg ‖y (j - 1) ω - xStar‖) (ha_pos (j - 2) ω)
          (ha_mono ω (by omega : j - 2 ≤ j - 1))
        exact ((div_le_div_of_nonneg_right hsq (ha_pos (j - 1) ω).le).trans_eq (by ring :
          _ = (2 / β ^ 2) * (‖y j ω - xStar‖ ^ 2 / a (j - 1) ω) +
            (2 / β ^ 2) * (‖y (j - 1) ω - xStar‖ ^ 2 / a (j - 1) ω))).trans (by gcongr)
      have hrhs : IntegrableOn (fun ω ↦ (2 / β ^ 2) * (‖y j ω - xStar‖ ^ 2 / a (j - 1) ω) +
          (2 / β ^ 2) * (‖y (j - 1) ω - xStar‖ ^ 2 / a (j - 2) ω)) (A_full (j - 1)) μ :=
        (h1.1.const_mul _).add ((h2.1.mono_set hsub).const_mul _)
      have hz_i : IntegrableOn (fun ω ↦ ‖z j ω - xStar‖ ^ 2 / a (j - 1) ω) (A_full (j - 1)) μ :=
        hrhs.mono' (((((hz_meas j (mem_Icc.mpr ⟨by omega, by omega⟩)).mono
          (fStep1_le ℱ j)).sub stronglyMeasurable_const).norm.pow 2).div
          (ha_meas (j - 1) (by omega))).aestronglyMeasurable.restrict
          (Eventually.of_forall fun ω ↦ by
            rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (ha_pos _ ω).le)]; exact hpw ω)
      refine ⟨hz_i, (setIntegral_mono_on hz_i hrhs
        (fFull_le ℱ (j - 1) _ (hA_full_meas (j - 1) (by omega))) fun ω _ ↦ hpw ω).trans ?_⟩
      rw [integral_add (h1.1.const_mul _) ((h2.1.mono_set hsub).const_mul _),
        integral_const_mul, integral_const_mul]
      have : 0 ≤ 2 / β ^ 2 := by positivity
      have h1_le : ∫ ω in A_full (j - 1), ‖y j ω - xStar‖ ^ 2 / a (j - 1) ω ∂μ ≤ D0Sq / a₀ := h1.2
      nlinarith [show 4 * D0Sq / (β ^ 2 * a₀) =
        (2 / β ^ 2) * (D0Sq / a₀) + (2 / β ^ 2) * (D0Sq / a₀) by ring]
  refine ⟨hz_out, fun r hr ↦ ?_⟩
  induction r with
  | zero =>
    have heq : (fun ω ↦ ‖x 0 ω - xStar‖ ^ 2 / a 0 ω) = fun _ ↦ ‖x₀ - xStar‖ ^ 2 / a₀ :=
      funext fun ω ↦ by rw [hx0, ha0]
    refine ⟨heq ▸ integrableOn_const (hs := measure_ne_top μ _), ?_⟩
    rw [heq, setIntegral_const, smul_eq_mul, norm_sub_rev x₀ xStar]
    refine (mul_le_of_le_one_left (by positivity) (probReal_le_one _)).trans
      ((div_le_div_iff₀ ha₀ (by positivity)).mpr ?_)
    have hnum : ‖xStar - x₀‖ ^ 2 * β ^ 2 ≤ 4 * D0Sq := by
      dsimp only [D0Sq]; rw [D0SqAnytime_def]; have : β ^ 2 ≤ 1 / 64 := by nlinarith
      nlinarith [sq_nonneg (η₁ * ‖gradF x₀ + s₀‖), sq_nonneg tildeD, sq_nonneg ‖xStar - x₀‖]
    nlinarith [mul_le_mul_of_nonneg_right hnum ha₀.le]
  | succ m ih =>
    obtain ⟨hx_i0, hx_le0⟩ := ih (by omega)
    obtain ⟨hz_i0, hz_le0⟩ := hz_out (m + 1) (mem_Icc.mpr ⟨Nat.succ_pos m, hr⟩)
    rw [Nat.add_sub_cancel] at hz_i0 hz_le0 ⊢
    have h1τ : 0 < 1 + τ (m + 1) := by linarith [hτ_pos (m + 1)]
    set α : ℝ := τ (m + 1) / (1 + τ (m + 1))
    have hα0 : 0 ≤ α := div_nonneg (hτ_pos _).le h1τ.le
    have h1α : 1 - α = 1 / (1 + τ (m + 1)) := by dsimp only [α]; field_simp [h1τ.ne']; ring
    have h1α0 : 0 ≤ 1 - α := by rw [h1α]; positivity
    have hpw : ∀ ω, ‖x (m + 1) ω - xStar‖ ^ 2 / a m ω ≤
        α * (‖x m ω - xStar‖ ^ 2 / a (m - 1) ω) +
        (1 - α) * (‖z (m + 1) ω - xStar‖ ^ 2 / a m ω) := fun ω ↦ by
      have hvec : x (m + 1) ω - xStar =
          α • (x m ω - xStar) + (1 - α) • (z (m + 1) ω - xStar) := by
        rw [hx_rec (m + 1) (mem_Icc.mpr ⟨Nat.succ_pos m, by omega⟩) ω, Nat.add_sub_cancel, h1α]
        have hs : α + 1 / (1 + τ (m + 1)) = 1 := by dsimp only [α]; field_simp [h1τ.ne']; ring
        calc α • x m ω + (1 / (1 + τ (m + 1))) • z (m + 1) ω - xStar
            = α • x m ω + (1 / (1 + τ (m + 1))) • z (m + 1) ω -
                (α + 1 / (1 + τ (m + 1))) • xStar := by rw [hs, one_smul]
          _ = _ := by module
      have haff := norm_affine_comb_sq α (x m ω - xStar) (z (m + 1) ω - xStar)
      rw [← hvec] at haff
      have hsq : ‖x (m + 1) ω - xStar‖ ^ 2 ≤
          α * ‖x m ω - xStar‖ ^ 2 + (1 - α) * ‖z (m + 1) ω - xStar‖ ^ 2 := by
        nlinarith [mul_nonneg (mul_nonneg hα0 h1α0)
          (sq_nonneg ‖(x m ω - xStar) - (z (m + 1) ω - xStar)‖)]
      have hm := div_le_div_of_nonneg_left (sq_nonneg ‖x m ω - xStar‖) (ha_pos (m - 1) ω)
        (ha_mono ω (Nat.sub_le m 1))
      exact ((div_le_div_of_nonneg_right hsq (ha_pos m ω).le).trans_eq (by ring :
        _ = α * (‖x m ω - xStar‖ ^ 2 / a m ω) +
          (1 - α) * (‖z (m + 1) ω - xStar‖ ^ 2 / a m ω))).trans (by gcongr)
    have hrhs : IntegrableOn (fun ω ↦ α * (‖x m ω - xStar‖ ^ 2 / a (m - 1) ω) +
        (1 - α) * (‖z (m + 1) ω - xStar‖ ^ 2 / a m ω)) (A_full m) μ :=
      (hx_i0.const_mul α).add (hz_i0.const_mul (1 - α))
    have hx_im : IntegrableOn (fun ω ↦ ‖x (m + 1) ω - xStar‖ ^ 2 / a m ω) (A_full m) μ :=
      hrhs.mono' ((((hx_meas (m + 1) (by omega)).sub stronglyMeasurable_const).norm.pow 2).div
        (ha_meas m (by omega))).aestronglyMeasurable.restrict (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (ha_pos m ω).le)]; exact hpw ω)
    have hx_lem : ∫ ω in A_full m, ‖x (m + 1) ω - xStar‖ ^ 2 / a m ω ∂μ ≤
        4 * D0Sq / (β ^ 2 * a₀) := by
      refine (setIntegral_mono_on hx_im hrhs (fFull_le ℱ m _ (hA_full_meas m (by omega)))
        fun ω _ ↦ hpw ω).trans ?_
      rw [integral_add (hx_i0.const_mul _) (hz_i0.const_mul _),
        integral_const_mul, integral_const_mul]; nlinarith
    have hs := hA_step m (by omega)
    exact ⟨hx_im.mono_set hs, (setIntegral_mono_set hx_im (Eventually.of_forall fun ω ↦
      div_nonneg (sq_nonneg _) (ha_pos m ω).le) hs.eventuallySubset).trans hx_lem⟩

private theorem anytime_stopped_master_aux :
    (∀ K ∈ Icc 1 N,
      ∫ ω in A_full K, ‖y (K + 1) ω - xStar‖ ^ 2 / aSeq ctildeAnytime β (fun i ↦ v i ω) K ∂μ ≤
        D0SqAnytime η₁ (‖gradF x₀ + s₀‖ ^ 2) (‖xStar - x₀‖ ^ 2) tildeD /
          (ctildeAnytime / β * v₀)) ∧
    (∀ K ∈ Icc 1 N,
      ∫ ω in A_full K, ‖z K ω - xStar‖ ^ 2 / aSeq ctildeAnytime β (fun i ↦ v i ω) (K - 1) ∂μ ≤
        4 * D0SqAnytime η₁ (‖gradF x₀ + s₀‖ ^ 2) (‖xStar - x₀‖ ^ 2) tildeD /
          (β ^ 2 * (ctildeAnytime / β * v₀))) ∧
    (∀ K ∈ Icc 1 N,
      ∫ ω in A_full K, ‖x K ω - xStar‖ ^ 2 / aSeq ctildeAnytime β (fun i ↦ v i ω) (K - 1) ∂μ ≤
        4 * D0SqAnytime η₁ (‖gradF x₀ + s₀‖ ^ 2) (‖xStar - x₀‖ ^ 2) tildeD /
          (β ^ 2 * (ctildeAnytime / β * v₀))) ∧
    IntegrableOn (fun ω ↦ stepsizeAnytime β η₁ (fun j ↦ barL j ω) (N + 1) * β *
      (((N : ℝ) + 2 - β) / 2 + 1) * (compositeObj f h (x N ω) - compositeObj f h xStar) /
      (aSeq ctildeAnytime β (fun i ↦ v i ω) (N + 1) * (1 + ((N + 1 : ℕ) : ℝ)⁻¹) *
        gammaProd (fun _ ↦ β) (fun j ↦ (j : ℝ)⁻¹) (N + 1))) (A_full (N + 1)) μ ∧
    IntegrableOn (fun ω ↦ ‖y (N + 1) ω - xStar‖ ^ 2 /
      (2 * aSeq ctildeAnytime β (fun i ↦ v i ω) N *
        gammaProd (fun _ ↦ β) (fun j ↦ (j : ℝ)⁻¹) (N + 1))) (A_full (N + 1)) μ ∧
    (∫ ω in A_full (N + 1), stepsizeAnytime β η₁ (fun j ↦ barL j ω) (N + 1) * β *
      (((N : ℝ) + 2 - β) / 2 + 1) * (compositeObj f h (x N ω) - compositeObj f h xStar) /
      (aSeq ctildeAnytime β (fun i ↦ v i ω) (N + 1) * (1 + ((N + 1 : ℕ) : ℝ)⁻¹) *
        gammaProd (fun _ ↦ β) (fun j ↦ (j : ℝ)⁻¹) (N + 1)) ∂μ +
    ∫ ω in A_full (N + 1), ‖y (N + 1) ω - xStar‖ ^ 2 /
      (2 * aSeq ctildeAnytime β (fun i ↦ v i ω) N *
        gammaProd (fun _ ↦ β) (fun j ↦ (j : ℝ)⁻¹) (N + 1)) ∂μ ≤
      (1 / (2 * gammaProd (fun _ ↦ β) (fun j ↦ (j : ℝ)⁻¹) (N + 1))) *
        (D0SqAnytime η₁ (‖gradF x₀ + s₀‖ ^ 2) (‖xStar - x₀‖ ^ 2) tildeD /
          (ctildeAnytime / β * v₀))) := by
  let γ : ℕ → ℝ := fun j ↦ (j : ℝ)⁻¹; let Γ := gammaProd (fun _ ↦ β) γ
  let η : ℕ → Ω → ℝ := fun k ω ↦ stepsizeAnytime β η₁ (fun j ↦ barL j ω) k
  let a : ℕ → Ω → ℝ := fun k ω ↦ aSeq ctildeAnytime β (fun i ↦ v i ω) k
  let a₀ : ℝ := ctildeAnytime / β * v₀
  let D0Sq : ℝ := D0SqAnytime η₁ (‖gradF x₀ + s₀‖ ^ 2) (‖xStar - x₀‖ ^ 2) tildeD
  let Ψ := compositeObj f h
  let τ : ℕ → ℝ := fun j ↦ ((j : ℝ) + 2 - β) / 2
  have hβ1 : β < 1 := by linarith
  have hz_mem : ∀ k ∈ Icc 1 (N + 1), ∀ ω, z k ω ∈ X := fun k hk ω ↦
    hz_rec k hk ω ▸ anchoredProxStep_mem hX_ne hX_closed hX_conv hh_conv hh_lsc
      (stepsizeAnytime_pos hβ1 hη₁ k) (by positivity)
  have hz_opt : ∀ k ∈ Icc 1 (N + 1), ∀ ω, ∀ w ∈ X, h (z k ω) - h w ≤
      ⟪g k ω + (stepsizeAnytime β η₁ (fun j ↦ barL j ω) k)⁻¹ • (z k ω - y (k - 1) ω) +
        ((k : ℝ)⁻¹ / stepsizeAnytime β η₁ (fun j ↦ barL j ω) k) • (z k ω - y 0 ω), w - z k ω⟫ :=
    fun k hk ω w hw ↦ by
      rw [hy0 ω, hz_rec k hk ω]
      exact anchoredProxStep_optimality hX_ne hX_closed hX_conv hh_conv hh_lsc
        (stepsizeAnytime_pos hβ1 hη₁ k) (by positivity) hw
  obtain ⟨_, ha₀, hτ_pos, hA_step, hA_sub, ha0, ha_pos, _, _, _⟩ :=
    anytime_stopped_setup (ℱ := ℱ) (v := v) (β := β) (v₀ := v₀) (N := N) (A_full := A_full)
      (A_step1 := A_step1) hβ0 hβ hv₀ hv0 hv_meas hA_fs hA_sf
  change ∀ k, 0 < τ k at hτ_pos; change ∀ ω, a 0 ω = a₀ at ha0; change 0 < a₀ at ha₀
  have hx_mem : ∀ k ≤ N, ∀ ω, x k ω ∈ X := fun k hk ω ↦ iterate_x_mem hX_conv
    (fun j _ ↦ hτ_pos j) (by rw [hx0]; exact hx0_mem)
    (fun j hj ↦ hz_mem j (Icc_subset_Icc_right (Nat.le_succ N) hj) ω)
    (fun j hj ↦ hx_rec j hj ω) k hk
  have sN1 := Icc_subset_Icc_right (a := 1) (Nat.le_succ N)
  obtain ⟨hd1_1_int, hd1_1_le⟩ := (anytime_noise_sum_bound_stopped_aux hN hβ0 hβ hη₁ hv₀ htildeD
    (fun k hk ↦ hA_full_meas k (by omega)) (fun k hk ↦ hA_step1_meas k (sN1 hk))
    (fun k hk ↦ hA_fs k (sN1 hk)) (fun k hk ↦ hA_sf k (sN1 hk)) hσ_le hδ_le hv0
    (fun k hk ↦ hv_meas k (sN1 hk)) hσ_meas hδ_meas hbarL_meas hm_meas hn_meas hm_pos hn_pos
    hm_ge hn_ge_var hg_sq_int hgBarCurr_sq_int hgBarPrev_sq_int hg_var hgBarCurr_var
    hgBarPrev_var).1 1 (mem_Icc.mpr ⟨le_rfl, by omega⟩)
  simp only [stepsizeAnytime_one, hx0, Nat.cast_one,
    show (1 : ℝ) + 2 = 3 by norm_num] at hd1_1_int hd1_1_le
  have h1N1 : 1 ∈ Icc 1 (N + 1) := mem_Icc.mpr ⟨le_rfl, by omega⟩
  obtain ⟨hz1_i0, hz1_le0, _, _, _⟩ := initial_z1_U0_bound (fFull_le ℱ 0)
    (η2 := η 2) hβ0 hβ hη₁ ha₀ hf_conv (hgradF x₀ hx0_mem) hx0_mem hxStar hs₀
    (hA_full_meas 0 (Nat.zero_le _)) (hz_mem 1 h1N1) ((hz_meas 1 h1N1).mono (fStep1_le ℱ 1))
    (fun ω w hw ↦ by simpa [stepsizeAnytime_one, hy0, Nat.sub_self] using hz_opt 1 h1N1 ω w hw)
    (fun ω ↦ by simp only [η, stepsizeAnytime_two]; exact guardedMin_le_growth _ _ _)
    (by simpa [Nat.sub_self, hx0] using hg_int 1 h1N1)
    (by simpa [Nat.sub_self, hx0] using hg_unbiased 1 h1N1) hd1_1_int hd1_1_le
  have hz1 : IntegrableOn (fun ω ↦ ‖z 1 ω - xStar‖ ^ 2 / a 0 ω) (A_full 0) μ ∧
      ∫ ω in A_full 0, ‖z 1 ω - xStar‖ ^ 2 / a 0 ω ∂μ ≤ 4 * D0Sq / (β ^ 2 * a₀) := by
    simpa only [ha0] using And.intro hz1_i0 hz1_le0
  have hmaster_prefix : ∀ M ≤ N, ∀ K ≤ M,
      (IntegrableOn (fun ω ↦ ‖y (K + 1) ω - xStar‖ ^ 2 / a K ω) (A_full K) μ ∧
        ∫ ω in A_full K, ‖y (K + 1) ω - xStar‖ ^ 2 / a K ω ∂μ ≤ D0Sq / a₀) ∧
      (1 ≤ K →
        IntegrableOn (fun ω ↦ η (K + 1) ω * β * (τ K + 1) * (Ψ (x K ω) - Ψ xStar) /
          (a (K + 1) ω * (1 + γ (K + 1)) * Γ (K + 1))) (A_full K) μ ∧
        IntegrableOn (fun ω ↦ ‖y (K + 1) ω - xStar‖ ^ 2 / (2 * a K ω * Γ (K + 1))) (A_full K) μ ∧
        ∫ ω in A_full K, η (K + 1) ω * β * (τ K + 1) * (Ψ (x K ω) - Ψ xStar) /
          (a (K + 1) ω * (1 + γ (K + 1)) * Γ (K + 1)) ∂μ +
        ∫ ω in A_full K, ‖y (K + 1) ω - xStar‖ ^ 2 / (2 * a K ω * Γ (K + 1)) ∂μ ≤
          (1 / (2 * Γ (K + 1))) * (D0Sq / a₀)) := by
    intro M; induction M with
    | zero =>
      intro _ K hK0; obtain rfl := Nat.le_zero.mp hK0
      have heq : (fun ω ↦ ‖y 1 ω - xStar‖ ^ 2 / a 0 ω) = fun _ ↦ ‖x₀ - xStar‖ ^ 2 / a₀ :=
        funext fun ω ↦ by rw [hy1, ha0]
      refine ⟨⟨heq ▸ integrableOn_const (hs := measure_ne_top μ _), ?_⟩, by omega⟩
      rw [heq, setIntegral_const, smul_eq_mul, norm_sub_rev x₀ xStar]
      refine (mul_le_of_le_one_left (by positivity) (probReal_le_one _)).trans
        (div_le_div_of_nonneg_right (by
          dsimp only [D0Sq]; rw [D0SqAnytime_def]
          nlinarith [sq_nonneg (η₁ * ‖gradF x₀ + s₀‖), sq_nonneg tildeD, sq_nonneg ‖xStar - x₀‖])
          ha₀.le)
    | succ M' ih =>
      intro hMN K hKM
      rcases Nat.eq_or_lt_of_le hKM with rfl | hKlt
      · have hprev := ih (Nat.le_of_succ_le hMN)
        obtain ⟨hz_ih, hx_ih⟩ := anytime_stopped_iter_bounds (ℱ := ℱ) (gradF := gradF)
          (x₀ := x₀) (xStar := xStar) (s₀ := s₀) (x := x) (y := y) (z := z) (v := v)
          (β := β) (η₁ := η₁) (v₀ := v₀) (tildeD := tildeD) (N := N) (A_full := A_full)
          (A_step1 := A_step1) hβ0 hβ hv₀ hx0 hx_rec hy_rec hv0 hz_meas hv_meas hA_full_meas
          hA_fs hA_sf hMN hz1 fun j hj ↦ (hprev j (Nat.le_of_lt_succ (by omega : j < M' + 1))).1
        have hstep := anytime_stopped_step (ℱ := ℱ) (X := X) (f := f) (h := h) (gradF := gradF)
          (x₀ := x₀) (xStar := xStar) (s₀ := s₀) (x := x) (y := y) (z := z) (g := g)
          (gBarCurr := gBarCurr) (gBarPrev := gBarPrev) (tRem := tRem) (Ltilde := Ltilde)
          (Lpop := Lpop) (barL := barL) (v := v) (σ := σ) (δ := δ) (m := m) (n := n)
          (β := β) (η₁ := η₁) (v₀ := v₀) (tildeD := tildeD) (N := N) (A_full := A_full)
          (A_step1 := A_step1) (vHat := vHat) (σHat := σHat) (δHat := δHat) (K := M' + 1)
          hX_ne hX_conv hX_closed hf_conv hh_conv hh_lsc hgradF hx0_mem hxStar hs₀ hN hβ0 hβ hη₁
          hv₀ htildeD hx0 hy0 hy1 hz_rec hx_rec hy_rec ht_nn ht_zero hbarL_eq hLtilde hLpop hv0
          hv_nn hz_meas hv_meas hσ_meas hδ_meas hbarL_meas hm_meas hn_meas hm_pos hn_pos hg_int
          hg_unbiased hg_sq_int hgBarCurr_sq_int hgBarPrev_sq_int hg_var hgBarCurr_var
          hgBarPrev_var hL_sq_int hL_var hA_full_meas hA_step1_meas hA_fs hA_sf hv_le hσ_le hδ_le
          hm_ge hn_ge_var hn_ge_smooth (Nat.succ_pos M') hMN hz_ih hx_ih
        exact ⟨hstep.1, fun _ ↦ hstep.2⟩
      · exact ih (Nat.le_of_succ_le hMN) K (Nat.le_of_lt_succ hKlt)
  have hmaster_all := hmaster_prefix N le_rfl
  obtain ⟨hz_all, hx_all⟩ := anytime_stopped_iter_bounds (ℱ := ℱ) (gradF := gradF)
    (x₀ := x₀) (xStar := xStar) (s₀ := s₀) (x := x) (y := y) (z := z) (v := v)
    (β := β) (η₁ := η₁) (v₀ := v₀) (tildeD := tildeD) (N := N) (A_full := A_full)
    (A_step1 := A_step1) hβ0 hβ hv₀ hx0 hx_rec hy_rec hv0 hz_meas hv_meas hA_full_meas
    hA_fs hA_sf le_rfl hz1 fun j hj ↦ (hmaster_all j (hj.trans (Nat.sub_le N 1))).1
  obtain ⟨hl1_int, hl2_int, hmaster_N⟩ := (hmaster_all N le_rfl).2 hN
  have hsub_last := hA_step N le_rfl
  refine ⟨fun K hK ↦ (hmaster_all K (mem_Icc.mp hK).2).1.2, fun K hK ↦ ?_,
    fun K hK ↦ (hx_all K (mem_Icc.mp hK).2).2, hl1_int.mono_set hsub_last,
    hl2_int.mono_set hsub_last, ?_⟩
  · have hKN := (mem_Icc.mp hK).2
    exact (setIntegral_mono_set (hz_all K hK).1 (Eventually.of_forall fun ω ↦
      div_nonneg (sq_nonneg _) (ha_pos (K - 1) ω).le)
      (hA_sub (Nat.sub_le K 1) (hKN.trans (Nat.le_succ N))).eventuallySubset).trans
      (hz_all K hK).2
  · have hG : 0 < Γ (N + 1) := gammaProd_pos (fun _ ↦ hβ1) (fun _ ↦ by positivity) (N + 1)
    have h1 := setIntegral_mono_set hl1_int (Eventually.of_forall fun ω ↦
      div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
        (stepsizeAnytime_pos (barL := fun j ↦ barL j ω) hβ1 hη₁ (N + 1)).le hβ0.le)
        (add_nonneg (hτ_pos N).le zero_le_one))
        (sub_nonneg.mpr (hxStar.2 (x N ω) (hx_mem N le_rfl ω))))
        (mul_nonneg (mul_nonneg (ha_pos (N + 1) ω).le
          (add_nonneg zero_le_one (inv_nonneg.mpr (Nat.cast_nonneg _)))) hG.le))
      hsub_last.eventuallySubset
    have h2 := setIntegral_mono_set hl2_int (Eventually.of_forall fun ω ↦
      div_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg two_pos.le (ha_pos N ω).le) hG.le))
      hsub_last.eventuallySubset
    linarith only [hmaster_N, h1, h2]

/-- **Master stopped anytime induction** (unified engine for Theorems 2 and 3): proves the inductive
second-moment bounds for `y_{K+1}`, `z_K`, `x_K` across `K ∈ Icc 1 N` and the weighted
optimality-gap plus iterate-distance master inequality on `A_full (N + 1)`. -/
theorem anytime_stopped_master :
    let γ : ℕ → ℝ := fun j ↦ (j : ℝ)⁻¹; let Γ := gammaProd (fun _ ↦ β) γ
    let η : ℕ → Ω → ℝ := fun k ω ↦ stepsizeAnytime β η₁ (fun j ↦ barL j ω) k
    let a : ℕ → Ω → ℝ := fun k ω ↦ aSeq ctildeAnytime β (fun i ↦ v i ω) k
    let a₀ : ℝ := ctildeAnytime / β * v₀
    let D0Sq : ℝ := D0SqAnytime η₁ (‖gradF x₀ + s₀‖ ^ 2) (‖xStar - x₀‖ ^ 2) tildeD
    let Ψ := compositeObj f h
    (∀ K ∈ Icc 1 N, ∫ ω in A_full K, ‖y (K + 1) ω - xStar‖ ^ 2 / a K ω ∂μ ≤ D0Sq / a₀) ∧
    (∀ K ∈ Icc 1 N,
      ∫ ω in A_full K, ‖z K ω - xStar‖ ^ 2 / a (K - 1) ω ∂μ ≤ 4 * D0Sq / (β ^ 2 * a₀)) ∧
    (∀ K ∈ Icc 1 N,
      ∫ ω in A_full K, ‖x K ω - xStar‖ ^ 2 / a (K - 1) ω ∂μ ≤ 4 * D0Sq / (β ^ 2 * a₀)) ∧
    (∫ ω in A_full (N + 1), η (N + 1) ω * β * (((N : ℝ) + 2 - β) / 2 + 1) *
      (Ψ (x N ω) - Ψ xStar) / (a (N + 1) ω * (1 + γ (N + 1)) * Γ (N + 1)) ∂μ +
    ∫ ω in A_full (N + 1), ‖y (N + 1) ω - xStar‖ ^ 2 / (2 * a N ω * Γ (N + 1)) ∂μ ≤
      (1 / (2 * Γ (N + 1))) * (D0Sq / a₀)) := by
  obtain ⟨h1, h2, h3, _, _, h4⟩ := anytime_stopped_master_aux hX_ne hX_conv hX_closed hf_conv
    hh_conv hh_lsc hgradF hx0_mem hxStar hs₀ hN hβ0 hβ hη₁ hv₀ htildeD hx0 hy0 hy1 hz_rec hx_rec
    hy_rec ht_nn ht_zero hbarL_eq hLtilde hLpop hv0 hv_nn hz_meas hv_meas hσ_meas hδ_meas
    hbarL_meas hm_meas hn_meas hm_pos hn_pos hg_int hg_unbiased hg_sq_int hgBarCurr_sq_int
    hgBarPrev_sq_int hg_var hgBarCurr_var hgBarPrev_var hL_sq_int hL_var hA_full_meas hA_step1_meas
    hA_fs hA_sf hv_le hσ_le hδ_le hm_ge hn_ge_var hn_ge_smooth
  exact ⟨h1, h2, h3, h4⟩

/-! ### Repaired Theorems 3 and 2 -/

/-- **Repaired Theorem 3** (`\label{cor:remove variance}`): variance-adaptive in-expectation
convergence on the high-probability event `A_N := A_full (N + 1)`, giving both unnormalized
indicator-expectation bounds and conditional-expectation bounds with the exact factor
`(μ.real A_N)⁻¹` (see `README.md#formalization-notes`). -/
theorem theorem_variance_adaptive_expectation {ℒ vMaxBound : ℝ}
    (hL_bound : ∀ k ∈ Icc 1 N, ∀ ω, barL k ω ≤ ℒ)
    (hv_bound : ∀ k ∈ Icc 1 (N + 1), ∀ ω, v k ω ≤ vMaxBound) :
    let A_N := A_full (N + 1); let Ψ := compositeObj f h
    let D0Sq : ℝ := D0SqAnytime η₁ (‖gradF x₀ + s₀‖ ^ 2) (‖xStar - x₀‖ ^ 2) tildeD
    let ℒ₀Star : ℝ := max ((3 - β) / (32 * (1 - β) * η₁)) ℒ
    let ℒ₀ : ℝ := max (1 / (64 * (1 - β) * η₁)) ℒ
    let Rv : ℝ := max (vMaxBound / v₀) 1
    (∫ ω in A_N, (Ψ (x N ω) - Ψ xStar) ∂μ ≤
      96 * (((N : ℝ) + 2) / 2) ^ β * ℒ₀Star * D0Sq / (β * (N : ℝ) ^ 2) * Rv) ∧
    (∫ ω in A_N, (Ψ (x N ω) - Ψ xStar) ∂μ ≤
      576 * (((N : ℝ) + 2) / 2) ^ β * ℒ₀ * D0Sq / (β * (N : ℝ) ^ 2) * Rv) ∧
    (∫ ω in A_N, ‖y (N + 1) ω - xStar‖ ^ 2 ∂μ ≤ D0Sq * Rv) ∧
    (0 < μ.real A_N →
      ((μ.real A_N)⁻¹ * ∫ ω in A_N, (Ψ (x N ω) - Ψ xStar) ∂μ ≤ (μ.real A_N)⁻¹ *
        (96 * (((N : ℝ) + 2) / 2) ^ β * ℒ₀Star * D0Sq / (β * (N : ℝ) ^ 2) * Rv)) ∧
      ((μ.real A_N)⁻¹ * ∫ ω in A_N, (Ψ (x N ω) - Ψ xStar) ∂μ ≤ (μ.real A_N)⁻¹ *
        (576 * (((N : ℝ) + 2) / 2) ^ β * ℒ₀ * D0Sq / (β * (N : ℝ) ^ 2) * Rv)) ∧
      ((μ.real A_N)⁻¹ * ∫ ω in A_N, ‖y (N + 1) ω - xStar‖ ^ 2 ∂μ ≤
        (μ.real A_N)⁻¹ * (D0Sq * Rv))) := by
  intro A_N Ψ D0Sq ℒ₀Star ℒ₀ Rv
  obtain ⟨_, _, _, hl1_int, hl2_int, hmaster⟩ := anytime_stopped_master_aux hX_ne hX_conv hX_closed
    hf_conv hh_conv hh_lsc hgradF hx0_mem hxStar hs₀ hN hβ0 hβ hη₁ hv₀ htildeD hx0 hy0 hy1 hz_rec
    hx_rec hy_rec ht_nn ht_zero hbarL_eq hLtilde hLpop hv0 hv_nn hz_meas hv_meas hσ_meas
    hδ_meas hbarL_meas hm_meas hn_meas hm_pos hn_pos hg_int hg_unbiased hg_sq_int hgBarCurr_sq_int
    hgBarPrev_sq_int hg_var hgBarCurr_var hgBarPrev_var hL_sq_int hL_var hA_full_meas hA_step1_meas
    hA_fs hA_sf hv_le hσ_le hδ_le hm_ge hn_ge_var hn_ge_smooth
  have hβ1 : β < 1 := by linarith
  have hz_mem : ∀ k ∈ Icc 1 (N + 1), ∀ ω, z k ω ∈ X := fun k hk ω ↦
    hz_rec k hk ω ▸ anchoredProxStep_mem hX_ne hX_closed hX_conv hh_conv hh_lsc
      (stepsizeAnytime_pos hβ1 hη₁ k) (by positivity)
  have hctA : (0 : ℝ) < ctildeAnytime := by rw [ctildeAnytime_def]; norm_num
  let γ : ℕ → ℝ := fun j ↦ (j : ℝ)⁻¹; let Γ := gammaProd (fun _ ↦ β) γ
  let η : ℕ → Ω → ℝ := fun k ω ↦ stepsizeAnytime β η₁ (fun j ↦ barL j ω) k
  let a : ℕ → Ω → ℝ := fun k ω ↦ aSeq ctildeAnytime β (fun i ↦ v i ω) k
  set a₀ : ℝ := ctildeAnytime / β * v₀
  have ha₀ : 0 < a₀ := by positivity
  have hRv : 0 < Rv := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hGN1 : 0 < Γ (N + 1) := gammaProd_pos (fun _ ↦ hβ1) (fun _ ↦ by positivity) (N + 1)
  have hAN_Ω := fFull_le ℱ (N + 1) _ (hA_full_meas (N + 1) le_rfl)
  have ha_pos : ∀ k ω, 0 < a k ω :=
    fun k ω ↦ aSeq_pos hctA hβ0 (v := fun i ↦ v i ω) (by rw [hv0]; exact hv₀) k
  have ha_ub : ∀ k ≤ N + 1, ∀ ω, a k ω ≤ a₀ * Rv := fun k hk ω ↦ by
    have hvM : vMax (fun i ↦ v i ω) k ≤ v₀ * Rv := vMax_le fun i hi ↦ by
      cases i with
      | zero => rw [hv0]; exact le_mul_of_one_le_right hv₀.le (le_max_right _ _)
      | succ r =>
        exact (hv_bound (r + 1) (mem_Icc.mpr ⟨Nat.succ_pos r, by omega⟩) ω).trans
          ((mul_le_mul_of_nonneg_left (le_max_left _ _) hv₀.le).trans_eq'
            (by field_simp [hv₀.ne']))
    exact (mul_le_mul_of_nonneg_left hvM (by positivity : 0 ≤ ctildeAnytime / β)).trans_eq
      (by dsimp only [a₀]; ring)
  have hℒ₀S : 0 < ℒ₀Star := lt_of_lt_of_le (div_pos (by linarith) (by nlinarith)) (le_max_left _ _)
  have hx_mem : ∀ ω, x N ω ∈ X := fun ω ↦ iterate_x_mem hX_conv
    (fun j _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) j]) (by rw [hx0]; exact hx0_mem)
    (fun j hj ↦ hz_mem j (Icc_subset_Icc_right (Nat.le_succ N) hj) ω)
    (fun j hj ↦ hx_rec j hj ω) N le_rfl
  have hl1_nn : ∀ ω, 0 ≤ η (N + 1) ω * β * (((N : ℝ) + 2 - β) / 2 + 1) *
      (Ψ (x N ω) - Ψ xStar) / (a (N + 1) ω * (1 + γ (N + 1)) * Γ (N + 1)) := fun ω ↦ by
    have := stepsizeAnytime_pos (barL := fun j ↦ barL j ω) hβ1 hη₁ (N + 1)
    have := ha_pos (N + 1) ω; have : 0 < 1 + γ (N + 1) := by dsimp only [γ]; positivity
    exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hβ0.le)
      (by linarith [Nat.cast_nonneg (α := ℝ) N]))
      (sub_nonneg.mpr (hxStar.2 (x N ω) (hx_mem ω)))) (by positivity)
  have hl2_nn : ∀ ω, 0 ≤ ‖y (N + 1) ω - xStar‖ ^ 2 / (2 * a N ω * Γ (N + 1)) :=
    fun ω ↦ div_nonneg (sq_nonneg _) (by have := ha_pos N ω; positivity)
  have hD0_nn : 0 ≤ D0Sq := by dsimp only [D0Sq]; rw [D0SqAnytime_def]; positivity
  have hgap_sharp : ∫ ω in A_N, (Ψ (x N ω) - Ψ xStar) ∂μ ≤
      96 * (((N : ℝ) + 2) / 2) ^ β * ℒ₀Star * D0Sq / (β * (N : ℝ) ^ 2) * Rv := by
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    set cg : ℝ := β * (N : ℝ) ^ 2 / (192 * ℒ₀Star * a₀ * Rv)
    have hcg : 0 < cg := by positivity
    have hpw : ∀ ω, cg * (Ψ (x N ω) - Ψ xStar) ≤ η (N + 1) ω * β * (((N : ℝ) + 2 - β) / 2 + 1) *
        (Ψ (x N ω) - Ψ xStar) / (a (N + 1) ω * (1 + γ (N + 1)) * Γ (N + 1)) := fun ω ↦ by
      have hL_le : hatLAnytimeSharp β η₁ (fun j ↦ barL j ω) N ≤ ℒ₀Star :=
        hatLSeq_le (le_max_left _ _) fun j hj ↦ (hL_bound j hj ω).trans (le_max_right _ _)
      have hL_p : 0 < hatLAnytimeSharp β η₁ (fun j ↦ barL j ω) N :=
        lt_of_lt_of_le (div_pos (by linarith) (by nlinarith)) (base_le_hatLSeq _ _ N)
      have h1γ : 0 < 1 + γ (N + 1) := by dsimp only [γ]; positivity
      have hηp := stepsizeAnytime_pos (barL := fun j ↦ barL j ω) hβ1 hη₁ (N + 1)
      have ha_p := ha_pos (N + 1) ω
      set t1 : ℝ := (((N + 1 : ℕ) : ℝ) + 2 - β) / 2; set t2 : ℝ := ((N : ℝ) + 2 - β) / 2 + 1
      have ht1 : 0 < t1 := by dsimp only [t1]; push_cast; linarith
      have ht2 : 0 < t2 := by dsimp only [t2]; linarith
      have hη_lb : Γ (N + 1) * (1 + γ (N + 1)) * t1 / (48 * ℒ₀Star) ≤ η (N + 1) ω :=
        (div_le_div_of_nonneg_left (by positivity) (mul_pos (by norm_num) hL_p)
          (mul_le_mul_of_nonneg_left hL_le (by norm_num))).trans
          (stepsizeAnytime_lower_bound_sharp (barL := fun j ↦ barL j ω) hβ0 hβ hη₁ (by omega))
      have hstep1 : cg ≤ η (N + 1) ω * β * t2 / (a (N + 1) ω * (1 + γ (N + 1)) * Γ (N + 1)) :=
        calc cg = (Γ (N + 1) * (1 + γ (N + 1)) * t1 / (48 * ℒ₀Star)) * β * t2 /
                (a₀ * Rv * (1 + γ (N + 1)) * Γ (N + 1)) * ((N : ℝ) ^ 2 / 4 / (t1 * t2)) := by
              dsimp only [cg]
              field_simp [hGN1.ne', h1γ.ne', hℒ₀S.ne', ha₀.ne', hRv.ne', ht1.ne', ht2.ne']; ring
          _ ≤ _ * 1 := mul_le_mul_of_nonneg_left ((div_le_one (mul_pos ht1 ht2)).mpr
                (by dsimp only [t1, t2]; push_cast; nlinarith)) (by positivity)
          _ ≤ _ := by
              rw [mul_one]; exact div_le_div₀ (by positivity)
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hη_lb hβ0.le) ht2.le)
                (by positivity) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                  (ha_ub (N + 1) le_rfl ω) h1γ.le) hGN1.le)
      exact (mul_le_mul_of_nonneg_right hstep1
        (sub_nonneg.mpr (hxStar.2 (x N ω) (hx_mem ω)))).trans_eq (by ring)
    have hgap_int : IntegrableOn (fun ω ↦ cg * (Ψ (x N ω) - Ψ xStar)) A_N μ :=
      hl1_int.mono' (((stronglyMeasurable_compositeObj_comp hX_closed hgradF hh_lsc
        (((iterate_x_meas_s1 hx0 hx_rec hz_meas N le_rfl).2 hN).mono (fStep1_le ℱ N))
        hx_mem).sub stronglyMeasurable_const).const_mul cg).aestronglyMeasurable.restrict
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg hcg.le
            (sub_nonneg.mpr (hxStar.2 (x N ω) (hx_mem ω))))]; exact hpw ω)
    have hmul_le : cg * ∫ ω in A_N, (Ψ (x N ω) - Ψ xStar) ∂μ ≤
        (1 / (2 * Γ (N + 1))) * (D0Sq / a₀) := by
      have := setIntegral_nonneg (μ := μ) hAN_Ω fun ω _ ↦ hl2_nn ω
      rw [← integral_const_mul]
      exact (setIntegral_mono_on hgap_int hl1_int hAN_Ω fun ω _ ↦ hpw ω).trans (by linarith)
    have hinvΓ : 1 / Γ (N + 1) ≤ (((N : ℝ) + 2) / 2) ^ β := by
      have h := inv_gammaProd_inv_nat_le hβ0 hβ1 (k := N + 1) (by omega)
      rwa [show (((N + 1 : ℕ) : ℝ) + 1) = (N : ℝ) + 2 by push_cast; ring] at h
    calc ∫ ω in A_N, (Ψ (x N ω) - Ψ xStar) ∂μ
        ≤ (1 / (2 * Γ (N + 1))) * (D0Sq / a₀) / cg := (le_div_iff₀' hcg).mpr hmul_le
      _ = (96 * ℒ₀Star * D0Sq / (β * (N : ℝ) ^ 2) * Rv) * (1 / Γ (N + 1)) := by
          dsimp only [cg]
          field_simp [hGN1.ne', ha₀.ne', hβ0.ne', hN_pos.ne', hℒ₀S.ne', hRv.ne']; ring
      _ ≤ _ * (((N : ℝ) + 2) / 2) ^ β :=
          mul_le_mul_of_nonneg_left hinvΓ (by positivity)
      _ = _ := by ring
  have hgap_paper : ∫ ω in A_N, (Ψ (x N ω) - Ψ xStar) ∂μ ≤
      576 * (((N : ℝ) + 2) / 2) ^ β * ℒ₀ * D0Sq / (β * (N : ℝ) ^ 2) * Rv := by
    have ⟨ω₀⟩ : Nonempty Ω := by_contra fun h ↦ by
      rw [not_nonempty_iff] at h
      simpa [eq_empty_of_isEmpty (univ : Set Ω)] using measure_univ (μ := μ)
    have h1 : 1 ∈ Icc 1 N := mem_Icc.mpr ⟨le_rfl, hN⟩
    have hℒ_nn : 0 ≤ ℒ :=
      ((hbarL_eq 1 h1 ω₀).symm ▸ empLocalSmooth_nonneg (ht_nn 1 h1 ω₀)).trans (hL_bound 1 h1 ω₀)
    have hcmp : ℒ₀Star ≤ 6 * ℒ₀ := max_le
      (((by rw [mul_one_div, div_le_div_iff₀ (by nlinarith) (by nlinarith)]
            nlinarith [mul_pos (show 0 < 1 - β by linarith) hη₁] :
        (3 - β) / (32 * (1 - β) * η₁) ≤ 6 * (1 / (64 * (1 - β) * η₁)))).trans
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)))
      ((le_mul_of_one_le_left hℒ_nn (by norm_num)).trans
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)))
    exact hgap_sharp.trans ((show 96 * (((N : ℝ) + 2) / 2) ^ β * ℒ₀Star * D0Sq /
      (β * (N : ℝ) ^ 2) * Rv ≤ 96 * (((N : ℝ) + 2) / 2) ^ β * (6 * ℒ₀) * D0Sq /
        (β * (N : ℝ) ^ 2) * Rv by gcongr).trans_eq (by ring))
  have hdist : ∫ ω in A_N, ‖y (N + 1) ω - xStar‖ ^ 2 ∂μ ≤ D0Sq * Rv := by
    have hpw : ∀ ω, ‖y (N + 1) ω - xStar‖ ^ 2 / (2 * a₀ * Rv * Γ (N + 1)) ≤
        ‖y (N + 1) ω - xStar‖ ^ 2 / (2 * a N ω * Γ (N + 1)) := fun ω ↦
      div_le_div_of_nonneg_left (sq_nonneg _) (by have := ha_pos N ω; positivity)
        (by nlinarith [ha_ub N (Nat.le_succ N) ω])
    have hy_div_int : IntegrableOn (fun ω ↦ ‖y (N + 1) ω - xStar‖ ^ 2 /
        (2 * a₀ * Rv * Γ (N + 1))) A_N μ :=
      hl2_int.mono' ((((iterate_y_meas hy0 hy1 hy_rec hz_meas (N + 1) le_rfl).sub
        stronglyMeasurable_const).norm.pow 2).div
          stronglyMeasurable_const).aestronglyMeasurable.restrict
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (by positivity))]; exact hpw ω)
    have h2le : ∫ ω in A_N, ‖y (N + 1) ω - xStar‖ ^ 2 / (2 * a N ω * Γ (N + 1)) ∂μ ≤
        (1 / (2 * Γ (N + 1))) * (D0Sq / a₀) := by
      have := setIntegral_nonneg (μ := μ) hAN_Ω fun ω _ ↦ hl1_nn ω; linarith
    have hle := (setIntegral_mono_on hy_div_int hl2_int hAN_Ω fun ω _ ↦ hpw ω).trans h2le
    rw [integral_div] at hle
    exact ((div_le_iff₀ (by positivity)).mp hle).trans_eq (by field_simp [hGN1.ne', ha₀.ne'])
  exact ⟨hgap_sharp, hgap_paper, hdist, fun hpos ↦
    ⟨mul_le_mul_of_nonneg_left hgap_sharp (inv_nonneg.mpr hpos.le),
     mul_le_mul_of_nonneg_left hgap_paper (inv_nonneg.mpr hpos.le),
     mul_le_mul_of_nonneg_left hdist (inv_nonneg.mpr hpos.le)⟩⟩

end AnytimeStopped

/-- **Repaired Theorem 2** (`\label{cor:main}`): anytime (`γ_k = 1 / k`) in-expectation convergence
of stochastic AC-FGM, obtained by specializing `theorem_variance_adaptive_expectation` to
`A_full k = A_step1 k = Set.univ` with exact local variances `vHat = v`, `σHat = σ`, `δHat = δ`. -/
theorem theorem_anytime_expectation {ℒ vMaxBound : ℝ}
    (hm_ge : ∀ k ∈ Icc 1 (N + 1), ∀ ω,
      ((k : ℝ) + 2) * stepsizeAnytime β η₁ (fun j ↦ barL j ω) k ^ 2 *
        cAnytime * σ (k - 1) ω ^ 2 / (β ^ 2 * tildeD ^ 2) ≤ (m k ω : ℝ))
    (hn_ge_var : ∀ k ∈ Icc 1 N, ∀ ω,
      ((k : ℝ) + 2) * stepsizeAnytime β η₁ (fun j ↦ barL j ω) k ^ 2 *
        cAnytime * (σ (k - 1) ω ^ 2 + δ k ω ^ 2) / (β ^ 2 * tildeD ^ 2) ≤ (n k ω : ℝ))
    (hn_ge_smooth : ∀ k ∈ Icc 1 N, ∀ ω,
      ctildeAnytime * ((k : ℝ) + 2) * stepsizeAnytime β η₁ (fun j ↦ barL j ω) k ^ 2 *
        vMax (fun i ↦ v i ω) (k - 1) / β ^ 4 ≤ (n k ω : ℝ))
    (hL_bound : ∀ k ∈ Icc 1 N, ∀ ω, barL k ω ≤ ℒ)
    (hv_bound : ∀ k ∈ Icc 1 (N + 1), ∀ ω, v k ω ≤ vMaxBound) :
    let Ψ := compositeObj f h
    let D0Sq : ℝ := D0SqAnytime η₁ (‖gradF x₀ + s₀‖ ^ 2) (‖xStar - x₀‖ ^ 2) tildeD
    let ℒ₀Star : ℝ := max ((3 - β) / (32 * (1 - β) * η₁)) ℒ
    let ℒ₀ : ℝ := max (1 / (64 * (1 - β) * η₁)) ℒ
    let Rv : ℝ := max (vMaxBound / v₀) 1
    (∫ ω, (Ψ (x N ω) - Ψ xStar) ∂μ ≤
      96 * (((N : ℝ) + 2) / 2) ^ β * ℒ₀Star * D0Sq / (β * (N : ℝ) ^ 2) * Rv) ∧
    (∫ ω, (Ψ (x N ω) - Ψ xStar) ∂μ ≤
      576 * (((N : ℝ) + 2) / 2) ^ β * ℒ₀ * D0Sq / (β * (N : ℝ) ^ 2) * Rv) ∧
    (∫ ω, ‖y (N + 1) ω - xStar‖ ^ 2 ∂μ ≤ D0Sq * Rv) := by
  obtain ⟨h1, h2, h3, _⟩ := theorem_variance_adaptive_expectation
    (A_full := fun _ ↦ univ) (A_step1 := fun _ ↦ univ) (vHat := v) (σHat := σ) (δHat := δ)
    hX_ne hX_conv hX_closed hf_conv hh_conv hh_lsc hgradF hx0_mem hxStar hs₀ hN hβ0 hβ hη₁ hv₀
    htildeD hx0 hy0 hy1 hz_rec hx_rec hy_rec ht_nn ht_zero hbarL_eq hLtilde hLpop hv0 hv_nn
    hz_meas hv_meas hσ_meas hδ_meas hbarL_meas hm_meas hn_meas hm_pos hn_pos hg_int hg_unbiased
    hg_sq_int hgBarCurr_sq_int hgBarPrev_sq_int hg_var hgBarCurr_var hgBarPrev_var hL_sq_int hL_var
    (fun _ _ ↦ .univ) (fun _ _ ↦ .univ) (fun _ _ ↦ Subset.rfl) (fun _ _ ↦ Subset.rfl)
    (fun _ _ _ _ ↦ le_rfl) (fun _ _ _ _ ↦ le_rfl) (fun _ _ _ _ ↦ le_rfl) hm_ge hn_ge_var
    hn_ge_smooth hL_bound hv_bound
  rw [setIntegral_univ] at h1 h2 h3; exact ⟨h1, h2, h3⟩

end AnytimeBase

end Papers.arxiv_2604_06525
