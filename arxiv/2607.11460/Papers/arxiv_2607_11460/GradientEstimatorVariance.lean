module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hubert Villuendas, Mathieu Besançon, Jérôme
   Malick, "First-Order Methods for Wasserstein Distributionally Robust Constrained
   Optimization", arXiv:2607.11460 (v2), https://arxiv.org/abs/2607.11460. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_11460.Defs
public import Papers.arxiv_2607_11460.SupportingLemmas
public import Papers.arxiv_2607_11460.GradientEstimatorProduct
public import Papers.arxiv_2607_11460.GradientEstimatorUnbiasedness

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Real
import all Papers.arxiv_2607_11460.Defs

/-!
# Monte Carlo Gradient Estimator: Variance Bounds and Repairs

Non-asymptotic `x`-variance bound, `C_c = maxCostOnXi Xi c` counterexample and universal `≲`
refutation, and bounded and unbounded `λ`-variance repairs (Lemma 2, `wdro.tex:734-922`) for the
smoothed WDRO mini-batch Monte Carlo gradient estimator from Villuendas, Besançon, and Malick
(`arXiv:2607.11460v2`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_11460.mcVarFactor`, `mcVarFactor_def`,
  `mcAmbientCostMeanSqBound`, `mcAmbientCostMeanSqBound_def`.
* `Papers.arxiv_2607_11460.variance_mcMiniBatchGradX_le`: non-asymptotic `x`-variance bound.
* `Papers.arxiv_2607_11460.mcMiniBatchGradLam_cc_bound_counterexample`: counterexample showing
  `mcVarFactor` with `C_c = maxCostOnXi Xi c` vanishes while true variance equals `1`.
* `Papers.arxiv_2607_11460.mcMiniBatchGradLam_cc_bound_universal_refuted`: refutation of any
  parameter-independent `≲` bound (`wdro.tex:759`) with `C_c = maxCostOnXi Xi c` under all
  Theorem 1 / Lemma 2 assumptions (`2 ≤ N`, `[FiniteDimensional ℝ E]`, `Convex ℝ X`,
  `Lc * σ ^ 2 * d < ϱ`, `lam ≤ lambdaMaxExplicit M ϱ Lc σ d`, `0 < M`, `0 < C`,
  `0 < maxCostOnXi Xi c`).
* `Papers.arxiv_2607_11460.variance_mcMiniBatchGradLam_le_of_cost_le`,
  `variance_mcMiniBatchGrad_le_of_cost_le`,
  `variance_mcMiniBatchGrad_le_of_cost_le_nonvacuous`: bounded-ambient-cost repairs (`μ = 0`) and
  joint non-vacuity witness.
* `Papers.arxiv_2607_11460.variance_mcMiniBatchGradLam_le_of_ambient`,
  `variance_mcMiniBatchGrad_le_of_ambient`: unbounded quadratic-ambient-cost repairs.

## Source correspondence

* `wdro.tex:734-922` (`lemma: variance of the gradient estimator`, `≲` constant at
  `wdro.tex:759`, `C_c` at `wdro.tex:719, 921`): `mcVarFactor`, `variance_mcMiniBatchGradX_le`,
  `mcMiniBatchGradLam_cc_bound_counterexample`, `mcMiniBatchGradLam_cc_bound_universal_refuted`,
  `variance_mcMiniBatchGradLam_le_of_cost_le`, `variance_mcMiniBatchGrad_le_of_cost_le`,
  `variance_mcMiniBatchGrad_le_of_cost_le_nonvacuous`,
  `variance_mcMiniBatchGradLam_le_of_ambient`, `variance_mcMiniBatchGrad_le_of_ambient`.

## Formalization notes

* Compact-`Xi` Assumptions 1–3 alone do not bound ambient gradient variance
  (`compact_assumptions_x_variance_unbounded_refuted` in `AmbientCounterexamples.lean`), so
  `variance_mcMiniBatchGradX_le` and the `λ`-variance repairs use ambient `ℝ^d` regularity
  (`HasAmbientGaussianBounds`) or explicit ambient bounds on `c`.
* Local discrepancy in Lemma 2 (`wdro.tex:734-922`, `≲` parameter-independent constant at
  `wdro.tex:759`, `C_c` at `wdro.tex:719, 921`): using `C_c = maxCostOnXi Xi c` yields a zero
  bound on `Xi = {0}` while the ambient Gaussian estimator has strictly positive variance
  (`mcMiniBatchGradLam_cc_bound_counterexample`), and cannot hold for any parameter-independent
  constant `K` even under all Theorem 1 / Lemma 2 assumptions with `2 ≤ N`,
  `[FiniteDimensional ℝ E]`, `Convex ℝ X`, `Lc * σ ^ 2 * d < ϱ`,
  `lam ≤ lambdaMaxExplicit M ϱ Lc σ d`, `0 < M`, `0 < C`, and `0 < maxCostOnXi Xi c`
  (`mcMiniBatchGradLam_cc_bound_universal_refuted`). Repaired under nonnegative bounded ambient
  cost `0 ≤ c(ξHat_k, ζ) ≤ Cc_amb` with `μ = 0` (`variance_mcMiniBatchGradLam_le_of_cost_le`,
  `variance_mcMiniBatchGrad_le_of_cost_le`, jointly inhabited alongside
  `HasQuadraticCostBounds Xi c (1 / 4) 1` on `Xi` in
  `variance_mcMiniBatchGrad_le_of_cost_le_nonvacuous`) and under unbounded quadratic ambient
  cost (`variance_mcMiniBatchGradLam_le_of_ambient`, `variance_mcMiniBatchGrad_le_of_ambient`).
  The finite-population factor in `mcVarFactor` and the ambient `λ`-variance bounds is guarded by
  `if N ≤ 1 then 0 else (N - b : ℝ) / ((b : ℝ) * ((N : ℝ) - 1))`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2607_11460

/-! ### 1. Lemma 2: Variance bounds, counterexample, and λ-component repairs -/

section LemmaTwo

/-- Variance factor from `wdro.tex:741-746, 752-757`. -/
def mcVarFactor (M C : ℝ) (N b S d : ℕ) (lam μ Lc σ ε : ℝ) : ℝ :=
  (4 * C ^ 2 / ((b : ℝ) * S)) * Real.exp (4 * M / ε) *
      (1 + 4 * lam * μ * σ ^ 2 / ε) ^ (-(d : ℝ) / 2) * (1 + 2 * lam * Lc * σ ^ 2 / ε) ^ d +
    (if N ≤ 1 then 0 else (N - b : ℝ) / ((b : ℝ) * ((N : ℝ) - 1))) * C ^ 2

/-- Definitional unfolding of `mcVarFactor`. -/
theorem mcVarFactor_def (M C : ℝ) (N b S d : ℕ) (lam μ Lc σ ε : ℝ) :
    mcVarFactor M C N b S d lam μ Lc σ ε = (4 * C ^ 2 / ((b : ℝ) * S)) * Real.exp (4 * M / ε) *
      (1 + 4 * lam * μ * σ ^ 2 / ε) ^ (-(d : ℝ) / 2) * (1 + 2 * lam * Lc * σ ^ 2 / ε) ^ d +
      (if N ≤ 1 then 0 else (N - b : ℝ) / ((b : ℝ) * ((N : ℝ) - 1))) * C ^ 2 := by rfl

/-- Mean-square bound for local cost expectations under `HasAmbientGaussianBounds`. -/
def mcAmbientCostMeanSqBound (M Lc σ ε lam : ℝ) (d : ℕ) : ℝ :=
  let R := Real.exp (2 * M / ε) * (1 + 2 * lam * Lc * σ ^ 2 / ε) ^ ((d : ℝ) / 2)
  2 * mcAmbientCostL2Bound M Lc σ ε lam d + 2 * (R * (Lc * σ ^ 2 * d)) ^ 2

/-- Definitional unfolding of `mcAmbientCostMeanSqBound`. -/
theorem mcAmbientCostMeanSqBound_def (M Lc σ ε lam : ℝ) (d : ℕ) :
    mcAmbientCostMeanSqBound M Lc σ ε lam d =
      let R := Real.exp (2 * M / ε) * (1 + 2 * lam * Lc * σ ^ 2 / ε) ^ ((d : ℝ) / 2)
      2 * mcAmbientCostL2Bound M Lc σ ε lam d + 2 * (R * (Lc * σ ^ 2 * d)) ^ 2 := by rfl

private lemma miniBatchAvg_var_le {d N b S : ℕ} (hb : 1 ≤ b) (hbN : b ≤ N) {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (ξHat : Fin N → EuclideanSpace ℝ (Fin d)) (σ : ℝ)
    (Y : Fin N → (Fin S → EuclideanSpace ℝ (Fin d)) → F)
    (hY : ∀ k, MemLp (Y k) 2 (mcLocalSampleMeasure S (ξHat k) σ)) {V_loc B : ℝ}
    (hV : ∀ k, ∫ ζk, ‖Y k ζk - ∫ ζ', Y k ζ' ∂mcLocalSampleMeasure S (ξHat k) σ‖ ^ 2
      ∂mcLocalSampleMeasure S (ξHat k) σ ≤ V_loc)
    (hm : ∀ k, ‖∫ ζk, Y k ζk ∂mcLocalSampleMeasure S (ξHat k) σ‖ ≤ B) :
    let G : Finset (Fin N) × (Fin N → Fin S → EuclideanSpace ℝ (Fin d)) → F :=
      fun ω ↦ (ω.1.card : ℝ)⁻¹ • ∑ k ∈ ω.1, Y k (ω.2 k)
    MemLp G 2 (mcBatchMeasure b S ξHat σ) ∧
      ∫ ω, ‖G ω - ∫ ω', G ω' ∂mcBatchMeasure b S ξHat σ‖ ^ 2 ∂mcBatchMeasure b S ξHat σ ≤
        V_loc / (b : ℝ) +
          (if N ≤ 1 then 0 else (N - b : ℝ) / ((b : ℝ) * ((N : ℝ) - 1))) * B ^ 2 := by
  intro G; have := isProbabilityMeasure_miniBatchMeasure hbN
  have := isProbabilityMeasure_mcBatchMeasure (S := S) hbN ξHat σ
  let P_all := mcAllSamplesMeasure S ξHat σ
  have hev : ∀ k, MeasurePreserving (Function.eval k) P_all (mcLocalSampleMeasure S (ξHat k) σ) :=
    fun k ↦ by dsimp [P_all]; rw [mcAllSamplesMeasure_def]; exact measurePreserving_eval _ k
  have hG_sl : ∀ J : Finset (Fin N),
      MemLp (fun ζ ↦ (J.card : ℝ)⁻¹ • ∑ k ∈ J, Y k (ζ k)) 2 P_all := fun J ↦
    (memLp_finsetSum J fun k _ ↦ (hY k).comp_measurePreserving (hev k)).const_smul (J.card : ℝ)⁻¹
  refine ⟨by rw [mcBatchMeasure_def]; exact memLp_finsetProd hG_sl, ?_⟩
  let m : Fin N → F := fun k ↦ ∫ ζk, Y k ζk ∂mcLocalSampleMeasure S (ξHat k) σ
  let mBar : F := (N : ℝ)⁻¹ • ∑ k : Fin N, m k
  let Z : Fin N → (Fin S → EuclideanSpace ℝ (Fin d)) → F := fun k ζk ↦ Y k ζk - m k
  have hZ : ∀ k : Fin N, MemLp (Z k) 2 (mcLocalSampleMeasure S (ξHat k) σ) :=
    fun k ↦ (hY k).sub (memLp_const (m k))
  have hZ_int : ∀ k, Integrable (fun ζ ↦ Z k (ζ k)) P_all :=
    fun k ↦ ((hZ k).comp_measurePreserving (hev k)).integrable one_le_two
  have hZ0 : ∀ k, ∫ ζk, Z k ζk ∂mcLocalSampleMeasure S (ξHat k) σ = 0 := fun k ↦ by
    dsimp [Z]; rw [integral_sub ((hY k).integrable one_le_two) (integrable_const _),
      integral_const, probReal_univ, one_smul, sub_self]
  have hsl_ae : ∀ᵐ J ∂miniBatchMeasure N b,
      ∫ ζ, ‖(J.card : ℝ)⁻¹ • ∑ k ∈ J, Y k (ζ k) - mBar‖ ^ 2 ∂P_all ≤
        V_loc / (b : ℝ) + ‖(J.card : ℝ)⁻¹ • ∑ k ∈ J, m k - mBar‖ ^ 2 := by
    filter_upwards [ae_card_miniBatchMeasure N b] with J hJ
    let U : (Fin N → Fin S → EuclideanSpace ℝ (Fin d)) → F :=
      fun ζ ↦ (b : ℝ)⁻¹ • ∑ k ∈ J, Z k (ζ k)
    have hU : MemLp U 2 P_all :=
      (memLp_finsetSum J fun k _ ↦ (hZ k).comp_measurePreserving (hev k)).const_smul (b : ℝ)⁻¹
    have hU0 : ∫ ζ, U ζ ∂P_all = 0 := by
      have hk0 : ∀ k, ∫ ζ, Z k (ζ k) ∂P_all = 0 := fun k ↦ by
        dsimp [P_all]; rw [mcAllSamplesMeasure_def]
        exact (integral_eval_pi _ k (hZ k).aestronglyMeasurable).trans (hZ0 k)
      dsimp [U]; rw [integral_smul, integral_finsetSum J fun k _ ↦ hZ_int k,
        Finset.sum_eq_zero fun k _ ↦ hk0 k, smul_zero]
    rw [show (fun ζ ↦ ‖(J.card : ℝ)⁻¹ • ∑ k ∈ J, Y k (ζ k) - mBar‖ ^ 2) = fun ζ ↦
        ‖U ζ + ((J.card : ℝ)⁻¹ • ∑ k ∈ J, m k - mBar)‖ ^ 2 from funext fun ζ ↦ by
          dsimp [U, Z]; rw [hJ, Finset.sum_sub_distrib, smul_sub, sub_add_sub_cancel],
      integral_norm_sq_add_const_of_integral_eq_zero hU hU0]
    refine add_le_add ?_ le_rfl; have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [show (fun ζ ↦ ‖U ζ‖ ^ 2) = fun ζ ↦ (b : ℝ)⁻¹ ^ 2 * ‖∑ k ∈ J, Z k (ζ k)‖ ^ 2 from
        funext fun ζ ↦ by dsimp [U]; rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow],
      integral_const_mul]; dsimp [P_all]; rw [mcAllSamplesMeasure_def,
        integral_norm_sq_finset_sum_pi _ Z J (fun k _ ↦ hZ k) (fun k _ ↦ hZ0 k)]
    exact (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun k _ ↦ hV k).trans_eq (by
      rw [Finset.sum_const, hJ, nsmul_eq_mul])) (sq_nonneg _)).trans_eq (by field_simp)
  let g : Finset (Fin N) → (Fin N → Fin S → EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun J ζ ↦ ‖(J.card : ℝ)⁻¹ • ∑ k ∈ J, Y k (ζ k) - mBar‖ ^ 2
  rw [integral_mcMiniBatch_avg_eq hb hbN ξHat σ Y fun k ↦ (hY k).integrable one_le_two,
    show (fun ω ↦ ‖G ω - mBar‖ ^ 2) = fun ω ↦ g ω.1 ω.2 from rfl, integral_mcBatchMeasure
      (g := g) hbN ξHat σ fun J ↦ by simpa only [g, Pi.sub_apply] using
        ((hG_sl J).sub (memLp_const mBar)).norm.integrable_sq]
  refine ((integral_mono_ae Integrable.of_finite ((integrable_const _).add Integrable.of_finite)
    hsl_ae).trans_eq (by simp only [Pi.add_apply]; rw [integral_add (integrable_const _)
      Integrable.of_finite, integral_const, probReal_univ, one_smul])).trans (add_le_add le_rfl ?_)
  split_ifs with hN1
  · rw [zero_mul]
    have hb_eq : b = N := by omega
    subst hb_eq; simpa [mBar] using (integral_norm_sq_miniBatchAvg_card_sub_self b m).le
  · exact integral_norm_sq_miniBatchAvg_card_sub_le hb hbN (by omega) m hm

private lemma mcVarFactor_second_nonneg {N b : ℕ} (hbN : b ≤ N) (C : ℝ) :
    0 ≤ (if N ≤ 1 then 0 else (N - b : ℝ) / ((b : ℝ) * ((N : ℝ) - 1))) * C ^ 2 := by
  split_ifs with hN1
  · exact mul_nonneg le_rfl (sq_nonneg C)
  · have hN1_lt : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
    have hden : 0 ≤ (b : ℝ) * ((N : ℝ) - 1) := mul_nonneg (Nat.cast_nonneg b) (by linarith)
    exact mul_nonneg (div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hbN)) hden) (sq_nonneg C)

private lemma variance_add_le {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Ω → E} {L : Ω → ℝ}
    (hX : MemLp X 2 P) (hL : MemLp L 2 P) {BX BL : ℝ}
    (hXv : ∫ ω, ‖X ω - ∫ ω', X ω' ∂P‖ ^ 2 ∂P ≤ BX)
    (hLv : ∫ ω, (L ω - ∫ ω', L ω' ∂P) ^ 2 ∂P ≤ BL) :
    ∫ ω, (‖X ω - ∫ ω', X ω' ∂P‖ ^ 2 + (L ω - ∫ ω', L ω' ∂P) ^ 2) ∂P ≤ BX + BL := by
  have h1 : Integrable (fun ω ↦ ‖X ω - ∫ ω', X ω' ∂P‖ ^ 2) P := by
    simpa only [Pi.sub_apply] using (hX.sub (memLp_const _)).norm.integrable_sq
  have h2 : Integrable (fun ω ↦ (L ω - ∫ ω', L ω' ∂P) ^ 2) P := by
    simpa only [Pi.sub_apply] using (hL.sub (memLp_const _)).integrable_sq
  rw [integral_add h1 h2]; exact add_le_add hXv hLv

private lemma mcMiniBatchGradLam_var_of_loc {d N b S : ℕ} (hb : 1 ≤ b) (hbN : b ≤ N) {E : Type*}
    (f : E → EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ξHat : Fin N → EuclideanSpace ℝ (Fin d)) (ε σ ϱ : ℝ) (x : E) (lam : ℝ)
    (hY : ∀ k, MemLp (mcLocalCostAvg f c ε x lam (ξHat k)) 2 (mcLocalSampleMeasure S (ξHat k) σ))
    {V_loc B : ℝ} (hV : ∀ k, ∫ ζk, ‖mcLocalCostAvg f c ε x lam (ξHat k) ζk -
      ∫ ζ', mcLocalCostAvg f c ε x lam (ξHat k) ζ' ∂mcLocalSampleMeasure S (ξHat k) σ‖ ^ 2
      ∂mcLocalSampleMeasure S (ξHat k) σ ≤ V_loc) (hm : ∀ k,
      ‖∫ ζk, mcLocalCostAvg f c ε x lam (ξHat k) ζk ∂mcLocalSampleMeasure S (ξHat k) σ‖ ≤ B) :
    MemLp (fun ω ↦ mcMiniBatchGradLam f c ξHat ε ϱ x lam ω.1 ω.2) 2 (mcBatchMeasure b S ξHat σ) ∧
      ∫ ω, (mcMiniBatchGradLam f c ξHat ε ϱ x lam ω.1 ω.2 - ∫ ω', mcMiniBatchGradLam f c ξHat ε
          ϱ x lam ω'.1 ω'.2 ∂mcBatchMeasure b S ξHat σ) ^ 2 ∂mcBatchMeasure b S ξHat σ ≤
        V_loc / (b : ℝ) +
          (if N ≤ 1 then 0 else (N - b : ℝ) / ((b : ℝ) * ((N : ℝ) - 1))) * B ^ 2 := by
  obtain ⟨hG_mem, hvar⟩ := miniBatchAvg_var_le hb hbN ξHat σ
    (fun k ↦ mcLocalCostAvg f c ε x lam (ξHat k)) hY hV hm
  have := isProbabilityMeasure_mcBatchMeasure (S := S) hbN ξHat σ
  have hLam_eq : ∀ ω : Finset (Fin N) × (Fin N → Fin S → EuclideanSpace ℝ (Fin d)),
      mcMiniBatchGradLam f c ξHat ε ϱ x lam ω.1 ω.2 =
        ϱ - (ω.1.card : ℝ)⁻¹ • ∑ k ∈ ω.1, mcLocalCostAvg f c ε x lam (ξHat k) (ω.2 k) :=
    fun ω ↦ by rw [mcMiniBatchGradLam_def, smul_eq_mul]
  refine ⟨by simp_rw [hLam_eq]; exact (memLp_const ϱ).sub hG_mem, ?_⟩
  simp_rw [hLam_eq]; rw [integral_sub (integrable_const ϱ) (hG_mem.integrable one_le_two),
    integral_const, probReal_univ, one_smul]
  simpa only [Real.norm_eq_abs, sq_abs, show ∀ a m : ℝ, ϱ - a - (ϱ - m) = -(a - m) from
    fun _ _ ↦ by ring, neg_sq] using hvar

private lemma miniBatch_localWeightedAvg_var_le {d N b S : ℕ} (hb : 1 ≤ b) (hbN : b ≤ N)
    (hS : 1 ≤ S) {E F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (f : E → EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ξHat : Fin N → EuclideanSpace ℝ (Fin d)) (ε σ : ℝ) (hε : 0 < ε) (x : E) {lam : ℝ}
    (hlam : 0 ≤ lam) {M B μ Lc : ℝ} (hμ : 0 ≤ μ) (hLc : 0 ≤ Lc)
    (hf_meas : Measurable (fun ζ ↦ f x ζ)) (hf_bdd : ∀ ζ, |f x ζ| ≤ M)
    (hc_meas : ∀ k, Measurable (fun ζ ↦ c (ξHat k) ζ))
    (hc_low : ∀ k ζ, μ * ‖ξHat k - ζ‖ ^ 2 ≤ c (ξHat k) ζ)
    (hc_upp : ∀ k ζ, c (ξHat k) ζ ≤ Lc * ‖ξHat k - ζ‖ ^ 2)
    (φ : Fin N → EuclideanSpace ℝ (Fin d) → F)
    (hφ_meas : ∀ k, AEStronglyMeasurable (φ k) (gaussianCenterMeasure (ξHat k) σ))
    (hφ_bdd : ∀ k ζ, ‖φ k ζ‖ ≤ B) :
    let Y : Fin N → (Fin S → EuclideanSpace ℝ (Fin d)) → F := fun k ζk ↦
      (∑ s : Fin S, mcWeight f c ε x lam (ξHat k) (ζk s))⁻¹ •
        ∑ s : Fin S, mcWeight f c ε x lam (ξHat k) (ζk s) • φ k (ζk s)
    let G : Finset (Fin N) × (Fin N → Fin S → EuclideanSpace ℝ (Fin d)) → F :=
      fun ω ↦ (ω.1.card : ℝ)⁻¹ • ∑ k ∈ ω.1, Y k (ω.2 k)
    MemLp G 2 (mcBatchMeasure b S ξHat σ) ∧
      ∫ ω, ‖G ω - ∫ ω', G ω' ∂mcBatchMeasure b S ξHat σ‖ ^ 2 ∂mcBatchMeasure b S ξHat σ ≤
        8 * mcVarFactor M B N b S d lam μ Lc σ ε := by
  intro Y G
  have hloc := fun k : Fin N ↦ localWeightedAvg_l2_of_bounds f c hμ hLc hf_meas hf_bdd (hc_meas k)
    (hc_low k) (hc_upp k) σ (hφ_meas k) (hφ_bdd k) hε hlam hS
  have hmv := miniBatchAvg_var_le hb hbN ξHat σ Y (fun k ↦ (hloc k).2.2.1)
    (fun k ↦ (integral_norm_sq_sub_integral_le (hloc k).2.2.1 _).trans (hloc k).2.2.2)
    (fun k ↦ (hloc k).2.1)
  refine ⟨hmv.1, hmv.2.trans ?_⟩; rw [mcVarFactor_def, mul_add]
  exact add_le_add (le_of_eq (by ring)) (by linarith [mcVarFactor_second_nonneg hbN B])

private lemma variance_mcMiniBatchGradX_le_of_bounds {d N b S : ℕ} (hb : 1 ≤ b) (hbN : b ≤ N)
    (hS : 1 ≤ S) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → EuclideanSpace ℝ (Fin d) → ℝ}
    {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (ξHat : Fin N → EuclideanSpace ℝ (Fin d)) (ε σ : ℝ) (hε : 0 < ε) {x : E} {lam : ℝ}
    (hlam : 0 ≤ lam) {M C μ Lc : ℝ} (hμ : 0 ≤ μ) (hLc : 0 ≤ Lc)
    (hf_meas : Measurable (fun ζ ↦ f x ζ)) (hf_bdd : ∀ ζ, |f x ζ| ≤ M)
    (hg_meas : ∀ k, AEStronglyMeasurable (fun ζ ↦ gradient (fun y ↦ f y ζ) x)
      (gaussianCenterMeasure (ξHat k) σ)) (hg_bdd : ∀ ζ, ‖gradient (fun y ↦ f y ζ) x‖ ≤ C)
    (hc_meas : ∀ k, Measurable (fun ζ ↦ c (ξHat k) ζ))
    (hc_low : ∀ k ζ, μ * ‖ξHat k - ζ‖ ^ 2 ≤ c (ξHat k) ζ)
    (hc_upp : ∀ k ζ, c (ξHat k) ζ ≤ Lc * ‖ξHat k - ζ‖ ^ 2) :
    MemLp (fun ω ↦ mcMiniBatchGradX f c ξHat ε x lam ω.1 ω.2) 2 (mcBatchMeasure b S ξHat σ) ∧
      ∫ ω, ‖mcMiniBatchGradX f c ξHat ε x lam ω.1 ω.2 - ∫ ω', mcMiniBatchGradX f c ξHat ε x lam
          ω'.1 ω'.2 ∂mcBatchMeasure b S ξHat σ‖ ^ 2 ∂mcBatchMeasure b S ξHat σ ≤
        8 * mcVarFactor M C N b S d lam μ Lc σ ε := by
  simpa only [← mcLocalGradX_def, ← mcMiniBatchGradX_def] using
    miniBatch_localWeightedAvg_var_le hb hbN hS f c ξHat ε σ hε x hlam hμ hLc hf_meas hf_bdd
      hc_meas hc_low hc_upp (fun _ ζ ↦ gradient (fun y ↦ f y ζ) x) hg_meas fun _ ↦ hg_bdd

private lemma variance_mcMiniBatchGradX_memLp_of_ambient {d N b S : ℕ} (hb : 1 ≤ b) (hbN : b ≤ N)
    (hS : 1 ≤ S) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {X : Set E} {f : E → EuclideanSpace ℝ (Fin d) → ℝ}
    {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {M C μ Lc : ℝ}
    (hamb : HasAmbientGaussianBounds X f c M C μ Lc) (ξHat : Fin N → EuclideanSpace ℝ (Fin d))
    (ε σ : ℝ) (hε : 0 < ε) {x : E} (hx : x ∈ convexHull ℝ X) {lam : ℝ} (hlam : 0 ≤ lam) :
    MemLp (fun ω ↦ mcMiniBatchGradX f c ξHat ε x lam ω.1 ω.2) 2 (mcBatchMeasure b S ξHat σ) ∧
      ∫ ω, ‖mcMiniBatchGradX f c ξHat ε x lam ω.1 ω.2 - ∫ ω', mcMiniBatchGradX f c ξHat ε x lam
          ω'.1 ω'.2 ∂mcBatchMeasure b S ξHat σ‖ ^ 2 ∂mcBatchMeasure b S ξHat σ ≤
        8 * mcVarFactor M C N b S d lam μ Lc σ ε := by
  obtain ⟨U, _, _, hxU, _, _, hf_meas, hg_cont, _, _, _, hf_bdd, hg_bdd, _, hc_meas, hμ, hLc,
    hc_low, hc_upp⟩ := id hamb
  exact variance_mcMiniBatchGradX_le_of_bounds hb hbN hS ξHat ε σ hε hlam hμ.le hLc.le
    (hf_meas x) (hf_bdd x (hxU hx)) (fun _ ↦ (hg_cont x).aestronglyMeasurable) (hg_bdd x (hxU hx))
    (fun k ↦ hc_meas (ξHat k)) (fun k ↦ hc_low (ξHat k)) (fun k ↦ hc_upp (ξHat k))

/-- **Lemma 2 (`wdro.tex:734-922`, `x`-component)**: non-asymptotic `x`-variance bound for
`mcMiniBatchGradX` (valid for all `S ≥ 1`, `1 ≤ b ≤ N`). -/
theorem variance_mcMiniBatchGradX_le {d N b S : ℕ} (hb : 1 ≤ b) (hbN : b ≤ N) (hS : 1 ≤ S)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {X : Set E}
    {f : E → EuclideanSpace ℝ (Fin d) → ℝ}
    {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {M C μ Lc : ℝ}
    (hamb : HasAmbientGaussianBounds X f c M C μ Lc) (ξHat : Fin N → EuclideanSpace ℝ (Fin d))
    (ε σ : ℝ) (hε : 0 < ε) {x : E} (hx : x ∈ convexHull ℝ X) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∫ ω, ‖mcMiniBatchGradX f c ξHat ε x lam ω.1 ω.2 - ∫ ω', mcMiniBatchGradX f c ξHat ε x lam
        ω'.1 ω'.2 ∂mcBatchMeasure b S ξHat σ‖ ^ 2 ∂mcBatchMeasure b S ξHat σ ≤
      8 * mcVarFactor M C N b S d lam μ Lc σ ε :=
  (variance_mcMiniBatchGradX_memLp_of_ambient hb hbN hS hamb ξHat ε σ hε hx hlam).2

private lemma variance_mcMiniBatchGradLam_sqNorm_two_two_one {E : Type*}
    (f : E → EuclideanSpace ℝ (Fin 1) → ℝ) (ε ϱ : ℝ) (x : E) (lam : ℝ) :
    ∫ ω, (mcMiniBatchGradLam f (fun ξ ζ ↦ ‖ξ - ζ‖ ^ 2)
        (fun _ : Fin 2 ↦ (0 : EuclideanSpace ℝ (Fin 1))) ε ϱ x lam ω.1 ω.2 -
      ∫ ω', mcMiniBatchGradLam f (fun ξ ζ ↦ ‖ξ - ζ‖ ^ 2)
        (fun _ : Fin 2 ↦ (0 : EuclideanSpace ℝ (Fin 1))) ε ϱ x lam ω'.1 ω'.2
        ∂mcBatchMeasure 2 1 (fun _ : Fin 2 ↦ (0 : EuclideanSpace ℝ (Fin 1))) 1) ^ 2
      ∂mcBatchMeasure 2 1 (fun _ : Fin 2 ↦ (0 : EuclideanSpace ℝ (Fin 1))) 1 = 1 := by
  let c : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ := fun ξ ζ ↦ ‖ξ - ζ‖ ^ 2
  let ξHat : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let z0 : EuclideanSpace ℝ (Fin 1) := 0; let P0 := gaussianCenterMeasure z0 1
  let P_loc := mcLocalSampleMeasure 1 z0 1; let P_all := mcAllSamplesMeasure 1 ξHat 1
  let P := mcBatchMeasure 2 1 ξHat 1
  let Y : (Fin 1 → EuclideanSpace ℝ (Fin 1)) → ℝ := fun ζk ↦ ‖z0 - ζk 0‖ ^ 2
  have hloc_eq : ∀ (k : Fin 2) ζk, mcLocalCostAvg f c ε x lam (ξHat k) ζk = Y ζk :=
    fun _ _ ↦ by
      rw [mcLocalCostAvg_def]; simp only [Fin.sum_univ_one]; dsimp [ξHat, c, Y]
      rw [inv_mul_cancel_left₀ (mcWeight_pos f c ε x lam _ _).ne']
  have hY_mem2 : MemLp Y 2 P_loc := by
    dsimp [P_loc]; rw [mcLocalSampleMeasure_def]
    exact ((memLp_sq_norm_sub_gaussianCenterMeasure_four z0 1).comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin 1 ↦ P0) 0)).mono_exponent (by norm_num)
  have hY_mean : ∫ ζk, Y ζk ∂P_loc = 1 := by
    dsimp [P_loc, Y]; rw [mcLocalSampleMeasure_def, integral_eval_pi (fun _ ↦ P0) 0
      (g := fun z ↦ ‖z0 - z‖ ^ 2) (by fun_prop), integral_sq_norm_sub_gaussianCenterMeasure]
    norm_num
  have hE : ∫ ω, mcMiniBatchGradLam f c ξHat ε ϱ x lam ω.1 ω.2 ∂P = ϱ - 1 := by
    rw [integral_mcMiniBatchGradLam_eq (by norm_num : 1 ≤ 2) (by norm_num : 2 ≤ 2) f c ξHat ε 1 ϱ
      x lam (fun _ ↦ by simp_rw [hloc_eq]; exact hY_mem2.integrable one_le_two)]
    simp_rw [hloc_eq, show ∀ k : Fin 2, mcLocalSampleMeasure 1 (ξHat k) 1 = P_loc from
      fun _ ↦ rfl, hY_mean]; norm_num
  have hZ_mean : ∫ ζk, (Y ζk - 1) ∂P_loc = 0 := by
    rw [integral_sub (hY_mem2.integrable one_le_two) (integrable_const 1), hY_mean,
      integral_const, probReal_univ, one_smul, sub_self]
  have hZ_sq : ∫ ζk, (Y ζk - 1) ^ 2 ∂P_loc = 2 := by
    have hi4 := integrable_pow_four_norm_sub_gaussianCenterMeasure z0 1
    have hi2 := integrable_sq_norm_sub_gaussianCenterMeasure z0 1
    have h1 : Integrable (fun z ↦ ‖z0 - z‖ ^ 4 - 2 * ‖z0 - z‖ ^ 2) P0 :=
      hi4.sub (hi2.const_mul 2)
    dsimp [P_loc, Y]; rw [mcLocalSampleMeasure_def, integral_eval_pi (fun _ ↦ P0) 0
      (g := fun z ↦ (‖z0 - z‖ ^ 2 - 1) ^ 2) (by fun_prop), show (fun z ↦ (‖z0 - z‖ ^ 2 - 1) ^ 2)
      = fun z ↦ (‖z0 - z‖ ^ 4 - 2 * ‖z0 - z‖ ^ 2) + 1 from funext fun _ ↦ by ring,
      integral_add h1 (integrable_const 1), integral_sub hi4 (hi2.const_mul 2),
      integral_const_mul, integral_pow_four_norm_sub_gaussianCenterMeasure,
      integral_sq_norm_sub_gaussianCenterMeasure, integral_const, probReal_univ, one_smul]
    norm_num
  have hY_all : ∀ k : Fin 2, MemLp (fun ζ ↦ Y (ζ k)) 2 P_all := fun k ↦ by
    dsimp [P_all, P_loc]; rw [mcAllSamplesMeasure_def]
    exact hY_mem2.comp_measurePreserving (measurePreserving_eval _ k)
  change ∫ ω, (mcMiniBatchGradLam f c ξHat ε ϱ x lam ω.1 ω.2 - ∫ ω',
    mcMiniBatchGradLam f c ξHat ε ϱ x lam ω'.1 ω'.2 ∂P) ^ 2 ∂P = 1
  rw [hE]
  rw [show P = mcBatchMeasure 2 1 ξHat 1 from rfl, integral_mcBatchMeasure
    (g := fun J ζ ↦ (mcMiniBatchGradLam f c ξHat ε ϱ x lam J ζ - (ϱ - 1)) ^ 2)
    (by norm_num : 2 ≤ 2) ξHat 1 fun J ↦ by simp_rw [mcMiniBatchGradLam_def, hloc_eq]; exact
      (((memLp_const ϱ).sub ((memLp_finsetSum J fun k _ ↦ hY_all k).const_mul _)).sub
        (memLp_const (ϱ - 1))).integrable_sq]
  have huniv : ∀ᵐ J ∂miniBatchMeasure 2 2,
      ∫ ζ, (mcMiniBatchGradLam f c ξHat ε ϱ x lam J ζ - (ϱ - 1)) ^ 2 ∂P_all = 1 := by
    filter_upwards [ae_card_miniBatchMeasure 2 2] with J hJ
    obtain rfl : J = Finset.univ := Finset.eq_univ_of_card J (by simpa using hJ)
    rw [show (fun ζ : Fin 2 → Fin 1 → EuclideanSpace ℝ (Fin 1) ↦
        (mcMiniBatchGradLam f c ξHat ε ϱ x lam Finset.univ ζ - (ϱ - 1)) ^ 2) = fun ζ ↦
        (2 : ℝ)⁻¹ ^ 2 * (∑ k : Fin 2, (Y (ζ k) - 1)) ^ 2 from funext fun ζ ↦ by
          rw [mcMiniBatchGradLam_def]; simp_rw [hloc_eq]; simp only [Finset.card_univ,
            Fintype.card_fin, Nat.cast_ofNat, Finset.sum_sub_distrib, Finset.sum_const,
            nsmul_eq_mul]; ring, integral_const_mul]
    dsimp [P_all]; rw [mcAllSamplesMeasure_def]
    have hpi := integral_norm_sq_finset_sum_pi (fun _ : Fin 2 ↦ P_loc) (fun _ ζk ↦ Y ζk - 1)
      Finset.univ (fun _ _ ↦ hY_mem2.sub (memLp_const 1)) (fun _ _ ↦ hZ_mean)
    simp only [Real.norm_eq_abs, sq_abs] at hpi; rw [hpi]; simp [hZ_sq]; norm_num
  have := isProbabilityMeasure_miniBatchMeasure (by norm_num : 2 ≤ 2)
  rw [integral_congr_ae huniv, integral_const, probReal_univ, one_smul]

/-- **Counterexample (`wdro.tex:719, 734-922`, `C_c` at `wdro.tex:719, 921`)**: using
`C_c = maxCostOnXi Xi c` in `lemma: variance of the gradient estimator` makes `mcVarFactor`
vanish on `Xi = {0}` while the true `λ`-variance of `mcMiniBatchGradLam` under ambient Gaussian
draws equals `1 > 0`. -/
theorem mcMiniBatchGradLam_cc_bound_counterexample :
    let X : Set ℝ := {(0 : ℝ)}; let Xi : Set (EuclideanSpace ℝ (Fin 1)) := {(0 : _)}
    let f : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ ↦ 0
    let c : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ := fun ξ ζ ↦ ‖ξ - ζ‖ ^ 2
    let ξHat : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    IsSmoothConvexObjective X Xi f ∧ IsCompactScenarioDecision X Xi ∧
      HasQuadraticCostBounds Xi c 1 1 ∧ HasAmbientGaussianBounds X f c 0 0 1 1 ∧
      (0 : ℝ) ∈ convexHull ℝ X ∧ expectedCenterCost ξHat c 1 < 2 ∧ maxCostOnXi Xi c = 0 ∧
      (∀ lam : ℝ, mcVarFactor 0 (maxCostOnXi Xi c) 2 2 1 1 lam 1 1 1 1 = 0) ∧
      (∀ lam : ℝ, ∫ ω, (mcMiniBatchGradLam f c ξHat 1 2 0 lam ω.1 ω.2 - ∫ ω',
          mcMiniBatchGradLam f c ξHat 1 2 0 lam ω'.1 ω'.2 ∂mcBatchMeasure 2 1 ξHat 1) ^ 2
          ∂mcBatchMeasure 2 1 ξHat 1 = 1) ∧
      (∀ lam K : ℝ, ¬ (∫ ω, (mcMiniBatchGradLam f c ξHat 1 2 0 lam ω.1 ω.2 - ∫ ω',
          mcMiniBatchGradLam f c ξHat 1 2 0 lam ω'.1 ω'.2 ∂mcBatchMeasure 2 1 ξHat 1) ^ 2
          ∂mcBatchMeasure 2 1 ξHat 1 ≤
        K * mcVarFactor 0 (maxCostOnXi Xi c) 2 2 1 1 lam 1 1 1 1)) := by
  intro X Xi f c ξHat
  have hCc : maxCostOnXi Xi c = 0 := by rw [maxCostOnXi_def, show {r : ℝ | ∃ ξ ∈ Xi, ∃ ζ ∈ Xi,
    r = c ξ ζ} = {(0 : ℝ)} by ext r; simp [Xi, c], csSup_singleton]
  have hvf : ∀ lam : ℝ, mcVarFactor 0 (maxCostOnXi Xi c) 2 2 1 1 lam 1 1 1 1 = 0 :=
    fun _ ↦ by rw [hCc, mcVarFactor_def]; simp
  have hvar : ∀ lam : ℝ, ∫ ω, (mcMiniBatchGradLam f c ξHat 1 2 0 lam ω.1 ω.2 - ∫ ω',
      mcMiniBatchGradLam f c ξHat 1 2 0 lam ω'.1 ω'.2 ∂mcBatchMeasure 2 1 ξHat 1) ^ 2
      ∂mcBatchMeasure 2 1 ξHat 1 = 1 :=
    fun lam ↦ variance_mcMiniBatchGradLam_sqNorm_two_two_one f 1 2 0 lam
  have hf0 : ∀ x ζ, fderiv ℝ (fun y ↦ f y ζ) x = 0 := fun _ _ ↦ by dsimp [f]; simp
  have hg0 : ∀ x ζ, gradient (fun y ↦ f y ζ) x = 0 := fun x ζ ↦ by
    unfold gradient; rw [hf0 x ζ, map_zero]
  have hh0 : ∀ x ζ, fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ f z ζ) y) x = 0 :=
    fun _ ζ ↦ by simp_rw [hf0 _ ζ]; simp
  have hm_c : ∀ k : Fin 2, ∫ ζ, c (ξHat k) ζ ∂gaussianCenterMeasure (ξHat k) 1 = 1 :=
    fun k ↦ by dsimp [c]; rw [integral_sq_norm_sub_gaussianCenterMeasure]; norm_num
  refine ⟨⟨Set.univ, isOpen_univ, convex_univ, Set.subset_univ _, fun _ _ ↦ contDiffOn_const,
      fun _ _ ↦ convexOn_const _ convex_univ, fun x _ ↦ by simp_rw [hg0 x]; exact
        continuousOn_const⟩, ⟨isCompact_singleton, ⟨0, rfl⟩, isCompact_singleton, ⟨0, rfl⟩⟩,
    ⟨one_pos, one_pos, fun _ _ _ _ ↦ sq_nonneg _, fun _ _ _ _ ↦ by rw [one_mul],
      fun _ _ _ _ ↦ by rw [one_mul], fun _ _ ↦ by dsimp [c]; simp⟩,
    ⟨Set.univ, isOpen_univ, convex_univ, Set.subset_univ _, fun _ ↦ contDiffOn_const,
      fun _ ↦ convexOn_const _ convex_univ, fun _ ↦ measurable_const,
      fun x ↦ by simp_rw [hg0 x]; exact continuous_const,
      fun x ↦ by simp_rw [hh0 x]; exact continuous_const, le_rfl, le_rfl,
      fun _ _ _ ↦ by dsimp [f]; simp, fun x _ ζ ↦ by rw [hg0 x ζ, norm_zero],
      fun _ _ _ ↦ ⟨0, le_rfl, fun x _ ζ ↦ by rw [hh0 x ζ, ContinuousLinearMap.opNorm_zero]⟩,
      fun _ ↦ by fun_prop, one_pos, one_pos, fun _ _ ↦ by rw [one_mul],
      fun _ _ ↦ by rw [one_mul]⟩, subset_convexHull ℝ X rfl,
    by rw [expectedCenterCost_def]; simp_rw [hm_c, ciSup_const]; norm_num, hCc, hvf, hvar,
    fun lam K hle ↦ by rw [hvar lam, hvf lam, mul_zero] at hle; linarith⟩

private lemma maxCostOnXi_closedBall_sqNorm {r : ℝ} (hr : 0 ≤ r) :
    maxCostOnXi (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) r)
      (fun ξ ζ ↦ ‖ξ - ζ‖ ^ 2) = 4 * r ^ 2 := by
  rw [maxCostOnXi_def]
  let e0 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)
  have he0 : ‖e0‖ = 1 := by simp [e0, PiLp.norm_eq_of_L2]
  have hm1 : r • e0 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) r := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hr, he0, mul_one]
  have hm2 : -(r • e0) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) r := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_neg, norm_smul, Real.norm_of_nonneg hr,
      he0, mul_one]
  have hc4 : ‖r • e0 - -(r • e0)‖ ^ 2 = 4 * r ^ 2 := by
    rw [sub_neg_eq_add, ← two_smul ℝ (r • e0), smul_smul, norm_smul,
      Real.norm_of_nonneg (by positivity), he0, mul_one]
    ring
  have hle : ∀ s ∈ {s : ℝ | ∃ ξ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) r,
      ∃ ζ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) r, s = ‖ξ - ζ‖ ^ 2},
      s ≤ 4 * r ^ 2 := by
    rintro s ⟨ξ, hξ, ζ, hζ, rfl⟩
    have hξr : ‖ξ‖ ≤ r := by simpa [dist_zero_right] using hξ
    have hζr : ‖ζ‖ ≤ r := by simpa [dist_zero_right] using hζ
    have hnorm : ‖ξ - ζ‖ ≤ 2 * r := (norm_sub_le ξ ζ).trans (by linarith)
    nlinarith [norm_nonneg (ξ - ζ)]
  exact le_antisymm (csSup_le ⟨4 * r ^ 2, r • e0, hm1, -(r • e0), hm2, hc4.symm⟩ hle)
    (le_csSup ⟨4 * r ^ 2, hle⟩ ⟨r • e0, hm1, -(r • e0), hm2, hc4.symm⟩)

/-- **Universal `≲` Refutation (`wdro.tex:719, 734-922`, `≲` constant at `wdro.tex:759`, `C_c` at
`wdro.tex:719, 921`)**: no parameter-independent constant `K` can bound the `λ`-variance of
`mcMiniBatchGradLam` by `K * mcVarFactor` with `C_c = maxCostOnXi Xi c`, even under all
`thm: convergence of SFW` / `lemma: variance of the gradient estimator` assumptions (`2 ≤ N`,
`[FiniteDimensional ℝ E]`, `Convex ℝ X`, `Lc * σ ^ 2 * d < ϱ`,
`lam ≤ lambdaMaxExplicit M ϱ Lc σ d`, `0 < M`, `0 < C`, `0 < maxCostOnXi Xi c`). -/
theorem mcMiniBatchGradLam_cc_bound_universal_refuted :
    ¬ (∃ K : ℝ, ∀ {d N b S : ℕ}, 2 ≤ N → 1 ≤ b → b ≤ N → 1 ≤ S →
      ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
        [FiniteDimensional ℝ E]
      {X : Set E} {Xi : Set (EuclideanSpace ℝ (Fin d))}
      {ξHat : Fin N → EuclideanSpace ℝ (Fin d)}
      {f : E → EuclideanSpace ℝ (Fin d) → ℝ}
      {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
      {M C μ Lc ε σ ϱ lam : ℝ},
      0 < ε → 0 < σ → Lc * σ ^ 2 * d < ϱ →
      0 ≤ lam → lam ≤ lambdaMaxExplicit M ϱ Lc σ d →
      IsSmoothConvexObjective X Xi f → IsCompactScenarioDecision X Xi → Convex ℝ X →
      HasQuadraticCostBounds Xi c μ Lc → HasAmbientGaussianBounds X f c M C μ Lc →
      (∀ k : Fin N, ξHat k ∈ Xi) →
      0 < M → M = unifLossNorm X Xi f →
      0 < C → (∀ x ∈ convexHull ℝ X, ∀ ζ ∈ Xi, ‖gradient (fun y ↦ f y ζ) x‖ ≤ C) →
      0 < maxCostOnXi Xi c →
      ∀ x ∈ convexHull ℝ X,
        ∫ ω, (mcMiniBatchGradLam f c ξHat ε ϱ x lam ω.1 ω.2 - ∫ ω',
          mcMiniBatchGradLam f c ξHat ε ϱ x lam ω'.1 ω'.2
            ∂mcBatchMeasure b S ξHat σ) ^ 2 ∂mcBatchMeasure b S ξHat σ ≤
          K * mcVarFactor M (maxCostOnXi Xi c) N b S d lam μ Lc σ ε) := by
  rintro ⟨K, hK⟩
  let B : ℝ := max 1 (|K| * (32 * Real.exp 4))
  have hB1 : 1 ≤ B := le_max_left _ _
  have hBK : |K| * (32 * Real.exp 4) ≤ B := le_max_right _ _
  let r : ℝ := (2 * B)⁻¹
  have hr_pos : 0 < r := by positivity
  have hr_le1 : r ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hr_pow4 : r ^ 4 ≤ r := by
    have hr2 : r ^ 2 ≤ 1 := by nlinarith
    have hr3 : r ^ 3 ≤ 1 := by nlinarith
    nlinarith
  let X : Set ℝ := Set.Icc (-1 : ℝ) 1
  let Xi : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 r
  let ξHat : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let f : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun x _ ↦ (1 / 4 : ℝ) * x ^ 2 - 1
  let c : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ := fun ξ ζ ↦ ‖ξ - ζ‖ ^ 2
  have hconvX : convexHull ℝ X = Set.Icc (-1 : ℝ) 1 := (convex_Icc (-1 : ℝ) 1).convexHull_eq
  have hf_hd : ∀ (x : ℝ) (ζ : EuclideanSpace ℝ (Fin 1)),
      HasDerivAt (fun y : ℝ ↦ f y ζ) ((1 / 2 : ℝ) * x) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun y : ℝ ↦ (1 / 4 : ℝ) * y ^ 2) ((1 / 2 : ℝ) * x) x := by
      convert (hasDerivAt_pow 2 x).const_mul (1 / 4 : ℝ) using 1; ring
    simpa only [f] using h1.sub_const 1
  have hf_fd : ∀ (x : ℝ) (ζ : EuclideanSpace ℝ (Fin 1)),
      fderiv ℝ (fun y : ℝ ↦ f y ζ) x = ((1 / 2 : ℝ) * x) • ContinuousLinearMap.id ℝ ℝ :=
    fun x ζ ↦ ((hf_hd x ζ).hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by
      simp [smul_eq_mul, mul_comm])).fderiv
  have hf_grad : ∀ (x : ℝ) (ζ : EuclideanSpace ℝ (Fin 1)),
      gradient (fun y ↦ f y ζ) x = (1 / 2 : ℝ) * x := fun x ζ ↦ by
    have hg : HasGradientAt (fun y ↦ f y ζ) ((1 / 2 : ℝ) * x) x := by
      refine (hf_hd x ζ).hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      simp [InnerProductSpace.toDual_apply_apply, RCLike.inner_apply, conj_trivial, mul_comm]
    exact hg.gradient
  have hf_hess : ∀ (x : ℝ) (ζ : EuclideanSpace ℝ (Fin 1)),
      fderiv ℝ (fun y : ℝ ↦ fderiv ℝ (fun z : ℝ ↦ f z ζ) y) x =
        ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ).smulRight
          (ContinuousLinearMap.id ℝ ℝ) := fun x ζ ↦ by
    have heq : (fun y : ℝ ↦ fderiv ℝ (fun z : ℝ ↦ f z ζ) y) =
        fun y ↦ ((1 / 2 : ℝ) * y) • ContinuousLinearMap.id ℝ ℝ := funext fun y ↦ hf_fd y ζ
    rw [heq]
    exact (((hasFDerivAt_id x).const_smul (1 / 2 : ℝ)).smul_const
      (ContinuousLinearMap.id ℝ ℝ)).fderiv
  let U : Set ℝ := Set.Ioo (-6 / 5 : ℝ) (6 / 5)
  have hU_open : IsOpen U := isOpen_Ioo
  have hU_conv : Convex ℝ U := convex_Ioo _ _
  have hX_sub : convexHull ℝ X ⊆ U := by
    rw [hconvX]; exact Set.Icc_subset_Ioo (by norm_num) (by norm_num)
  have hf_cd : ∀ ζ : EuclideanSpace ℝ (Fin 1), ContDiffOn ℝ 2 (fun x ↦ f x ζ) U := fun _ ↦
    (((contDiff_id.pow 2).const_smul (1 / 4 : ℝ)).sub contDiff_const).contDiffOn
  have hf_cvx : ∀ ζ : EuclideanSpace ℝ (Fin 1), ConvexOn ℝ U (fun x ↦ f x ζ) := fun _ ↦
    (((Even.convexOn_pow (𝕜 := ℝ) (by decide : Even 2)).smul
      (by norm_num : (0 : ℝ) ≤ 1 / 4)).add (convexOn_const (-1 : ℝ) convex_univ)).subset
      (Set.subset_univ _) hU_conv
  have hsmooth : IsSmoothConvexObjective X Xi f :=
    ⟨U, hU_open, hU_conv, hX_sub, fun ζ _ ↦ hf_cd ζ, fun ζ _ ↦ hf_cvx ζ, fun x _ ↦ by
      simp_rw [hf_grad x]; exact continuousOn_const⟩
  have hcomp : IsCompactScenarioDecision X Xi :=
    ⟨isCompact_closedBall 0 r, ⟨0, Metric.mem_closedBall_self hr_pos.le⟩,
      isCompact_Icc, ⟨0, by norm_num, by norm_num⟩⟩
  have hquad : HasQuadraticCostBounds Xi c 1 1 :=
    ⟨one_pos, one_pos, fun _ _ _ _ ↦ sq_nonneg _, fun _ _ _ _ ↦ by dsimp [c]; rw [one_mul],
      fun _ _ _ _ ↦ by dsimp [c]; rw [one_mul], fun _ _ ↦ by dsimp [c]; simp⟩
  have hamb : HasAmbientGaussianBounds X f c 1 1 1 1 := by
    refine ⟨U, hU_open, hU_conv, hX_sub, hf_cd, hf_cvx, fun _ ↦ measurable_const,
      fun x ↦ by simp_rw [hf_grad x]; exact continuous_const,
      fun x ↦ by simp_rw [hf_hess x]; exact continuous_const, zero_le_one, zero_le_one,
      fun x hx _ ↦ ?_, fun x hx ζ ↦ ?_, fun _ _ _ ↦ ⟨1, zero_le_one, fun x _ ζ ↦ ?_⟩,
      fun _ ↦ by dsimp [c]; fun_prop, one_pos, one_pos,
      fun _ _ ↦ by dsimp [c]; rw [one_mul], fun _ _ ↦ by dsimp [c]; rw [one_mul]⟩
    · dsimp [f]
      have hx2 : x ^ 2 ≤ 36 / 25 := by nlinarith [hx.1, hx.2]
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg x]
    · rw [hf_grad x ζ, Real.norm_eq_abs, abs_le]
      constructor <;> linarith [hx.1, hx.2]
    · rw [hf_hess x ζ]
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
      have hv : ‖((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) v‖ ≤ ‖v‖ := by
        simp only [smul_apply, ContinuousLinearMap.coe_id', id_eq, Real.norm_eq_abs, smul_eq_mul,
          abs_mul]
        have hhalf : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
        rw [hhalf]; linarith [abs_nonneg v]
      simpa [ContinuousLinearMap.smulRight_apply] using
        (norm_smul (((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) v)
          (ContinuousLinearMap.id ℝ ℝ)).trans_le
          ((mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le).trans hv)
  have h0x : (0 : ℝ) ∈ convexHull ℝ X := by rw [hconvX]; constructor <;> norm_num
  have h0xi : (0 : EuclideanSpace ℝ (Fin 1)) ∈ Xi := Metric.mem_closedBall_self hr_pos.le
  have hM : (1 : ℝ) = unifLossNorm X Xi f := by
    rw [unifLossNorm_def]
    have hle : ∀ x ∈ convexHull ℝ X, ∀ ξ ∈ Xi, |f x ξ| ≤ 1 := fun x hx _ _ ↦ by
      rw [hconvX] at hx
      have hx2 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
      dsimp [f]; rw [abs_le]; constructor <;> nlinarith [sq_nonneg x]
    have hbdd : BddAbove {s : ℝ | ∃ x ∈ convexHull ℝ X, ∃ ξ ∈ Xi, s = |f x ξ|} :=
      ⟨1, by rintro s ⟨x, hx, ξ, hξ, rfl⟩; exact hle x hx ξ hξ⟩
    refine le_antisymm (le_csSup hbdd ⟨0, h0x, 0, h0xi, by simp [f]⟩)
      (csSup_le ⟨1, 0, h0x, 0, h0xi, by simp [f]⟩ ?_)
    rintro s ⟨x, hx, ξ, hξ, rfl⟩
    exact hle x hx ξ hξ
  have hgb : ∀ x ∈ convexHull ℝ X, ∀ ζ ∈ Xi, ‖gradient (fun y ↦ f y ζ) x‖ ≤ 1 :=
    fun x hx ζ _ ↦ by
      rw [hconvX] at hx
      rw [hf_grad x ζ, Real.norm_eq_abs, abs_le]
      constructor <;> linarith [hx.1, hx.2]
  have hCc : maxCostOnXi Xi c = 4 * r ^ 2 := maxCostOnXi_closedBall_sqNorm hr_pos.le
  have hCc_pos : 0 < maxCostOnXi Xi c := by rw [hCc]; positivity
  have hbound := hK (d := 1) (N := 2) (b := 2) (S := 1) le_rfl (by norm_num) le_rfl le_rfl
    (E := ℝ) (X := X) (Xi := Xi) (ξHat := ξHat) (f := f) (c := c)
    (M := 1) (C := 1) (μ := 1) (Lc := 1) (ε := 1) (σ := 1) (ϱ := 2) (lam := 0)
    one_pos one_pos (by norm_num) le_rfl (by rw [lambdaMaxExplicit_def]; norm_num)
    hsmooth hcomp (convex_Icc (-1 : ℝ) 1) hquad hamb (fun _ ↦ h0xi)
    one_pos hM one_pos hgb hCc_pos 0 h0x
  have hvar : ∫ ω, (mcMiniBatchGradLam f c ξHat 1 2 0 0 ω.1 ω.2 - ∫ ω',
      mcMiniBatchGradLam f c ξHat 1 2 0 0 ω'.1 ω'.2 ∂mcBatchMeasure 2 1 ξHat 1) ^ 2
      ∂mcBatchMeasure 2 1 ξHat 1 = 1 :=
    variance_mcMiniBatchGradLam_sqNorm_two_two_one f 1 2 0 0
  have hvf : mcVarFactor 1 (maxCostOnXi Xi c) 2 2 1 1 0 1 1 1 1 = 32 * Real.exp 4 * r ^ 4 := by
    rw [hCc, mcVarFactor_def]
    split_ifs with h21
    · omega
    · simp only [Nat.cast_ofNat, Nat.cast_one, mul_zero, zero_mul, zero_div, add_zero,
        Real.one_rpow, one_pow, mul_one, sub_self, div_one]
      ring
  rw [hvar, hvf] at hbound
  have hrhs_le : K * (32 * Real.exp 4 * r ^ 4) ≤ 1 / 2 := calc
    K * (32 * Real.exp 4 * r ^ 4) ≤ |K| * (32 * Real.exp 4 * r ^ 4) :=
      mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)
    _ = (|K| * (32 * Real.exp 4)) * r ^ 4 := by ring
    _ ≤ B * r ^ 4 := mul_le_mul_of_nonneg_right hBK (pow_nonneg hr_pos.le 4)
    _ ≤ B * r := mul_le_mul_of_nonneg_left hr_pow4 (by linarith)
    _ = 1 / 2 := by dsimp [r]; field_simp
  linarith

private lemma variance_mcMiniBatchGradLam_memLp_of_cost_le {d N b S : ℕ} (hb : 1 ≤ b)
    (hbN : b ≤ N) (hS : 1 ≤ S) {E : Type*} (f : E → EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ξHat : Fin N → EuclideanSpace ℝ (Fin d)) (ε σ ϱ : ℝ) (hε : 0 < ε) (x : E) {lam : ℝ}
    (hlam : 0 ≤ lam) {M Cc_amb Lc : ℝ} (hLc : 0 ≤ Lc)
    (hf_meas : Measurable (fun ζ ↦ f x ζ)) (hf_bdd : ∀ ζ, |f x ζ| ≤ M)
    (hc_meas : ∀ k, Measurable (fun ζ ↦ c (ξHat k) ζ))
    (hc_nonneg : ∀ k ζ, 0 ≤ c (ξHat k) ζ)
    (hc_upp : ∀ k ζ, c (ξHat k) ζ ≤ Lc * ‖ξHat k - ζ‖ ^ 2)
    (hc_amb : ∀ k ζ, c (ξHat k) ζ ≤ Cc_amb) :
    MemLp (fun ω ↦ mcMiniBatchGradLam f c ξHat ε ϱ x lam ω.1 ω.2) 2 (mcBatchMeasure b S ξHat σ) ∧
      ∫ ω, (mcMiniBatchGradLam f c ξHat ε ϱ x lam ω.1 ω.2 - ∫ ω', mcMiniBatchGradLam f c ξHat ε
          ϱ x lam ω'.1 ω'.2 ∂mcBatchMeasure b S ξHat σ) ^ 2 ∂mcBatchMeasure b S ξHat σ ≤
        8 * mcVarFactor M Cc_amb N b S d lam 0 Lc σ ε := by
  have hc_low0 : ∀ k ζ, (0 : ℝ) * ‖ξHat k - ζ‖ ^ 2 ≤ c (ξHat k) ζ := fun k ζ ↦ by
    simpa only [zero_mul] using hc_nonneg k ζ
  have hloc := fun k : Fin N ↦ localWeightedAvg_l2_of_bounds f c le_rfl hLc hf_meas hf_bdd
    (hc_meas k) (hc_low0 k) (hc_upp k) σ (hc_meas k).aestronglyMeasurable (fun ζ ↦ by
      rw [Real.norm_of_nonneg (hc_nonneg k ζ)]
      exact hc_amb k ζ) hε hlam hS
  have heq : ∀ k, (fun ζk : Fin S → EuclideanSpace ℝ (Fin d) ↦ (∑ s : Fin S, mcWeight f c ε x lam
      (ξHat k) (ζk s))⁻¹ • ∑ s : Fin S, mcWeight f c ε x lam (ξHat k) (ζk s) •
        c (ξHat k) (ζk s)) = mcLocalCostAvg f c ε x lam (ξHat k) := fun k ↦ funext fun ζk ↦ by
    simpa only [smul_eq_mul] using (mcLocalCostAvg_def _ _ _ _ _ _ ζk).symm
  have hmv := mcMiniBatchGradLam_var_of_loc hb hbN f c ξHat ε σ ϱ x lam
    (fun k ↦ heq k ▸ (hloc k).2.2.1) (fun k ↦ by
      have hk := (integral_norm_sq_sub_integral_le (hloc k).2.2.1 _).trans (hloc k).2.2.2
      rwa [heq k] at hk) (fun k ↦ by rw [← heq k]; exact (hloc k).2.1)
  refine ⟨hmv.1, hmv.2.trans ?_⟩; rw [mcVarFactor_def, mul_add]
  exact add_le_add (le_of_eq (by ring)) (by linarith [mcVarFactor_second_nonneg hbN Cc_amb])

/-- **Repaired bound 1 (bounded ambient cost)**: when `0 ≤ c(ξHat_k, ζ) ≤ Cc_amb` alongside the
quadratic upper bound `c(ξHat_k, ζ) ≤ Lc * ‖ξHat_k - ζ‖ ^ 2` (`0 ≤ Lc`), `mcMiniBatchGradLam`
satisfies `8 * mcVarFactor` with `Cc_amb` and `μ = 0`. -/
theorem variance_mcMiniBatchGradLam_le_of_cost_le {d N b S : ℕ} (hb : 1 ≤ b) (hbN : b ≤ N)
    (hS : 1 ≤ S) {E : Type*} (f : E → EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ξHat : Fin N → EuclideanSpace ℝ (Fin d)) (ε σ ϱ : ℝ) (hε : 0 < ε) (x : E) {lam : ℝ}
    (hlam : 0 ≤ lam) {M Cc_amb Lc : ℝ} (hLc : 0 ≤ Lc)
    (hf_meas : Measurable (fun ζ ↦ f x ζ)) (hf_bdd : ∀ ζ, |f x ζ| ≤ M)
    (hc_meas : ∀ k, Measurable (fun ζ ↦ c (ξHat k) ζ))
    (hc_nonneg : ∀ k ζ, 0 ≤ c (ξHat k) ζ)
    (hc_upp : ∀ k ζ, c (ξHat k) ζ ≤ Lc * ‖ξHat k - ζ‖ ^ 2)
    (hc_amb : ∀ k ζ, c (ξHat k) ζ ≤ Cc_amb) :
    ∫ ω, (mcMiniBatchGradLam f c ξHat ε ϱ x lam ω.1 ω.2 - ∫ ω', mcMiniBatchGradLam f c ξHat ε ϱ
        x lam ω'.1 ω'.2 ∂mcBatchMeasure b S ξHat σ) ^ 2 ∂mcBatchMeasure b S ξHat σ ≤
      8 * mcVarFactor M Cc_amb N b S d lam 0 Lc σ ε :=
  (variance_mcMiniBatchGradLam_memLp_of_cost_le hb hbN hS f c ξHat ε σ ϱ hε x hlam hLc
    hf_meas hf_bdd hc_meas hc_nonneg hc_upp hc_amb).2

/-- **Repaired bound 1 (combined `(x, λ)` estimator under bounded ambient cost)**. -/
theorem variance_mcMiniBatchGrad_le_of_cost_le {d N b S : ℕ} (hb : 1 ≤ b) (hbN : b ≤ N)
    (hS : 1 ≤ S) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ξHat : Fin N → EuclideanSpace ℝ (Fin d)) (ε σ ϱ : ℝ) (hε : 0 < ε) (x : E) {lam : ℝ}
    (hlam : 0 ≤ lam) {M C Cc_amb Lc : ℝ} (hLc : 0 ≤ Lc)
    (hf_meas : Measurable (fun ζ ↦ f x ζ)) (hf_bdd : ∀ ζ, |f x ζ| ≤ M)
    (hg_meas : ∀ k, AEStronglyMeasurable (fun ζ ↦ gradient (fun y ↦ f y ζ) x)
      (gaussianCenterMeasure (ξHat k) σ)) (hg_bdd : ∀ ζ, ‖gradient (fun y ↦ f y ζ) x‖ ≤ C)
    (hc_meas : ∀ k, Measurable (fun ζ ↦ c (ξHat k) ζ))
    (hc_nonneg : ∀ k ζ, 0 ≤ c (ξHat k) ζ)
    (hc_upp : ∀ k ζ, c (ξHat k) ζ ≤ Lc * ‖ξHat k - ζ‖ ^ 2)
    (hc_amb : ∀ k ζ, c (ξHat k) ζ ≤ Cc_amb) :
    ∫ ω, (‖mcMiniBatchGradX f c ξHat ε x lam ω.1 ω.2 - ∫ ω', mcMiniBatchGradX f c ξHat ε x lam
          ω'.1 ω'.2 ∂mcBatchMeasure b S ξHat σ‖ ^ 2 + (mcMiniBatchGradLam f c ξHat ε ϱ x lam ω.1
          ω.2 - ∫ ω', mcMiniBatchGradLam f c ξHat ε ϱ x lam ω'.1 ω'.2
            ∂mcBatchMeasure b S ξHat σ) ^ 2) ∂mcBatchMeasure b S ξHat σ ≤
      8 * mcVarFactor M C N b S d lam 0 Lc σ ε +
        8 * mcVarFactor M Cc_amb N b S d lam 0 Lc σ ε := by
  have := isProbabilityMeasure_mcBatchMeasure (S := S) hbN ξHat σ
  have hc_low0 : ∀ k ζ, (0 : ℝ) * ‖ξHat k - ζ‖ ^ 2 ≤ c (ξHat k) ζ := fun k ζ ↦ by
    simpa only [zero_mul] using hc_nonneg k ζ
  have hx := variance_mcMiniBatchGradX_le_of_bounds hb hbN hS ξHat ε σ hε hlam le_rfl hLc hf_meas
    hf_bdd hg_meas hg_bdd hc_meas hc_low0 hc_upp
  have hl := variance_mcMiniBatchGradLam_memLp_of_cost_le hb hbN hS f c ξHat ε σ ϱ hε x hlam
    hLc hf_meas hf_bdd hc_meas hc_nonneg hc_upp hc_amb
  exact variance_add_le hx.1 hl.1 hx.2 hl.2

/-- **Joint non-vacuity witness** for `variance_mcMiniBatchGrad_le_of_cost_le` alongside
standing assumptions (`IsSmoothConvexObjective`, `IsCompactScenarioDecision`, `Convex ℝ X`, and
`HasQuadraticCostBounds Xi c (1 / 4) 1` on `Xi = closedBall 0 1`). -/
theorem variance_mcMiniBatchGrad_le_of_cost_le_nonvacuous :
    let X : Set ℝ := Set.Icc (-1 : ℝ) 1
    let Xi : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
    let ξHat : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let f : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun x _ ↦ x ^ 2 / 2
    let c : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun ξ ζ ↦ min (‖ξ - ζ‖ ^ 2) 1
    IsSmoothConvexObjective X Xi f ∧ IsCompactScenarioDecision X Xi ∧ Convex ℝ X ∧
      HasQuadraticCostBounds Xi c (1 / 4) 1 ∧ (∀ k : Fin 2, ξHat k ∈ Xi) ∧
      (0 : ℝ) ∈ X ∧ (0 : ℝ) ∈ convexHull ℝ X ∧ unifLossNorm X Xi f = 1 / 2 ∧
      maxCostOnXi Xi c = 1 ∧ (∀ x ∈ X, ∀ ζ, |f x ζ| ≤ 1 / 2) ∧
      (∀ x ∈ X, ∀ ζ, ‖gradient (fun y ↦ f y ζ) x‖ ≤ 1) ∧
      Measurable (fun ζ ↦ f (0 : ℝ) ζ) ∧ (∀ ζ, |f (0 : ℝ) ζ| ≤ 1 / 2) ∧
      (∀ k : Fin 2, AEStronglyMeasurable (fun ζ ↦ gradient (fun y ↦ f y ζ) (0 : ℝ))
        (gaussianCenterMeasure (ξHat k) 1)) ∧
      (∀ ζ, ‖gradient (fun y ↦ f y ζ) (0 : ℝ)‖ ≤ 1) ∧
      (∀ k : Fin 2, Measurable (fun ζ ↦ c (ξHat k) ζ)) ∧
      (∀ k : Fin 2, ∀ ζ, 0 ≤ c (ξHat k) ζ) ∧
      (∀ k : Fin 2, ∀ ζ, c (ξHat k) ζ ≤ 1 * ‖ξHat k - ζ‖ ^ 2) ∧
      (∀ k : Fin 2, ∀ ζ, c (ξHat k) ζ ≤ 1) ∧
      ∫ ω, (‖mcMiniBatchGradX f c ξHat 1 (0 : ℝ) 0 ω.1 ω.2 - ∫ ω', mcMiniBatchGradX f c ξHat 1
            (0 : ℝ) 0 ω'.1 ω'.2 ∂mcBatchMeasure 2 1 ξHat 1‖ ^ 2 +
          (mcMiniBatchGradLam f c ξHat 1 2 (0 : ℝ) 0 ω.1 ω.2 - ∫ ω', mcMiniBatchGradLam f c ξHat 1
            2 (0 : ℝ) 0 ω'.1 ω'.2 ∂mcBatchMeasure 2 1 ξHat 1) ^ 2)
          ∂mcBatchMeasure 2 1 ξHat 1 ≤
        8 * mcVarFactor (1 / 2) 1 2 2 1 1 0 0 1 1 1 +
          8 * mcVarFactor (1 / 2) 1 2 2 1 1 0 0 1 1 1 := by
  intro X Xi ξHat f c
  have hconvX : convexHull ℝ X = Set.Icc (-1 : ℝ) 1 := (convex_Icc (-1 : ℝ) 1).convexHull_eq
  have hfeq : (fun y : ℝ ↦ y ^ 2 / 2) = fun y ↦ (1 / 2 : ℝ) • y ^ 2 :=
    funext fun y ↦ by rw [smul_eq_mul]; ring
  have hf_hd : ∀ (x : ℝ) (ζ : EuclideanSpace ℝ (Fin 1)),
      HasDerivAt (fun y : ℝ ↦ f y ζ) x x := fun x ζ ↦ by
    rw [show (fun y : ℝ ↦ f y ζ) = fun y ↦ (1 / 2 : ℝ) * y ^ 2 from
      funext fun y ↦ by dsimp [f]; ring]
    convert (hasDerivAt_pow 2 x).const_mul (1 / 2 : ℝ) using 1
    ring
  have hf_grad : ∀ (x : ℝ) (ζ : EuclideanSpace ℝ (Fin 1)),
      gradient (fun y ↦ f y ζ) x = x := fun x ζ ↦ by
    have hg : HasGradientAt (fun y ↦ f y ζ) x x := by
      refine (hf_hd x ζ).hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      simp [InnerProductSpace.toDual_apply_apply, RCLike.inner_apply, conj_trivial, mul_comm]
    exact hg.gradient
  have hsmooth : IsSmoothConvexObjective X Xi f := by
    refine ⟨Set.univ, isOpen_univ, convex_univ, Set.subset_univ _, fun _ _ ↦ ?_,
      fun _ _ ↦ ?_, fun x _ ↦ ?_⟩
    · dsimp [f]; rw [hfeq]
      exact ((contDiff_id.pow 2).const_smul (1 / 2 : ℝ)).contDiffOn
    · dsimp [f]; rw [hfeq]
      exact (Even.convexOn_pow (𝕜 := ℝ) (by decide : Even 2)).smul (by norm_num : (0 : ℝ) ≤ 1 / 2)
    · simp_rw [hf_grad x]; exact continuousOn_const
  have hcomp : IsCompactScenarioDecision X Xi :=
    ⟨isCompact_closedBall 0 1, ⟨0, Metric.mem_closedBall_self zero_le_one⟩,
      isCompact_Icc, ⟨0, by norm_num, by norm_num⟩⟩
  have hquad : HasQuadraticCostBounds Xi c (1 / 4) 1 := by
    refine ⟨by norm_num, one_pos, fun _ _ _ _ ↦ le_min (sq_nonneg _) zero_le_one,
      fun ξ hξ ζ hζ ↦ ?_, fun ξ _ ζ _ ↦ (min_le_left _ _).trans_eq (one_mul _).symm,
      fun ξ _ ↦ by dsimp [c]; rw [sub_self, norm_zero]; norm_num⟩
    have hξ1 : ‖ξ‖ ≤ 1 := by simpa [Xi, dist_zero_right] using hξ
    have hζ1 : ‖ζ‖ ≤ 1 := by simpa [Xi, dist_zero_right] using hζ
    have hnorm : ‖ξ - ζ‖ ≤ 2 := (norm_sub_le ξ ζ).trans (by linarith)
    have hsq : ‖ξ - ζ‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (ξ - ζ)]
    exact le_min (by nlinarith [sq_nonneg ‖ξ - ζ‖]) (by linarith)
  have hxi : ∀ k : Fin 2, ξHat k ∈ Xi := fun _ ↦ Metric.mem_closedBall_self zero_le_one
  have h0x : (0 : ℝ) ∈ X := ⟨by norm_num, by norm_num⟩
  have h0hull : (0 : ℝ) ∈ convexHull ℝ X := subset_convexHull ℝ X h0x
  have h1hull : (1 : ℝ) ∈ convexHull ℝ X := by rw [hconvX]; exact ⟨by norm_num, le_rfl⟩
  have hfx_bdd : ∀ x ∈ X, ∀ ζ, |f x ζ| ≤ 1 / 2 := fun x hx _ ↦ by
    have hx2 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
    dsimp [f]; rw [abs_le]; constructor <;> nlinarith [sq_nonneg x]
  have hM : unifLossNorm X Xi f = 1 / 2 := by
    rw [unifLossNorm_def]
    have hle : ∀ y ∈ convexHull ℝ X, ∀ ξ ∈ Xi, |f y ξ| ≤ 1 / 2 := fun y hy ξ _ ↦ by
      rw [hconvX] at hy; exact hfx_bdd y hy ξ
    have hbdd : BddAbove {r : ℝ | ∃ y ∈ convexHull ℝ X, ∃ ξ ∈ Xi, r = |f y ξ|} :=
      ⟨1 / 2, by rintro r ⟨y, hy, ξ, hξ, rfl⟩; exact hle y hy ξ hξ⟩
    refine le_antisymm
      (csSup_le ⟨1 / 2, 1, h1hull, 0, Metric.mem_closedBall_self zero_le_one,
        by dsimp [f]; norm_num⟩ ?_)
      (le_csSup hbdd ⟨1, h1hull, 0, Metric.mem_closedBall_self zero_le_one,
        by dsimp [f]; norm_num⟩)
    rintro r ⟨y, hy, ξ, hξ, rfl⟩
    exact hle y hy ξ hξ
  have hCc : maxCostOnXi Xi c = 1 := by
    rw [maxCostOnXi_def]
    let e1 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)
    have he1 : ‖e1‖ = 1 := by simp [e1, PiLp.norm_eq_of_L2]
    have hmem1 : e1 ∈ Xi := by dsimp [Xi]; rw [Metric.mem_closedBall, dist_zero_right, he1]
    have hmem2 : -e1 ∈ Xi := by
      dsimp [Xi]; rw [Metric.mem_closedBall, dist_zero_right, norm_neg, he1]
    have hc1 : c e1 (-e1) = 1 := by
      dsimp [c]
      rw [sub_neg_eq_add, ← two_smul ℝ e1, norm_smul, Real.norm_of_nonneg (by norm_num), he1]
      norm_num
    have hle_all : ∀ r ∈ {r : ℝ | ∃ ξ ∈ Xi, ∃ ζ ∈ Xi, r = c ξ ζ}, r ≤ 1 := by
      rintro r ⟨_, _, _, _, rfl⟩
      exact min_le_right _ _
    exact le_antisymm (csSup_le ⟨1, e1, hmem1, -e1, hmem2, hc1.symm⟩ hle_all)
      (le_csSup ⟨1, hle_all⟩ ⟨e1, hmem1, -e1, hmem2, hc1.symm⟩)
  have hgx_bdd : ∀ x ∈ X, ∀ ζ, ‖gradient (fun y ↦ f y ζ) x‖ ≤ 1 := fun x hx ζ ↦ by
    rw [hf_grad x ζ, Real.norm_eq_abs, abs_le]; exact ⟨hx.1, hx.2⟩
  have hf_meas : Measurable (fun ζ ↦ f (0 : ℝ) ζ) := measurable_const
  have hf_bdd : ∀ ζ, |f (0 : ℝ) ζ| ≤ 1 / 2 := hfx_bdd 0 h0x
  have hg_meas : ∀ k : Fin 2, AEStronglyMeasurable (fun ζ ↦ gradient (fun y ↦ f y ζ) (0 : ℝ))
      (gaussianCenterMeasure (ξHat k) 1) := fun _ ↦ by
    simp_rw [hf_grad 0]; exact aestronglyMeasurable_const
  have hg_bdd : ∀ ζ, ‖gradient (fun y ↦ f y ζ) (0 : ℝ)‖ ≤ 1 := hgx_bdd 0 h0x
  have hc_meas : ∀ k : Fin 2, Measurable (fun ζ ↦ c (ξHat k) ζ) := fun _ ↦ by
    dsimp [c]
    exact (((continuous_const.sub continuous_id).norm.pow 2).measurable).min measurable_const
  have hc_nonneg : ∀ k : Fin 2, ∀ ζ, 0 ≤ c (ξHat k) ζ := fun _ _ ↦
    le_min (sq_nonneg _) zero_le_one
  have hc_upp : ∀ k : Fin 2, ∀ ζ, c (ξHat k) ζ ≤ 1 * ‖ξHat k - ζ‖ ^ 2 := fun _ _ ↦
    (min_le_left _ _).trans_eq (one_mul _).symm
  have hc_amb : ∀ k : Fin 2, ∀ ζ, c (ξHat k) ζ ≤ 1 := fun _ _ ↦ min_le_right _ _
  have hvar := variance_mcMiniBatchGrad_le_of_cost_le (d := 1) (N := 2) (b := 2) (S := 1)
    (by norm_num) le_rfl le_rfl f c ξHat 1 1 2 one_pos (0 : ℝ) (lam := 0) le_rfl
    (M := 1 / 2) (C := 1) (Cc_amb := 1) (Lc := 1) zero_le_one
    hf_meas hf_bdd hg_meas hg_bdd hc_meas hc_nonneg hc_upp hc_amb
  exact ⟨hsmooth, hcomp, convex_Icc (-1 : ℝ) 1, hquad, hxi, h0x, h0hull, hM, hCc, hfx_bdd,
    hgx_bdd, hf_meas, hf_bdd, hg_meas, hg_bdd, hc_meas, hc_nonneg, hc_upp, hc_amb, hvar⟩

private lemma norm_integral_sub_le_of_l1 {Ω F : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {Y : Ω → F} (hY : Integrable Y P) (μ : F) : ‖(∫ ω, Y ω ∂P) - μ‖ ≤ ∫ ω, ‖Y ω - μ‖ ∂P := by
  conv_lhs => rhs; rw [← show ∫ _, μ ∂P = μ by rw [integral_const, probReal_univ, one_smul]]
  rw [← integral_sub hY (integrable_const μ)]; exact norm_integral_le_integral_norm _

private lemma variance_mcMiniBatchGradLam_memLp_of_ambient {d N b S : ℕ} (hb : 1 ≤ b)
    (hbN : b ≤ N) (hS : 1 ≤ S) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {X : Set E} {f : E → EuclideanSpace ℝ (Fin d) → ℝ}
    {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {M C μ Lc : ℝ}
    (hamb : HasAmbientGaussianBounds X f c M C μ Lc) (ξHat : Fin N → EuclideanSpace ℝ (Fin d))
    (ε σ ϱ : ℝ) (hε : 0 < ε) {x : E} (hx : x ∈ convexHull ℝ X) {lam : ℝ} (hlam : 0 ≤ lam) :
    MemLp (fun ω ↦ mcMiniBatchGradLam f c ξHat ε ϱ x lam ω.1 ω.2) 2 (mcBatchMeasure b S ξHat σ) ∧
      ∫ ω, (mcMiniBatchGradLam f c ξHat ε ϱ x lam ω.1 ω.2 - ∫ ω', mcMiniBatchGradLam f c ξHat ε
          ϱ x lam ω'.1 ω'.2 ∂mcBatchMeasure b S ξHat σ) ^ 2 ∂mcBatchMeasure b S ξHat σ ≤
        mcAmbientCostL2Bound M Lc σ ε lam d / ((b : ℝ) * S) +
          (if N ≤ 1 then 0 else (N - b : ℝ) / ((b : ℝ) * ((N : ℝ) - 1))) *
            mcAmbientCostMeanSqBound M Lc σ ε lam d := by
  let L2 := mcAmbientCostL2Bound M Lc σ ε lam d
  let R := Real.exp (2 * M / ε) * (1 + 2 * lam * Lc * σ ^ 2 / ε) ^ ((d : ℝ) / 2)
  let B := Real.sqrt L2 + R * (Lc * σ ^ 2 * d)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hLc, _, _⟩ := id hamb
  have hL2_nn : 0 ≤ L2 := by dsimp [L2]; rw [mcAmbientCostL2Bound_def]; positivity
  have hloc := fun k : Fin N ↦ localCost_l2_ambient hamb hx hε hlam (ξHat k) σ hS
  have hm_le : ∀ k : Fin N, ‖∫ ζk, mcLocalCostAvg f c ε x lam (ξHat k) ζk
      ∂mcLocalSampleMeasure S (ξHat k) σ‖ ≤ B := fun k ↦ by
    obtain ⟨hμ0, _, hY_mem, hY_var⟩ := hloc k
    let μ_k := ∫ ζ', c (ξHat k) ζ' ∂tiltedSamplingMeasure f c ε σ x lam (ξHat k)
    have hcs := integral_norm_le_sqrt_integral_norm_sq (hY_mem.sub (memLp_const μ_k))
    simp only [Real.norm_eq_abs, sq_abs] at hcs
    have hdiff := (norm_integral_sub_le_of_l1 (hY_mem.integrable one_le_two) μ_k).trans
      (hcs.trans (Real.sqrt_le_sqrt (hY_var.trans (div_le_self hL2_nn (by exact_mod_cast hS)))))
    rw [Real.norm_eq_abs] at hdiff ⊢
    linarith [abs_sub_abs_le_abs_sub (∫ ζk, mcLocalCostAvg f c ε x lam (ξHat k) ζk
      ∂mcLocalSampleMeasure S (ξHat k) σ) μ_k, abs_of_nonneg hμ0]
  have hmv := mcMiniBatchGradLam_var_of_loc hb hbN f c ξHat ε σ ϱ x lam
    (fun k ↦ (hloc k).2.2.1) (fun k ↦ (integral_norm_sq_sub_integral_le (hloc k).2.2.1 _).trans
      (by simpa only [Real.norm_eq_abs, sq_abs] using (hloc k).2.2.2)) hm_le
  have hB2 : B ^ 2 ≤ mcAmbientCostMeanSqBound M Lc σ ε lam d :=
    (by nlinarith [sq_nonneg (Real.sqrt L2 - R * (Lc * σ ^ 2 * d))] :
        B ^ 2 ≤ 2 * (Real.sqrt L2) ^ 2 + 2 * (R * (Lc * σ ^ 2 * d)) ^ 2).trans_eq
      (by rw [Real.sq_sqrt hL2_nn, mcAmbientCostMeanSqBound_def])
  exact ⟨hmv.1, hmv.2.trans (add_le_add (le_of_eq (by rw [div_div, mul_comm (S : ℝ)]))
    (mul_le_mul_of_nonneg_left hB2 (by simpa using mcVarFactor_second_nonneg hbN 1)))⟩

/-- **Repaired bound 2 (unbounded quadratic ambient cost)**: under pure `HasAmbientGaussianBounds`,
`mcMiniBatchGradLam` satisfies an explicit `O(1 / (b S)) + (N - b)/(b (N - 1)) * K₂` variance
bound valid for all `S ≥ 1` and `1 ≤ b ≤ N`. -/
theorem variance_mcMiniBatchGradLam_le_of_ambient {d N b S : ℕ} (hb : 1 ≤ b) (hbN : b ≤ N)
    (hS : 1 ≤ S) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {X : Set E} {f : E → EuclideanSpace ℝ (Fin d) → ℝ}
    {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {M C μ Lc : ℝ}
    (hamb : HasAmbientGaussianBounds X f c M C μ Lc) (ξHat : Fin N → EuclideanSpace ℝ (Fin d))
    (ε σ ϱ : ℝ) (hε : 0 < ε) {x : E} (hx : x ∈ convexHull ℝ X) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∫ ω, (mcMiniBatchGradLam f c ξHat ε ϱ x lam ω.1 ω.2 - ∫ ω', mcMiniBatchGradLam f c ξHat ε ϱ
        x lam ω'.1 ω'.2 ∂mcBatchMeasure b S ξHat σ) ^ 2 ∂mcBatchMeasure b S ξHat σ ≤
      mcAmbientCostL2Bound M Lc σ ε lam d / ((b : ℝ) * S) +
        (if N ≤ 1 then 0 else (N - b : ℝ) / ((b : ℝ) * ((N : ℝ) - 1))) *
          mcAmbientCostMeanSqBound M Lc σ ε lam d :=
  (variance_mcMiniBatchGradLam_memLp_of_ambient hb hbN hS hamb ξHat ε σ ϱ hε hx hlam).2

/-- **Repaired bound 2 (combined `(x, λ)` estimator under `HasAmbientGaussianBounds`)**. -/
theorem variance_mcMiniBatchGrad_le_of_ambient {d N b S : ℕ} (hb : 1 ≤ b) (hbN : b ≤ N)
    (hS : 1 ≤ S) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {X : Set E} {f : E → EuclideanSpace ℝ (Fin d) → ℝ}
    {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {M C μ Lc : ℝ}
    (hamb : HasAmbientGaussianBounds X f c M C μ Lc) (ξHat : Fin N → EuclideanSpace ℝ (Fin d))
    (ε σ ϱ : ℝ) (hε : 0 < ε) {x : E} (hx : x ∈ convexHull ℝ X) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∫ ω, (‖mcMiniBatchGradX f c ξHat ε x lam ω.1 ω.2 - ∫ ω', mcMiniBatchGradX f c ξHat ε x lam
          ω'.1 ω'.2 ∂mcBatchMeasure b S ξHat σ‖ ^ 2 + (mcMiniBatchGradLam f c ξHat ε ϱ x lam ω.1
          ω.2 - ∫ ω', mcMiniBatchGradLam f c ξHat ε ϱ x lam ω'.1 ω'.2
            ∂mcBatchMeasure b S ξHat σ) ^ 2) ∂mcBatchMeasure b S ξHat σ ≤
      8 * mcVarFactor M C N b S d lam μ Lc σ ε +
        (mcAmbientCostL2Bound M Lc σ ε lam d / ((b : ℝ) * S) +
          (if N ≤ 1 then 0 else (N - b : ℝ) / ((b : ℝ) * ((N : ℝ) - 1))) *
            mcAmbientCostMeanSqBound M Lc σ ε lam d) := by
  have := isProbabilityMeasure_mcBatchMeasure (S := S) hbN ξHat σ
  have hx_v := variance_mcMiniBatchGradX_memLp_of_ambient hb hbN hS hamb ξHat ε σ hε hx hlam
  have hl_v := variance_mcMiniBatchGradLam_memLp_of_ambient hb hbN hS hamb ξHat ε σ ϱ hε hx hlam
  exact variance_add_le hx_v.1 hl_v.1 hx_v.2 hl_v.2

end LemmaTwo

end Papers.arxiv_2607_11460

end
