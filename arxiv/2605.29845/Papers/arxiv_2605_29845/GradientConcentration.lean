module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiguo Zhang, Cheng Kui, Qian Ma, Dongrui
   Wu, "Local Differential Privacy via Dynamic Quantization in Distributed Online Stochastic
   Optimization", arXiv:2605.29845, https://arxiv.org/abs/2605.29845. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_29845.Defs
public import Papers.arxiv_2605_29845.GradientNet

import Papers.arxiv_2605_29845.StochasticSequences
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Uniform Empirical Gradient Concentration

Formalizes the sub-Gaussian/Hoeffding uniform-in-ball empirical gradient expectation bound
`expected_sup_ball_onlineLocalGrad_sub_sq_le` and deduces summability against `algoStepSize` for
polynomially growing ball radii (`summable_algoStepSize_mul_integral_ballGradErrorMajorant`),
replacing the invalid Step III conditional variance step in `arXiv:2605.29845`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `expected_sup_ball_onlineLocalGrad_sub_sq_le`: uniform-in-ball empirical gradient concentration
  bound over `Metric.closedBall 0 R`.
- `summable_algoStepSize_mul_integral_ballGradErrorMajorant`: summability of
  `algoStepSize lam0 nu t * ∫ ballGradErrorMajorant ... (R t)` for `1 / 2 < nu` and
  polynomially bounded radius schedule `R t`.

## Source correspondence

- `...tex`: Appendix Step III (line 807 conditional variance
  erratum and uniform-in-ball Hoeffding replacement).
-/

public section

namespace Papers.arxiv_2605_29845

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology NNReal

noncomputable section

section UniformBallConcentration

private lemma coord_sub_avg_tail_le {m d : ℕ} {Data Ω : Type*} [MeasurableSpace Data]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradf : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradL : Fin m → EuclideanSpace ℝ (Fin d) → Data → EuclideanSpace ℝ (Fin d)}
    {X : Fin m → ℕ → Ω → Data} {κ L d_l : ℝ}
    (hAssump2 : HasBoundedVarianceLipschitzGrad μ F gradF gradf gradL X κ L)
    (hAssump3 : HasBoundedGradL1 gradL d_l)
    (i : Fin m) (t : ℕ) (θp : EuclideanSpace ℝ (Fin d)) (ℓ : Fin d)
    {η : ℝ} (hη : 0 ≤ η) :
    μ.real {ω |
        η ≤ |(onlineLocalGrad gradL (fun j k ↦ X j k ω) i t θp - gradf i θp).ofLp ℓ|} ≤
      2 * Real.exp (-(((t : ℝ) + 1) * η ^ 2) / (8 * d_l ^ 2)) := by
  rcases hasBoundedVarianceLipschitzGrad_iff.mp hAssump2 with
    ⟨_, _, _, _, _, _, hX_meas, hX_ind, _, hgradL_meas, h_int, _, h_mean, _⟩
  rcases hasBoundedGradL1_iff.mp hAssump3 with ⟨hdl_pos, hdl_bound⟩
  let φ : Data → ℝ := fun data ↦ (gradL i θp data - gradf i θp).ofLp ℓ
  have hφ_meas : Measurable φ :=
    ((measurable_pi_apply ℓ).comp (WithLp.measurable_ofLp 2 (Fin d → ℝ))).comp
      (((hgradL_meas i).comp (measurable_const.prodMk measurable_id)).sub measurable_const)
  let Z : ℕ → Ω → ℝ := fun k ω ↦ φ (X i k ω)
  have hZ_ind : iIndepFun Z μ := (hX_ind i).comp (fun _ ↦ φ) (fun _ ↦ hφ_meas)
  have hnegZ_ind : iIndepFun (fun k ω ↦ -Z k ω) μ :=
    hZ_ind.comp (fun _ ↦ Neg.neg) (fun _ ↦ measurable_neg)
  have hZ_bnd : ∀ k ω, Z k ω ∈ Set.Icc (-(2 * d_l)) (2 * d_l) := by
    intro k ω
    have hnorm : |Z k ω| ≤ 2 * d_l := by
      refine (PiLp.norm_apply_le (gradL i θp (X i k ω) - gradf i θp) ℓ).trans ?_
      calc ‖gradL i θp (X i k ω) - gradf i θp‖
          ≤ ‖gradL i θp (X i k ω)‖ + ‖gradf i θp‖ := norm_sub_le _ _
        _ ≤ d_l + d_l := add_le_add
            ((norm_le_vecL1Norm _).trans (hdl_bound i (X i k ω) θp))
            (norm_gradf_le_dl hAssump2 hAssump3 i θp)
        _ = 2 * d_l := by ring
    exact abs_le.mp hnorm
  have hZ_mean : ∀ k, μ[Z k] = 0 := fun k ↦ by
    have hproj := (EuclideanSpace.proj (𝕜 := ℝ) ℓ).integral_comp_comm (h_int i k θp)
    have hsub : Z k = fun ω ↦
        (EuclideanSpace.proj (𝕜 := ℝ) ℓ) (gradL i θp (X i k ω)) -
        (EuclideanSpace.proj (𝕜 := ℝ) ℓ) (gradf i θp) := by
      ext ω; simp [Z, φ]
    rw [hsub, integral_sub ((EuclideanSpace.proj (𝕜 := ℝ) ℓ).integrable_comp (h_int i k θp))
      (integrable_const _)]
    have hproj' : ∫ ω, (EuclideanSpace.proj (𝕜 := ℝ) ℓ) (gradL i θp (X i k ω)) ∂μ =
        (EuclideanSpace.proj (𝕜 := ℝ) ℓ) (∫ ω, gradL i θp (X i k ω) ∂μ) := hproj
    rw [hproj', h_mean i k θp, integral_const]
    simp [Measure.real]
  let c₀ : ℝ≥0 := (‖2 * d_l - (-(2 * d_l))‖₊ / 2) ^ 2
  have hc₀_val : (c₀ : ℝ) = 4 * d_l ^ 2 := by
    simp only [c₀, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, coe_nnNorm,
      Real.norm_eq_abs]
    rw [show 2 * d_l - -(2 * d_l) = 4 * d_l by ring, abs_of_pos (by positivity)]
    ring
  have hZ_subG : ∀ k, HasSubgaussianMGF (Z k) c₀ μ := fun k ↦
    hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (hφ_meas.comp (hX_meas i k)).aemeasurable
      (ae_of_all _ (hZ_bnd k)) (hZ_mean k)
  have hnegZ_subG : ∀ k, HasSubgaussianMGF (fun ω ↦ -Z k ω) c₀ μ :=
    fun k ↦ (hZ_subG k).neg
  have havg_eq : ∀ ω,
      (onlineLocalGrad gradL (fun j k ↦ X j k ω) i t θp - gradf i θp).ofLp ℓ =
      (1 / ((t : ℝ) + 1)) * ∑ k ∈ Finset.range (t + 1), Z k ω := by
    intro ω
    have hconst : gradf i θp =
        ((1 / ((t : ℝ) + 1)) : ℝ) • ∑ _k ∈ Finset.range (t + 1), gradf i θp := by
      rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      have ht_ne : (t : ℝ) + 1 ≠ 0 := by positivity
      have heq : (1 / ((t : ℝ) + 1)) * ((t + 1 : ℕ) : ℝ) = 1 := by
        push_cast; field_simp [ht_ne]
      rw [heq, one_smul]
    conv_lhs => rw [hconst]
    rw [onlineLocalGrad_apply, ← smul_sub, ← Finset.sum_sub_distrib]
    simp [Z, φ]
  let eps : ℝ := ((t : ℝ) + 1) * η
  have heps_nn : 0 ≤ eps := mul_nonneg (by positivity) hη
  have hsub_union :
      {ω | η ≤ |(onlineLocalGrad gradL (fun j k ↦ X j k ω) i t θp - gradf i θp).ofLp ℓ|} ⊆
      {ω | eps ≤ ∑ k ∈ Finset.range (t + 1), Z k ω} ∪
      {ω | eps ≤ ∑ k ∈ Finset.range (t + 1), (-Z k ω)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    rw [havg_eq, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ((t : ℝ) + 1))] at hω
    have ht1 : (0 : ℝ) < (t : ℝ) + 1 := by positivity
    have hω' : eps ≤ |∑ k ∈ Finset.range (t + 1), Z k ω| := by
      have hm := mul_le_mul_of_nonneg_left hω ht1.le
      rwa [← mul_assoc, mul_one_div_cancel ht1.ne', one_mul] at hm
    rcases le_abs.mp hω' with hpos | hneg
    · exact Or.inl hpos
    · exact Or.inr (by simpa [Finset.sum_neg_distrib] using hneg)
  have hpos_tail := HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun hZ_ind
    (n := t + 1) (fun k _ ↦ hZ_subG k) heps_nn
  have hneg_tail := HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun hnegZ_ind
    (n := t + 1) (fun k _ ↦ hnegZ_subG k) heps_nn
  have hexp_eq : -eps ^ 2 / (2 * ((t + 1 : ℕ) : ℝ) * (c₀ : ℝ)) =
      -(((t : ℝ) + 1) * η ^ 2) / (8 * d_l ^ 2) := by
    rw [hc₀_val]
    dsimp [eps]
    push_cast
    have ht_ne : (t : ℝ) + 1 ≠ 0 := by positivity
    field_simp [ht_ne, hdl_pos.ne']
    ring
  calc μ.real {ω |
          η ≤ |(onlineLocalGrad gradL (fun j k ↦ X j k ω) i t θp - gradf i θp).ofLp ℓ|}
      ≤ μ.real ({ω | eps ≤ ∑ k ∈ Finset.range (t + 1), Z k ω} ∪
          {ω | eps ≤ ∑ k ∈ Finset.range (t + 1), (-Z k ω)}) :=
        measureReal_mono hsub_union
    _ ≤ μ.real {ω | eps ≤ ∑ k ∈ Finset.range (t + 1), Z k ω} +
          μ.real {ω | eps ≤ ∑ k ∈ Finset.range (t + 1), (-Z k ω)} :=
        measureReal_union_le _ _
    _ ≤ Real.exp (-eps ^ 2 / (2 * ((t + 1 : ℕ) : ℝ) * (c₀ : ℝ))) +
          Real.exp (-eps ^ 2 / (2 * ((t + 1 : ℕ) : ℝ) * (c₀ : ℝ))) :=
        add_le_add hpos_tail hneg_tail
    _ = 2 * Real.exp (-(((t : ℝ) + 1) * η ^ 2) / (8 * d_l ^ 2)) := by rw [hexp_eq, two_mul]

private lemma onlineLocalGrad_lipschitz {m d : ℕ} {Data : Type*}
    {gradL : Fin m → EuclideanSpace ℝ (Fin d) → Data → EuclideanSpace ℝ (Fin d)}
    {L : ℝ} (hLipL : ∀ i data θ₁ θ₂, ‖gradL i θ₁ data - gradL i θ₂ data‖ ≤ L * ‖θ₁ - θ₂‖)
    (x : Fin m → ℕ → Data) (i : Fin m) (t : ℕ)
    (θ θp : EuclideanSpace ℝ (Fin d)) :
    ‖onlineLocalGrad gradL x i t θ - onlineLocalGrad gradL x i t θp‖ ≤ L * ‖θ - θp‖ := by
  rw [onlineLocalGrad_apply, onlineLocalGrad_apply, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (by positivity), ← Finset.sum_sub_distrib]
  calc (1 / ((t : ℝ) + 1)) * ‖∑ k ∈ Finset.range (t + 1),
        (gradL i θ (x i k) - gradL i θp (x i k))‖
      ≤ (1 / ((t : ℝ) + 1)) * ∑ k ∈ Finset.range (t + 1),
          ‖gradL i θ (x i k) - gradL i θp (x i k)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (1 / ((t : ℝ) + 1)) * ∑ _k ∈ Finset.range (t + 1), (L * ‖θ - θp‖) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hLipL i (x i k) θ θp)
          (by positivity)
    _ = L * ‖θ - θp‖ := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        field_simp [(by positivity : ((t : ℝ) + 1) ≠ 0)]

private lemma ballGradErrorMajorant_le_of_good {m d : ℕ} {Data Ω : Type*}
    {gradf : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradL : Fin m → EuclideanSpace ℝ (Fin d) → Data → EuclideanSpace ℝ (Fin d)}
    {X : Fin m → ℕ → Ω → Data} {L : ℝ} (hL : 0 ≤ L)
    (hLipf : ∀ i θ₁ θ₂, ‖gradf i θ₁ - gradf i θ₂‖ ≤ L * ‖θ₁ - θ₂‖)
    (hLipL : ∀ i data θ₁ θ₂, ‖gradL i θ₁ data - gradL i θ₂ data‖ ≤ L * ‖θ₁ - θ₂‖)
    (i : Fin m) (t : ℕ) {R : ℝ} (hR : 0 ≤ R) {N : ℕ} (hN : 1 ≤ N)
    {η : ℝ} (hη_nn : 0 ≤ η) (ω : Ω)
    (hgood : ∀ θp ∈ ballNet d R N, ∀ ℓ : Fin d,
      |(onlineLocalGrad gradL (fun j k ↦ X j k ω) i t θp - gradf i θp).ofLp ℓ| < η) :
    ballGradErrorMajorant gradf gradL X i t R ω ≤
      2 * ((d : ℝ) * η ^ 2 + 4 * L ^ 2 * (Real.sqrt (d : ℝ) * R / N) ^ 2) := by
  let eps : ℝ := Real.sqrt (d : ℝ) * R / N
  rw [ballGradErrorMajorant_apply]
  refine ciSup_le fun θ ↦ ?_
  by_cases hθ : θ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R
  · rw [ciSup_pos hθ]
    obtain ⟨θp, hθp_mem, hθp_dist⟩ := exists_mem_ballNet_dist_le hR hN
      (by rw [← dist_zero_right]; exact Metric.mem_closedBall.mp hθ)
    have hcoord_lt := hgood θp hθp_mem
    have hnet_sq : ‖gradf i θp - onlineLocalGrad gradL (fun j k ↦ X j k ω) i t θp‖ ^ 2 ≤
        (d : ℝ) * η ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      calc ∑ ℓ : Fin d, ‖(gradf i θp -
              onlineLocalGrad gradL (fun j k ↦ X j k ω) i t θp).ofLp ℓ‖ ^ 2
          = ∑ ℓ : Fin d,
              |(onlineLocalGrad gradL (fun j k ↦ X j k ω) i t θp - gradf i θp).ofLp ℓ| ^ 2 :=
            Finset.sum_congr rfl fun ℓ _ ↦ by
              simp [Real.norm_eq_abs, abs_sub_comm]
        _ ≤ ∑ _ℓ : Fin d, η ^ 2 :=
            Finset.sum_le_sum fun ℓ _ ↦ sq_le_sq.mpr (by
              rw [abs_of_nonneg hη_nn, abs_abs]; exact (hcoord_lt ℓ).le)
        _ = (d : ℝ) * η ^ 2 := by simp
    have hlip_diff : ‖(gradf i θ - gradf i θp) -
        (onlineLocalGrad gradL (fun j k ↦ X j k ω) i t θ -
          onlineLocalGrad gradL (fun j k ↦ X j k ω) i t θp)‖ ≤ 2 * L * eps := by
      have h1 : ‖gradf i θ - gradf i θp‖ ≤ L * eps :=
        (hLipf i θ θp).trans (mul_le_mul_of_nonneg_left hθp_dist hL)
      have h2 : ‖onlineLocalGrad gradL (fun j k ↦ X j k ω) i t θ -
          onlineLocalGrad gradL (fun j k ↦ X j k ω) i t θp‖ ≤ L * eps :=
        (onlineLocalGrad_lipschitz hLipL _ i t θ θp).trans
          (mul_le_mul_of_nonneg_left hθp_dist hL)
      exact (norm_sub_le _ _).trans (by linarith)
    have htri : ‖gradf i θ - onlineLocalGrad gradL (fun j k ↦ X j k ω) i t θ‖ ≤
        ‖gradf i θp - onlineLocalGrad gradL (fun j k ↦ X j k ω) i t θp‖ + 2 * L * eps := by
      have heq : gradf i θ - onlineLocalGrad gradL (fun j k ↦ X j k ω) i t θ =
          (gradf i θp - onlineLocalGrad gradL (fun j k ↦ X j k ω) i t θp) +
            ((gradf i θ - gradf i θp) -
              (onlineLocalGrad gradL (fun j k ↦ X j k ω) i t θ -
                onlineLocalGrad gradL (fun j k ↦ X j k ω) i t θp)) := by abel
      rw [heq]
      exact (norm_add_le _ _).trans (add_le_add le_rfl hlip_diff)
    calc ‖gradf i θ - onlineLocalGrad gradL (fun j k ↦ X j k ω) i t θ‖ ^ 2
        ≤ (‖gradf i θp - onlineLocalGrad gradL (fun j k ↦ X j k ω) i t θp‖ +
            2 * L * eps) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ ≤ 2 * (‖gradf i θp - onlineLocalGrad gradL (fun j k ↦ X j k ω) i t θp‖ ^ 2 +
            (2 * L * eps) ^ 2) := by
          nlinarith [sq_nonneg
            (‖gradf i θp - onlineLocalGrad gradL (fun j k ↦ X j k ω) i t θp‖ - 2 * L * eps)]
      _ ≤ 2 * ((d : ℝ) * η ^ 2 + 4 * L ^ 2 * eps ^ 2) := by
          nlinarith [show (2 * L * eps) ^ 2 = 4 * L ^ 2 * eps ^ 2 by ring]
  · have hzero : (⨆ (_ : θ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R),
        ‖gradf i θ - onlineLocalGrad gradL (fun j k ↦ X j k ω) i t θ‖ ^ 2) = 0 := by
      simp [hθ]
    rw [hzero]
    positivity

/-- **Uniform-in-ball empirical gradient concentration bound** (replaces the invalid Step III
conditional variance bound at Appendix line 807 of the source paper). -/
theorem expected_sup_ball_onlineLocalGrad_sub_sq_le {m d : ℕ} {Data Ω : Type*}
    [MeasurableSpace Data] {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradf : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradL : Fin m → EuclideanSpace ℝ (Fin d) → Data → EuclideanSpace ℝ (Fin d)}
    {X : Fin m → ℕ → Ω → Data} {κ L d_l : ℝ}
    (hAssump2 : HasBoundedVarianceLipschitzGrad μ F gradF gradf gradL X κ L)
    (hAssump3 : HasBoundedGradL1 gradL d_l)
    (i : Fin m) (t : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    ∫ ω, ballGradErrorMajorant gradf gradL X i t R ω ∂μ ≤
      (16 * (d : ℝ) * d_l ^ 2 *
        Real.log (2 * (d : ℝ) *
          (2 * R * Real.sqrt (d : ℝ) * Real.sqrt ((t : ℝ) + 1) + 3) ^ d *
          ((t : ℝ) + 2) ^ 2 + 1) +
        8 * L ^ 2 + 4 * d_l ^ 2) / ((t : ℝ) + 1) := by
  rcases hasBoundedVarianceLipschitzGrad_iff.mp hAssump2 with
    ⟨_, hL, _, _, hLipf, hLipL, hX_meas, _, _, hgradL_meas, _, _, _, _⟩
  rcases hasBoundedGradL1_iff.mp hAssump3 with ⟨hdl_pos, _⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · have hzero : ballGradErrorMajorant gradf gradL X i t R = fun _ ↦ 0 := by
      ext ω
      have hsub0 : ∀ θ : EuclideanSpace ℝ (Fin 0),
          ‖gradf i θ - onlineLocalGrad gradL (fun j k ↦ X j k ω) i t θ‖ ^ 2 = 0 := fun θ ↦ by
        simp [EuclideanSpace.norm_eq]
      have h0_nn : 0 ≤ ballGradErrorMajorant gradf gradL X i t R ω :=
        (sq_nonneg _).trans (norm_sub_onlineLocalGrad_sq_le_ballGradErrorMajorant
          hAssump2 hAssump3 i t (θ := (0 : EuclideanSpace ℝ (Fin 0))) (by simp [hR]) ω)
      refine le_antisymm ?_ h0_nn
      rw [ballGradErrorMajorant_apply]
      refine ciSup_le fun θ ↦ ?_
      by_cases hθ : θ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 0)) R
      · rw [ciSup_pos hθ, hsub0]
      · simp [hθ]
    rw [hzero, integral_zero]
    simp only [Nat.cast_zero, mul_zero, zero_mul, zero_add]
    positivity
  · let N : ℕ := max 1 ⌈R * Real.sqrt (d : ℝ) * Real.sqrt ((t : ℝ) + 1)⌉₊
    have hN_ge : 1 ≤ N := le_max_left _ _
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_ge
    let eps : ℝ := Real.sqrt (d : ℝ) * R / N
    have heps_nn : 0 ≤ eps := by positivity
    have heps_le : eps ≤ 1 / Real.sqrt ((t : ℝ) + 1) := by
      have hceil : R * Real.sqrt (d : ℝ) * Real.sqrt ((t : ℝ) + 1) ≤ (N : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
      have hsq_pos : 0 < Real.sqrt ((t : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
      dsimp [eps]
      rw [div_le_div_iff₀ hN_pos hsq_pos, one_mul]
      linarith
    have heps_sq_le : eps ^ 2 ≤ 1 / ((t : ℝ) + 1) := by
      calc eps ^ 2 ≤ (1 / Real.sqrt ((t : ℝ) + 1)) ^ 2 :=
            pow_le_pow_left₀ heps_nn heps_le 2
        _ = 1 / ((t : ℝ) + 1) := by
            rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
    have hN_bound : 2 * (N : ℝ) + 1 ≤
        2 * R * Real.sqrt (d : ℝ) * Real.sqrt ((t : ℝ) + 1) + 3 := by
      have hx_nn : 0 ≤ R * Real.sqrt (d : ℝ) * Real.sqrt ((t : ℝ) + 1) := by positivity
      by_cases hle1 : ⌈R * Real.sqrt (d : ℝ) * Real.sqrt ((t : ℝ) + 1)⌉₊ ≤ 1
      · have hN1 : N = 1 := max_eq_left hle1
        rw [hN1]; norm_num; linarith
      · push Not at hle1
        have hN_eq : N = ⌈R * Real.sqrt (d : ℝ) * Real.sqrt ((t : ℝ) + 1)⌉₊ := max_eq_right hle1.le
        rw [hN_eq]
        have hceil := Nat.ceil_lt_add_one hx_nn
        linarith
    let A0 : ℝ := 2 * (d : ℝ) * ((2 * (N : ℝ) + 1) ^ d) * ((t : ℝ) + 2) ^ 2 + 1
    let A1 : ℝ := 2 * (d : ℝ) *
      (2 * R * Real.sqrt (d : ℝ) * Real.sqrt ((t : ℝ) + 1) + 3) ^ d * ((t : ℝ) + 2) ^ 2 + 1
    have hA0_gt1 : 1 < A0 := by
      have hd_pos_r : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
      have hpow_pos : 0 < (2 * (N : ℝ) + 1) ^ d := by positivity
      have ht2_pos : 0 < ((t : ℝ) + 2) ^ 2 := by positivity
      have hterm : 0 < 2 * (d : ℝ) * ((2 * (N : ℝ) + 1) ^ d) * ((t : ℝ) + 2) ^ 2 := by positivity
      dsimp [A0]; linarith
    have hA0_le_A1 : A0 ≤ A1 := by
      dsimp [A0, A1]
      gcongr
    let η : ℝ := Real.sqrt (8 * d_l ^ 2 * Real.log A0 / ((t : ℝ) + 1))
    have hη_nn : 0 ≤ η := Real.sqrt_nonneg _
    have hη_sq : η ^ 2 = 8 * d_l ^ 2 * Real.log A0 / ((t : ℝ) + 1) :=
      Real.sq_sqrt (div_nonneg (mul_nonneg (by positivity)
        (Real.log_nonneg hA0_gt1.le)) (by positivity))
    let net := ballNet d R N
    let bad : EuclideanSpace ℝ (Fin d) → Fin d → Set Ω := fun θp ℓ ↦
      {ω | η ≤ |(onlineLocalGrad gradL (fun j k ↦ X j k ω) i t θp - gradf i θp).ofLp ℓ|}
    let B : Set Ω := ⋃ θp ∈ net, ⋃ ℓ : Fin d, bad θp ℓ
    have hbad_meas : ∀ θp ℓ, MeasurableSet (bad θp ℓ) := fun θp ℓ ↦ by
      have hsum : Measurable (fun ω ↦ ∑ k ∈ Finset.range (t + 1), gradL i θp (X i k ω)) :=
        Finset.measurable_sum _ fun k _ ↦
          (hgradL_meas i).comp (measurable_const.prodMk (hX_meas i k))
      have havg : Measurable (fun ω ↦ onlineLocalGrad gradL (fun j k ↦ X j k ω) i t θp) := by
        simp_rw [onlineLocalGrad_apply]
        exact hsum.const_smul (1 / ((t : ℝ) + 1))
      have hm : Measurable (fun ω ↦
          |(onlineLocalGrad gradL (fun j k ↦ X j k ω) i t θp - gradf i θp).ofLp ℓ|) :=
        (((measurable_pi_apply ℓ).comp (WithLp.measurable_ofLp 2 (Fin d → ℝ))).comp
          (havg.sub measurable_const)).norm
      exact measurableSet_le measurable_const hm
    have hB_meas : MeasurableSet B :=
      Finset.measurableSet_biUnion net fun θp _ ↦ MeasurableSet.iUnion (hbad_meas θp)
    have hB_prob : μ.real B ≤ 1 / ((t : ℝ) + 2) ^ 2 := by
      have hunion : B = ⋃ p ∈ (net ×ˢ (Finset.univ : Finset (Fin d))), bad p.1 p.2 := by
        ext ω
        simp [B, bad]
      rw [hunion]
      have hsum_le := measureReal_biUnion_finset_le (μ := μ)
        (net ×ˢ (Finset.univ : Finset (Fin d))) (fun p ↦ bad p.1 p.2)
      have hterm_le : ∀ p ∈ net ×ˢ (Finset.univ : Finset (Fin d)),
          μ.real (bad p.1 p.2) ≤ 2 / A0 := fun p _ ↦ by
        have htail := coord_sub_avg_tail_le hAssump2 hAssump3 i t p.1 p.2 hη_nn
        have hexp : Real.exp (-(((t : ℝ) + 1) * η ^ 2) / (8 * d_l ^ 2)) = A0⁻¹ := by
          have harg : -(((t : ℝ) + 1) * η ^ 2) / (8 * d_l ^ 2) = -Real.log A0 := by
            rw [hη_sq]
            have ht_ne : (t : ℝ) + 1 ≠ 0 := by positivity
            field_simp [ht_ne, hdl_pos.ne']
          rw [harg, Real.exp_neg, Real.exp_log (lt_trans zero_lt_one hA0_gt1)]
        rw [hexp, ← div_eq_mul_inv] at htail
        exact htail
      calc μ.real (⋃ p ∈ net ×ˢ Finset.univ, bad p.1 p.2)
          ≤ ∑ p ∈ net ×ˢ (Finset.univ : Finset (Fin d)), μ.real (bad p.1 p.2) := hsum_le
        _ ≤ ∑ _p ∈ net ×ˢ (Finset.univ : Finset (Fin d)), (2 / A0) :=
            Finset.sum_le_sum hterm_le
        _ = ((net ×ˢ (Finset.univ : Finset (Fin d))).card : ℝ) * (2 / A0) := by simp
        _ ≤ ((2 * N + 1) ^ d * d : ℝ) * (2 / A0) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [Finset.card_product, Finset.card_fin, Nat.cast_mul]
            exact mul_le_mul_of_nonneg_right
              (by exact_mod_cast card_ballNet_le d R N) (Nat.cast_nonneg d)
        _ ≤ 1 / ((t : ℝ) + 2) ^ 2 := by
            have hA0_ge : 2 * (d : ℝ) * ((2 * (N : ℝ) + 1) ^ d) * ((t : ℝ) + 2) ^ 2 ≤ A0 := by
              dsimp [A0]; linarith
            have hA0_pos : 0 < A0 := lt_trans zero_lt_one hA0_gt1
            have hden_pos : 0 < ((t : ℝ) + 2) ^ 2 := by positivity
            rw [mul_div_assoc', div_le_div_iff₀ hA0_pos hden_pos, one_mul]
            calc ((2 * (N : ℝ) + 1) ^ d * (d : ℝ) * 2) * ((t : ℝ) + 2) ^ 2
                = 2 * (d : ℝ) * ((2 * (N : ℝ) + 1) ^ d) * ((t : ℝ) + 2) ^ 2 := by ring
              _ ≤ A0 := hA0_ge
    have hgood_bound : ∀ ω ∈ Bᶜ,
        ballGradErrorMajorant gradf gradL X i t R ω ≤
          2 * ((d : ℝ) * η ^ 2 + 4 * L ^ 2 * eps ^ 2) := by
      intro ω hω
      refine ballGradErrorMajorant_le_of_good hL.le hLipf hLipL i t hR hN_ge hη_nn ω ?_
      intro θp hθp_mem ℓ
      by_contra hge
      push Not at hge
      exact hω (Set.mem_biUnion hθp_mem (Set.mem_iUnion.mpr ⟨ℓ, hge⟩))
    have hint := integrable_ballGradErrorMajorant hAssump2 hAssump3 i t hR
    have hsplit : ∫ ω, ballGradErrorMajorant gradf gradL X i t R ω ∂μ =
        (∫ ω in B, ballGradErrorMajorant gradf gradL X i t R ω ∂μ) +
          ∫ ω in Bᶜ, ballGradErrorMajorant gradf gradL X i t R ω ∂μ :=
      (integral_add_compl hB_meas hint).symm
    have hint_B : ∫ ω in B, ballGradErrorMajorant gradf gradL X i t R ω ∂μ ≤
        (4 * d_l ^ 2) / ((t : ℝ) + 1) := by
      have h1 : ∫ ω in B, ballGradErrorMajorant gradf gradL X i t R ω ∂μ ≤
          ∫ _ω in B, (2 * d_l) ^ 2 ∂μ :=
        setIntegral_mono_on hint.integrableOn (integrable_const ((2 * d_l) ^ 2)).integrableOn
          hB_meas fun ω _ ↦ (ballGradErrorMajorant_le hAssump2 hAssump3 i t hR ω).2
      rw [setIntegral_const, smul_eq_mul] at h1
      have h2 : μ.real B * (2 * d_l) ^ 2 ≤ (1 / ((t : ℝ) + 2) ^ 2) * (4 * d_l ^ 2) :=
        mul_le_mul hB_prob (by nlinarith) (by positivity) (by positivity)
      have h3 : (1 / ((t : ℝ) + 2) ^ 2) * (4 * d_l ^ 2) ≤ (4 * d_l ^ 2) / ((t : ℝ) + 1) := by
        rw [one_div_mul_eq_div]
        refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
        nlinarith [show (0 : ℝ) ≤ (t : ℝ) by positivity]
      exact h1.trans (h2.trans h3)
    have hint_Bc : ∫ ω in Bᶜ, ballGradErrorMajorant gradf gradL X i t R ω ∂μ ≤
        2 * ((d : ℝ) * η ^ 2 + 4 * L ^ 2 * eps ^ 2) := by
      have h1 : ∫ ω in Bᶜ, ballGradErrorMajorant gradf gradL X i t R ω ∂μ ≤
          ∫ _ω in Bᶜ, 2 * ((d : ℝ) * η ^ 2 + 4 * L ^ 2 * eps ^ 2) ∂μ :=
        setIntegral_mono_on hint.integrableOn (integrable_const _).integrableOn
          hB_meas.compl hgood_bound
      rw [setIntegral_const, smul_eq_mul] at h1
      have hprob_Bc : μ.real Bᶜ ≤ 1 := measureReal_le_one
      exact h1.trans (mul_le_of_le_one_left (by positivity) hprob_Bc)
    have hlog_le : Real.log A0 ≤ Real.log A1 :=
      Real.log_le_log (lt_trans zero_lt_one hA0_gt1) hA0_le_A1
    calc ∫ ω, ballGradErrorMajorant gradf gradL X i t R ω ∂μ
        = (∫ ω in B, ballGradErrorMajorant gradf gradL X i t R ω ∂μ) +
            ∫ ω in Bᶜ, ballGradErrorMajorant gradf gradL X i t R ω ∂μ := hsplit
      _ ≤ (4 * d_l ^ 2) / ((t : ℝ) + 1) + 2 * ((d : ℝ) * η ^ 2 + 4 * L ^ 2 * eps ^ 2) :=
          add_le_add hint_B hint_Bc
      _ ≤ (4 * d_l ^ 2) / ((t : ℝ) + 1) +
            2 * ((d : ℝ) * (8 * d_l ^ 2 * Real.log A1 / ((t : ℝ) + 1)) +
              4 * L ^ 2 * (1 / ((t : ℝ) + 1))) := by
          rw [hη_sq]
          gcongr
      _ = (16 * (d : ℝ) * d_l ^ 2 * Real.log A1 + 8 * L ^ 2 + 4 * d_l ^ 2) /
            ((t : ℝ) + 1) := by
          ring

/-- Summability of `algoStepSize lam0 nu t * ∫ ballGradErrorMajorant ... (R t)` for `1 / 2 < nu`
and any polynomially bounded radius schedule `R t ≤ K * (t + 1) ^ p`. -/
theorem summable_algoStepSize_mul_integral_ballGradErrorMajorant {m d : ℕ} {Data Ω : Type*}
    [MeasurableSpace Data] {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradf : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradL : Fin m → EuclideanSpace ℝ (Fin d) → Data → EuclideanSpace ℝ (Fin d)}
    {X : Fin m → ℕ → Ω → Data} {κ L d_l : ℝ}
    (hAssump2 : HasBoundedVarianceLipschitzGrad μ F gradF gradf gradL X κ L)
    (hAssump3 : HasBoundedGradL1 gradL d_l)
    (i : Fin m) {R : ℕ → ℝ} (hR_nn : ∀ t, 0 ≤ R t)
    (hR_poly : ∃ K ≥ 0, ∃ p : ℕ, ∀ t, R t ≤ K * ((t : ℝ) + 1) ^ p)
    (lam0 : ℝ) {nu : ℝ} (hnu : 1 / 2 < nu) :
    Summable (fun t ↦
      algoStepSize lam0 nu t * ∫ ω, ballGradErrorMajorant gradf gradL X i t (R t) ω ∂μ) := by
  have hL_pos : 0 < L := (hasBoundedVarianceLipschitzGrad_iff.mp hAssump2).2.1
  have hdl_pos : 0 < d_l := (hasBoundedGradL1_iff.mp hAssump3).1
  obtain ⟨K, hK_nn, p, hR_le⟩ := hR_poly
  let q : ℕ := d * (p + 1) + 2
  let M : ℝ := 2 * (d : ℝ) * (2 * K * Real.sqrt (d : ℝ) + 3) ^ d * 4 + 1
  have hM_ge1 : 1 ≤ M := by
    dsimp [M]
    linarith [show 0 ≤ 2 * (d : ℝ) * (2 * K * Real.sqrt (d : ℝ) + 3) ^ d * 4 by positivity]
  let α : ℝ := (1 / 4 : ℝ) / ((q : ℝ) + 1)
  have hα_pos : 0 < α := by dsimp [α]; positivity
  let C₁ : ℝ := 16 * (d : ℝ) * d_l ^ 2 * (M ^ α / α)
  let C₂ : ℝ := 8 * L ^ 2 + 4 * d_l ^ 2
  have hC₁_nn : 0 ≤ C₁ := by dsimp [C₁]; positivity
  have hC₂_nn : 0 ≤ C₂ := by dsimp [C₂]; positivity
  have hbase_sum :
      Summable (fun t ↦ (|lam0| * (C₁ + C₂)) * polyStepSize 1 1 (nu + 3 / 4) t) :=
    ((summable_polyStepSize_iff one_pos one_pos).mpr (by linarith)).mul_left _
  refine Summable.of_norm_bounded hbase_sum fun t ↦ ?_
  let s : ℝ := (t : ℝ) + 1
  have hs_ge1 : 1 ≤ s := by dsimp [s]; linarith [show (0 : ℝ) ≤ t by positivity]
  have hs_pos : 0 < s := by positivity
  have hRt_nn : 0 ≤ R t := hR_nn t
  have hint_nn : 0 ≤ ∫ ω, ballGradErrorMajorant gradf gradL X i t (R t) ω ∂μ :=
    integral_nonneg fun ω ↦ (ballGradErrorMajorant_le hAssump2 hAssump3 i t (hR_nn t) ω).1
  have hint_le := expected_sup_ball_onlineLocalGrad_sub_sq_le hAssump2 hAssump3 i t (hR_nn t)
  have hsqrt_le : Real.sqrt s ≤ s := by
    nlinarith [Real.sqrt_nonneg s, Real.sq_sqrt hs_pos.le]
  have hlin_le : 2 * R t * Real.sqrt (d : ℝ) * Real.sqrt s + 3 ≤
      (2 * K * Real.sqrt (d : ℝ) + 3) * s ^ (p + 1) := by
    have h1 : 2 * R t * Real.sqrt (d : ℝ) * Real.sqrt s ≤
        (2 * K * Real.sqrt (d : ℝ)) * s ^ (p + 1) := by
      calc 2 * R t * Real.sqrt (d : ℝ) * Real.sqrt s
          ≤ 2 * (K * s ^ p) * Real.sqrt (d : ℝ) * s := by gcongr; exact hR_le t
        _ = (2 * K * Real.sqrt (d : ℝ)) * s ^ (p + 1) := by rw [pow_succ]; ring
    have h3 : 3 ≤ 3 * s ^ (p + 1) := by
      have : 1 ≤ s ^ (p + 1) := one_le_pow₀ hs_ge1
      linarith
    linarith
  have ht2_le : ((t : ℝ) + 2) ^ 2 ≤ 4 * s ^ 2 := by
    have : (t : ℝ) + 2 ≤ 2 * s := by dsimp [s]; linarith
    nlinarith [show (0 : ℝ) ≤ (t : ℝ) + 2 by positivity]
  have harg_le : 2 * (d : ℝ) * (2 * R t * Real.sqrt (d : ℝ) * Real.sqrt s + 3) ^ d *
      ((t : ℝ) + 2) ^ 2 + 1 ≤ M * s ^ q := by
    have hp1_le : (2 * R t * Real.sqrt (d : ℝ) * Real.sqrt s + 3) ^ d ≤
        (2 * K * Real.sqrt (d : ℝ) + 3) ^ d * s ^ (d * (p + 1)) := by
      calc (2 * R t * Real.sqrt (d : ℝ) * Real.sqrt s + 3) ^ d
          ≤ ((2 * K * Real.sqrt (d : ℝ) + 3) * s ^ (p + 1)) ^ d :=
            pow_le_pow_left₀ (by positivity) hlin_le d
        _ = (2 * K * Real.sqrt (d : ℝ) + 3) ^ d * s ^ (d * (p + 1)) := by
            rw [mul_pow, ← pow_mul]; ring_nf
    have hs_q : 1 ≤ s ^ q := one_le_pow₀ hs_ge1
    calc 2 * (d : ℝ) * (2 * R t * Real.sqrt (d : ℝ) * Real.sqrt s + 3) ^ d *
            ((t : ℝ) + 2) ^ 2 + 1
        ≤ 2 * (d : ℝ) * ((2 * K * Real.sqrt (d : ℝ) + 3) ^ d * s ^ (d * (p + 1))) *
            (4 * s ^ 2) + 1 := by gcongr
      _ = 2 * (d : ℝ) * (2 * K * Real.sqrt (d : ℝ) + 3) ^ d * 4 * s ^ q + 1 := by
          dsimp [q]; rw [pow_add]; ring
      _ ≤ M * s ^ q := by dsimp [M]; nlinarith
  have harg_pos : 0 < 2 * (d : ℝ) * (2 * R t * Real.sqrt (d : ℝ) * Real.sqrt s + 3) ^ d *
      ((t : ℝ) + 2) ^ 2 + 1 := by positivity
  have hlog_le : Real.log (2 * (d : ℝ) * (2 * R t * Real.sqrt (d : ℝ) * Real.sqrt s + 3) ^ d *
      ((t : ℝ) + 2) ^ 2 + 1) ≤ (M ^ α / α) * s ^ (1 / 4 : ℝ) := by
    have h1 := Real.log_le_log harg_pos harg_le
    have hy_ge1 : 1 ≤ M * s ^ q :=
      (one_mul (1 : ℝ)).symm.trans_le
        (mul_le_mul hM_ge1 (one_le_pow₀ (n := q) hs_ge1) zero_le_one (by positivity))
    have hyα_pos : 0 < (M * s ^ q) ^ α := Real.rpow_pos_of_pos (by positivity) α
    have hlog_rpow : α * Real.log (M * s ^ q) ≤ (M * s ^ q) ^ α := by
      rw [← Real.log_rpow (by positivity)]
      exact (Real.log_le_sub_one_of_pos hyα_pos).trans (by linarith)
    have h2 : Real.log (M * s ^ q) ≤ (M * s ^ q) ^ α / α := (le_div_iff₀' hα_pos).mpr hlog_rpow
    have hpow_le : (M * s ^ q) ^ α ≤ M ^ α * s ^ (1 / 4 : ℝ) := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast s q,
        ← Real.rpow_mul hs_pos.le]
      have hqα : (q : ℝ) * α ≤ 1 / 4 := by
        dsimp [α]
        rw [mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < (q : ℝ) + 1)]
        linarith
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hs_ge1 hqα) (Real.rpow_nonneg (by positivity) α)
    calc Real.log (2 * (d : ℝ) * (2 * R t * Real.sqrt (d : ℝ) * Real.sqrt s + 3) ^ d *
            ((t : ℝ) + 2) ^ 2 + 1)
        ≤ Real.log (M * s ^ q) := h1
      _ ≤ (M * s ^ q) ^ α / α := h2
      _ ≤ (M ^ α * s ^ (1 / 4 : ℝ)) / α := div_le_div_of_nonneg_right hpow_le hα_pos.le
      _ = (M ^ α / α) * s ^ (1 / 4 : ℝ) := by ring
  have hs_quarter : 1 ≤ s ^ (1 / 4 : ℝ) := Real.one_le_rpow hs_ge1 (by norm_num)
  have hint_s : ∫ ω, ballGradErrorMajorant gradf gradL X i t (R t) ω ∂μ ≤
      (C₁ + C₂) * s ^ (1 / 4 : ℝ) / s := by
    have hnum1 : 16 * (d : ℝ) * d_l ^ 2 *
          Real.log (2 * (d : ℝ) * (2 * R t * Real.sqrt (d : ℝ) * Real.sqrt s + 3) ^ d *
            ((t : ℝ) + 2) ^ 2 + 1) + 8 * L ^ 2 + 4 * d_l ^ 2 ≤
        16 * (d : ℝ) * d_l ^ 2 * ((M ^ α / α) * s ^ (1 / 4 : ℝ)) + C₂ := by
      rw [add_assoc]
      exact add_le_add (mul_le_mul_of_nonneg_left hlog_le (by positivity)) le_rfl
    have hnum2 : 16 * (d : ℝ) * d_l ^ 2 * ((M ^ α / α) * s ^ (1 / 4 : ℝ)) + C₂ ≤
        C₁ * s ^ (1 / 4 : ℝ) + C₂ * s ^ (1 / 4 : ℝ) := by
      refine add_le_add (le_of_eq (by dsimp [C₁]; ring)) ?_
      exact le_mul_of_one_le_right hC₂_nn hs_quarter
    calc ∫ ω, ballGradErrorMajorant gradf gradL X i t (R t) ω ∂μ
        ≤ (16 * (d : ℝ) * d_l ^ 2 * ((M ^ α / α) * s ^ (1 / 4 : ℝ)) + C₂) / s :=
          hint_le.trans (div_le_div_of_nonneg_right hnum1 hs_pos.le)
      _ ≤ (C₁ * s ^ (1 / 4 : ℝ) + C₂ * s ^ (1 / 4 : ℝ)) / s :=
          div_le_div_of_nonneg_right hnum2 hs_pos.le
      _ = (C₁ + C₂) * s ^ (1 / 4 : ℝ) / s := by ring
  have hstep_pos : 0 < s ^ nu := Real.rpow_pos_of_pos hs_pos nu
  have hnorm_eq : ‖algoStepSize lam0 nu t *
      ∫ ω, ballGradErrorMajorant gradf gradL X i t (R t) ω ∂μ‖ =
      (|lam0| / s ^ nu) * ∫ ω, ballGradErrorMajorant gradf gradL X i t (R t) ω ∂μ := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hint_nn, algoStepSize_apply, abs_div,
      abs_of_pos hstep_pos]
  rw [hnorm_eq]
  calc (|lam0| / s ^ nu) * ∫ ω, ballGradErrorMajorant gradf gradL X i t (R t) ω ∂μ
      ≤ (|lam0| / s ^ nu) * ((C₁ + C₂) * s ^ (1 / 4 : ℝ) / s) :=
        mul_le_mul_of_nonneg_left hint_s (div_nonneg (abs_nonneg _) hstep_pos.le)
    _ = (|lam0| * (C₁ + C₂)) * polyStepSize 1 1 (nu + 3 / 4) t := by
        rw [polyStepSize_apply]
        have heq_rpow : s ^ (nu + 3 / 4) * s ^ (1 / 4 : ℝ) = s ^ nu * s := by
          rw [← Real.rpow_add hs_pos, ← Real.rpow_add_one hs_pos.ne']
          congr 1; ring
        have hs14_ne : s ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hs_pos (1 / 4 : ℝ)).ne'
        have hsn34_ne : s ^ (nu + 3 / 4) ≠ 0 := (Real.rpow_pos_of_pos hs_pos (nu + 3 / 4)).ne'
        calc (|lam0| / s ^ nu) * ((C₁ + C₂) * s ^ (1 / 4 : ℝ) / s)
            = (|lam0| * (C₁ + C₂)) * (s ^ (1 / 4 : ℝ) / (s ^ nu * s)) := by
                field_simp [(Real.rpow_pos_of_pos hs_pos nu).ne', hs_pos.ne']
          _ = (|lam0| * (C₁ + C₂)) * (s ^ (1 / 4 : ℝ) / (s ^ (nu + 3 / 4) * s ^ (1 / 4 : ℝ))) :=
              by rw [heq_rpow]
          _ = (|lam0| * (C₁ + C₂)) * (1 / s ^ (nu + 3 / 4)) := by
              field_simp [hs14_ne, hsn34_ne]

end UniformBallConcentration

end

end Papers.arxiv_2605_29845
