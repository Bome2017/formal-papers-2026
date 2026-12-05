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
public import Papers.arxiv_2605_29845.StochasticSequences
public import Papers.arxiv_2605_29845.GraphConsensus
public import Papers.arxiv_2605_29845.QuantizerMoments
public import Papers.arxiv_2605_29845.ConsensusNorms
public import Papers.arxiv_2605_29845.ConsensusCondExp
public import Papers.arxiv_2605_29845.ConvergenceSteps
public import Papers.arxiv_2605_29845.GradientNet
public import Papers.arxiv_2605_29845.GradientConcentration

import PaperLib.Optimization.NonlinearProgramming.MeritFunction
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Smooth Convex Descent, Tracker Error Decomposition, and Initial-Ball Localization

Provides auxiliary smoothness/convexity optimality lemmas, the weighted average recursion
decomposition (`agentAvgTheta_succ_decomp`), polynomial initial-ball iterate growth bounds
(`exists_norm_theta_le_on_init_ball`), and pathwise gradient-error bounds for Step III of Theorem 1
in `arXiv:2605.29845`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `norm_gradF_le_dl`, `norm_gradF_sub_le`, `descent_global_sub_le`, `abs_sub_objective_le`,
  `gradF_eq_zero_of_isMinOn`, `sub_min_objective_le_norm_sq`, `isMinOn_of_convexOn_gradF_eq_zero`:
  global smoothness and convexity optimality bounds for `F` via `MeritFunction`.
- `trackerScalarErr`, `trackerVecErr`, `abs_trackerScalarErr_le`, `norm_trackerVecErr_sq_le`,
  `agentAvgTheta_succ_decomp`: tracker inverse error decomposition `(782)–(786)`.
- `exists_norm_theta_le_on_init_ball`: polynomial iterate bound `‖θ t i ω‖ ≤ C_K (t + 1)^2` on
  bounded initial-state events `E_K`.
- `tendsto_rpow_mul_pow_zero`, `step3_pathwise_grad_error_bound`, `norm_add5_sq_le`,
  `real_inner_le_half_sq_of_pos`: Step III gradient error and Cauchy–Schwarz helpers.

## Source correspondence

- `...tex`: Appendix Steps III–IV (`step3_E`, `step3_conculsion`).
-/

public section

namespace Papers.arxiv_2605_29845

open MeasureTheory ProbabilityTheory Filter Finset Matrix
open scoped InnerProductSpace RealInnerProductSpace Topology ENNReal NNReal

noncomputable section

section SmoothConvexOptimality

lemma norm_gradF_le_dl {m d : ℕ} {Data Ω : Type*} [MeasurableSpace Data]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] (hm : 0 < m)
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradf : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradL : Fin m → EuclideanSpace ℝ (Fin d) → Data → EuclideanSpace ℝ (Fin d)}
    {X : Fin m → ℕ → Ω → Data} {κ L d_l : ℝ}
    (hAssump2 : HasBoundedVarianceLipschitzGrad μ F gradF gradf gradL X κ L)
    (hAssump3 : HasBoundedGradL1 gradL d_l) (θ : EuclideanSpace ℝ (Fin d)) :
    ‖gradF θ‖ ≤ d_l := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have havg := (hasBoundedVarianceLipschitzGrad_iff.mp hAssump2).2.2.2.1 θ
  rw [havg, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc (1 / (m : ℝ)) * ‖∑ i : Fin m, gradf i θ‖
      ≤ (1 / (m : ℝ)) * ∑ i : Fin m, ‖gradf i θ‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (1 / (m : ℝ)) * ∑ _i : Fin m, d_l :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ ↦ norm_gradf_le_dl hAssump2 hAssump3 i θ) (by positivity)
    _ = d_l := by simp [hm_pos.ne']

lemma norm_gradF_sub_le {m d : ℕ} {Data Ω : Type*} [MeasurableSpace Data]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} (hm : 0 < m)
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradf : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradL : Fin m → EuclideanSpace ℝ (Fin d) → Data → EuclideanSpace ℝ (Fin d)}
    {X : Fin m → ℕ → Ω → Data} {κ L : ℝ}
    (hAssump2 : HasBoundedVarianceLipschitzGrad μ F gradF gradf gradL X κ L)
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin d)) :
    ‖gradF θ₁ - gradF θ₂‖ ≤ L * ‖θ₁ - θ₂‖ := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  obtain ⟨_, _, _, havg, hlip, _⟩ := hasBoundedVarianceLipschitzGrad_iff.mp hAssump2
  rw [havg θ₁, havg θ₂, ← smul_sub, ← Finset.sum_sub_distrib, norm_smul,
    Real.norm_of_nonneg (by positivity)]
  calc (1 / (m : ℝ)) * ‖∑ i : Fin m, (gradf i θ₁ - gradf i θ₂)‖
      ≤ (1 / (m : ℝ)) * ∑ i : Fin m, ‖gradf i θ₁ - gradf i θ₂‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (1 / (m : ℝ)) * ∑ _i : Fin m, L * ‖θ₁ - θ₂‖ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hlip i θ₁ θ₂) (by positivity)
    _ = L * ‖θ₁ - θ₂‖ := by simp [hm_pos.ne']

lemma descent_global_sub_le {m d : ℕ} {Data Ω : Type*} [MeasurableSpace Data]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} (hm : 0 < m)
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradf : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradL : Fin m → EuclideanSpace ℝ (Fin d) → Data → EuclideanSpace ℝ (Fin d)}
    {X : Fin m → ℕ → Ω → Data} {κ L : ℝ}
    (hAssump2 : HasBoundedVarianceLipschitzGrad μ F gradF gradf gradL X κ L)
    (x y : EuclideanSpace ℝ (Fin d)) :
    F y ≤ F x + ⟪gradF x, y - x⟫_ℝ + (L / 2) * ‖y - x‖ ^ 2 := by
  have hgrad := (hasBoundedVarianceLipschitzGrad_iff.mp hAssump2).2.2.1
  have hdiff : ∀ z ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin d))), DifferentiableAt ℝ F z :=
    fun z _ ↦ (hgrad z).differentiableAt
  have hnab : ∀ z, gradient F z = gradF z := fun z ↦ (hgrad z).gradient
  have hlip : ∀ a ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin d))),
      ∀ b ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin d))),
        ‖gradient F a - gradient F b‖ ≤ L * ‖a - b‖ :=
    fun a _ b _ ↦ by rw [hnab a, hnab b]; exact norm_gradF_sub_le hm hAssump2 a b
  have hdesc := Optimization.descent_lemma_of_gradient_lipschitzOn_segment (f := F)
    (S := Set.univ) (x := x) (d := y - x) (α := 1) (L := L) zero_le_one
    (fun _ _ ↦ Set.mem_univ _) hdiff hlip
  simpa [hnab x] using hdesc

lemma abs_sub_objective_le {m d : ℕ} {Data Ω : Type*} [MeasurableSpace Data]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] (hm : 0 < m)
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradf : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradL : Fin m → EuclideanSpace ℝ (Fin d) → Data → EuclideanSpace ℝ (Fin d)}
    {X : Fin m → ℕ → Ω → Data} {κ L d_l : ℝ}
    (hAssump2 : HasBoundedVarianceLipschitzGrad μ F gradF gradf gradL X κ L)
    (hAssump3 : HasBoundedGradL1 gradL d_l)
    (x y : EuclideanSpace ℝ (Fin d)) :
    |F y - F x| ≤ d_l * ‖y - x‖ + (L / 2) * ‖y - x‖ ^ 2 := by
  have hgrad := (hasBoundedVarianceLipschitzGrad_iff.mp hAssump2).2.2.1
  have hdiff : ∀ z ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin d))), DifferentiableAt ℝ F z :=
    fun z _ ↦ (hgrad z).differentiableAt
  have hnab : ∀ z, gradient F z = gradF z := fun z ↦ (hgrad z).gradient
  have hlip : ∀ a ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin d))),
      ∀ b ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin d))),
        ‖gradient F a - gradient F b‖ ≤ L * ‖a - b‖ :=
    fun a _ b _ ↦ by rw [hnab a, hnab b]; exact norm_gradF_sub_le hm hAssump2 a b
  have hrem := Optimization.abs_sub_inner_gradient_le_of_gradient_lipschitzOn_segment (f := F)
    (S := Set.univ) (x := x) (d := y - x) (α := 1) (L := L) zero_le_one
    (fun _ _ ↦ Set.mem_univ _) hdiff hlip
  simp only [one_smul, add_sub_cancel, one_mul, one_pow, mul_one, hnab x] at hrem
  have hinner : |⟪gradF x, y - x⟫_ℝ| ≤ d_l * ‖y - x‖ :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (norm_gradF_le_dl hm hAssump2 hAssump3 x) (norm_nonneg _))
  calc |F y - F x|
      = |(F y - F x - ⟪gradF x, y - x⟫_ℝ) + ⟪gradF x, y - x⟫_ℝ| := by ring_nf
    _ ≤ |F y - F x - ⟪gradF x, y - x⟫_ℝ| + |⟪gradF x, y - x⟫_ℝ| := abs_add_le _ _
    _ ≤ (L / 2) * ‖y - x‖ ^ 2 + d_l * ‖y - x‖ := add_le_add hrem hinner
    _ = d_l * ‖y - x‖ + (L / 2) * ‖y - x‖ ^ 2 := by ring

lemma gradF_eq_zero_of_isMinOn {d : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {θStar : EuclideanSpace ℝ (Fin d)}
    (hMin : IsMinOn F Set.univ θStar) (hgrad : HasGradientAt F (gradF θStar) θStar) :
    gradF θStar = 0 := by
  have hf0 : fderiv ℝ F θStar = 0 := (hMin.isLocalMin Filter.univ_mem).fderiv_eq_zero
  have hdual : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (gradF θStar) = 0 := by
    rw [← hgrad.hasFDerivAt.fderiv, hf0]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).injective (by simpa using hdual)

lemma sub_min_objective_le_norm_sq {m d : ℕ} {Data Ω : Type*} [MeasurableSpace Data]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} (hm : 0 < m)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {θStar : EuclideanSpace ℝ (Fin d)}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradf : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradL : Fin m → EuclideanSpace ℝ (Fin d) → Data → EuclideanSpace ℝ (Fin d)}
    {X : Fin m → ℕ → Ω → Data} {κ L : ℝ}
    (hAssump1 : HasOptimalAndBoundedLevelSets F θStar)
    (hAssump2 : HasBoundedVarianceLipschitzGrad μ F gradF gradf gradL X κ L)
    (θ : EuclideanSpace ℝ (Fin d)) :
    0 ≤ F θ - F θStar ∧ F θ - F θStar ≤ (L / 2) * ‖θ - θStar‖ ^ 2 := by
  have hMin : IsMinOn F Set.univ θStar := (hasOptimalAndBoundedLevelSets_iff.mp hAssump1).1
  have h0 : gradF θStar = 0 := gradF_eq_zero_of_isMinOn hMin
    ((hasBoundedVarianceLipschitzGrad_iff.mp hAssump2).2.2.1 θStar)
  have hdesc := descent_global_sub_le hm hAssump2 θStar θ
  rw [h0, inner_zero_left, add_zero] at hdesc
  exact ⟨sub_nonneg.mpr (hMin (Set.mem_univ θ)), by linarith⟩

lemma isMinOn_of_convexOn_gradF_eq_zero {d : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {θ_hat : EuclideanSpace ℝ (Fin d)}
    (hConv : ConvexOn ℝ Set.univ F)
    (hgrad : HasGradientAt F (gradF θ_hat) θ_hat) (h0 : gradF θ_hat = 0) :
    IsMinOn F Set.univ θ_hat := by
  intro y _
  let φ : ℝ → ℝ := fun s ↦ F (θ_hat + s • (y - θ_hat))
  have hline : HasDerivAt (fun s : ℝ ↦ θ_hat + s • (y - θ_hat)) (y - θ_hat) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - θ_hat)).const_add θ_hat
  have hgrad0 :
      HasFDerivAt F (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (gradF θ_hat))
        (θ_hat + (0 : ℝ) • (y - θ_hat)) := by simpa using hgrad.hasFDerivAt
  have hcomp := hgrad0.comp_hasDerivAt 0 hline
  have htend : Tendsto (fun s : ℝ ↦ (φ s - F θ_hat) / s) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have ht := (hasDerivAt_iff_tendsto_slope.mp hcomp).mono_left
      (nhdsWithin_mono 0 fun _ (hx : _ ∈ Set.Ioi (0 : ℝ)) ↦ ne_of_gt hx)
    simp only [h0, map_zero, zero_apply] at ht
    refine ht.congr' (Eventually.of_forall fun s ↦ ?_)
    simp [slope_def_field, φ]
  have hconv_le : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), (φ s - F θ_hat) / s ≤ F y - F θ_hat := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
    have heq : θ_hat + s • (y - θ_hat) = (1 - s) • θ_hat + s • y := by
      rw [smul_sub, sub_smul, one_smul]; abel
    have hcv := hConv.2 (Set.mem_univ θ_hat) (Set.mem_univ y) (sub_nonneg.mpr hs.2.le) hs.1.le
      (sub_add_cancel 1 s)
    simp only [smul_eq_mul] at hcv
    have hsub : φ s - F θ_hat ≤ s * (F y - F θ_hat) := by
      dsimp [φ]; rw [heq]; linarith
    exact (div_le_iff₀ hs.1).mpr (by linarith)
  have hnonneg : 0 ≤ F y - F θ_hat :=
    le_of_tendsto_of_frequently (f := fun s ↦ (φ s - F θ_hat) / s) htend hconv_le.frequently
  exact sub_nonneg.mp hnonneg

end SmoothConvexOptimality

section Step3DecompAndLocalization

/-- Scalar eigenvector-tracker inverse error $\Pi_{u,v}^e(t)$ in Step III. -/
def trackerScalarErr {m : ℕ} (R C : Matrix (Fin m) (Fin m) ℝ)
    (hRC : HasSpanningTreeWeights R C) (t : ℕ) : ℝ :=
  (1 / (m : ℝ)) * ∑ i : Fin m, leftPerronVec R C hRC i * rightPerronVec R C hRC i *
    (((m : ℝ) * eigenvectorTracker R t i i)⁻¹ - (leftPerronVec R C hRC i)⁻¹)

/-- Vector eigenvector-tracker inverse error operator $\Pi_{u,d}^e(t) w$ in Step III. -/
def trackerVecErr {m d : ℕ} (R C : Matrix (Fin m) (Fin m) ℝ)
    (hRC : HasSpanningTreeWeights R C) (t : ℕ) (w : Fin m → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  ((1 / (m : ℝ)) : ℝ) • ∑ i : Fin m,
    (leftPerronVec R C hRC i *
      (((m : ℝ) * eigenvectorTracker R t i i)⁻¹ - (leftPerronVec R C hRC i)⁻¹)) • w i

lemma abs_trackerScalarErr_le {m : ℕ} {R C : Matrix (Fin m) (Fin m) ℝ}
    (hRC : HasSpanningTreeWeights R C) {C_z P_z : ℝ} (_hCz : 0 ≤ C_z) (_hPz : 0 ≤ P_z)
    (hdiff : ∀ (i : Fin m) (t : ℕ),
      |((m : ℝ) * eigenvectorTracker R t i i)⁻¹ - (leftPerronVec R C hRC i)⁻¹| ≤ C_z * P_z ^ t)
    (t : ℕ) :
    |trackerScalarErr R C hRC t| ≤ (m : ℝ) * C_z * P_z ^ t := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hRC.pos_card
  let u := leftPerronVec R C hRC
  let v := rightPerronVec R C hRC
  have hu_le : ∀ i : Fin m, u i ≤ (m : ℝ) := fun i ↦ by
    have := Finset.single_le_sum (f := u) (fun j _ ↦ leftPerronVec_nonneg hRC j)
      (Finset.mem_univ i)
    linarith [sum_leftPerronVec hRC]
  rw [trackerScalarErr, abs_mul, abs_of_nonneg (by positivity)]
  calc (1 / (m : ℝ)) * |∑ i : Fin m, u i * v i *
          (((m : ℝ) * eigenvectorTracker R t i i)⁻¹ - (u i)⁻¹)|
      ≤ (1 / (m : ℝ)) * ∑ i : Fin m, u i * v i *
          |((m : ℝ) * eigenvectorTracker R t i i)⁻¹ - (u i)⁻¹| := by
        refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ ↦ ?_)) (by positivity)
        rw [abs_mul, abs_mul, abs_of_nonneg (leftPerronVec_nonneg hRC i),
          abs_of_nonneg (rightPerronVec_nonneg hRC i)]
    _ ≤ (1 / (m : ℝ)) * ∑ i : Fin m, (m : ℝ) * v i * (C_z * P_z ^ t) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
        exact mul_le_mul (mul_le_mul_of_nonneg_right (hu_le i) (rightPerronVec_nonneg hRC i))
          (hdiff i t) (abs_nonneg _) (mul_nonneg hm_pos.le (rightPerronVec_nonneg hRC i))
    _ = (1 / (m : ℝ)) * ((m : ℝ) * (∑ i : Fin m, v i) * (C_z * P_z ^ t)) := by
        congr 1; simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ = (m : ℝ) * C_z * P_z ^ t := by
        rw [sum_rightPerronVec hRC]; field_simp [hm_pos.ne']

lemma norm_trackerVecErr_sq_le {m d : ℕ} {R C : Matrix (Fin m) (Fin m) ℝ}
    (hRC : HasSpanningTreeWeights R C) {C_z P_z : ℝ} (_hCz : 0 ≤ C_z) (_hPz : 0 ≤ P_z)
    (hdiff : ∀ (i : Fin m) (t : ℕ),
      |((m : ℝ) * eigenvectorTracker R t i i)⁻¹ - (leftPerronVec R C hRC i)⁻¹| ≤ C_z * P_z ^ t)
    (t : ℕ) (w : Fin m → EuclideanSpace ℝ (Fin d)) :
    ‖trackerVecErr R C hRC t w‖ ^ 2 ≤ (C_z * P_z ^ t) ^ 2 * ∑ i : Fin m, ‖w i‖ ^ 2 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hRC.pos_card
  let u := leftPerronVec R C hRC
  let α : Fin m → ℝ := fun i ↦ u i / (m : ℝ)
  have hα_nn : ∀ i, 0 ≤ α i := fun i ↦ div_nonneg (leftPerronVec_nonneg hRC i) hm_pos.le
  have hα_sum : ∑ i : Fin m, α i = 1 := by
    dsimp [α]; rw [← Finset.sum_div, sum_leftPerronVec hRC, div_self hm_pos.ne']
  have hα_le1 : ∀ i, α i ≤ 1 := fun i ↦ by
    rw [← hα_sum]
    exact Finset.single_le_sum (fun j _ ↦ hα_nn j) (Finset.mem_univ i)
  have hα_sq_sum : ∑ i : Fin m, α i ^ 2 ≤ 1 := by
    calc ∑ i : Fin m, α i ^ 2 ≤ ∑ i : Fin m, α i :=
          Finset.sum_le_sum fun i _ ↦ by nlinarith [hα_nn i, hα_le1 i]
      _ = 1 := hα_sum
  have hnorm_le : ‖trackerVecErr R C hRC t w‖ ≤ (C_z * P_z ^ t) * ∑ i : Fin m, α i * ‖w i‖ := by
    rw [trackerVecErr, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc (1 / (m : ℝ)) * ‖∑ i : Fin m, (u i *
            (((m : ℝ) * eigenvectorTracker R t i i)⁻¹ - (u i)⁻¹)) • w i‖
        ≤ (1 / (m : ℝ)) * ∑ i : Fin m, u i *
            |((m : ℝ) * eigenvectorTracker R t i i)⁻¹ - (u i)⁻¹| * ‖w i‖ := by
          refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
            (Finset.sum_le_sum fun i _ ↦ ?_)) (by positivity)
          rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (leftPerronVec_nonneg hRC i),
            mul_assoc]
      _ ≤ (1 / (m : ℝ)) * ∑ i : Fin m, u i * (C_z * P_z ^ t) * ‖w i‖ := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hdiff i t)
            (leftPerronVec_nonneg hRC i)) (norm_nonneg _)
      _ = (C_z * P_z ^ t) * ∑ i : Fin m, α i * ‖w i‖ := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp [α]; ring
  calc ‖trackerVecErr R C hRC t w‖ ^ 2
      ≤ ((C_z * P_z ^ t) * ∑ i : Fin m, α i * ‖w i‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    _ = (C_z * P_z ^ t) ^ 2 * (∑ i : Fin m, α i * ‖w i‖) ^ 2 := by rw [mul_pow]
    _ ≤ (C_z * P_z ^ t) ^ 2 * ((∑ i : Fin m, α i ^ 2) * ∑ i : Fin m, ‖w i‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ α fun i ↦ ‖w i‖)
          (sq_nonneg _)
    _ ≤ (C_z * P_z ^ t) ^ 2 * (1 * ∑ i : Fin m, ‖w i‖ ^ 2) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hα_sq_sum (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
          (sq_nonneg _)
    _ = (C_z * P_z ^ t) ^ 2 * ∑ i : Fin m, ‖w i‖ ^ 2 := by rw [one_mul]

lemma agentAvgTheta_succ_decomp {m d : ℕ} {Data : Type*}
    {R C : Matrix (Fin m) (Fin m) ℝ} (hRC : HasSpanningTreeWeights R C)
    (hPos : HasPositiveLeftEigenvector R)
    {gradL : Fin m → EuclideanSpace ℝ (Fin d) → Data → EuclideanSpace ℝ (Fin d)}
    {x : Fin m → ℕ → Data} {lam0 nu : ℝ}
    {θ ψ qθ qψ : ℕ → Fin m → EuclideanSpace ℝ (Fin d)}
    (hTraj : IsAlgoTrajectory R C gradL x lam0 nu θ ψ qθ qψ) (t : ℕ) :
    let u := leftPerronVec R C hRC
    let v := rightPerronVec R C hRC
    let barζ := ((1 / (m : ℝ)) : ℝ) • ∑ i : Fin m, u i •
      ∑ j ∈ Finset.univ.erase i, R i j • (qθ t j - θ t j)
    let barξ := ((1 / (m : ℝ)) : ℝ) • ∑ i : Fin m,
      ∑ j ∈ Finset.univ.erase i, C i j • (qψ t j - ψ t j)
    let gbar := ((1 / (m : ℝ)) : ℝ) • ∑ i : Fin m, onlineLocalGrad gradL x i t (θ t i)
    let πuv := trackerScalarErr R C hRC t
    let Δψ (s : ℕ) : Fin m → EuclideanSpace ℝ (Fin d) := fun i ↦ ψ s i - v i • agentAvgPsi (ψ s)
    agentAvgTheta u (θ (t + 1)) - agentAvgTheta u (θ t) =
      barζ - (1 + πuv) • barξ - ((1 + πuv) * algoStepSize lam0 nu t) • gbar -
        trackerVecErr R C hRC t (Δψ (t + 1)) + trackerVecErr R C hRC t (Δψ t) := by
  intro u v barζ barξ gbar πuv Δψ
  have hu_pos := leftPerronVec_pos_of_hasPositiveLeftEigenvector hRC hPos
  have hθ := agentAvgTheta_succ hRC hTraj t
  have hψ := agentAvgPsi_succ hRC hTraj t
  have hψ_diff : agentAvgPsi (ψ (t + 1)) - agentAvgPsi (ψ t) =
      barξ + algoStepSize lam0 nu t • gbar := by
    rw [hψ]; dsimp [barξ, gbar]; abel
  have hsplit_sum :
      ((1 / (m : ℝ)) : ℝ) • ∑ i : Fin m, u i •
          (((1 / ((m : ℝ) * eigenvectorTracker R t i i)) : ℝ) • (ψ (t + 1) i - ψ t i)) =
        (agentAvgPsi (ψ (t + 1)) - agentAvgPsi (ψ t)) +
          (trackerVecErr R C hRC t (Δψ (t + 1)) - trackerVecErr R C hRC t (Δψ t) +
            πuv • (agentAvgPsi (ψ (t + 1)) - agentAvgPsi (ψ t))) := by
    have hcoeff : ∀ i : Fin m,
        u i * (1 / ((m : ℝ) * eigenvectorTracker R t i i)) =
          1 + u i * (((m : ℝ) * eigenvectorTracker R t i i)⁻¹ - (u i)⁻¹) := fun i ↦ by
      rw [one_div, mul_sub, mul_inv_cancel₀ (hu_pos i).ne']; ring
    have hdiff_ψ : ∀ i : Fin m, ψ (t + 1) i - ψ t i =
        (Δψ (t + 1) i - Δψ t i) + v i • (agentAvgPsi (ψ (t + 1)) - agentAvgPsi (ψ t)) := by
      intro i; dsimp [Δψ]; rw [smul_sub]; abel
    have h1 : ∀ i : Fin m,
        u i • (((1 / ((m : ℝ) * eigenvectorTracker R t i i)) : ℝ) • (ψ (t + 1) i - ψ t i)) =
          (ψ (t + 1) i - ψ t i) +
            (u i * (((m : ℝ) * eigenvectorTracker R t i i)⁻¹ - (u i)⁻¹)) •
              (Δψ (t + 1) i - Δψ t i) +
            (u i * v i * (((m : ℝ) * eigenvectorTracker R t i i)⁻¹ - (u i)⁻¹)) •
              (agentAvgPsi (ψ (t + 1)) - agentAvgPsi (ψ t)) := by
      intro i
      rw [smul_smul, hcoeff i, add_smul, one_smul]
      conv_lhs => rhs; rw [hdiff_ψ i, smul_add, smul_smul]
      rw [mul_assoc (u i) _ (v i), mul_comm _ (v i), ← mul_assoc (u i) (v i)]
      abel
    simp_rw [h1, Finset.sum_add_distrib, smul_add]
    have hA : ((1 / (m : ℝ)) : ℝ) • ∑ i : Fin m, (ψ (t + 1) i - ψ t i) =
        agentAvgPsi (ψ (t + 1)) - agentAvgPsi (ψ t) := by
      rw [Finset.sum_sub_distrib, smul_sub, agentAvgPsi_apply, agentAvgPsi_apply]
    have hB : ((1 / (m : ℝ)) : ℝ) • ∑ i : Fin m,
          (u i * (((m : ℝ) * eigenvectorTracker R t i i)⁻¹ - (u i)⁻¹)) •
            (Δψ (t + 1) i - Δψ t i) =
        trackerVecErr R C hRC t (Δψ (t + 1)) - trackerVecErr R C hRC t (Δψ t) := by
      simp_rw [smul_sub, Finset.sum_sub_distrib, smul_sub]; rfl
    have hC : ((1 / (m : ℝ)) : ℝ) • ∑ i : Fin m,
          (u i * v i * (((m : ℝ) * eigenvectorTracker R t i i)⁻¹ - (u i)⁻¹)) •
            (agentAvgPsi (ψ (t + 1)) - agentAvgPsi (ψ t)) =
        πuv • (agentAvgPsi (ψ (t + 1)) - agentAvgPsi (ψ t)) := by
      rw [← Finset.sum_smul, smul_smul]; rfl
    rw [hA, hB, hC, add_assoc]
  have hθ_sub : agentAvgTheta u (θ (t + 1)) - agentAvgTheta u (θ t) =
      barζ - ((1 / (m : ℝ)) : ℝ) • ∑ i : Fin m, u i •
        (((1 / ((m : ℝ) * eigenvectorTracker R t i i)) : ℝ) • (ψ (t + 1) i - ψ t i)) := by
    rw [hθ]; dsimp [barζ]; abel
  rw [hθ_sub, hsplit_sum, hψ_diff]
  simp only [smul_add, add_mul, one_mul, add_smul, one_smul, smul_smul]
  abel

lemma exists_norm_theta_le_on_init_ball {m d : ℕ} {Data Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {R C : Matrix (Fin m) (Fin m) ℝ} {d_l : ℝ}
    {gradL : Fin m → EuclideanSpace ℝ (Fin d) → Data → EuclideanSpace ℝ (Fin d)}
    {X : Fin m → ℕ → Ω → Data} {lam0 nu : ℝ} {d0 sigma : Fin m → ℝ}
    {θ ψ qθ qψ : ℕ → Fin m → Ω → EuclideanSpace ℝ (Fin d)}
    (hRC : HasSpanningTreeWeights R C) (hPos : HasPositiveLeftEigenvector R)
    (hProc : IsAlgoStochasticProcess μ ℱ R C gradL X lam0 nu d0 sigma θ ψ qθ qψ)
    (hParams : IsValidAlgoParams lam0 nu d0 sigma) (hAssump3 : HasBoundedGradL1 gradL d_l)
    (K : ℕ) :
    ∃ C_K ≥ 0, ∀ᵐ ω ∂μ,
      ((∀ i : Fin m, ‖θ 0 i ω‖ ≤ (K : ℝ)) ∧ (∀ i : Fin m, ‖ψ 0 i ω‖ ≤ (K : ℝ))) →
        ∀ (t : ℕ) (i : Fin m), ‖θ t i ω‖ ≤ C_K * ((t : ℝ) + 1) ^ 2 := by
  have hp := (isAlgoStochasticProcess_def μ ℱ R C gradL X lam0 nu d0 sigma θ ψ qθ qψ).mp hProc
  obtain ⟨hlam0, _, _, hd0, hsig1, _⟩ := isValidAlgoParams_iff.mp hParams
  obtain ⟨hdl, _⟩ := hasBoundedGradL1_iff.mp hAssump3
  obtain ⟨M_inv, hMinv_nn, _, _, _, _, _, hM_inv⟩ := exists_tracker_inv_uniform_bound hRC hPos
  have hae_qθ : ∀ᵐ ω ∂μ, ∀ (t : ℕ) (i : Fin m) (ℓ : Fin d),
      |(qθ t i ω - θ t i ω).ofLp ℓ| ≤ quantStepsize (d0 i) (sigma i) t :=
    ae_all_iff.mpr fun t ↦ ae_quantizer_theta_coord_sub_le hProc hParams t
  have hae_qψ : ∀ᵐ ω ∂μ, ∀ (t : ℕ) (i : Fin m) (ℓ : Fin d),
      |(qψ t i ω - ψ t i ω).ofLp ℓ| ≤ quantStepsize (d0 i) (sigma i) t :=
    ae_all_iff.mpr fun t ↦ ae_quantizer_psi_coord_sub_le hProc hParams t
  have h1C_nn : ∀ i j : Fin m, 0 ≤ (1 + C) i j := fun i j ↦ by
    simpa [Matrix.add_apply, Matrix.one_apply, eq_comm] using
      hRC.isStochasticMatrix_one_add_C_transpose.nonneg j i
  have h1C_col : ∀ j : Fin m, ∑ i : Fin m, (1 + C) i j = 1 := fun j ↦ by
    simpa [Matrix.add_apply, Matrix.one_apply, eq_comm] using
      hRC.isStochasticMatrix_one_add_C_transpose.row_sum j
  have h1R_nn : ∀ i j : Fin m, 0 ≤ (1 + R) i j := hRC.isStochasticMatrix_one_add_R.nonneg
  have h1R_row : ∀ i : Fin m, ∑ j : Fin m, (1 + R) i j = 1 :=
    hRC.isStochasticMatrix_one_add_R.row_sum
  have hdt_le : ∀ (j : Fin m) (t : ℕ), quantStepsize (d0 j) (sigma j) t ≤ d0 j := by
    intro j t; rw [quantStepsize_apply]
    have hpow : (1 : ℝ) ≤ ((t : ℝ) + 1) ^ sigma j :=
      Real.one_le_rpow (by linarith) (by linarith [hsig1 j])
    exact div_le_self (hd0 j).le hpow
  have hlam_le : ∀ t : ℕ, algoStepSize lam0 nu t ≤ lam0 := by
    intro t; rw [algoStepSize_apply]
    have h12 := (isValidAlgoParams_iff.mp hParams).2.1
    have hpow : (1 : ℝ) ≤ ((t : ℝ) + 1) ^ nu := Real.one_le_rpow (by linarith) (by linarith)
    exact div_le_self hlam0.le hpow
  let C_ψ : ℝ := (m : ℝ) * (lam0 * d_l) +
    ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, |C i j| * (Real.sqrt (d : ℝ) * d0 j)
  let B_θ : ℝ := ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, |R i j| * (Real.sqrt (d : ℝ) * d0 j)
  let C_step : ℝ := B_θ + M_inv * (2 * ((m : ℝ) * (K : ℝ)) + C_ψ)
  have hCψ_nn : 0 ≤ C_ψ := add_nonneg (mul_nonneg (Nat.cast_nonneg m) (mul_nonneg hlam0.le hdl.le))
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (hd0 j).le))
  have hBθ_nn : 0 ≤ B_θ :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (hd0 j).le)
  have hCstep_nn : 0 ≤ C_step := add_nonneg hBθ_nn (mul_nonneg hMinv_nn (by positivity))
  refine ⟨(K : ℝ) + C_step, by positivity, ?_⟩
  filter_upwards [hae_qθ, hae_qψ] with ω hqθ hqψ ⟨hθ0, hψ0⟩ t
  have htraj := hp.2.2.2.2.1 ω
  have hsum_ψ : ∀ s : ℕ, ∑ i : Fin m, ‖ψ s i ω‖ ≤ (m : ℝ) * (K : ℝ) + C_ψ * (s : ℝ) := by
    intro s; induction s with
    | zero =>
      calc ∑ i : Fin m, ‖ψ 0 i ω‖ ≤ ∑ _i : Fin m, (K : ℝ) := Finset.sum_le_sum fun i _ ↦ hψ0 i
        _ = (m : ℝ) * (K : ℝ) + C_ψ * ((0 : ℕ) : ℝ) := by simp
    | succ s ih =>
      have hstep : ∀ i : Fin m, ‖ψ (s + 1) i ω‖ ≤
          (∑ j : Fin m, (1 + C) i j * ‖ψ s j ω‖) +
            (∑ j ∈ Finset.univ.erase i, |C i j| * (Real.sqrt (d : ℝ) * d0 j)) +
            lam0 * d_l := by
        intro i
        have hsplit : ∑ j ∈ Finset.univ.erase i, C i j • qψ s j ω =
            (∑ j ∈ Finset.univ.erase i, C i j • ψ s j ω) +
              ∑ j ∈ Finset.univ.erase i, C i j • (qψ s j ω - ψ s j ω) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [← smul_add, add_sub_cancel]
        have hsum1C : (1 + C i i) • ψ s i ω + ∑ j ∈ Finset.univ.erase i, C i j • ψ s j ω =
            ∑ j : Fin m, (1 + C) i j • ψ s j ω := by
          rw [← Finset.add_sum_erase Finset.univ (fun j ↦ (1 + C) i j • ψ s j ω)
            (Finset.mem_univ i)]
          congr 1
          · simp
          · exact Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.ne_of_mem_erase hj).symm]
        have heq_rec := (isAlgoTrajectory_iff.mp htraj s i).1
        rw [hsplit] at heq_rec
        have hassoc : (1 + C i i) • ψ s i ω +
            ((∑ j ∈ Finset.univ.erase i, C i j • ψ s j ω) +
              ∑ j ∈ Finset.univ.erase i, C i j • (qψ s j ω - ψ s j ω)) +
            algoStepSize lam0 nu s •
              onlineLocalGrad gradL (fun j k ↦ X j k ω) i s (θ s i ω) =
            (∑ j : Fin m, (1 + C) i j • ψ s j ω) +
              (∑ j ∈ Finset.univ.erase i, C i j • (qψ s j ω - ψ s j ω)) +
              algoStepSize lam0 nu s •
                onlineLocalGrad gradL (fun j k ↦ X j k ω) i s (θ s i ω) := by
          rw [← hsum1C]; abel
        rw [heq_rec, hassoc]
        have h1 : ‖∑ j : Fin m, (1 + C) i j • ψ s j ω‖ ≤
            ∑ j : Fin m, (1 + C) i j * ‖ψ s j ω‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by
            rw [norm_smul, Real.norm_of_nonneg (h1C_nn i j)])
        have h2 : ‖∑ j ∈ Finset.univ.erase i, C i j • (qψ s j ω - ψ s j ω)‖ ≤
            ∑ j ∈ Finset.univ.erase i, |C i j| * (Real.sqrt (d : ℝ) * d0 j) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
          rw [norm_smul, Real.norm_eq_abs]
          have hq := (norm_sub_le_sqrt_dim_mul_quantStepsize (hd0 j).le s (hqψ s j)).trans
            (mul_le_mul_of_nonneg_left (hdt_le j s) (Real.sqrt_nonneg _))
          exact mul_le_mul_of_nonneg_left hq (abs_nonneg _)
        have h3 : ‖algoStepSize lam0 nu s •
            onlineLocalGrad gradL (fun j k ↦ X j k ω) i s (θ s i ω)‖ ≤ lam0 * d_l := by
          have hlam_nn : 0 ≤ algoStepSize lam0 nu s := by rw [algoStepSize_apply]; positivity
          rw [norm_smul, Real.norm_of_nonneg hlam_nn]
          exact mul_le_mul (hlam_le s) (norm_onlineLocalGrad_le_dl hAssump3 _ i s _)
            (norm_nonneg _) hlam0.le
        exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
          (add_le_add (add_le_add h1 h2) h3)
      have hsum_mat : ∑ i : Fin m, ∑ j : Fin m, (1 + C) i j * ‖ψ s j ω‖ =
          ∑ j : Fin m, ‖ψ s j ω‖ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.sum_mul, h1C_col j, one_mul]
      calc ∑ i : Fin m, ‖ψ (s + 1) i ω‖
          ≤ ∑ i : Fin m, ((∑ j : Fin m, (1 + C) i j * ‖ψ s j ω‖) +
              (∑ j ∈ Finset.univ.erase i, |C i j| * (Real.sqrt (d : ℝ) * d0 j)) +
              lam0 * d_l) := Finset.sum_le_sum fun i _ ↦ hstep i
        _ = (∑ j : Fin m, ‖ψ s j ω‖) + C_ψ := by
            simp only [Finset.sum_add_distrib, hsum_mat, Finset.sum_const, Finset.card_fin,
              nsmul_eq_mul]
            dsimp [C_ψ]; ring
        _ ≤ (m : ℝ) * (K : ℝ) + C_ψ * ((s + 1 : ℕ) : ℝ) := by
            rw [Nat.cast_succ]; linarith
  have hmax_θ : ∀ s : ℕ, ∀ i : Fin m, ‖θ s i ω‖ ≤ (K : ℝ) + C_step * (s : ℝ) ^ 2 := by
    intro s; induction s with
    | zero => intro i; simpa using hθ0 i
    | succ s ih =>
      intro i
      have hsplit : ∑ j ∈ Finset.univ.erase i, R i j • qθ s j ω =
          (∑ j ∈ Finset.univ.erase i, R i j • θ s j ω) +
            ∑ j ∈ Finset.univ.erase i, R i j • (qθ s j ω - θ s j ω) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [← smul_add, add_sub_cancel]
      have hsum1R : (1 + R i i) • θ s i ω + ∑ j ∈ Finset.univ.erase i, R i j • θ s j ω =
          ∑ j : Fin m, (1 + R) i j • θ s j ω := by
        rw [← Finset.add_sum_erase Finset.univ (fun j ↦ (1 + R) i j • θ s j ω)
          (Finset.mem_univ i)]
        congr 1
        · simp
        · exact Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.ne_of_mem_erase hj).symm]
      have heq_rec := (isAlgoTrajectory_iff.mp htraj s i).2
      rw [hsplit] at heq_rec
      have hassoc : (1 + R i i) • θ s i ω +
          ((∑ j ∈ Finset.univ.erase i, R i j • θ s j ω) +
            ∑ j ∈ Finset.univ.erase i, R i j • (qθ s j ω - θ s j ω)) -
          ((1 / ((m : ℝ) * eigenvectorTracker R s i i)) : ℝ) • (ψ (s + 1) i ω - ψ s i ω) =
          (∑ j : Fin m, (1 + R) i j • θ s j ω) +
            (∑ j ∈ Finset.univ.erase i, R i j • (qθ s j ω - θ s j ω)) -
            ((1 / ((m : ℝ) * eigenvectorTracker R s i i)) : ℝ) • (ψ (s + 1) i ω - ψ s i ω) := by
        rw [← hsum1R]; abel
      rw [heq_rec, hassoc]
      have h1 : ‖∑ j : Fin m, (1 + R) i j • θ s j ω‖ ≤ (K : ℝ) + C_step * (s : ℝ) ^ 2 := by
        calc ‖∑ j : Fin m, (1 + R) i j • θ s j ω‖
            ≤ ∑ j : Fin m, (1 + R) i j * ‖θ s j ω‖ :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by
                rw [norm_smul, Real.norm_of_nonneg (h1R_nn i j)])
          _ ≤ ∑ j : Fin m, (1 + R) i j * ((K : ℝ) + C_step * (s : ℝ) ^ 2) :=
              Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (ih j) (h1R_nn i j)
          _ = (K : ℝ) + C_step * (s : ℝ) ^ 2 := by rw [← Finset.sum_mul, h1R_row i, one_mul]
      have h2 : ‖∑ j ∈ Finset.univ.erase i, R i j • (qθ s j ω - θ s j ω)‖ ≤ B_θ := by
        calc ‖∑ j ∈ Finset.univ.erase i, R i j • (qθ s j ω - θ s j ω)‖
            ≤ ∑ j ∈ Finset.univ.erase i, ‖R i j • (qθ s j ω - θ s j ω)‖ := norm_sum_le _ _
          _ ≤ ∑ j ∈ Finset.univ.erase i, |R i j| * (Real.sqrt (d : ℝ) * d0 j) := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              rw [norm_smul, Real.norm_eq_abs]
              have hq := (norm_sub_le_sqrt_dim_mul_quantStepsize (hd0 j).le s (hqθ s j)).trans
                (mul_le_mul_of_nonneg_left (hdt_le j s) (Real.sqrt_nonneg _))
              exact mul_le_mul_of_nonneg_left hq (abs_nonneg _)
          _ ≤ B_θ := Finset.single_le_sum
              (f := fun r ↦ ∑ j ∈ Finset.univ.erase r, |R r j| * (Real.sqrt (d : ℝ) * d0 j))
              (fun _ _ ↦ Finset.sum_nonneg fun j _ ↦
                mul_nonneg (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (hd0 j).le))
              (Finset.mem_univ i)
      have hψs1 : ‖ψ (s + 1) i ω‖ ≤ ∑ j : Fin m, ‖ψ (s + 1) j ω‖ :=
        Finset.single_le_sum (fun j _ ↦ norm_nonneg (ψ (s + 1) j ω)) (Finset.mem_univ i)
      have hψs : ‖ψ s i ω‖ ≤ ∑ j : Fin m, ‖ψ s j ω‖ :=
        Finset.single_le_sum (fun j _ ↦ norm_nonneg (ψ s j ω)) (Finset.mem_univ i)
      have h3 : ‖((1 / ((m : ℝ) * eigenvectorTracker R s i i)) : ℝ) •
          (ψ (s + 1) i ω - ψ s i ω)‖ ≤ M_inv * (2 * ((m : ℝ) * (K : ℝ)) + C_ψ) *
            (2 * (s : ℝ) + 1) := by
        rw [norm_smul, Real.norm_eq_abs, one_div]
        have hnorm_sub : ‖ψ (s + 1) i ω - ψ s i ω‖ ≤
            (2 * ((m : ℝ) * (K : ℝ)) + C_ψ) * (2 * (s : ℝ) + 1) := by
          have hs1 := hψs1.trans (hsum_ψ (s + 1))
          have hs0 := hψs.trans (hsum_ψ s)
          push_cast at hs1
          have hadd := (norm_sub_le (ψ (s + 1) i ω) (ψ s i ω)).trans (add_le_add hs1 hs0)
          nlinarith [show (0 : ℝ) ≤ (s : ℝ) by positivity, show (0 : ℝ) ≤ (m : ℝ) * (K : ℝ) by
            positivity, hCψ_nn]
        exact (mul_le_mul (hM_inv i s) hnorm_sub (norm_nonneg _) hMinv_nn).trans_eq (by ring)
      have hB_le : B_θ ≤ B_θ * (2 * (s : ℝ) + 1) :=
        le_mul_of_one_le_right hBθ_nn (by linarith [show (0 : ℝ) ≤ (s : ℝ) by positivity])
      calc ‖(∑ j : Fin m, (1 + R) i j • θ s j ω) +
              (∑ j ∈ Finset.univ.erase i, R i j • (qθ s j ω - θ s j ω)) -
              ((1 / ((m : ℝ) * eigenvectorTracker R s i i)) : ℝ) • (ψ (s + 1) i ω - ψ s i ω)‖
          ≤ ‖∑ j : Fin m, (1 + R) i j • θ s j ω‖ +
              ‖∑ j ∈ Finset.univ.erase i, R i j • (qθ s j ω - θ s j ω)‖ +
              ‖((1 / ((m : ℝ) * eigenvectorTracker R s i i)) : ℝ) •
                (ψ (s + 1) i ω - ψ s i ω)‖ :=
            (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ ≤ ((K : ℝ) + C_step * (s : ℝ) ^ 2) + B_θ +
              M_inv * (2 * ((m : ℝ) * (K : ℝ)) + C_ψ) * (2 * (s : ℝ) + 1) := by linarith
        _ ≤ ((K : ℝ) + C_step * (s : ℝ) ^ 2) + C_step * (2 * (s : ℝ) + 1) := by
            dsimp [C_step]; linarith
        _ = (K : ℝ) + C_step * ((s + 1 : ℕ) : ℝ) ^ 2 := by push_cast; ring
  intro i
  calc ‖θ t i ω‖ ≤ (K : ℝ) + C_step * (t : ℝ) ^ 2 := hmax_θ t i
    _ ≤ (K : ℝ) * ((t : ℝ) + 1) ^ 2 + C_step * ((t : ℝ) + 1) ^ 2 := by
        refine add_le_add (le_mul_of_one_le_right (Nat.cast_nonneg K) ?_)
          (mul_le_mul_of_nonneg_left (by nlinarith [show (0 : ℝ) ≤ (t : ℝ) by positivity])
            hCstep_nn)
        nlinarith [show (0 : ℝ) ≤ (t : ℝ) by positivity]
    _ = ((K : ℝ) + C_step) * ((t : ℝ) + 1) ^ 2 := by ring

end Step3DecompAndLocalization

section Step3GradientErrorHelpers

lemma tendsto_rpow_mul_pow_zero {nu P_z : ℝ} (hPz : P_z ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun t : ℕ ↦ ((t : ℝ) + 1) ^ nu * P_z ^ t) atTop (𝓝 0) := by
  have hnorm : ‖P_z‖ < 1 := by simpa [Real.norm_of_nonneg hPz.1.le] using hPz.2
  rcases le_or_gt nu 0 with hnu | hnu
  · have hlim : Tendsto (fun t : ℕ ↦ (1 : ℝ) * P_z ^ t) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hPz.1.le hPz.2).const_mul 1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun t ↦ mul_nonneg (by positivity) (pow_nonneg hPz.1.le t)) (fun t ↦ ?_)
    have hpow : ((t : ℝ) + 1) ^ nu ≤ 1 := by
      rcases eq_or_lt_of_le hnu with rfl | _
      · simp
      · exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) hnu
    exact mul_le_mul_of_nonneg_right hpow (pow_nonneg hPz.1.le t)
  · obtain ⟨k : ℕ, hk⟩ := exists_nat_ge nu
    have hsum : Summable (fun t : ℕ ↦ (t : ℝ) ^ k * P_z ^ t) :=
      summable_pow_mul_geometric_of_norm_lt_one k hnorm
    have hsum1 : Summable (fun t : ℕ ↦ (t : ℝ) ^ k * P_z ^ t + P_z ^ t) :=
      hsum.add (summable_geometric_of_lt_one hPz.1.le hPz.2)
    have hzero : Tendsto (fun t : ℕ ↦ 2 ^ k * ((t : ℝ) ^ k * P_z ^ t + P_z ^ t)) atTop (𝓝 0) := by
      simpa using hsum1.tendsto_atTop_zero.const_mul ((2 : ℝ) ^ k)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero
      (fun t ↦ mul_nonneg (by positivity) (pow_nonneg hPz.1.le t)) (fun t ↦ ?_)
    have ht_ge1 : (1 : ℝ) ≤ (t : ℝ) + 1 := by linarith
    have hrpow : ((t : ℝ) + 1) ^ nu ≤ ((t : ℝ) + 1) ^ (k : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le ht_ge1 hk
    rw [Real.rpow_natCast] at hrpow
    have hpoly : ((t : ℝ) + 1) ^ k ≤ 2 ^ k * ((t : ℝ) ^ k + 1) := by
      cases t with
      | zero =>
        simp only [Nat.cast_zero, zero_add, one_pow]
        have h12 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
        have h0k : (0 : ℝ) ≤ (0 : ℝ) ^ k := pow_nonneg le_rfl k
        nlinarith
      | succ n =>
        have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
        have hle : ((n + 1 : ℕ) : ℝ) + 1 ≤ 2 * ((n + 1 : ℕ) : ℝ) := by linarith
        calc (((n + 1 : ℕ) : ℝ) + 1) ^ k ≤ (2 * ((n + 1 : ℕ) : ℝ)) ^ k :=
              pow_le_pow_left₀ (by positivity) hle k
          _ = 2 ^ k * ((n + 1 : ℕ) : ℝ) ^ k := mul_pow _ _ _
          _ ≤ 2 ^ k * (((n + 1 : ℕ) : ℝ) ^ k + 1) := by
              linarith [pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) k]
    calc ((t : ℝ) + 1) ^ nu * P_z ^ t
        ≤ ((t : ℝ) + 1) ^ k * P_z ^ t := mul_le_mul_of_nonneg_right hrpow (pow_nonneg hPz.1.le t)
      _ ≤ (2 ^ k * ((t : ℝ) ^ k + 1)) * P_z ^ t :=
          mul_le_mul_of_nonneg_right hpoly (pow_nonneg hPz.1.le t)
      _ = 2 ^ k * ((t : ℝ) ^ k * P_z ^ t + P_z ^ t) := by ring

lemma step3_pathwise_grad_error_bound {m d : ℕ} {Data Ω : Type*} [MeasurableSpace Data]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] (hm : 0 < m)
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradf : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradL : Fin m → EuclideanSpace ℝ (Fin d) → Data → EuclideanSpace ℝ (Fin d)}
    {X : Fin m → ℕ → Ω → Data} {κ L d_l : ℝ}
    (hAssump2 : HasBoundedVarianceLipschitzGrad μ F gradF gradf gradL X κ L)
    (hAssump3 : HasBoundedGradL1 gradL d_l)
    {R : Matrix (Fin m) (Fin m) ℝ} {C : Matrix (Fin m) (Fin m) ℝ}
    (hRC : HasSpanningTreeWeights R C)
    (θ : Fin m → EuclideanSpace ℝ (Fin d)) (x : Fin m → ℕ → Data) (t : ℕ)
    (u : Fin m → ℝ) (RK : ℝ) (hθ_ball : ∀ i : Fin m, ‖θ i‖ ≤ RK) (ω : Ω)
    (hx_eq : ∀ i k, x i k = X i k ω) :
    ‖gradF (agentAvgTheta u θ) -
        ((1 / (m : ℝ)) : ℝ) • ∑ i : Fin m, onlineLocalGrad gradL x i t (θ i)‖ ^ 2 ≤
      (2 * L ^ 2 * delta2R R C hRC ^ 2 / (m : ℝ)) * thetaLyapError R C hRC u θ +
        (2 / (m : ℝ)) * ∑ i : Fin m, ballGradErrorMajorant gradf gradL X i t RK ω := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hLipf := (hasBoundedVarianceLipschitzGrad_iff.mp hAssump2).2.2.2.2.1
  have havgF := (hasBoundedVarianceLipschitzGrad_iff.mp hAssump2).2.2.2.1 (agentAvgTheta u θ)
  let barθ := agentAvgTheta u θ
  let a : Fin m → EuclideanSpace ℝ (Fin d) := fun i ↦ gradf i barθ - gradf i (θ i)
  let b : Fin m → EuclideanSpace ℝ (Fin d) := fun i ↦
    gradf i (θ i) - onlineLocalGrad gradL x i t (θ i)
  have hsplit : gradF barθ - ((1 / (m : ℝ)) : ℝ) • ∑ i : Fin m, onlineLocalGrad gradL x i t (θ i) =
      ((1 / (m : ℝ)) : ℝ) • ∑ i : Fin m, a i + ((1 / (m : ℝ)) : ℝ) • ∑ i : Fin m, b i := by
    rw [havgF, ← smul_sub, ← Finset.sum_sub_distrib, ← smul_add, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; dsimp [a, b]; abel
  have havg_sq : ∀ z : Fin m → EuclideanSpace ℝ (Fin d),
      ‖((1 / (m : ℝ)) : ℝ) • ∑ i : Fin m, z i‖ ^ 2 ≤ (1 / (m : ℝ)) * ∑ i : Fin m, ‖z i‖ ^ 2 := by
    intro z
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
    have hnorm : ‖∑ i : Fin m, z i‖ ^ 2 ≤ (m : ℝ) * ∑ i : Fin m, ‖z i‖ ^ 2 := by
      have h1 : ‖∑ i : Fin m, z i‖ ≤ ∑ i : Fin m, 1 * ‖z i‖ := by
        simpa using norm_sum_le (Finset.univ : Finset (Fin m)) z
      calc ‖∑ i : Fin m, z i‖ ^ 2 ≤ (∑ i : Fin m, 1 * ‖z i‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ ≤ (∑ _i : Fin m, (1 : ℝ) ^ 2) * ∑ i : Fin m, ‖z i‖ ^ 2 :=
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ ↦ (1 : ℝ)) (fun i ↦ ‖z i‖)
        _ = (m : ℝ) * ∑ i : Fin m, ‖z i‖ ^ 2 := by simp
    calc (1 / (m : ℝ)) ^ 2 * ‖∑ i : Fin m, z i‖ ^ 2
        ≤ (1 / (m : ℝ)) ^ 2 * ((m : ℝ) * ∑ i : Fin m, ‖z i‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hnorm (sq_nonneg _)
      _ = (1 / (m : ℝ)) * ∑ i : Fin m, ‖z i‖ ^ 2 := by field_simp [hm_pos.ne']
  have h2 : ‖((1 / (m : ℝ)) : ℝ) • ∑ i : Fin m, a i +
      ((1 / (m : ℝ)) : ℝ) • ∑ i : Fin m, b i‖ ^ 2 ≤
      2 * ‖((1 / (m : ℝ)) : ℝ) • ∑ i : Fin m, a i‖ ^ 2 +
        2 * ‖((1 / (m : ℝ)) : ℝ) • ∑ i : Fin m, b i‖ ^ 2 := by
    have htri := norm_add_le (((1 / (m : ℝ)) : ℝ) • ∑ i : Fin m, a i)
      (((1 / (m : ℝ)) : ℝ) • ∑ i : Fin m, b i)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖((1 / (m : ℝ)) : ℝ) • ∑ i : Fin m, a i‖ -
      ‖((1 / (m : ℝ)) : ℝ) • ∑ i : Fin m, b i‖)]
  have ha_le : ∑ i : Fin m, ‖a i‖ ^ 2 ≤
      L ^ 2 * delta2R R C hRC ^ 2 * thetaLyapError R C hRC u θ := by
    have h1 : ∑ i : Fin m, ‖a i‖ ^ 2 ≤ L ^ 2 * ∑ i : Fin m, ‖θ i - barθ‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hli := (hLipf i barθ (θ i)).trans_eq (by rw [norm_sub_rev])
      calc ‖a i‖ ^ 2 ≤ (L * ‖θ i - barθ‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hli 2
        _ = L ^ 2 * ‖θ i - barθ‖ ^ 2 := mul_pow _ _ _
    exact h1.trans ((mul_le_mul_of_nonneg_left
      (sum_theta_sub_sq_le_delta2R_sq_mul_thetaLyapError R C hRC u θ)
      (sq_nonneg L)).trans_eq (by ring))
  have hb_le : ∑ i : Fin m, ‖b i‖ ^ 2 ≤
      ∑ i : Fin m, ballGradErrorMajorant gradf gradL X i t RK ω := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have heq_x : onlineLocalGrad gradL x i t (θ i) =
        onlineLocalGrad gradL (fun j k ↦ X j k ω) i t (θ i) := by
      simp only [onlineLocalGrad_apply]
      congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [hx_eq i k]
    dsimp [b]; rw [heq_x]
    exact norm_sub_onlineLocalGrad_sq_le_ballGradErrorMajorant hAssump2 hAssump3 i t (hθ_ball i) ω
  rw [hsplit]
  calc ‖((1 / (m : ℝ)) : ℝ) • ∑ i : Fin m, a i + ((1 / (m : ℝ)) : ℝ) • ∑ i : Fin m, b i‖ ^ 2
      ≤ 2 * ((1 / (m : ℝ)) * ∑ i : Fin m, ‖a i‖ ^ 2) +
          2 * ((1 / (m : ℝ)) * ∑ i : Fin m, ‖b i‖ ^ 2) :=
        h2.trans (add_le_add (mul_le_mul_of_nonneg_left (havg_sq a) two_pos.le)
          (mul_le_mul_of_nonneg_left (havg_sq b) two_pos.le))
    _ ≤ 2 * ((1 / (m : ℝ)) * (L ^ 2 * delta2R R C hRC ^ 2 * thetaLyapError R C hRC u θ)) +
          2 * ((1 / (m : ℝ)) * ∑ i : Fin m, ballGradErrorMajorant gradf gradL X i t RK ω) :=
        add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha_le (by positivity))
          two_pos.le)
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb_le (by positivity)) two_pos.le)
    _ = (2 * L ^ 2 * delta2R R C hRC ^ 2 / (m : ℝ)) * thetaLyapError R C hRC u θ +
          (2 / (m : ℝ)) * ∑ i : Fin m, ballGradErrorMajorant gradf gradL X i t RK ω := by ring

private lemma sq_sum5_le {a b c d e : ℝ} :
    (a + b + c + d + e) ^ 2 ≤ 5 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d), sq_nonneg (a - e),
    sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (b - e), sq_nonneg (c - d), sq_nonneg (c - e),
    sq_nonneg (d - e)]

lemma norm_add5_sq_le {E : Type*} [SeminormedAddCommGroup E] (a b c d e : E) :
    ‖a + b + c + d + e‖ ^ 2 ≤ 5 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2 + ‖e‖ ^ 2) := by
  have h1 : ‖a + b + c + d + e‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ :=
    (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)) le_rfl)
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans sq_sum5_le

lemma real_inner_le_half_sq_of_pos {a b ε : ℝ} (hε : 0 < ε) :
    a * b ≤ (ε / 2) * a ^ 2 + (1 / (2 * ε)) * b ^ 2 := by
  have hsq : 0 ≤ (ε * a - b) ^ 2 := sq_nonneg _
  have hdiv : 0 ≤ (ε * a - b) ^ 2 / (2 * ε) := div_nonneg hsq (by positivity)
  have heq : (ε * a - b) ^ 2 / (2 * ε) = (ε / 2) * a ^ 2 + (1 / (2 * ε)) * b ^ 2 - a * b := by
    field_simp [hε.ne']; ring
  linarith

end Step3GradientErrorHelpers

end

end Papers.arxiv_2605_29845
