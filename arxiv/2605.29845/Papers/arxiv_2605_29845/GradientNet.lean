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

/-!
# Empirical Gradient Error Majorant and Euclidean Ball Covering Net

Defines the pathwise supremum `ballGradErrorMajorant` of the squared empirical local gradient error
over a closed Euclidean ball `Metric.closedBall 0 R`, establishes its uniform boundedness,
measurability (via countable dense restriction), and integrability, and constructs the explicit
grid covering net `ballNet` for `arXiv:2605.29845`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `ballGradErrorMajorant`: pathwise supremum of `‖∇f_i(θ) - ∇f_t^i(θ)‖^2` on `closedBall 0 R`.
- `norm_gradf_le_dl`, `norm_onlineLocalGrad_le_dl`, `norm_sub_onlineLocalGrad_le_two_dl`: uniform
  gradient norm bounds under Assumptions 2 and 3.
- `norm_sub_onlineLocalGrad_sq_le_ballGradErrorMajorant`, `ballGradErrorMajorant_le`,
  `measurable_ballGradErrorMajorant`, `integrable_ballGradErrorMajorant`: properties of the
  majorant.
- `ballNet`, `card_ballNet_le`, `exists_mem_ballNet_dist_le`: explicit finite covering net.

## Source correspondence

- `...tex`: Appendix Step III (uniform-in-ball empirical gradient
  concentration covering net and majorant).
-/

public section

namespace Papers.arxiv_2605_29845

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology

noncomputable section

section GradientMajorantAndNet

/-- Pathwise supremum of the squared empirical local gradient error
$\|\nabla f_i(\theta) - \nabla f_t^i(\theta)\|^2$ over the closed ball $\overline{B}(0, R)$. -/
def ballGradErrorMajorant {m d : ℕ} {Data Ω : Type*}
    (gradf : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gradL : Fin m → EuclideanSpace ℝ (Fin d) → Data → EuclideanSpace ℝ (Fin d))
    (X : Fin m → ℕ → Ω → Data) (i : Fin m) (t : ℕ) (R : ℝ) (ω : Ω) : ℝ :=
  ⨆ θ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
    ‖gradf i θ - onlineLocalGrad gradL (fun j k ↦ X j k ω) i t θ‖ ^ 2

lemma ballGradErrorMajorant_def {m d : ℕ} {Data Ω : Type*}
    (gradf : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gradL : Fin m → EuclideanSpace ℝ (Fin d) → Data → EuclideanSpace ℝ (Fin d))
    (X : Fin m → ℕ → Ω → Data) (i : Fin m) (t : ℕ) (R : ℝ) (ω : Ω) :
    ballGradErrorMajorant gradf gradL X i t R ω =
      ⨆ θ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
        ‖gradf i θ - onlineLocalGrad gradL (fun j k ↦ X j k ω) i t θ‖ ^ 2 := by rfl

@[simp]
lemma ballGradErrorMajorant_apply {m d : ℕ} {Data Ω : Type*}
    (gradf : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gradL : Fin m → EuclideanSpace ℝ (Fin d) → Data → EuclideanSpace ℝ (Fin d))
    (X : Fin m → ℕ → Ω → Data) (i : Fin m) (t : ℕ) (R : ℝ) (ω : Ω) :
    ballGradErrorMajorant gradf gradL X i t R ω =
      ⨆ θ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
        ‖gradf i θ - onlineLocalGrad gradL (fun j k ↦ X j k ω) i t θ‖ ^ 2 := by rfl

/-- Under Assumptions 2 and 3, the expected local gradient satisfies `‖gradf i θ‖ ≤ d_l`. -/
theorem norm_gradf_le_dl {m d : ℕ} {Data Ω : Type*} [MeasurableSpace Data]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradf : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradL : Fin m → EuclideanSpace ℝ (Fin d) → Data → EuclideanSpace ℝ (Fin d)}
    {X : Fin m → ℕ → Ω → Data} {κ L d_l : ℝ}
    (hAssump2 : HasBoundedVarianceLipschitzGrad μ F gradF gradf gradL X κ L)
    (hAssump3 : HasBoundedGradL1 gradL d_l)
    (i : Fin m) (θ : EuclideanSpace ℝ (Fin d)) :
    ‖gradf i θ‖ ≤ d_l := by
  rcases hasBoundedVarianceLipschitzGrad_iff.mp hAssump2 with
    ⟨_, _, _, _, _, _, _, _, _, _, h_int, _, h_mean, _⟩
  rcases hasBoundedGradL1_iff.mp hAssump3 with ⟨_, hdl_bound⟩
  rw [← h_mean i 0 θ]
  calc ‖∫ ω, gradL i θ (X i 0 ω) ∂μ‖
      ≤ ∫ ω, ‖gradL i θ (X i 0 ω)‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ _ω, d_l ∂μ :=
        integral_mono (h_int i 0 θ).norm (integrable_const d_l) fun ω ↦
          (norm_le_vecL1Norm _).trans (hdl_bound i (X i 0 ω) θ)
    _ = d_l := by simp [Measure.real]

/-- Under Assumption 3, the empirical local gradient satisfies `‖onlineLocalGrad ...‖ ≤ d_l`. -/
lemma norm_onlineLocalGrad_le_dl {m d : ℕ} {Data : Type*}
    {gradL : Fin m → EuclideanSpace ℝ (Fin d) → Data → EuclideanSpace ℝ (Fin d)}
    {d_l : ℝ} (hAssump3 : HasBoundedGradL1 gradL d_l)
    (x : Fin m → ℕ → Data) (i : Fin m) (t : ℕ) (θ : EuclideanSpace ℝ (Fin d)) :
    ‖onlineLocalGrad gradL x i t θ‖ ≤ d_l := by
  rcases hasBoundedGradL1_iff.mp hAssump3 with ⟨_, hdl_bound⟩
  rw [onlineLocalGrad_apply, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc (1 / ((t : ℝ) + 1)) * ‖∑ k ∈ Finset.range (t + 1), gradL i θ (x i k)‖
      ≤ (1 / ((t : ℝ) + 1)) * ∑ k ∈ Finset.range (t + 1), ‖gradL i θ (x i k)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (1 / ((t : ℝ) + 1)) * ∑ _k ∈ Finset.range (t + 1), d_l :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦
          (norm_le_vecL1Norm _).trans (hdl_bound i (x i k) θ)) (by positivity)
    _ = d_l := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        field_simp [(by positivity : ((t : ℝ) + 1) ≠ 0)]

/-- Under Assumptions 2 and 3, the empirical gradient error is uniformly bounded by `2 * d_l`. -/
lemma norm_sub_onlineLocalGrad_le_two_dl {m d : ℕ} {Data Ω : Type*} [MeasurableSpace Data]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradf : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradL : Fin m → EuclideanSpace ℝ (Fin d) → Data → EuclideanSpace ℝ (Fin d)}
    {X : Fin m → ℕ → Ω → Data} {κ L d_l : ℝ}
    (hAssump2 : HasBoundedVarianceLipschitzGrad μ F gradF gradf gradL X κ L)
    (hAssump3 : HasBoundedGradL1 gradL d_l)
    (i : Fin m) (t : ℕ) (θ : EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    ‖gradf i θ - onlineLocalGrad gradL (fun j k ↦ X j k ω) i t θ‖ ≤ 2 * d_l := by
  calc ‖gradf i θ - onlineLocalGrad gradL (fun j k ↦ X j k ω) i t θ‖
      ≤ ‖gradf i θ‖ + ‖onlineLocalGrad gradL (fun j k ↦ X j k ω) i t θ‖ := norm_sub_le _ _
    _ ≤ d_l + d_l := add_le_add (norm_gradf_le_dl hAssump2 hAssump3 i θ)
        (norm_onlineLocalGrad_le_dl hAssump3 _ i t θ)
    _ = 2 * d_l := by ring

/-- Boundedness above of the family defining `ballGradErrorMajorant`. -/
lemma bddAbove_ballGradError {m d : ℕ} {Data Ω : Type*} [MeasurableSpace Data]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradf : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradL : Fin m → EuclideanSpace ℝ (Fin d) → Data → EuclideanSpace ℝ (Fin d)}
    {X : Fin m → ℕ → Ω → Data} {κ L d_l : ℝ}
    (hAssump2 : HasBoundedVarianceLipschitzGrad μ F gradF gradf gradL X κ L)
    (hAssump3 : HasBoundedGradL1 gradL d_l)
    (i : Fin m) (t : ℕ) (R : ℝ) (ω : Ω) :
    BddAbove (Set.range fun θ : EuclideanSpace ℝ (Fin d) ↦
      ⨆ (_ : θ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R),
        ‖gradf i θ - onlineLocalGrad gradL (fun j k ↦ X j k ω) i t θ‖ ^ 2) := by
  refine ⟨(2 * d_l) ^ 2, ?_⟩
  rintro _ ⟨θ, rfl⟩
  by_cases hθ : θ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R
  · dsimp only
    rw [ciSup_pos hθ]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (norm_sub_onlineLocalGrad_le_two_dl hAssump2 hAssump3 i t θ ω) 2
  · simp [hθ, sq_nonneg]

/-- Pathwise bound of the empirical gradient error by `ballGradErrorMajorant` on the ball. -/
lemma norm_sub_onlineLocalGrad_sq_le_ballGradErrorMajorant {m d : ℕ} {Data Ω : Type*}
    [MeasurableSpace Data] {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradf : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradL : Fin m → EuclideanSpace ℝ (Fin d) → Data → EuclideanSpace ℝ (Fin d)}
    {X : Fin m → ℕ → Ω → Data} {κ L d_l : ℝ}
    (hAssump2 : HasBoundedVarianceLipschitzGrad μ F gradF gradf gradL X κ L)
    (hAssump3 : HasBoundedGradL1 gradL d_l)
    (i : Fin m) (t : ℕ) {R : ℝ} {θ : EuclideanSpace ℝ (Fin d)} (hθ : ‖θ‖ ≤ R) (ω : Ω) :
    ‖gradf i θ - onlineLocalGrad gradL (fun j k ↦ X j k ω) i t θ‖ ^ 2 ≤
      ballGradErrorMajorant gradf gradL X i t R ω := by
  have hmem : θ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hθ
  rw [ballGradErrorMajorant_apply]
  calc ‖gradf i θ - onlineLocalGrad gradL (fun j k ↦ X j k ω) i t θ‖ ^ 2
      = ⨆ (_ : θ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R),
          ‖gradf i θ - onlineLocalGrad gradL (fun j k ↦ X j k ω) i t θ‖ ^ 2 := by
        rw [ciSup_pos hmem]
    _ ≤ ⨆ θ' ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
          ‖gradf i θ' - onlineLocalGrad gradL (fun j k ↦ X j k ω) i t θ'‖ ^ 2 :=
        le_ciSup (bddAbove_ballGradError hAssump2 hAssump3 i t R ω) θ

/-- `ballGradErrorMajorant` is uniformly bounded in `[0, (2 * d_l) ^ 2]` for `0 ≤ R`. -/
lemma ballGradErrorMajorant_le {m d : ℕ} {Data Ω : Type*} [MeasurableSpace Data]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradf : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradL : Fin m → EuclideanSpace ℝ (Fin d) → Data → EuclideanSpace ℝ (Fin d)}
    {X : Fin m → ℕ → Ω → Data} {κ L d_l : ℝ}
    (hAssump2 : HasBoundedVarianceLipschitzGrad μ F gradF gradf gradL X κ L)
    (hAssump3 : HasBoundedGradL1 gradL d_l)
    (i : Fin m) (t : ℕ) {R : ℝ} (hR : 0 ≤ R) (ω : Ω) :
    0 ≤ ballGradErrorMajorant gradf gradL X i t R ω ∧
      ballGradErrorMajorant gradf gradL X i t R ω ≤ (2 * d_l) ^ 2 := by
  refine ⟨(sq_nonneg _).trans (norm_sub_onlineLocalGrad_sq_le_ballGradErrorMajorant
      hAssump2 hAssump3 i t (θ := 0) (by simp [hR]) ω), ?_⟩
  rw [ballGradErrorMajorant_apply]
  refine ciSup_le fun θ ↦ ?_
  by_cases hθ : θ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R
  · rw [ciSup_pos hθ]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (norm_sub_onlineLocalGrad_le_two_dl hAssump2 hAssump3 i t θ ω) 2
  · simp [hθ, sq_nonneg]

private lemma continuous_onlineLocalGrad {m d : ℕ} {Data : Type*}
    {gradL : Fin m → EuclideanSpace ℝ (Fin d) → Data → EuclideanSpace ℝ (Fin d)}
    {L : ℝ} (hLipL : ∀ i data θ₁ θ₂, ‖gradL i θ₁ data - gradL i θ₂ data‖ ≤ L * ‖θ₁ - θ₂‖)
    (x : Fin m → ℕ → Data) (i : Fin m) (t : ℕ) :
    Continuous (fun θ ↦ onlineLocalGrad gradL x i t θ) := by
  simp_rw [onlineLocalGrad_apply]
  have hterm : ∀ k ∈ Finset.range (t + 1), Continuous (fun θ ↦ gradL i θ (x i k)) := fun k _ ↦
    Metric.continuous_iff.mpr fun θ ε hε ↦ by
      by_cases hL : L ≤ 0
      · refine ⟨1, one_pos, fun θ' _ ↦ ?_⟩
        rw [dist_eq_norm]
        have hle := hLipL i (x i k) θ' θ
        have h0 : L * ‖θ' - θ‖ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hL (norm_nonneg _)
        linarith [norm_nonneg (gradL i θ' (x i k) - gradL i θ (x i k))]
      · push Not at hL
        refine ⟨ε / L, div_pos hε hL, fun θ' hθ' ↦ ?_⟩
        rw [dist_eq_norm] at hθ' ⊢
        exact (hLipL i (x i k) θ' θ).trans_lt
          ((mul_lt_mul_of_pos_left hθ' hL).trans_eq (mul_div_cancel₀ ε hL.ne'))
  exact (continuous_finsetSum (Finset.range (t + 1)) hterm).const_smul ((1 / ((t : ℝ) + 1) : ℝ))

private lemma continuous_gradf {m d : ℕ}
    {gradf : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L : ℝ} (hL : 0 < L) (hLipf : ∀ i θ₁ θ₂, ‖gradf i θ₁ - gradf i θ₂‖ ≤ L * ‖θ₁ - θ₂‖)
    (i : Fin m) : Continuous (gradf i) :=
  Metric.continuous_iff.mpr fun θ ε hε ↦ ⟨ε / L, div_pos hε hL, fun θ' hθ' ↦ by
    rw [dist_eq_norm] at hθ' ⊢
    exact (hLipf i θ' θ).trans_lt
      ((mul_lt_mul_of_pos_left hθ' hL).trans_eq (mul_div_cancel₀ ε hL.ne'))⟩

/-- Measurability of `ballGradErrorMajorant` via restriction to a countable dense subset of the
closed ball. -/
lemma measurable_ballGradErrorMajorant {m d : ℕ} {Data Ω : Type*} [MeasurableSpace Data]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradf : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradL : Fin m → EuclideanSpace ℝ (Fin d) → Data → EuclideanSpace ℝ (Fin d)}
    {X : Fin m → ℕ → Ω → Data} {κ L d_l : ℝ}
    (hAssump2 : HasBoundedVarianceLipschitzGrad μ F gradF gradf gradL X κ L)
    (hAssump3 : HasBoundedGradL1 gradL d_l)
    (i : Fin m) (t : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    Measurable (ballGradErrorMajorant gradf gradL X i t R) := by
  rcases hasBoundedVarianceLipschitzGrad_iff.mp hAssump2 with
    ⟨_, hL, _, _, hLipf, hLipL, hX_meas, _, _, hgradL_meas, _, _, _, _⟩
  obtain ⟨D, hD_cnt, hD_dense⟩ :=
    TopologicalSpace.exists_countable_dense (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)
  have hB_ne : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R).Nonempty :=
    Metric.nonempty_closedBall.mpr hR
  have : Nonempty (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) := hB_ne.to_subtype
  have hD_ne : D.Nonempty := hD_dense.nonempty
  have : Countable D := hD_cnt.to_subtype
  have : Nonempty D := hD_ne.to_subtype
  let g : EuclideanSpace ℝ (Fin d) → Ω → ℝ := fun θ ω ↦
    ‖gradf i θ - onlineLocalGrad gradL (fun j k ↦ X j k ω) i t θ‖ ^ 2
  have hg_meas : ∀ θ, Measurable (g θ) := fun θ ↦ by
    have hsum : Measurable (fun ω ↦ ∑ k ∈ Finset.range (t + 1), gradL i θ (X i k ω)) :=
      Finset.measurable_sum _ fun k _ ↦
        (hgradL_meas i).comp (measurable_const.prodMk (hX_meas i k))
    have havg : Measurable (fun ω ↦ onlineLocalGrad gradL (fun j k ↦ X j k ω) i t θ) := by
      simp_rw [onlineLocalGrad_apply]
      exact hsum.const_smul (1 / ((t : ℝ) + 1))
    exact (measurable_const.sub havg).norm.pow_const 2
  have heq : ballGradErrorMajorant gradf gradL X i t R = fun ω ↦ ⨆ (θ : D), g θ.1.1 ω := by
    ext ω
    have hbdd_D : BddAbove (Set.range fun θ : D ↦ g θ.1.1 ω) :=
      ⟨(2 * d_l) ^ 2, by
        rintro _ ⟨θ, rfl⟩
        exact pow_le_pow_left₀ (norm_nonneg _)
          (norm_sub_onlineLocalGrad_le_two_dl hAssump2 hAssump3 i t θ.1.1 ω) 2⟩
    refine le_antisymm ?_ (ciSup_le fun θ ↦ ?_)
    · rw [ballGradErrorMajorant_apply]
      refine ciSup_le fun θ ↦ ?_
      by_cases hθ : θ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R
      · rw [ciSup_pos hθ]
        obtain ⟨u, huD, hu_lim⟩ := mem_closure_iff_seq_limit.mp (hD_dense ⟨θ, hθ⟩)
        have hcont : Continuous (fun θ' ↦ g θ' ω) :=
          ((continuous_gradf hL hLipf i).sub
            (continuous_onlineLocalGrad hLipL (fun j k ↦ X j k ω) i t)).norm.pow 2
        have hval_lim : Tendsto (fun n ↦ g (u n).1 ω) atTop (𝓝 (g θ ω)) :=
          (hcont.tendsto θ).comp (continuous_subtype_val.tendsto ⟨θ, hθ⟩ |>.comp hu_lim)
        exact le_of_tendsto hval_lim (Eventually.of_forall fun n ↦
          le_ciSup hbdd_D ⟨u n, huD n⟩)
      · have hzero : (⨆ (_ : θ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R),
            ‖gradf i θ - onlineLocalGrad gradL (fun j k ↦ X j k ω) i t θ‖ ^ 2) = 0 := by
          simp [hθ]
        rw [hzero]
        exact le_ciSup_of_le hbdd_D (Classical.arbitrary D) (sq_nonneg _)
    · exact norm_sub_onlineLocalGrad_sq_le_ballGradErrorMajorant hAssump2 hAssump3 i t
        (by rw [← dist_zero_right]; exact Metric.mem_closedBall.mp θ.1.2) ω
  rw [heq]
  exact Measurable.iSup fun θ ↦ hg_meas θ.1.1

/-- Integrability of `ballGradErrorMajorant` for `0 ≤ R`. -/
lemma integrable_ballGradErrorMajorant {m d : ℕ} {Data Ω : Type*} [MeasurableSpace Data]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradf : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradL : Fin m → EuclideanSpace ℝ (Fin d) → Data → EuclideanSpace ℝ (Fin d)}
    {X : Fin m → ℕ → Ω → Data} {κ L d_l : ℝ}
    (hAssump2 : HasBoundedVarianceLipschitzGrad μ F gradF gradf gradL X κ L)
    (hAssump3 : HasBoundedGradL1 gradL d_l)
    (i : Fin m) (t : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    Integrable (ballGradErrorMajorant gradf gradL X i t R) μ := by
  refine Integrable.of_bound
    (measurable_ballGradErrorMajorant hAssump2 hAssump3 i t hR).aestronglyMeasurable
    ((2 * d_l) ^ 2) (ae_of_all _ fun ω ↦ ?_)
  have hb := ballGradErrorMajorant_le hAssump2 hAssump3 i t hR ω
  rw [Real.norm_of_nonneg hb.1]
  exact hb.2

/-- Explicit finite grid net covering the closed ball `Metric.closedBall 0 R` in
`EuclideanSpace ℝ (Fin d)`. -/
def ballNet (d : ℕ) (R : ℝ) (N : ℕ) : Finset (EuclideanSpace ℝ (Fin d)) :=
  Finset.univ.image (fun f : Fin d → Fin (2 * N + 1) ↦
    WithLp.toLp 2 fun ℓ ↦ R * ((f ℓ : ℝ) - N) / N)

lemma ballNet_def (d : ℕ) (R : ℝ) (N : ℕ) :
    ballNet d R N = Finset.univ.image (fun f : Fin d → Fin (2 * N + 1) ↦
      WithLp.toLp 2 fun ℓ ↦ R * ((f ℓ : ℝ) - N) / N) := by rfl

/-- Cardinality bound for the explicit covering net `ballNet d R N`. -/
lemma card_ballNet_le (d : ℕ) (R : ℝ) (N : ℕ) :
    (ballNet d R N).card ≤ (2 * N + 1) ^ d := by
  rw [ballNet_def]
  refine Finset.card_image_le.trans_eq ?_
  simp

/-- Covering approximation property: every point in `closedBall 0 R` lies within distance
`Real.sqrt d * R / N` of some point in `ballNet d R N`. -/
lemma exists_mem_ballNet_dist_le {d : ℕ} {R : ℝ} (hR : 0 ≤ R) {N : ℕ} (hN : 1 ≤ N)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : ‖θ‖ ≤ R) :
    ∃ θp ∈ ballNet d R N, ‖θ - θp‖ ≤ Real.sqrt (d : ℝ) * R / N := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hN)
  let idx : Fin d → Fin (2 * N + 1) := fun ℓ ↦
    if hR0 : R = 0 then ⟨N, by omega⟩
    else ⟨min (2 * N) ⌊(N : ℝ) * (θ.ofLp ℓ / R + 1)⌋₊, by omega⟩
  refine ⟨WithLp.toLp 2 fun ℓ ↦ R * ((idx ℓ : ℝ) - N) / N,
    Finset.mem_image.mpr ⟨idx, Finset.mem_univ _, rfl⟩, ?_⟩
  have hcoord : ∀ ℓ : Fin d, |θ.ofLp ℓ - R * ((idx ℓ : ℝ) - N) / N| ≤ R / N := by
    intro ℓ
    have hθ_ℓ : |θ.ofLp ℓ| ≤ R := (PiLp.norm_apply_le θ ℓ).trans hθ
    rcases eq_or_lt_of_le hR with rfl | hR_pos
    · have h0 : θ.ofLp ℓ = 0 := by simpa using hθ_ℓ
      simp [h0]
    · have hR_ne : R ≠ 0 := hR_pos.ne'
      obtain ⟨hlow, hhigh⟩ := abs_le.mp hθ_ℓ
      let u : ℝ := (N : ℝ) * (θ.ofLp ℓ / R + 1)
      have hu_nn : 0 ≤ u := by
        dsimp [u]
        refine mul_nonneg hN_pos.le ?_
        have hdiv : -1 ≤ θ.ofLp ℓ / R := (le_div_iff₀ hR_pos).mpr (by linarith)
        linarith
      have hu_le : u ≤ 2 * (N : ℝ) := by
        dsimp [u]
        have h1 : θ.ofLp ℓ / R + 1 ≤ 2 := by
          linarith [(div_le_one hR_pos).mpr hhigh]
        nlinarith
      have hfl_le : ⌊u⌋₊ ≤ 2 * N := by
        by_contra hgt
        push Not at hgt
        have h1 : (2 * N + 1 : ℝ) ≤ (⌊u⌋₊ : ℝ) := by exact_mod_cast hgt
        have h2 : (⌊u⌋₊ : ℝ) ≤ u := Nat.floor_le hu_nn
        linarith
      have hidx_val : (idx ℓ : ℕ) = ⌊u⌋₊ := by
        simp [idx, hR_ne, u, min_eq_right hfl_le]
      have hfl1 : (⌊u⌋₊ : ℝ) ≤ u := Nat.floor_le hu_nn
      have hfl2 : u < (⌊u⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one u
      rw [hidx_val]
      have hdiff : θ.ofLp ℓ - R * (((⌊u⌋₊ : ℕ) : ℝ) - N) / N =
          (R / N) * (u - (⌊u⌋₊ : ℝ)) := by
        dsimp [u]; field_simp [hR_ne, hN_pos.ne']; ring
      rw [hdiff, abs_mul, abs_of_nonneg (div_nonneg hR_pos.le hN_pos.le),
        abs_of_nonneg (sub_nonneg.mpr hfl1)]
      exact mul_le_of_le_one_right (div_nonneg hR_pos.le hN_pos.le) (by linarith)
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ ℓ : Fin d,
      ‖(θ - WithLp.toLp 2 fun ℓ ↦ R * ((idx ℓ : ℝ) - N) / N).ofLp ℓ‖ ^ 2 ≤
      (d : ℝ) * (R / N) ^ 2 := by
    calc ∑ ℓ : Fin d,
          ‖(θ - WithLp.toLp 2 fun ℓ ↦ R * ((idx ℓ : ℝ) - N) / N).ofLp ℓ‖ ^ 2
        = ∑ ℓ : Fin d, |θ.ofLp ℓ - R * ((idx ℓ : ℝ) - N) / N| ^ 2 := by
            refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
            simp [Real.norm_eq_abs]
      _ ≤ ∑ _ℓ : Fin d, (R / N) ^ 2 :=
            Finset.sum_le_sum fun ℓ _ ↦ sq_le_sq.mpr (by
              rw [abs_of_nonneg (div_nonneg hR hN_pos.le), abs_abs]
              exact hcoord ℓ)
      _ = (d : ℝ) * (R / N) ^ 2 := by simp
  calc Real.sqrt (∑ ℓ : Fin d,
        ‖(θ - WithLp.toLp 2 fun ℓ ↦ R * ((idx ℓ : ℝ) - N) / N).ofLp ℓ‖ ^ 2)
      ≤ Real.sqrt ((d : ℝ) * (R / N) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt (d : ℝ) * R / N := by
        rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (div_nonneg hR hN_pos.le)]
        ring

end GradientMajorantAndNet

end

end Papers.arxiv_2605_29845
