module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Rezapour, Vahed Maroufy,
   "Ball-Codifference Screening for Heavy-Tailed Predictors", arXiv:2607.20821 (v1),
   https://arxiv.org/abs/2607.20821. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2607_20821.BallCodifference

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Moments.Variance

/-!
# Local Denominator Expansion and Leave-Two-Out $L^1$ and $L^2$ Rates

Lean 4 formalization of Appendix D and `\eqref{eq:pi_ij}` of Mohsen Rezapour
and Vahed Maroufy, *Ball-Codifference Screening for Heavy-Tailed Predictors* (`arXiv:2607.20821v1`),
under `namespace Papers.arxiv_2607_20821`.

## Main declarations

* `Papers.arxiv_2607_20821.piBall`, `Papers.arxiv_2607_20821.piBall_eq_condExp`,
  `Papers.arxiv_2607_20821.measurable_piBall`, `Papers.arxiv_2607_20821.piBallX`,
  `Papers.arxiv_2607_20821.piBallY`: local product-ball probabilities
  $\pi_{ij} = F(B_X(X_i, X_j) \times B_Y(Y_i, Y_j))$, conditional expectation characterization,
  Borel measurability, and marginal ball probabilities.
* `Papers.arxiv_2607_20821.empC1`, `Papers.arxiv_2607_20821.empC2`,
  `Papers.arxiv_2607_20821.empC3`, `Papers.arxiv_2607_20821.empXi`,
  `Papers.arxiv_2607_20821.empU1`, `Papers.arxiv_2607_20821.empU2`,
  `Papers.arxiv_2607_20821.abs_empC1_le_empDeltaXY`,
  `Papers.arxiv_2607_20821.empLocalCodiff_eq_div`,
  `Papers.arxiv_2607_20821.empBallCodiffSq_eq_denominator_expanded`,
  `Papers.arxiv_2607_20821.empBallCodiffSq_eq_xi_form`: exact denominator and
  $\xi_{ij}$-quotient expansions of `\widehat{BCodif}_s^2`.
* `Papers.arxiv_2607_20821.empDeltaXYLeaveTwo`,
  `Papers.arxiv_2607_20821.cond_variance_empDeltaXYLeaveTwo_le`,
  `Papers.arxiv_2607_20821.abs_fullAvg_sub_subsetAvg_le`,
  `Papers.arxiv_2607_20821.integral_pi_avg_leaveTwo_sq_le`,
  `Papers.arxiv_2607_20821.integral_abs_empKernelAvg_sub_integral_le_of_iIndepFun`,
  `Papers.arxiv_2607_20821.integral_avg_abs_empDeltaXY_sub_piBall_le`,
  `Papers.arxiv_2607_20821.measureReal_avg_abs_empDeltaXY_sub_piBall_ge_le`: leave-two-out
  conditional variance identity and exact $O(n^{-1/2})$ $L^1$/Markov concentration rates for
  $\Delta^{XY}_{ij}$, $\Delta^X_{ij}$, $\Delta^Y_{ij}$, and
  $C^{(1)}_{ij}, C^{(2)}_{ij}, C^{(3)}_{ij}$.

## Source correspondence

* `ball_codifference.tex`: Appendix D (`\label{app:local}`,
  `\eqref{eq:bcodif_denominator_expanded}`, `\eqref{eq:bcodif_xi_form}`, `\eqref{eq:pi_ij}`,
  `\eqref{eq:average_delta_rate}`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2607_20821

/-! ### 1. Local Ball Probabilities (`\eqref{eq:pi_ij}`) -/

section PiBall

section PiBallJoint

variable {𝓧 𝓨 : Type*} [PseudoMetricSpace 𝓧] [MeasurableSpace 𝓧]
  [PseudoMetricSpace 𝓨] [MeasurableSpace 𝓨]

/-- The local product-ball probability
$\pi(w_1, w_2) = F(B_X(w_1.1, w_2.1) \times B_Y(w_1.2, w_2.2))$. -/
noncomputable def piBall (F : Measure (𝓧 × 𝓨)) (w₁ w₂ : 𝓧 × 𝓨) : ℝ :=
  F.real (prodMetricBall w₁ w₂)

lemma piBall_def (F : Measure (𝓧 × 𝓨)) (w₁ w₂ : 𝓧 × 𝓨) :
    piBall F w₁ w₂ = F.real (prodMetricBall w₁ w₂) := rfl

theorem piBall_nonneg (F : Measure (𝓧 × 𝓨)) (w₁ w₂ : 𝓧 × 𝓨) :
    0 ≤ piBall F w₁ w₂ :=
  measureReal_nonneg

theorem piBall_le_one (F : Measure (𝓧 × 𝓨)) [IsProbabilityMeasure F] (w₁ w₂ : 𝓧 × 𝓨) :
    piBall F w₁ w₂ ≤ 1 :=
  measureReal_le_one

/-- Integral representation of `piBall` via the indicator of `prodMetricBall`. -/
theorem piBall_eq_integral [OpensMeasurableSpace 𝓧] [OpensMeasurableSpace 𝓨]
    (F : Measure (𝓧 × 𝓨)) (w₁ w₂ : 𝓧 × 𝓨) :
    piBall F w₁ w₂ =
      ∫ w, (prodMetricBall w₁ w₂).indicator (fun _ ↦ (1 : ℝ)) w ∂F := by
  rw [piBall_def]
  exact (integral_indicator_one (measurableSet_prodMetricBall w₁ w₂)).symm

/-- Joint Borel measurability of `(w₁, w₂) ↦ piBall F w₁ w₂`. -/
theorem measurable_piBall [BorelSpace 𝓧] [SecondCountableTopology 𝓧]
    [BorelSpace 𝓨] [SecondCountableTopology 𝓨] (F : Measure (𝓧 × 𝓨)) [IsFiniteMeasure F] :
    Measurable fun p : (𝓧 × 𝓨) × (𝓧 × 𝓨) ↦ piBall F p.1 p.2 := by
  have hproj : Measurable fun q : ((𝓧 × 𝓨) × (𝓧 × 𝓨)) × (𝓧 × 𝓨) ↦
      (q.1.1, (q.1.2, q.2)) :=
    (measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have hind : Measurable fun q : ((𝓧 × 𝓨) × (𝓧 × 𝓨)) × (𝓧 × 𝓨) ↦
      (prodMetricBall q.1.1 q.1.2).indicator (fun _ ↦ (1 : ℝ)) q.2 :=
    (measurable_prodMetricBall_indicator (𝓧 := 𝓧) (𝓨 := 𝓨)).comp hproj
  have heq : (fun p : (𝓧 × 𝓨) × (𝓧 × 𝓨) ↦ piBall F p.1 p.2) =
      fun p : (𝓧 × 𝓨) × (𝓧 × 𝓨) ↦
        ∫ w, (prodMetricBall p.1 p.2).indicator (fun _ ↦ (1 : ℝ)) w ∂F :=
    funext fun p ↦ piBall_eq_integral F p.1 p.2
  rw [heq]
  exact hind.stronglyMeasurable.integral_prod_right'.measurable

/-- Conditional expectation identity (`\eqref{eq:pi_ij}`): if `W` has law `F` and is independent
of `(W₁, W₂)`, then the conditional probability of `W ∈ prodMetricBall W₁ W₂` given `(W₁, W₂)`
equals `piBall F W₁ W₂` almost surely. -/
theorem piBall_eq_condExp [BorelSpace 𝓧] [SecondCountableTopology 𝓧]
    [BorelSpace 𝓨] [SecondCountableTopology 𝓨]
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Measure (𝓧 × 𝓨)} [IsProbabilityMeasure F]
    {W₁ W₂ W : Ω → 𝓧 × 𝓨} (hW₁ : Measurable W₁) (hW₂ : Measurable W₂) (hW : HasLaw W F P)
    (hind : IndepFun W (fun ω ↦ (W₁ ω, W₂ ω)) P) :
    P[fun ω ↦ (prodMetricBall (W₁ ω) (W₂ ω)).indicator (fun _ ↦ (1 : ℝ)) (W ω) |
        MeasurableSpace.comap (fun ω ↦ (W₁ ω, W₂ ω)) inferInstance] =ᵐ[P]
      fun ω ↦ piBall F (W₁ ω) (W₂ ω) := by
  let Z : Ω → (𝓧 × 𝓨) × (𝓧 × 𝓨) := fun ω ↦ (W₁ ω, W₂ ω)
  have hZ : Measurable Z := hW₁.prodMk hW₂
  have hm : MeasurableSpace.comap Z inferInstance ≤ mΩ := hZ.comap_le
  let W' : Ω → 𝓧 × 𝓨 := hW.aemeasurable.mk W
  have hW_ae : W =ᵐ[P] W' := hW.aemeasurable.ae_eq_mk
  have hW'_meas : Measurable W' := hW.aemeasurable.measurable_mk
  have hW' : HasLaw W' F P := hW.congr hW_ae.symm
  have hind' : IndepFun W' Z P := hind.congr hW_ae EventuallyEq.rfl
  have hcond_ae :
      (fun ω ↦ (prodMetricBall (W₁ ω) (W₂ ω)).indicator (fun _ ↦ (1 : ℝ)) (W ω)) =ᵐ[P]
        fun ω ↦ (prodMetricBall (W₁ ω) (W₂ ω)).indicator (fun _ ↦ (1 : ℝ)) (W' ω) := by
    filter_upwards [hW_ae] with ω hω
    rw [hω]
  refine (condExp_congr_ae hcond_ae).trans ?_
  let g : (𝓧 × 𝓨) × (𝓧 × 𝓨) × (𝓧 × 𝓨) → ℝ :=
    fun q ↦ (prodMetricBall q.1 q.2.1).indicator (fun _ ↦ (1 : ℝ)) q.2.2
  have hg_meas : Measurable g := measurable_prodMetricBall_indicator
  let f : Ω → ℝ := fun ω ↦ g (W₁ ω, (W₂ ω, W' ω))
  have hf_meas : Measurable f :=
    hg_meas.comp (hW₁.prodMk (hW₂.prodMk hW'_meas))
  have hf_bd : ∀ ω, ‖f ω‖ ≤ 1 := fun ω ↦ by
    classical
    dsimp only [f, g]
    by_cases hmem : W' ω ∈ prodMetricBall (W₁ ω) (W₂ ω) <;> simp [hmem]
  have hf_int : Integrable f P :=
    Integrable.of_bound hf_meas.aestronglyMeasurable 1 (ae_of_all _ hf_bd)
  let rhs : Ω → ℝ := fun ω ↦ piBall F (W₁ ω) (W₂ ω)
  have hrhs_meas_m : Measurable[MeasurableSpace.comap Z inferInstance] rhs :=
    (measurable_piBall F).comp (Measurable.of_comap_le le_rfl)
  have hrhs_meas : Measurable rhs := hrhs_meas_m.mono hm le_rfl
  have hrhs_int : Integrable rhs P :=
    Integrable.of_bound hrhs_meas.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (piBall_nonneg _ _ _)]
      exact piBall_le_one _ _ _)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm hf_int
    (fun _ _ _ ↦ hrhs_int.integrableOn) ?_ hrhs_meas_m.aestronglyMeasurable).symm
  intro s hs _
  rcases hs with ⟨B, hB, rfl⟩
  have hmap_prod : P.map (fun ω ↦ (W' ω, Z ω)) = F.prod (P.map Z) := by
    rw [hind'.map_prod_eq_prod_map_map hW'.aemeasurable hZ.aemeasurable, hW'.map_eq]
  have hf_eq : (Z ⁻¹' B).indicator f =
      fun ω ↦ B.indicator (fun _ ↦ (1 : ℝ)) (Z ω) * g ((Z ω).1, ((Z ω).2, W' ω)) := by
    ext ω
    classical
    by_cases hω : Z ω ∈ B <;> simp [Set.mem_preimage, hω, f, Z]
  have hrhs_eq : (Z ⁻¹' B).indicator rhs =
      fun ω ↦ B.indicator (fun _ ↦ (1 : ℝ)) (Z ω) * piBall F (Z ω).1 (Z ω).2 := by
    ext ω
    classical
    by_cases hω : Z ω ∈ B <;> simp [Set.mem_preimage, hω, rhs, Z]
  have hF_integrand :
      Integrable (fun p : (𝓧 × 𝓨) × ((𝓧 × 𝓨) × (𝓧 × 𝓨)) ↦
        B.indicator (fun _ ↦ (1 : ℝ)) p.2 * g (p.2.1, (p.2.2, p.1))) (F.prod (P.map Z)) := by
    have hm1 : Measurable fun p : (𝓧 × 𝓨) × ((𝓧 × 𝓨) × (𝓧 × 𝓨)) ↦
        B.indicator (fun _ ↦ (1 : ℝ)) p.2 :=
      (measurable_const.indicator hB).comp measurable_snd
    have hm2 : Measurable fun p : (𝓧 × 𝓨) × ((𝓧 × 𝓨) × (𝓧 × 𝓨)) ↦
        g (p.2.1, (p.2.2, p.1)) :=
      hg_meas.comp ((measurable_fst.comp measurable_snd).prodMk
        ((measurable_snd.comp measurable_snd).prodMk measurable_fst))
    refine Integrable.of_bound (hm1.mul hm2).aestronglyMeasurable 1 (ae_of_all _ fun p ↦ ?_)
    classical
    rw [Real.norm_eq_abs, abs_mul]
    have hb1 : |B.indicator (fun _ ↦ (1 : ℝ)) p.2| ≤ 1 := by
      by_cases hp : p.2 ∈ B <;> simp [hp]
    have hb2 : |g (p.2.1, (p.2.2, p.1))| ≤ 1 := by
      dsimp only [g]
      by_cases hp : p.1 ∈ prodMetricBall p.2.1 p.2.2 <;> simp [hp]
    exact (mul_le_mul_of_nonneg_left hb2 (abs_nonneg _)).trans_eq (mul_one _) |>.trans hb1
  rw [← integral_indicator (hZ hB), ← integral_indicator (hZ hB), hf_eq, hrhs_eq]
  have hL : ∫ ω, B.indicator (fun _ ↦ (1 : ℝ)) (Z ω) * g ((Z ω).1, ((Z ω).2, W' ω)) ∂P =
      ∫ p : (𝓧 × 𝓨) × ((𝓧 × 𝓨) × (𝓧 × 𝓨)),
        B.indicator (fun _ ↦ (1 : ℝ)) p.2 * g (p.2.1, (p.2.2, p.1)) ∂(F.prod (P.map Z)) := by
    have hF_map : Integrable (fun p : (𝓧 × 𝓨) × ((𝓧 × 𝓨) × (𝓧 × 𝓨)) ↦
        B.indicator (fun _ ↦ (1 : ℝ)) p.2 * g (p.2.1, (p.2.2, p.1)))
        (P.map (fun ω ↦ (W' ω, Z ω))) := by
      rw [hmap_prod]
      exact hF_integrand
    rw [← hmap_prod]
    exact (integral_map (hW'_meas.prodMk hZ).aemeasurable
      hF_map.aestronglyMeasurable).symm
  have hR : ∫ ω, B.indicator (fun _ ↦ (1 : ℝ)) (Z ω) * piBall F (Z ω).1 (Z ω).2 ∂P =
      ∫ z : (𝓧 × 𝓨) × (𝓧 × 𝓨),
        B.indicator (fun _ ↦ (1 : ℝ)) z * piBall F z.1 z.2 ∂(P.map Z) := by
    have hm_rhs : Measurable fun z : (𝓧 × 𝓨) × (𝓧 × 𝓨) ↦
        B.indicator (fun _ ↦ (1 : ℝ)) z * piBall F z.1 z.2 :=
      (measurable_const.indicator hB).mul (measurable_piBall F)
    exact (integral_map hZ.aemeasurable hm_rhs.aestronglyMeasurable).symm
  rw [hL, hR, integral_prod_symm _ hF_integrand]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only
  rw [integral_const_mul, piBall_eq_integral F z.1 z.2]

end PiBallJoint

private lemma measurable_closedMetricBall_indicator {𝓩 : Type*} [PseudoMetricSpace 𝓩]
    [MeasurableSpace 𝓩] [BorelSpace 𝓩] [SecondCountableTopology 𝓩] :
    Measurable fun q : (𝓩 × 𝓩) × 𝓩 ↦
      (closedMetricBall q.1.1 q.1.2).indicator (fun _ ↦ (1 : ℝ)) q.2 := by
  let S : Set ((𝓩 × 𝓩) × 𝓩) := {q | dist q.2 q.1.1 ≤ dist q.1.2 q.1.1}
  have hS : MeasurableSet S := measurableSet_le
    (continuous_dist.comp (continuous_snd.prodMk (continuous_fst.comp continuous_fst))).measurable
    (continuous_dist.comp ((continuous_snd.comp continuous_fst).prodMk
      (continuous_fst.comp continuous_fst))).measurable
  have heq : (fun q : (𝓩 × 𝓩) × 𝓩 ↦
      (closedMetricBall q.1.1 q.1.2).indicator (fun _ ↦ (1 : ℝ)) q.2) =
      S.indicator (fun _ ↦ (1 : ℝ)) := by
    funext q
    classical
    by_cases hq : q ∈ S
    · have hq' : q.2 ∈ closedMetricBall q.1.1 q.1.2 := by simpa [S, mem_closedMetricBall] using hq
      simp [hq, hq']
    · have hq' : q.2 ∉ closedMetricBall q.1.1 q.1.2 := by simpa [S, mem_closedMetricBall] using hq
      simp [hq, hq']
  rw [heq]; exact measurable_const.indicator hS

section PiBallX

variable {𝓧 𝓨 : Type*} [PseudoMetricSpace 𝓧] [MeasurableSpace 𝓧] [MeasurableSpace 𝓨]

/-- Marginal $X$-ball probability $F_X(B_X(x_1, x_2))$. -/
noncomputable def piBallX (F : Measure (𝓧 × 𝓨)) (x₁ x₂ : 𝓧) : ℝ :=
  F.fst.real (closedMetricBall x₁ x₂)

lemma piBallX_def (F : Measure (𝓧 × 𝓨)) (x₁ x₂ : 𝓧) :
    piBallX F x₁ x₂ = F.fst.real (closedMetricBall x₁ x₂) := rfl

theorem piBallX_nonneg (F : Measure (𝓧 × 𝓨)) (x₁ x₂ : 𝓧) : 0 ≤ piBallX F x₁ x₂ :=
  measureReal_nonneg

theorem piBallX_le_one (F : Measure (𝓧 × 𝓨)) [IsProbabilityMeasure F] (x₁ x₂ : 𝓧) :
    piBallX F x₁ x₂ ≤ 1 :=
  measureReal_le_one

/-- Borel measurability of `(x₁, x₂) ↦ piBallX F x₁ x₂`. -/
theorem measurable_piBallX [BorelSpace 𝓧] [SecondCountableTopology 𝓧]
    (F : Measure (𝓧 × 𝓨)) [IsFiniteMeasure F] :
    Measurable fun p : 𝓧 × 𝓧 ↦ piBallX F p.1 p.2 := by
  have heq : (fun p : 𝓧 × 𝓧 ↦ piBallX F p.1 p.2) =
      fun p : 𝓧 × 𝓧 ↦ ∫ x, (closedMetricBall p.1 p.2).indicator (fun _ ↦ (1 : ℝ)) x ∂F.fst :=
    funext fun p ↦ by
      rw [piBallX_def]
      exact (integral_indicator_one (measurableSet_closedMetricBall _ _)).symm
  rw [heq]
  exact (measurable_closedMetricBall_indicator (𝓩 := 𝓧)).stronglyMeasurable
    |>.integral_prod_right'.measurable

end PiBallX

section PiBallY

variable {𝓧 𝓨 : Type*} [MeasurableSpace 𝓧] [PseudoMetricSpace 𝓨] [MeasurableSpace 𝓨]

/-- Marginal $Y$-ball probability $F_Y(B_Y(y_1, y_2))$. -/
noncomputable def piBallY (F : Measure (𝓧 × 𝓨)) (y₁ y₂ : 𝓨) : ℝ :=
  F.snd.real (closedMetricBall y₁ y₂)

lemma piBallY_def (F : Measure (𝓧 × 𝓨)) (y₁ y₂ : 𝓨) :
    piBallY F y₁ y₂ = F.snd.real (closedMetricBall y₁ y₂) := rfl

theorem piBallY_nonneg (F : Measure (𝓧 × 𝓨)) (y₁ y₂ : 𝓨) : 0 ≤ piBallY F y₁ y₂ :=
  measureReal_nonneg

theorem piBallY_le_one (F : Measure (𝓧 × 𝓨)) [IsProbabilityMeasure F] (y₁ y₂ : 𝓨) :
    piBallY F y₁ y₂ ≤ 1 :=
  measureReal_le_one

/-- Borel measurability of `(y₁, y₂) ↦ piBallY F y₁ y₂`. -/
theorem measurable_piBallY [BorelSpace 𝓨] [SecondCountableTopology 𝓨]
    (F : Measure (𝓧 × 𝓨)) [IsFiniteMeasure F] :
    Measurable fun p : 𝓨 × 𝓨 ↦ piBallY F p.1 p.2 := by
  have heq : (fun p : 𝓨 × 𝓨 ↦ piBallY F p.1 p.2) =
      fun p : 𝓨 × 𝓨 ↦ ∫ y, (closedMetricBall p.1 p.2).indicator (fun _ ↦ (1 : ℝ)) y ∂F.snd :=
    funext fun p ↦ by
      rw [piBallY_def]
      exact (integral_indicator_one (measurableSet_closedMetricBall _ _)).symm
  rw [heq]
  exact (measurable_closedMetricBall_indicator (𝓩 := 𝓨)).stronglyMeasurable
    |>.integral_prod_right'.measurable

end PiBallY

end PiBall

/-! ### 2. Empirical Denominator Algebra -/

section LocalAlgebra

variable {n : ℕ}

/-- Empirical numerator sum $C^{(1)}_{ij} = n^{-1} \sum_k \delta^{XY}_{ij;k} \cos(X_k - Y_k)$. -/
noncomputable def empC1 (x y : Fin n → ℝ) (i j : Fin n) : ℝ :=
  (n : ℝ)⁻¹ * ∑ k : Fin n, deltaXY x y i j k * Real.cos (x k - y k)

lemma empC1_def (x y : Fin n → ℝ) (i j : Fin n) :
    empC1 x y i j = (n : ℝ)⁻¹ * ∑ k : Fin n, deltaXY x y i j k * Real.cos (x k - y k) := rfl

/-- Empirical numerator sum $C^{(2)}_{ij} = n^{-1} \sum_k \delta^{XY}_{ij;k} \cos(X_k)$. -/
noncomputable def empC2 (x y : Fin n → ℝ) (i j : Fin n) : ℝ :=
  (n : ℝ)⁻¹ * ∑ k : Fin n, deltaXY x y i j k * Real.cos (x k)

lemma empC2_def (x y : Fin n → ℝ) (i j : Fin n) :
    empC2 x y i j = (n : ℝ)⁻¹ * ∑ k : Fin n, deltaXY x y i j k * Real.cos (x k) := rfl

/-- Empirical numerator sum $C^{(3)}_{ij} = n^{-1} \sum_k \delta^{XY}_{ij;k} \cos(Y_k)$. -/
noncomputable def empC3 (x y : Fin n → ℝ) (i j : Fin n) : ℝ :=
  (n : ℝ)⁻¹ * ∑ k : Fin n, deltaXY x y i j k * Real.cos (y k)

lemma empC3_def (x y : Fin n → ℝ) (i j : Fin n) :
    empC3 x y i j = (n : ℝ)⁻¹ * ∑ k : Fin n, deltaXY x y i j k * Real.cos (y k) := rfl

/-- Empirical ball ratio $\xi_{ij} = \Delta^X_{ij} \Delta^Y_{ij} / \Delta^{XY}_{ij}$. -/
noncomputable def empXi (x y : Fin n → ℝ) (i j : Fin n) : ℝ :=
  (empDeltaX x i j * empDeltaY y i j) / empDeltaXY x y i j

lemma empXi_def (x y : Fin n → ℝ) (i j : Fin n) :
    empXi x y i j = (empDeltaX x i j * empDeltaY y i j) / empDeltaXY x y i j := rfl

/-- Cross kernel $U_1(i,j,l,k) = \delta^{XY}_{ij;l} \delta^{XY}_{ij;k} \cos(X_k - Y_k)$. -/
noncomputable def empU1 (x y : Fin n → ℝ) (i j l k : Fin n) : ℝ :=
  deltaXY x y i j l * deltaXY x y i j k * Real.cos (x k - y k)

lemma empU1_def (x y : Fin n → ℝ) (i j l k : Fin n) :
    empU1 x y i j l k = deltaXY x y i j l * deltaXY x y i j k * Real.cos (x k - y k) := rfl

/-- Cross kernel $U_2(i,j,l,k) = \delta^{XY}_{ij;l} \cos(X_l) \delta^{XY}_{ij;k} \cos(Y_k)$. -/
noncomputable def empU2 (x y : Fin n → ℝ) (i j l k : Fin n) : ℝ :=
  deltaXY x y i j l * Real.cos (x l) * (deltaXY x y i j k * Real.cos (y k))

lemma empU2_def (x y : Fin n → ℝ) (i j l k : Fin n) :
    empU2 x y i j l k = deltaXY x y i j l * Real.cos (x l) * (deltaXY x y i j k * Real.cos (y k)) :=
  rfl

private lemma deltaXY_mem_Icc (x y : Fin n → ℝ) (i j k : Fin n) :
    deltaXY x y i j k ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  rw [deltaXY_eq_indicator]
  by_cases h : (x k, y k) ∈ prodMetricBall (x i, y i) (x j, y j) <;> simp [h]

private lemma abs_empSumWeighted_le_empDeltaXY (x y : Fin n → ℝ) (i j : Fin n) (g : Fin n → ℝ)
    (hg : ∀ k, |g k| ≤ 1) :
    |(n : ℝ)⁻¹ * ∑ k : Fin n, deltaXY x y i j k * g k| ≤ empDeltaXY x y i j := by
  rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)), empDeltaXY_def]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg n))
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [abs_mul, abs_of_nonneg (deltaXY_mem_Icc x y i j k).1]
  exact mul_le_of_le_one_right (deltaXY_mem_Icc x y i j k).1 (hg k)

theorem abs_empC1_le_empDeltaXY (x y : Fin n → ℝ) (i j : Fin n) :
    |empC1 x y i j| ≤ empDeltaXY x y i j :=
  abs_empSumWeighted_le_empDeltaXY x y i j _ fun _ ↦ Real.abs_cos_le_one _

theorem abs_empC2_le_empDeltaXY (x y : Fin n → ℝ) (i j : Fin n) :
    |empC2 x y i j| ≤ empDeltaXY x y i j :=
  abs_empSumWeighted_le_empDeltaXY x y i j _ fun _ ↦ Real.abs_cos_le_one _

theorem abs_empC3_le_empDeltaXY (x y : Fin n → ℝ) (i j : Fin n) :
    |empC3 x y i j| ≤ empDeltaXY x y i j :=
  abs_empSumWeighted_le_empDeltaXY x y i j _ fun _ ↦ Real.abs_cos_le_one _

private lemma empDeltaXY_le_one_local (x y : Fin n → ℝ) (i j : Fin n) :
    empDeltaXY x y i j ≤ 1 := by
  rw [empDeltaXY_def]
  have hn : (0 : ℝ) < n := by exact_mod_cast i.pos
  have hsum : ∑ k : Fin n, deltaXY x y i j k ≤ n :=
    (Finset.sum_le_sum fun k _ ↦ (deltaXY_mem_Icc x y i j k).2).trans_eq (by simp)
  exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn.le)).trans_eq (inv_mul_cancel₀ hn.ne')

theorem abs_empC1_le_one (x y : Fin n → ℝ) (i j : Fin n) : |empC1 x y i j| ≤ 1 :=
  (abs_empC1_le_empDeltaXY x y i j).trans (empDeltaXY_le_one_local x y i j)

theorem abs_empC2_le_one (x y : Fin n → ℝ) (i j : Fin n) : |empC2 x y i j| ≤ 1 :=
  (abs_empC2_le_empDeltaXY x y i j).trans (empDeltaXY_le_one_local x y i j)

theorem abs_empC3_le_one (x y : Fin n → ℝ) (i j : Fin n) : |empC3 x y i j| ≤ 1 :=
  (abs_empC3_le_empDeltaXY x y i j).trans (empDeltaXY_le_one_local x y i j)

/-- Ratio representation of `\widehat{κ}_{ij}` via $C^{(1)}_{ij}, C^{(2)}_{ij}, C^{(3)}_{ij}$
and $\Delta^{XY}_{ij}$. -/
theorem empLocalCodiff_eq_div (x y : Fin n → ℝ) (i j : Fin n) :
    empLocalCodiff x y i j =
      empC1 x y i j / empDeltaXY x y i j -
        (empC2 x y i j * empC3 x y i j) / (empDeltaXY x y i j) ^ 2 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast i.pos
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hN_pos : 0 < empCountXY x y i j := zero_lt_one.trans_le (one_le_empCountXY x y i j)
  have hD_pos : 0 < empDeltaXY x y i j := zero_lt_empDeltaXY x y i j
  have hND : empCountXY x y i j = (n : ℝ) * empDeltaXY x y i j := by
    rw [empDeltaXY_def, ← empCountXY_def, mul_inv_cancel_left₀ hn_ne]
  rw [empLocalCodiff_def, ite_eq_right hN_pos.ne', empC1_def, empC2_def, empC3_def, hND]
  field_simp [hn_ne, hD_pos.ne']

/-- Denominator-expanded identity `\eqref{eq:bcodif_denominator_expanded}`. -/
theorem empBallCodiffSq_eq_denominator_expanded (x y : Fin n → ℝ) :
    empBallCodiffSq x y =
      (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
        (empDeltaXY x y i j - empDeltaX x i j * empDeltaY y i j) ^ 2 *
          (empC1 x y i j / empDeltaXY x y i j -
            (empC2 x y i j * empC3 x y i j) / (empDeltaXY x y i j) ^ 2) := by
  rw [empBallCodiffSq_def]
  exact congrArg ((n : ℝ)⁻¹ ^ 2 * ·) (Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun j _ ↦ by rw [empLocalCodiff_eq_div])

/-- Intermediate $\xi_{ij}$ expansion (`\eqref{eq:bcodif_xi_form}`, first line). -/
theorem empBallCodiffSq_eq_xi_form_intermediate (x y : Fin n → ℝ) :
    empBallCodiffSq x y =
      (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
        (empC1 x y i j - empC2 x y i j * empC3 x y i j / empDeltaXY x y i j) *
          empDeltaXY x y i j *
            (1 - empDeltaX x i j * empDeltaY y i j / empDeltaXY x y i j) ^ 2 := by
  rw [empBallCodiffSq_eq_denominator_expanded]
  refine congrArg ((n : ℝ)⁻¹ ^ 2 * ·) (Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun j _ ↦ ?_)
  have hD : empDeltaXY x y i j ≠ 0 := (zero_lt_empDeltaXY x y i j).ne'
  field_simp [hD]

/-- Four-sum $\xi_{ij}$ expansion (`\eqref{eq:bcodif_xi_form}`, second line). -/
theorem empBallCodiffSq_eq_xi_form (x y : Fin n → ℝ) :
    empBallCodiffSq x y =
      (n : ℝ)⁻¹ ^ 4 * ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n, ∑ k : Fin n,
        (empU1 x y i j l k - empU2 x y i j l k) *
          (1 - 2 * empXi x y i j + (empXi x y i j) ^ 2) := by
  rw [empBallCodiffSq_eq_xi_form_intermediate]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hinner (i j : Fin n) :
      (empC1 x y i j - empC2 x y i j * empC3 x y i j / empDeltaXY x y i j) *
          empDeltaXY x y i j *
            (1 - empDeltaX x i j * empDeltaY y i j / empDeltaXY x y i j) ^ 2 =
        (n : ℝ)⁻¹ ^ 2 * ∑ l : Fin n, ∑ k : Fin n,
          (empU1 x y i j l k - empU2 x y i j l k) *
            (1 - 2 * empXi x y i j + (empXi x y i j) ^ 2) := by
    have hD : empDeltaXY x y i j ≠ 0 := (zero_lt_empDeltaXY x y i j).ne'
    have hfac1 : empC1 x y i j * empDeltaXY x y i j =
        (n : ℝ)⁻¹ ^ 2 * ∑ l : Fin n, ∑ k : Fin n, empU1 x y i j l k := by
      rw [empC1_def, empDeltaXY_def]
      simp_rw [empU1_def]
      rw [mul_mul_mul_comm, ← sq, mul_comm (∑ k : Fin n, deltaXY x y i j k * _),
        Finset.sum_mul_sum]
      refine congrArg ((n : ℝ)⁻¹ ^ 2 * ·) (Finset.sum_congr rfl fun l _ ↦
        Finset.sum_congr rfl fun k _ ↦ by ring)
    have hfac2 : empC2 x y i j * empC3 x y i j =
        (n : ℝ)⁻¹ ^ 2 * ∑ l : Fin n, ∑ k : Fin n, empU2 x y i j l k := by
      rw [empC2_def, empC3_def]
      simp_rw [empU2_def]
      rw [mul_mul_mul_comm, ← sq, Finset.sum_mul_sum]
    have hpref : (empC1 x y i j - empC2 x y i j * empC3 x y i j / empDeltaXY x y i j) *
          empDeltaXY x y i j =
        empC1 x y i j * empDeltaXY x y i j - empC2 x y i j * empC3 x y i j := by
      field_simp [hD]
    have hxi : (1 - empDeltaX x i j * empDeltaY y i j / empDeltaXY x y i j) ^ 2 =
        1 - 2 * empXi x y i j + (empXi x y i j) ^ 2 := by
      rw [empXi_def]; ring
    rw [hpref, hxi, hfac1, hfac2]
    calc ((n : ℝ)⁻¹ ^ 2 * ∑ l : Fin n, ∑ k : Fin n, empU1 x y i j l k -
            (n : ℝ)⁻¹ ^ 2 * ∑ l : Fin n, ∑ k : Fin n, empU2 x y i j l k) *
            (1 - 2 * empXi x y i j + empXi x y i j ^ 2)
        = (n : ℝ)⁻¹ ^ 2 * ((∑ l : Fin n, ∑ k : Fin n, (empU1 x y i j l k - empU2 x y i j l k)) *
            (1 - 2 * empXi x y i j + empXi x y i j ^ 2)) := by
          simp_rw [Finset.sum_sub_distrib]; ring
      _ = (n : ℝ)⁻¹ ^ 2 * ∑ l : Fin n, ∑ k : Fin n,
            (empU1 x y i j l k - empU2 x y i j l k) *
              (1 - 2 * empXi x y i j + empXi x y i j ^ 2) := by
          simp_rw [Finset.sum_mul]
  simp_rw [hinner, ← Finset.mul_sum]
  ring

end LocalAlgebra

/-! ### 3. Leave-Two-Out Conditional Variance and $O(n^{-1/2})$ Rates -/

section LeaveTwoOutRates

/-- Leave-two-out empirical product-ball frequency `\Delta^{XY,-ij}_{ij}`. -/
noncomputable def empDeltaXYLeaveTwo {𝓧 𝓨 : Type*} [PseudoMetricSpace 𝓧]
    [PseudoMetricSpace 𝓨] {n : ℕ} (x : Fin n → 𝓧) (y : Fin n → 𝓨) (i j : Fin n) : ℝ :=
  ((n - 2 : ℕ) : ℝ)⁻¹ * ∑ k ∈ (Finset.univ.erase i).erase j, deltaXY x y i j k

lemma empDeltaXYLeaveTwo_def {𝓧 𝓨 : Type*} [PseudoMetricSpace 𝓧] [PseudoMetricSpace 𝓨]
    {n : ℕ} (x : Fin n → 𝓧) (y : Fin n → 𝓨) (i j : Fin n) :
    empDeltaXYLeaveTwo x y i j =
      ((n - 2 : ℕ) : ℝ)⁻¹ * ∑ k ∈ (Finset.univ.erase i).erase j, deltaXY x y i j k := rfl

/-- Exact conditional variance equality for `\Delta^{XY,-ij}_{ij}` given fixed centers `(w₁, w₂)`
when `i ≠ j` and `3 ≤ n`: `(n - 2)⁻¹ * π(w₁, w₂) * (1 - π(w₁, w₂)) ≤ 1 / (4 * (n - 2))`. -/
theorem cond_variance_empDeltaXYLeaveTwo_le {𝓧 𝓨 : Type*} [PseudoMetricSpace 𝓧]
    [MeasurableSpace 𝓧] [OpensMeasurableSpace 𝓧] [PseudoMetricSpace 𝓨] [MeasurableSpace 𝓨]
    [OpensMeasurableSpace 𝓨] (F : Measure (𝓧 × 𝓨)) [IsProbabilityMeasure F]
    {n : ℕ} (hn : 3 ≤ n) {i j : Fin n} (hij : i ≠ j) (w₁ w₂ : 𝓧 × 𝓨) :
    let S : Finset (Fin n) := (Finset.univ.erase i).erase j
    let f : Fin n → (𝓧 × 𝓨) → ℝ := fun _ w ↦
      (prodMetricBall w₁ w₂).indicator (fun _ ↦ (1 : ℝ)) w
    Var[fun x : S → (𝓧 × 𝓨) ↦ ((n - 2 : ℕ) : ℝ)⁻¹ * ∑ k : S, f k.1 (x k);
        Measure.pi fun _ : S ↦ F] =
      piBall F w₁ w₂ * (1 - piBall F w₁ w₂) / (n - 2 : ℝ) ∧
      piBall F w₁ w₂ * (1 - piBall F w₁ w₂) / (n - 2 : ℝ) ≤ 1 / (4 * ((n - 2 : ℕ) : ℝ)) := by
  intro S f
  have hS_card : S.card = n - 2 := by
    have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [Finset.card_erase_of_mem hj, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin, Nat.sub_sub]
  have hm_f : Measurable fun w : 𝓧 × 𝓨 ↦
      (prodMetricBall w₁ w₂).indicator (fun _ ↦ (1 : ℝ)) w :=
    measurable_const.indicator (measurableSet_prodMetricBall w₁ w₂)
  let π := Measure.pi fun _ : S ↦ F
  have hmem : ∀ k : S, MemLp (fun x : S → 𝓧 × 𝓨 ↦ ((n - 2 : ℕ) : ℝ)⁻¹ * f k.1 (x k)) 2 π :=
    fun k ↦ MemLp.of_bound
      ((measurable_const.mul (hm_f.comp (measurable_pi_apply k))).aestronglyMeasurable)
      ((n - 2 : ℕ) : ℝ)⁻¹ (ae_of_all _ fun x ↦ by
        classical
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
        have hb : |f k.1 (x k)| ≤ 1 := by
          dsimp [f]; by_cases h : x k ∈ prodMetricBall w₁ w₂ <;> simp [h]
        exact mul_le_of_le_one_right (inv_nonneg.mpr (Nat.cast_nonneg _)) hb)
  have hind : iIndepFun (fun (k : S) (x : S → 𝓧 × 𝓨) ↦ ((n - 2 : ℕ) : ℝ)⁻¹ * f k.1 (x k)) π :=
    (iIndepFun_pi (X := fun (_ : S) (w : 𝓧 × 𝓨) ↦ ((n - 2 : ℕ) : ℝ)⁻¹ * f i w)
      fun _ ↦ (measurable_const.mul hm_f).aemeasurable).congr
      fun _ ↦ ae_of_all _ fun _ ↦ rfl
  have heq_sum : (fun x : S → 𝓧 × 𝓨 ↦ ((n - 2 : ℕ) : ℝ)⁻¹ * ∑ k : S, f k.1 (x k)) =
      ∑ k : S, fun x : S → 𝓧 × 𝓨 ↦ ((n - 2 : ℕ) : ℝ)⁻¹ * f k.1 (x k) := by
    ext x; simp [Finset.mul_sum]
  have hvar_single : Var[fun w : 𝓧 × 𝓨 ↦
      (prodMetricBall w₁ w₂).indicator (fun _ ↦ (1 : ℝ)) w; F] =
      piBall F w₁ w₂ * (1 - piBall F w₁ w₂) := by
    have h2 : MemLp (fun w : 𝓧 × 𝓨 ↦
        (prodMetricBall w₁ w₂).indicator (fun _ ↦ (1 : ℝ)) w) 2 F :=
      MemLp.of_bound hm_f.aestronglyMeasurable 1 (ae_of_all _ fun w ↦ by
        classical
        by_cases h : w ∈ prodMetricBall w₁ w₂ <;> simp [h])
    rw [variance_eq_sub h2]
    have hsq :
        ((fun w : 𝓧 × 𝓨 ↦ (prodMetricBall w₁ w₂).indicator (fun _ ↦ (1 : ℝ)) w) ^ 2) =
          fun w : 𝓧 × 𝓨 ↦ (prodMetricBall w₁ w₂).indicator (fun _ ↦ (1 : ℝ)) w := by
      ext w
      classical
      by_cases h : w ∈ prodMetricBall w₁ w₂ <;> simp [h]
    rw [hsq, ← piBall_eq_integral F w₁ w₂]
    ring
  have hvar_k (k : S) :
      Var[fun x : S → 𝓧 × 𝓨 ↦ ((n - 2 : ℕ) : ℝ)⁻¹ * f k.1 (x k); π] =
        (((n - 2 : ℕ) : ℝ)⁻¹) ^ 2 * (piBall F w₁ w₂ * (1 - piBall F w₁ w₂)) := by
    rw [variance_const_mul]
    have hmp := measurePreserving_eval (fun _ : S ↦ F) k
    have hev : Var[fun x : S → 𝓧 × 𝓨 ↦ f k.1 (x k); π] =
        Var[fun w : 𝓧 × 𝓨 ↦ f k.1 w; F] :=
      hmp.variance_fun_comp hm_f.aemeasurable
    rw [hev, hvar_single]
  have hvar_eq : Var[fun x : S → 𝓧 × 𝓨 ↦ ((n - 2 : ℕ) : ℝ)⁻¹ * ∑ k : S, f k.1 (x k); π] =
      piBall F w₁ w₂ * (1 - piBall F w₁ w₂) / (n - 2 : ℝ) := by
    rw [heq_sum, IndepFun.variance_sum (fun k _ ↦ hmem k) fun k _ l _ hkl ↦ hind.indepFun hkl]
    simp_rw [hvar_k]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, hS_card, nsmul_eq_mul]
    have hn2 : ((n - 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcast : (n : ℝ) - 2 = ((n - 2 : ℕ) : ℝ) := by rw [Nat.cast_sub (by omega)]; norm_num
    rw [hcast]
    field_simp [hn2]
  refine ⟨hvar_eq, ?_⟩
  have hquad : piBall F w₁ w₂ * (1 - piBall F w₁ w₂) ≤ 1 / 4 := by
    nlinarith [sq_nonneg (piBall F w₁ w₂ - 1 / 2)]
  have hn2_pos : (0 : ℝ) < (n - 2 : ℕ) := Nat.cast_pos.mpr (by omega)
  have hcast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
  rw [← hcast]
  calc piBall F w₁ w₂ * (1 - piBall F w₁ w₂) / ((n - 2 : ℕ) : ℝ)
      ≤ (1 / 4) / ((n - 2 : ℕ) : ℝ) := div_le_div_of_nonneg_right hquad hn2_pos.le
    _ = 1 / (4 * ((n - 2 : ℕ) : ℝ)) := by ring

/-- Deterministic difference between full average and leave-subset average of a bounded sequence. -/
theorem abs_fullAvg_sub_subsetAvg_le {n : ℕ} {S : Finset (Fin n)} (hn : 3 ≤ n)
    (hS : n - 2 ≤ S.card) {f : Fin n → ℝ} {a b : ℝ} (hf : ∀ k, f k ∈ Set.Icc a b) :
    |(n : ℝ)⁻¹ * ∑ k : Fin n, f k - (S.card : ℝ)⁻¹ * ∑ k ∈ S, f k| ≤
      2 * (b - a) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hS_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr (by omega)
  have hshift : (n : ℝ)⁻¹ * ∑ k : Fin n, f k - (S.card : ℝ)⁻¹ * ∑ k ∈ S, f k =
      (n : ℝ)⁻¹ * ∑ k : Fin n, (f k - a) - (S.card : ℝ)⁻¹ * ∑ k ∈ S, (f k - a) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_sub]
    rw [inv_mul_cancel_left₀ hn_pos.ne', inv_mul_cancel_left₀ hS_pos.ne']
    ring
  rw [hshift]
  let g : Fin n → ℝ := fun k ↦ f k - a
  have hg : ∀ k, 0 ≤ g k ∧ g k ≤ b - a := fun k ↦
    ⟨sub_nonneg.mpr (hf k).1, sub_le_sub_right (hf k).2 a⟩
  have hsplit : ∑ k : Fin n, g k = ∑ k ∈ S, g k + ∑ k ∈ Finset.univ \ S, g k := by
    rw [← Finset.sum_sdiff (Finset.subset_univ S), add_comm]
  have hdiff_card : (Finset.univ \ S).card ≤ 2 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    omega
  have hcomp_eq : (n : ℝ)⁻¹ * ∑ k : Fin n, g k - (S.card : ℝ)⁻¹ * ∑ k ∈ S, g k =
      (n : ℝ)⁻¹ * ∑ k ∈ Finset.univ \ S, g k +
        ((n : ℝ)⁻¹ - (S.card : ℝ)⁻¹) * ∑ k ∈ S, g k := by
    rw [hsplit]; ring
  rw [hcomp_eq]
  have ht1_nn : 0 ≤ (n : ℝ)⁻¹ * ∑ k ∈ Finset.univ \ S, g k :=
    mul_nonneg (inv_nonneg.mpr hn_pos.le) (Finset.sum_nonneg fun k _ ↦ (hg k).1)
  have ht1_le : (n : ℝ)⁻¹ * ∑ k ∈ Finset.univ \ S, g k ≤ 2 * (b - a) / (n : ℝ) := by
    have hsum_le : ∑ k ∈ Finset.univ \ S, g k ≤ 2 * (b - a) := by
      refine (Finset.sum_le_sum fun k _ ↦ (hg k).2).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have hba : 0 ≤ b - a := (hg ⟨0, by omega⟩).1.trans (hg ⟨0, by omega⟩).2
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hdiff_card) hba
    calc (n : ℝ)⁻¹ * ∑ k ∈ Finset.univ \ S, g k ≤ (n : ℝ)⁻¹ * (2 * (b - a)) :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hn_pos.le)
      _ = 2 * (b - a) / (n : ℝ) := by ring
  have hinv_le : (n : ℝ)⁻¹ - (S.card : ℝ)⁻¹ ≤ 0 := by
    have hSn : (S.card : ℝ) ≤ n := by
      exact_mod_cast (Finset.card_le_univ S).trans_eq (Fintype.card_fin n)
    linarith [inv_anti₀ hS_pos hSn]
  have hS_sum_nn : 0 ≤ ∑ k ∈ S, g k := Finset.sum_nonneg fun k _ ↦ (hg k).1
  have hS_sum_le : ∑ k ∈ S, g k ≤ (S.card : ℝ) * (b - a) :=
    (Finset.sum_le_sum fun k _ ↦ (hg k).2).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
  have ht2_le : ((n : ℝ)⁻¹ - (S.card : ℝ)⁻¹) * ∑ k ∈ S, g k ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hinv_le hS_sum_nn
  have ht2_ge : -(2 * (b - a) / (n : ℝ)) ≤ ((n : ℝ)⁻¹ - (S.card : ℝ)⁻¹) * ∑ k ∈ S, g k := by
    have h1 : ((n : ℝ)⁻¹ - (S.card : ℝ)⁻¹) * ((S.card : ℝ) * (b - a)) ≤
        ((n : ℝ)⁻¹ - (S.card : ℝ)⁻¹) * ∑ k ∈ S, g k :=
      mul_le_mul_of_nonpos_left hS_sum_le hinv_le
    have hcoeff : ((n : ℝ)⁻¹ - (S.card : ℝ)⁻¹) * (S.card : ℝ) =
        -((n - S.card : ℕ) : ℝ) / (n : ℝ) := by
      have hSn : S.card ≤ n := (Finset.card_le_univ S).trans_eq (Fintype.card_fin n)
      rw [Nat.cast_sub hSn]
      field_simp [hn_pos.ne', hS_pos.ne']
      ring
    have hba : 0 ≤ b - a := (hg ⟨0, by omega⟩).1.trans (hg ⟨0, by omega⟩).2
    have hnS_le2 : ((n - S.card : ℕ) : ℝ) ≤ 2 := by
      exact_mod_cast show n - S.card ≤ 2 by omega
    have h2 : -(2 * (b - a) / (n : ℝ)) ≤
        ((n : ℝ)⁻¹ - (S.card : ℝ)⁻¹) * ((S.card : ℝ) * (b - a)) := by
      rw [← mul_assoc, hcoeff]
      have hdiv : -(2 / (n : ℝ)) ≤ -(((n - S.card : ℕ) : ℝ) / (n : ℝ)) := by
        rw [neg_le_neg_iff]
        exact div_le_div_of_nonneg_right hnS_le2 hn_pos.le
      calc -(2 * (b - a) / (n : ℝ)) = -(2 / (n : ℝ)) * (b - a) := by ring
        _ ≤ (-(((n - S.card : ℕ) : ℝ) / (n : ℝ))) * (b - a) :=
          mul_le_mul_of_nonneg_right hdiv hba
        _ = -((n - S.card : ℕ) : ℝ) / (n : ℝ) * (b - a) := by rw [neg_div]
    exact h2.trans h1
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma nonempty_of_isProbabilityMeasure {α : Type*} [MeasurableSpace α] (F : Measure α)
    [IsProbabilityMeasure F] : Nonempty α := by
  by_contra h
  rw [not_nonempty_iff] at h
  have hu := IsProbabilityMeasure.measure_univ (μ := F)
  simp [Set.univ_eq_empty_iff.mpr h] at hu

/-- Leave-two-out $O(n^{-1})$ $L^2$ bound for fixed indices `i j` on `Measure.pi`. -/
theorem integral_pi_avg_leaveTwo_sq_le {α : Type*} [MeasurableSpace α] (F : Measure α)
    [IsProbabilityMeasure F] {n : ℕ} (hn : 3 ≤ n) (i j : Fin n) {φ : α → α → α → ℝ}
    (hφ_meas : Measurable fun q : (α × α) × α ↦ φ q.1.1 q.1.2 q.2)
    {a b : ℝ} (hφ_bd : ∀ u v w, φ u v w ∈ Set.Icc a b) :
    let S : Finset (Fin n) := (Finset.univ.erase i).erase j
    let m : α → α → ℝ := fun u v ↦ ∫ w, φ u v w ∂F
    ∫ x : Fin n → α,
        ((S.card : ℝ)⁻¹ * ∑ k ∈ S, (φ (x i) (x j) (x k) - m (x i) (x j))) ^ 2
          ∂(Measure.pi fun _ : Fin n ↦ F) ≤
      (b - a) ^ 2 / (4 * ((n - 2 : ℕ) : ℝ)) := by
  intro S m
  have hS_ge : n - 2 ≤ S.card := by
    have h1 : (Finset.univ.erase i).card = n - 1 :=
      (Finset.card_erase_of_mem (Finset.mem_univ i)).trans (by simp)
    have h2 : (Finset.univ.erase i).card - 1 ≤ S.card := Finset.pred_card_le_card_erase
    omega
  have hS_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr (by omega)
  let πn := Measure.pi fun _ : Fin n ↦ F
  let ψ : α → α → α → ℝ := fun u v w ↦ φ u v w - m u v
  have hm_meas : Measurable fun p : α × α ↦ m p.1 p.2 :=
    hφ_meas.stronglyMeasurable.integral_prod_right'.measurable
  have hψ_meas : Measurable fun q : (α × α) × α ↦ ψ q.1.1 q.1.2 q.2 :=
    hφ_meas.sub (hm_meas.comp measurable_fst)
  have ⟨x₀⟩ : Nonempty α := nonempty_of_isProbabilityMeasure F
  have hba : 0 ≤ b - a := sub_nonneg.mpr ((hφ_bd x₀ x₀ x₀).1.trans (hφ_bd x₀ x₀ x₀).2)
  have hm_mem (u v : α) : m u v ∈ Set.Icc a b := by
    have hmeas_w : Measurable fun w ↦ φ u v w :=
      hφ_meas.comp ((measurable_const (a := (u, v))).prodMk measurable_id)
    have hint_w : Integrable (fun w ↦ φ u v w) F :=
      Integrable.of_bound hmeas_w.aestronglyMeasurable (max |a| |b|) (ae_of_all _ fun w ↦ by
        rw [Real.norm_eq_abs]; exact abs_le_max_abs_abs (hφ_bd u v w).1 (hφ_bd u v w).2)
    refine ⟨?_, ?_⟩
    · simpa [integral_const, probReal_univ] using
        integral_mono (integrable_const a) hint_w fun w ↦ (hφ_bd u v w).1
    · simpa [integral_const, probReal_univ] using
        integral_mono hint_w (integrable_const b) fun w ↦ (hφ_bd u v w).2
  have hψ_bd (u v w : α) : |ψ u v w| ≤ b - a := by
    dsimp [ψ]
    have hw := hφ_bd u v w; have hm := hm_mem u v
    exact abs_le.mpr ⟨by linarith [hw.1, hm.2], by linarith [hw.2, hm.1]⟩
  have hψ_int (k l : Fin n) :
      Integrable (fun x : Fin n → α ↦ ψ (x i) (x j) (x k) * ψ (x i) (x j) (x l)) πn := by
    have hpk : Measurable fun x : Fin n → α ↦ ((x i, x j), x k) :=
      ((measurable_pi_apply i).prodMk (measurable_pi_apply j)).prodMk (measurable_pi_apply k)
    have hpl : Measurable fun x : Fin n → α ↦ ((x i, x j), x l) :=
      ((measurable_pi_apply i).prodMk (measurable_pi_apply j)).prodMk (measurable_pi_apply l)
    have hmk : Measurable fun x : Fin n → α ↦ ψ (x i) (x j) (x k) := hψ_meas.comp hpk
    have hml : Measurable fun x : Fin n → α ↦ ψ (x i) (x j) (x l) := hψ_meas.comp hpl
    refine Integrable.of_bound (hmk.mul hml).aestronglyMeasurable ((b - a) ^ 2)
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, sq]
    exact mul_le_mul (hψ_bd _ _ _) (hψ_bd _ _ _) (abs_nonneg _) hba
  have hsplit_term (k l : Fin n) (hk : k ∈ S) (hl : l ∈ S) :
      ∫ x : Fin n → α, ψ (x i) (x j) (x k) * ψ (x i) (x j) (x l) ∂πn =
        if k = l then
          ∫ r : {s : Fin n // s ≠ k} → α,
            Var[fun u ↦ φ (r ⟨i, by intro h; subst h; simp [S] at hk⟩)
              (r ⟨j, by intro h; subst h; simp [S] at hk⟩) u; F]
              ∂(Measure.pi fun _ : {s : Fin n // s ≠ k} ↦ F)
        else 0 := by
    have hik : i ≠ k := fun h ↦ by subst h; simp [S] at hk
    have hjk : j ≠ k := fun h ↦ by subst h; simp [S] at hk
    have hmp := TauCeti.measurePreserving_piSplitAt (fun _ : Fin n ↦ F) k
    have he_eq (x : Fin n → α) (s : Fin n) (hs : s ≠ k) :
        x s = (Equiv.piSplitAt k (fun _ : Fin n ↦ α) x).2 ⟨s, hs⟩ := rfl
    have he_k (x : Fin n → α) : x k = (Equiv.piSplitAt k (fun _ : Fin n ↦ α) x).1 := rfl
    have hcomp_eq (x : Fin n → α) :
        ψ (x i) (x j) (x k) * ψ (x i) (x j) (x l) =
          (fun p : α × ({s : Fin n // s ≠ k} → α) ↦
            ψ (p.2 ⟨i, hik⟩) (p.2 ⟨j, hjk⟩) p.1 *
              ψ (p.2 ⟨i, hik⟩) (p.2 ⟨j, hjk⟩)
                (if hlk : l = k then p.1 else p.2 ⟨l, hlk⟩))
            (Equiv.piSplitAt k (fun _ : Fin n ↦ α) x) := by
      dsimp only
      rw [he_eq x i hik, he_eq x j hjk, he_k x]
      split_ifs with hlk
      · subst hlk; rw [he_k x]
      · rw [he_eq x l hlk]
    have hf_prod_int : Integrable (fun p : α × ({s : Fin n // s ≠ k} → α) ↦
        ψ (p.2 ⟨i, hik⟩) (p.2 ⟨j, hjk⟩) p.1 *
          ψ (p.2 ⟨i, hik⟩) (p.2 ⟨j, hjk⟩) (if hlk : l = k then p.1 else p.2 ⟨l, hlk⟩))
        (F.prod (Measure.pi fun _ : {s : Fin n // s ≠ k} ↦ F)) := by
      have hmeas_prod : Measurable fun p : α × ({s : Fin n // s ≠ k} → α) ↦
          ψ (p.2 ⟨i, hik⟩) (p.2 ⟨j, hjk⟩) p.1 *
            ψ (p.2 ⟨i, hik⟩) (p.2 ⟨j, hjk⟩) (if hlk : l = k then p.1 else p.2 ⟨l, hlk⟩) := by
        have hp_left : Measurable fun p : α × ({s : Fin n // s ≠ k} → α) ↦
            ((p.2 ⟨i, hik⟩, p.2 ⟨j, hjk⟩), p.1) := by
          have hi_m : Measurable fun q : {s : Fin n // s ≠ k} → α ↦ q ⟨i, hik⟩ :=
            measurable_pi_apply (⟨i, hik⟩ : {s : Fin n // s ≠ k})
          have hj_m : Measurable fun q : {s : Fin n // s ≠ k} → α ↦ q ⟨j, hjk⟩ :=
            measurable_pi_apply (⟨j, hjk⟩ : {s : Fin n // s ≠ k})
          exact ((hi_m.comp measurable_snd).prodMk (hj_m.comp measurable_snd)).prodMk measurable_fst
        have hm_left : Measurable fun p : α × ({s : Fin n // s ≠ k} → α) ↦
            ψ (p.2 ⟨i, hik⟩) (p.2 ⟨j, hjk⟩) p.1 := hψ_meas.comp hp_left
        have hm_right : Measurable fun p : α × ({s : Fin n // s ≠ k} → α) ↦
            ψ (p.2 ⟨i, hik⟩) (p.2 ⟨j, hjk⟩) (if hlk : l = k then p.1 else p.2 ⟨l, hlk⟩) := by
          split_ifs with hlk
          · exact hm_left
          · have hp_right : Measurable fun p : α × ({s : Fin n // s ≠ k} → α) ↦
                ((p.2 ⟨i, hik⟩, p.2 ⟨j, hjk⟩), p.2 ⟨l, hlk⟩) := by
              have hi_m : Measurable fun q : {s : Fin n // s ≠ k} → α ↦ q ⟨i, hik⟩ :=
                measurable_pi_apply (⟨i, hik⟩ : {s : Fin n // s ≠ k})
              have hj_m : Measurable fun q : {s : Fin n // s ≠ k} → α ↦ q ⟨j, hjk⟩ :=
                measurable_pi_apply (⟨j, hjk⟩ : {s : Fin n // s ≠ k})
              have hl_m : Measurable fun q : {s : Fin n // s ≠ k} → α ↦ q ⟨l, hlk⟩ :=
                measurable_pi_apply (⟨l, hlk⟩ : {s : Fin n // s ≠ k})
              exact ((hi_m.comp measurable_snd).prodMk (hj_m.comp measurable_snd)).prodMk
                (hl_m.comp measurable_snd)
            exact hψ_meas.comp hp_right
        exact hm_left.mul hm_right
      exact Integrable.of_bound hmeas_prod.aestronglyMeasurable ((b - a) ^ 2)
        (ae_of_all _ fun p ↦ by
          rw [Real.norm_eq_abs, abs_mul, sq]
          exact mul_le_mul (hψ_bd _ _ _) (hψ_bd _ _ _) (abs_nonneg _) hba)
    have hcomp_fun : (fun x ↦ ψ (x i) (x j) (x k) * ψ (x i) (x j) (x l)) =
        (fun p : α × ({s : Fin n // s ≠ k} → α) ↦
          ψ (p.2 ⟨i, hik⟩) (p.2 ⟨j, hjk⟩) p.1 *
            ψ (p.2 ⟨i, hik⟩) (p.2 ⟨j, hjk⟩)
              (if hlk : l = k then p.1 else p.2 ⟨l, hlk⟩)) ∘
          ⇑(Equiv.piSplitAt k (fun _ : Fin n ↦ α)) := funext hcomp_eq
    have hpi_eq :
        ∫ x : Fin n → α,
          ((fun p : α × ({s : Fin n // s ≠ k} → α) ↦
            ψ (p.2 ⟨i, hik⟩) (p.2 ⟨j, hjk⟩) p.1 *
              ψ (p.2 ⟨i, hik⟩) (p.2 ⟨j, hjk⟩)
                (if hlk : l = k then p.1 else p.2 ⟨l, hlk⟩)) ∘
            ⇑(Equiv.piSplitAt k (fun _ : Fin n ↦ α))) x ∂πn =
        ∫ p : α × ({s : Fin n // s ≠ k} → α),
          ψ (p.2 ⟨i, hik⟩) (p.2 ⟨j, hjk⟩) p.1 *
            ψ (p.2 ⟨i, hik⟩) (p.2 ⟨j, hjk⟩)
              (if hlk : l = k then p.1 else p.2 ⟨l, hlk⟩)
            ∂(F.prod (Measure.pi fun _ : {s : Fin n // s ≠ k} ↦ F)) := by
      rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
        ((hmp.map_eq.symm ▸ hf_prod_int).aestronglyMeasurable)]
      rfl
    rw [hcomp_fun, hpi_eq, integral_prod_symm _ hf_prod_int]
    by_cases hkl : k = l
    · rw [ite_eq_left hkl]
      have hlk : l = k := hkl.symm
      simp only [hlk, ↓reduceDIte]
      refine integral_congr_ae (ae_of_all _ fun r ↦ ?_)
      dsimp only
      have hmeas_r : Measurable fun u : α ↦ φ (r ⟨i, hik⟩) (r ⟨j, hjk⟩) u :=
        hφ_meas.comp ((measurable_const (a := (r ⟨i, hik⟩, r ⟨j, hjk⟩))).prodMk measurable_id)
      have hmem2 : MemLp (fun u : α ↦ φ (r ⟨i, hik⟩) (r ⟨j, hjk⟩) u) 2 F :=
        MemLp.of_bound hmeas_r.aestronglyMeasurable (max |a| |b|) (ae_of_all _ fun u ↦ by
          rw [Real.norm_eq_abs]
          exact abs_le_max_abs_abs (hφ_bd _ _ _).1 (hφ_bd _ _ _).2)
      rw [variance_eq_integral hmem2.aemeasurable]
      simp_rw [sq]
      rfl
    · rw [ite_eq_right hkl]
      have hlk : l ≠ k := Ne.symm hkl
      simp only [hlk, ↓reduceDIte]
      have hzero (r : {s : Fin n // s ≠ k} → α) :
          ∫ u : α, ψ (r ⟨i, hik⟩) (r ⟨j, hjk⟩) u *
            ψ (r ⟨i, hik⟩) (r ⟨j, hjk⟩) (r ⟨l, hlk⟩) ∂F = 0 := by
        rw [integral_mul_const]
        have hmeas_r : Measurable fun u : α ↦ φ (r ⟨i, hik⟩) (r ⟨j, hjk⟩) u :=
          hφ_meas.comp ((measurable_const (a := (r ⟨i, hik⟩, r ⟨j, hjk⟩))).prodMk measurable_id)
        have hint_r : Integrable (fun u : α ↦ φ (r ⟨i, hik⟩) (r ⟨j, hjk⟩) u) F :=
          Integrable.of_bound hmeas_r.aestronglyMeasurable (max |a| |b|) (ae_of_all _ fun u ↦ by
            rw [Real.norm_eq_abs]
            exact abs_le_max_abs_abs (hφ_bd _ _ _).1 (hφ_bd _ _ _).2)
        have hm0 : ∫ u : α, ψ (r ⟨i, hik⟩) (r ⟨j, hjk⟩) u ∂F = 0 := by
          dsimp [ψ, m]
          rw [integral_sub hint_r (integrable_const _), integral_const, probReal_univ, one_smul,
            sub_self]
        rw [hm0, zero_mul]
      simp_rw [hzero, integral_zero]
  have hvar_bd (k : Fin n) (hk : k ∈ S) :
      ∫ r : {s : Fin n // s ≠ k} → α,
        Var[fun u ↦ φ (r ⟨i, by intro h; subst h; simp [S] at hk⟩)
          (r ⟨j, by intro h; subst h; simp [S] at hk⟩) u; F]
          ∂(Measure.pi fun _ : {s : Fin n // s ≠ k} ↦ F) ≤ (b - a) ^ 2 / 4 := by
    have hik : i ≠ k := fun h ↦ by subst h; simp [S] at hk
    have hjk : j ≠ k := fun h ↦ by subst h; simp [S] at hk
    let V : ({s : Fin n // s ≠ k} → α) → ℝ := fun r ↦
      Var[fun u ↦ φ (r ⟨i, hik⟩) (r ⟨j, hjk⟩) u; F]
    have hV_le (r : {s : Fin n // s ≠ k} → α) : V r ≤ (b - a) ^ 2 / 4 := by
      have hmeas_r : Measurable fun u ↦ φ (r ⟨i, hik⟩) (r ⟨j, hjk⟩) u :=
        hφ_meas.comp ((measurable_const (a := (r ⟨i, hik⟩, r ⟨j, hjk⟩))).prodMk measurable_id)
      refine (variance_le_sq_of_bounded (ae_of_all F fun u ↦ hφ_bd _ _ u)
        hmeas_r.aemeasurable).trans_eq (by ring)
    have hV_nn (r : {s : Fin n // s ≠ k} → α) : 0 ≤ V r := variance_nonneg _ _
    have hV_eq (r : {s : Fin n // s ≠ k} → α) :
        V r = ∫ u, (ψ (r ⟨i, hik⟩) (r ⟨j, hjk⟩) u) ^ 2 ∂F := by
      have hmeas_r : Measurable fun u ↦ φ (r ⟨i, hik⟩) (r ⟨j, hjk⟩) u :=
        hφ_meas.comp ((measurable_const (a := (r ⟨i, hik⟩, r ⟨j, hjk⟩))).prodMk measurable_id)
      have hmem2 : MemLp (fun u ↦ φ (r ⟨i, hik⟩) (r ⟨j, hjk⟩) u) 2 F :=
        MemLp.of_bound hmeas_r.aestronglyMeasurable (max |a| |b|) (ae_of_all _ fun u ↦ by
          rw [Real.norm_eq_abs]
          exact abs_le_max_abs_abs (hφ_bd _ _ _).1 (hφ_bd _ _ _).2)
      rw [show V r = Var[fun u ↦ φ (r ⟨i, hik⟩) (r ⟨j, hjk⟩) u; F] from rfl,
        variance_eq_integral hmem2.aemeasurable]
    have hV_meas : Measurable V := by
      simp_rw [funext hV_eq]
      have hp_prod : Measurable fun p : ({s : Fin n // s ≠ k} → α) × α ↦
          ((p.1 ⟨i, hik⟩, p.1 ⟨j, hjk⟩), p.2) := by
        have hi_m : Measurable fun q : {s : Fin n // s ≠ k} → α ↦ q ⟨i, hik⟩ :=
          measurable_pi_apply (⟨i, hik⟩ : {s : Fin n // s ≠ k})
        have hj_m : Measurable fun q : {s : Fin n // s ≠ k} → α ↦ q ⟨j, hjk⟩ :=
          measurable_pi_apply (⟨j, hjk⟩ : {s : Fin n // s ≠ k})
        exact ((hi_m.comp measurable_fst).prodMk (hj_m.comp measurable_fst)).prodMk measurable_snd
      have hmeas_prod : Measurable fun p : ({s : Fin n // s ≠ k} → α) × α ↦
          (ψ (p.1 ⟨i, hik⟩) (p.1 ⟨j, hjk⟩) p.2) ^ 2 :=
        (hψ_meas.comp hp_prod).pow_const 2
      exact hmeas_prod.stronglyMeasurable.integral_prod_right'.measurable
    have hV_int : Integrable V (Measure.pi fun _ : {s : Fin n // s ≠ k} ↦ F) :=
      Integrable.of_bound hV_meas.aestronglyMeasurable ((b - a) ^ 2 / 4)
        (ae_of_all _ fun r ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hV_nn r)]; exact hV_le r)
    simpa [integral_const, probReal_univ] using integral_mono hV_int (integrable_const _) hV_le
  have hexpand :
      (fun x : Fin n → α ↦
          ((S.card : ℝ)⁻¹ * ∑ k ∈ S, (φ (x i) (x j) (x k) - m (x i) (x j))) ^ 2) =
        fun x ↦ ((S.card : ℝ)⁻¹) ^ 2 *
          ∑ k ∈ S, ∑ l ∈ S, ψ (x i) (x j) (x k) * ψ (x i) (x j) (x l) := by
    ext x; rw [mul_pow, sq (∑ k ∈ S, (φ (x i) (x j) (x k) - m (x i) (x j))), Finset.sum_mul_sum]
  rw [hexpand, integral_const_mul,
    integral_finsetSum S fun k _ ↦ integrable_finsetSum S fun l _ ↦ hψ_int k l]
  have hsum_k : ∑ k ∈ S, ∫ x : Fin n → α, ∑ l ∈ S, ψ (x i) (x j) (x k) * ψ (x i) (x j) (x l) ∂πn ≤
      (S.card : ℝ) * ((b - a) ^ 2 / 4) := by
    refine (Finset.sum_le_sum fun k hk ↦ ?_).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
    rw [integral_finsetSum S fun l _ ↦ hψ_int k l,
      Finset.sum_congr rfl fun l hl ↦ hsplit_term k l hk hl]
    simp_rw [eq_comm (a := k)]
    rw [Finset.sum_ite_eq' S k, ite_eq_left hk]
    exact hvar_bd k hk
  have hn2_pos : (0 : ℝ) < (n - 2 : ℕ) := Nat.cast_pos.mpr (by omega)
  have hS_le : (S.card : ℝ)⁻¹ ≤ ((n - 2 : ℕ) : ℝ)⁻¹ :=
    inv_anti₀ hn2_pos (by exact_mod_cast hS_ge)
  calc ((S.card : ℝ)⁻¹) ^ 2 *
        ∑ k ∈ S, ∫ x : Fin n → α, ∑ l ∈ S, ψ (x i) (x j) (x k) * ψ (x i) (x j) (x l) ∂πn
      ≤ ((S.card : ℝ)⁻¹) ^ 2 * ((S.card : ℝ) * ((b - a) ^ 2 / 4)) :=
        mul_le_mul_of_nonneg_left hsum_k (sq_nonneg _)
    _ = (S.card : ℝ)⁻¹ * ((b - a) ^ 2 / 4) := by
        rw [sq, mul_assoc, ← mul_assoc (S.card : ℝ)⁻¹ (S.card : ℝ) _,
          inv_mul_cancel₀ hS_pos.ne', one_mul]
    _ ≤ ((n - 2 : ℕ) : ℝ)⁻¹ * ((b - a) ^ 2 / 4) :=
        mul_le_mul_of_nonneg_right hS_le (by positivity)
    _ = (b - a) ^ 2 / (4 * ((n - 2 : ℕ) : ℝ)) := by ring

/-- General leave-two-out $L^1$ rate bound for any bounded measurable kernel
$\varphi : \alpha \times \alpha \times \alpha \to [a, b]$ under independent identically distributed
samples `iIndepFun W P` with common law `F`. -/
theorem integral_abs_empKernelAvg_sub_integral_le_of_iIndepFun
    {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] {P : Measure Ω}
    {F : Measure α} [IsProbabilityMeasure F]
    {n : ℕ} (hn : 3 ≤ n) {W : Fin n → Ω → α}
    (hW_indep : iIndepFun W P) (hW_law : ∀ k, HasLaw (W k) F P)
    {φ : α → α → α → ℝ} (hφ_meas : Measurable fun q : (α × α) × α ↦ φ q.1.1 q.1.2 q.2)
    {a b : ℝ} (hφ_bd : ∀ u v w, φ u v w ∈ Set.Icc a b) :
    ∫ ω, (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
        |(n : ℝ)⁻¹ * ∑ k : Fin n, φ (W i ω) (W j ω) (W k ω) -
          ∫ w, φ (W i ω) (W j ω) w ∂F| ∂P ≤
      (b - a) / (2 * √((n - 2 : ℕ) : ℝ)) + 2 * (b - a) / (n : ℝ) := by
  have hpi_law : HasLaw (fun ω i ↦ W i ω) (Measure.pi fun _ : Fin n ↦ F) P :=
    hW_indep.hasLaw_pi hW_law
  let m : α → α → ℝ := fun u v ↦ ∫ w, φ u v w ∂F
  have hm_meas : Measurable fun p : α × α ↦ m p.1 p.2 :=
    hφ_meas.stronglyMeasurable.integral_prod_right'.measurable
  have ⟨x₀⟩ : Nonempty α := nonempty_of_isProbabilityMeasure F
  have hba : 0 ≤ b - a := sub_nonneg.mpr ((hφ_bd x₀ x₀ x₀).1.trans (hφ_bd x₀ x₀ x₀).2)
  let Φ : (Fin n → α) → ℝ := fun x ↦ (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
    |(n : ℝ)⁻¹ * ∑ k : Fin n, φ (x i) (x j) (x k) - m (x i) (x j)|
  have hΦ_meas : Measurable Φ := by
    refine measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
      Finset.measurable_sum Finset.univ fun j _ ↦ ?_)
    have hm1 : Measurable fun x : Fin n → α ↦ (n : ℝ)⁻¹ * ∑ k : Fin n, φ (x i) (x j) (x k) := by
      refine measurable_const.mul (Finset.measurable_sum Finset.univ fun k _ ↦ ?_)
      have hp : Measurable fun x : Fin n → α ↦ ((x i, x j), x k) :=
        ((measurable_pi_apply i).prodMk (measurable_pi_apply j)).prodMk (measurable_pi_apply k)
      exact hφ_meas.comp hp
    have hm2 : Measurable fun x : Fin n → α ↦ m (x i) (x j) := by
      have hp2 : Measurable fun x : Fin n → α ↦ (x i, x j) :=
        (measurable_pi_apply i).prodMk (measurable_pi_apply j)
      exact hm_meas.comp hp2
    exact continuous_abs.measurable.comp (hm1.sub hm2)
  have hcomp : (fun ω ↦ (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
      |(n : ℝ)⁻¹ * ∑ k : Fin n, φ (W i ω) (W j ω) (W k ω) -
        ∫ w, φ (W i ω) (W j ω) w ∂F|) = Φ ∘ fun ω i ↦ W i ω := rfl
  rw [hcomp, hpi_law.integral_comp hΦ_meas.aestronglyMeasurable]
  let πn := Measure.pi fun _ : Fin n ↦ F
  have hm_mem (u v : α) : m u v ∈ Set.Icc a b := by
    have hmeas_w : Measurable fun w ↦ φ u v w :=
      hφ_meas.comp ((measurable_const (a := (u, v))).prodMk measurable_id)
    have hint_w : Integrable (fun w ↦ φ u v w) F :=
      Integrable.of_bound hmeas_w.aestronglyMeasurable (max |a| |b|) (ae_of_all _ fun w ↦ by
        rw [Real.norm_eq_abs]; exact abs_le_max_abs_abs (hφ_bd u v w).1 (hφ_bd u v w).2)
    exact ⟨by simpa [integral_const, probReal_univ] using
        integral_mono (integrable_const a) hint_w fun w ↦ (hφ_bd u v w).1,
      by simpa [integral_const, probReal_univ] using
        integral_mono hint_w (integrable_const b) fun w ↦ (hφ_bd u v w).2⟩
  have hterm_bd (i j : Fin n) (x : Fin n → α) :
      |(n : ℝ)⁻¹ * ∑ k : Fin n, φ (x i) (x j) (x k) - m (x i) (x j)| ≤ b - a := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have havg : (n : ℝ)⁻¹ * ∑ k : Fin n, φ (x i) (x j) (x k) ∈ Set.Icc a b := by
      have hlo : (n : ℝ) * a ≤ ∑ k : Fin n, φ (x i) (x j) (x k) := by
        calc (n : ℝ) * a = ∑ _k : Fin n, a := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ ≤ ∑ k : Fin n, φ (x i) (x j) (x k) :=
              Finset.sum_le_sum fun k _ ↦ (hφ_bd (x i) (x j) (x k)).1
      have hhi : ∑ k : Fin n, φ (x i) (x j) (x k) ≤ (n : ℝ) * b := by
        calc ∑ k : Fin n, φ (x i) (x j) (x k) ≤ ∑ _k : Fin n, b :=
              Finset.sum_le_sum fun k _ ↦ (hφ_bd (x i) (x j) (x k)).2
          _ = (n : ℝ) * b := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      refine ⟨?_, ?_⟩
      · calc a = (n : ℝ)⁻¹ * ((n : ℝ) * a) := (inv_mul_cancel_left₀ hn_pos.ne' a).symm
          _ ≤ (n : ℝ)⁻¹ * ∑ k : Fin n, φ (x i) (x j) (x k) :=
            mul_le_mul_of_nonneg_left hlo (inv_nonneg.mpr hn_pos.le)
      · calc (n : ℝ)⁻¹ * ∑ k : Fin n, φ (x i) (x j) (x k) ≤ (n : ℝ)⁻¹ * ((n : ℝ) * b) :=
            mul_le_mul_of_nonneg_left hhi (inv_nonneg.mpr hn_pos.le)
          _ = b := inv_mul_cancel_left₀ hn_pos.ne' b
    have hm := hm_mem (x i) (x j)
    exact abs_le.mpr ⟨by linarith [havg.1, hm.2], by linarith [havg.2, hm.1]⟩
  have hterm_int (i j : Fin n) :
      Integrable (fun x : Fin n → α ↦
        |(n : ℝ)⁻¹ * ∑ k : Fin n, φ (x i) (x j) (x k) - m (x i) (x j)|) πn := by
    have hm1 : Measurable fun x : Fin n → α ↦ (n : ℝ)⁻¹ * ∑ k : Fin n, φ (x i) (x j) (x k) := by
      refine measurable_const.mul (Finset.measurable_sum Finset.univ fun k _ ↦ ?_)
      have hp : Measurable fun x : Fin n → α ↦ ((x i, x j), x k) :=
        ((measurable_pi_apply i).prodMk (measurable_pi_apply j)).prodMk (measurable_pi_apply k)
      exact hφ_meas.comp hp
    have hm2 : Measurable fun x : Fin n → α ↦ m (x i) (x j) := by
      have hp2 : Measurable fun x : Fin n → α ↦ (x i, x j) :=
        (measurable_pi_apply i).prodMk (measurable_pi_apply j)
      exact hm_meas.comp hp2
    have hm_ij : Measurable fun x : Fin n → α ↦
        |(n : ℝ)⁻¹ * ∑ k : Fin n, φ (x i) (x j) (x k) - m (x i) (x j)| :=
      continuous_abs.measurable.comp (hm1.sub hm2)
    exact Integrable.of_bound hm_ij.aestronglyMeasurable (b - a) (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_abs]; exact hterm_bd i j x)
  have hterm_rate (i j : Fin n) :
      ∫ x : Fin n → α, |(n : ℝ)⁻¹ * ∑ k : Fin n, φ (x i) (x j) (x k) - m (x i) (x j)| ∂πn ≤
        (b - a) / (2 * √((n - 2 : ℕ) : ℝ)) + 2 * (b - a) / (n : ℝ) := by
    let S : Finset (Fin n) := (Finset.univ.erase i).erase j
    have hS_ge : n - 2 ≤ S.card := by
      have h1 : (Finset.univ.erase i).card = n - 1 :=
        (Finset.card_erase_of_mem (Finset.mem_univ i)).trans (by simp)
      have h2 : (Finset.univ.erase i).card - 1 ≤ S.card := Finset.pred_card_le_card_erase
      omega
    let g_lo : (Fin n → α) → ℝ := fun x ↦
      |(S.card : ℝ)⁻¹ * ∑ k ∈ S, (φ (x i) (x j) (x k) - m (x i) (x j))|
    have hg_lo_meas : Measurable g_lo := by
      refine continuous_abs.measurable.comp
        (measurable_const.mul (Finset.measurable_sum S fun k _ ↦ ?_))
      have hp : Measurable fun x : Fin n → α ↦ ((x i, x j), x k) :=
        ((measurable_pi_apply i).prodMk (measurable_pi_apply j)).prodMk (measurable_pi_apply k)
      have hm1 : Measurable fun x : Fin n → α ↦ φ (x i) (x j) (x k) := hφ_meas.comp hp
      have hm2 : Measurable fun x : Fin n → α ↦ m (x i) (x j) := by
        have hp2 : Measurable fun x : Fin n → α ↦ (x i, x j) :=
          (measurable_pi_apply i).prodMk (measurable_pi_apply j)
        exact hm_meas.comp hp2
      exact hm1.sub hm2
    have hg_lo_mem : MemLp g_lo 2 πn :=
      MemLp.of_bound hg_lo_meas.aestronglyMeasurable (b - a) (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_abs]
        have hS_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr (by omega)
        have hsum_le :
            |∑ k ∈ S, (φ (x i) (x j) (x k) - m (x i) (x j))| ≤ (S.card : ℝ) * (b - a) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ ↦ ?_).trans_eq
            (by rw [Finset.sum_const, nsmul_eq_mul]))
          have hw := hφ_bd (x i) (x j) (x k); have hm := hm_mem (x i) (x j)
          exact abs_le.mpr ⟨by linarith [hw.1, hm.2], by linarith [hw.2, hm.1]⟩
        rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hS_pos.le)]
        calc (S.card : ℝ)⁻¹ * |∑ k ∈ S, (φ (x i) (x j) (x k) - m (x i) (x j))|
            ≤ (S.card : ℝ)⁻¹ * ((S.card : ℝ) * (b - a)) :=
              mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hS_pos.le)
          _ = b - a := inv_mul_cancel_left₀ hS_pos.ne' _)
    have hpt (x : Fin n → α) :
        |(n : ℝ)⁻¹ * ∑ k : Fin n, φ (x i) (x j) (x k) - m (x i) (x j)| ≤
          g_lo x + 2 * (b - a) / (n : ℝ) := by
      have hS_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr (by omega)
      have hsplit : (n : ℝ)⁻¹ * ∑ k : Fin n, φ (x i) (x j) (x k) - m (x i) (x j) =
          ((S.card : ℝ)⁻¹ * ∑ k ∈ S, (φ (x i) (x j) (x k) - m (x i) (x j))) +
            ((n : ℝ)⁻¹ * ∑ k : Fin n, φ (x i) (x j) (x k) -
              (S.card : ℝ)⁻¹ * ∑ k ∈ S, φ (x i) (x j) (x k)) := by
        simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_sub]
        rw [inv_mul_cancel_left₀ hS_pos.ne']
        ring
      rw [hsplit]
      exact (abs_add_le _ _).trans (add_le_add le_rfl
        (abs_fullAvg_sub_subsetAvg_le hn hS_ge fun k ↦ hφ_bd (x i) (x j) (x k)))
    have hL2 : ∫ x : Fin n → α, g_lo x ^ 2 ∂πn ≤ (b - a) ^ 2 / (4 * ((n - 2 : ℕ) : ℝ)) := by
      simpa only [g_lo, sq_abs] using
        integral_pi_avg_leaveTwo_sq_le F hn i j hφ_meas hφ_bd
    have hL1 : ∫ x : Fin n → α, g_lo x ∂πn ≤ (b - a) / (2 * √((n - 2 : ℕ) : ℝ)) := by
      refine (MeasureTheory.integral_le_sqrt_integral_sq hg_lo_mem).trans ?_
      refine (Real.sqrt_le_sqrt hL2).trans_eq ?_
      have h4eq : 4 * ((n - 2 : ℕ) : ℝ) = 2 ^ 2 * ((n - 2 : ℕ) : ℝ) := by ring
      rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hba, h4eq,
        Real.sqrt_mul (sq_nonneg 2), Real.sqrt_sq zero_le_two]
    calc ∫ x : Fin n → α, |(n : ℝ)⁻¹ * ∑ k : Fin n, φ (x i) (x j) (x k) - m (x i) (x j)| ∂πn
        ≤ ∫ x : Fin n → α, (g_lo x + 2 * (b - a) / (n : ℝ)) ∂πn :=
          integral_mono (hterm_int i j)
            ((hg_lo_mem.integrable one_le_two).add (integrable_const _)) hpt
      _ = (∫ x : Fin n → α, g_lo x ∂πn) + 2 * (b - a) / (n : ℝ) := by
          rw [integral_add (hg_lo_mem.integrable one_le_two) (integrable_const _),
            integral_const, probReal_univ, one_smul]
      _ ≤ (b - a) / (2 * √((n - 2 : ℕ) : ℝ)) + 2 * (b - a) / (n : ℝ) :=
          add_le_add hL1 le_rfl
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  dsimp only [Φ]
  rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hterm_int i j]
  have hsum_bd :
      ∑ i : Fin n, ∫ x, ∑ j : Fin n,
        |(n : ℝ)⁻¹ * ∑ k : Fin n, φ (x i) (x j) (x k) - m (x i) (x j)| ∂πn ≤
        (n : ℝ) ^ 2 * ((b - a) / (2 * √((n - 2 : ℕ) : ℝ)) + 2 * (b - a) / (n : ℝ)) := by
    have hrow (i : Fin n) :
        ∫ x, ∑ j : Fin n, |(n : ℝ)⁻¹ * ∑ k : Fin n, φ (x i) (x j) (x k) - m (x i) (x j)| ∂πn ≤
          (n : ℝ) * ((b - a) / (2 * √((n - 2 : ℕ) : ℝ)) + 2 * (b - a) / (n : ℝ)) := by
      rw [integral_finsetSum Finset.univ fun j _ ↦ hterm_int i j]
      exact (Finset.sum_le_sum fun j _ ↦ hterm_rate i j).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    exact (Finset.sum_le_sum fun i _ ↦ hrow i).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
  calc (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n,
        ∫ x, ∑ j : Fin n, |(n : ℝ)⁻¹ * ∑ k : Fin n, φ (x i) (x j) (x k) - m (x i) (x j)| ∂πn
      ≤ (n : ℝ)⁻¹ ^ 2 * ((n : ℝ) ^ 2 *
          ((b - a) / (2 * √((n - 2 : ℕ) : ℝ)) + 2 * (b - a) / (n : ℝ))) :=
        mul_le_mul_of_nonneg_left hsum_bd (sq_nonneg _)
    _ = (b - a) / (2 * √((n - 2 : ℕ) : ℝ)) + 2 * (b - a) / (n : ℝ) := by
        field_simp [hn_pos.ne']

/-- Exact $L^1$ rate bound `\eqref{eq:average_delta_rate}`:
$\mathbb{E}[n^{-2} \sum_{i,j} |\Delta^{XY}_{ij} - \pi_{ij}|] \le (2\sqrt{n-2})^{-1} + 2/n$. -/
theorem integral_avg_abs_empDeltaXY_sub_piBall_le
    {Ω 𝓧 𝓨 : Type*} [MeasurableSpace Ω] [PseudoMetricSpace 𝓧] [MeasurableSpace 𝓧]
    [BorelSpace 𝓧] [SecondCountableTopology 𝓧] [PseudoMetricSpace 𝓨] [MeasurableSpace 𝓨]
    [BorelSpace 𝓨] [SecondCountableTopology 𝓨]
    {P : Measure Ω} {F : Measure (𝓧 × 𝓨)} [IsProbabilityMeasure F]
    {n : ℕ} (hn : 3 ≤ n) {X : Fin n → Ω → 𝓧} {Y : Fin n → Ω → 𝓨}
    (hW_indep : iIndepFun (fun k ω ↦ (X k ω, Y k ω)) P)
    (hW_law : ∀ k, HasLaw (fun ω ↦ (X k ω, Y k ω)) F P) :
    ∫ ω, (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
        |empDeltaXY (fun k ↦ X k ω) (fun k ↦ Y k ω) i j -
          piBall F (X i ω, Y i ω) (X j ω, Y j ω)| ∂P ≤
      1 / (2 * √((n - 2 : ℕ) : ℝ)) + 2 / (n : ℝ) := by
  let φ : (𝓧 × 𝓨) → (𝓧 × 𝓨) → (𝓧 × 𝓨) → ℝ :=
    fun w₁ w₂ w ↦ (prodMetricBall w₁ w₂).indicator (fun _ ↦ (1 : ℝ)) w
  have hφ_meas : Measurable fun q : ((𝓧 × 𝓨) × (𝓧 × 𝓨)) × (𝓧 × 𝓨) ↦ φ q.1.1 q.1.2 q.2 :=
    (measurable_prodMetricBall_indicator (𝓧 := 𝓧) (𝓨 := 𝓨)).comp
      ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hφ_bd (u v w : 𝓧 × 𝓨) : φ u v w ∈ Set.Icc (0 : ℝ) 1 := by
    classical
    dsimp [φ]
    by_cases h : w ∈ prodMetricBall u v <;> simp [h]
  have heq : (fun ω ↦ (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
        |empDeltaXY (fun k ↦ X k ω) (fun k ↦ Y k ω) i j -
          piBall F (X i ω, Y i ω) (X j ω, Y j ω)|) =
      fun ω ↦ (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
        |(n : ℝ)⁻¹ * ∑ k : Fin n, φ (X i ω, Y i ω) (X j ω, Y j ω) (X k ω, Y k ω) -
          ∫ w, φ (X i ω, Y i ω) (X j ω, Y j ω) w ∂F| := by
    ext ω
    refine congrArg ((n : ℝ)⁻¹ ^ 2 * ·) (Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [empDeltaXY_def, piBall_eq_integral]
    congr 1; congr 1
    · congr 1; exact Finset.sum_congr rfl fun k _ ↦ deltaXY_eq_indicator _ _ i j k
  rw [heq]
  simpa using integral_abs_empKernelAvg_sub_integral_le_of_iIndepFun hn
    hW_indep hW_law hφ_meas hφ_bd

/-- Markov $O_p(n^{-1/2})$ tail bound for $n^{-2} \sum_{i,j} |\Delta^{XY}_{ij} - \pi_{ij}|$. -/
theorem measureReal_avg_abs_empDeltaXY_sub_piBall_ge_le
    {Ω 𝓧 𝓨 : Type*} [MeasurableSpace Ω] [PseudoMetricSpace 𝓧] [MeasurableSpace 𝓧]
    [BorelSpace 𝓧] [SecondCountableTopology 𝓧] [PseudoMetricSpace 𝓨] [MeasurableSpace 𝓨]
    [BorelSpace 𝓨] [SecondCountableTopology 𝓨]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Measure (𝓧 × 𝓨)} [IsProbabilityMeasure F]
    {n : ℕ} (hn : 3 ≤ n) {X : Fin n → Ω → 𝓧} {Y : Fin n → Ω → 𝓨}
    (hX : ∀ k, Measurable (X k)) (hY : ∀ k, Measurable (Y k))
    (hW_indep : iIndepFun (fun k ω ↦ (X k ω, Y k ω)) P)
    (hW_law : ∀ k, HasLaw (fun ω ↦ (X k ω, Y k ω)) F P)
    {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | ε ≤ (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
        |empDeltaXY (fun k ↦ X k ω) (fun k ↦ Y k ω) i j -
          piBall F (X i ω, Y i ω) (X j ω, Y j ω)|} ≤
      (1 / (2 * √((n - 2 : ℕ) : ℝ)) + 2 / (n : ℝ)) / ε := by
  let Z : Ω → ℝ := fun ω ↦ (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
    |empDeltaXY (fun k ↦ X k ω) (fun k ↦ Y k ω) i j -
      piBall F (X i ω, Y i ω) (X j ω, Y j ω)|
  have hZ_meas : Measurable Z := by
    have hind : Measurable fun q : ((𝓧 × 𝓨) × (𝓧 × 𝓨)) × (𝓧 × 𝓨) ↦
        (prodMetricBall q.1.1 q.1.2).indicator (fun _ ↦ (1 : ℝ)) q.2 :=
      (measurable_prodMetricBall_indicator (𝓧 := 𝓧) (𝓨 := 𝓨)).comp
        ((measurable_fst.comp measurable_fst).prodMk
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    have hZ_eq : Z = fun ω ↦ (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
        |(n : ℝ)⁻¹ * ∑ k : Fin n,
          (prodMetricBall (X i ω, Y i ω) (X j ω, Y j ω)).indicator (fun _ ↦ (1 : ℝ))
            (X k ω, Y k ω) -
          piBall F (X i ω, Y i ω) (X j ω, Y j ω)| := by
      ext ω; refine congrArg ((n : ℝ)⁻¹ ^ 2 * ·) (Finset.sum_congr rfl fun i _ ↦
        Finset.sum_congr rfl fun j _ ↦ ?_)
      rw [empDeltaXY_def]
      exact congrArg (fun t ↦ |t - _|) (congrArg ((n : ℝ)⁻¹ * ·)
        (Finset.sum_congr rfl fun k _ ↦ deltaXY_eq_indicator _ _ i j k))
    rw [hZ_eq]
    refine measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
      Finset.measurable_sum Finset.univ fun j _ ↦ continuous_abs.measurable.comp
        ((measurable_const.mul (Finset.measurable_sum Finset.univ fun k _ ↦
          hind.comp ((((hX i).prodMk (hY i)).prodMk ((hX j).prodMk (hY j))).prodMk
            ((hX k).prodMk (hY k))))).sub
          ((measurable_piBall F).comp
            (((hX i).prodMk (hY i)).prodMk ((hX j).prodMk (hY j))))))
  have hZ_nn (ω : Ω) : 0 ≤ Z ω :=
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hZ_le_one (ω : Ω) : Z ω ≤ 1 := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hterm (i j : Fin n) :
        |empDeltaXY (fun k ↦ X k ω) (fun k ↦ Y k ω) i j -
          piBall F (X i ω, Y i ω) (X j ω, Y j ω)| ≤ 1 := by
      have hd_mem (k : Fin n) :
          deltaXY (fun k ↦ X k ω) (fun k ↦ Y k ω) i j k ∈ Set.Icc (0 : ℝ) 1 := by
        classical
        rw [deltaXY_eq_indicator]
        by_cases h : (X k ω, Y k ω) ∈ prodMetricBall (X i ω, Y i ω) (X j ω, Y j ω) <;> simp [h]
      have h1 : 0 ≤ empDeltaXY (fun k ↦ X k ω) (fun k ↦ Y k ω) i j :=
        mul_nonneg (inv_nonneg.mpr hn_pos.le) (Finset.sum_nonneg fun k _ ↦ (hd_mem k).1)
      have h2 : empDeltaXY (fun k ↦ X k ω) (fun k ↦ Y k ω) i j ≤ 1 := by
        rw [empDeltaXY_def]
        have hsum : ∑ k : Fin n, deltaXY (fun k ↦ X k ω) (fun k ↦ Y k ω) i j k ≤ n :=
          (Finset.sum_le_sum fun k _ ↦ (hd_mem k).2).trans_eq
            (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one])
        exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn_pos.le)).trans_eq
          (inv_mul_cancel₀ hn_pos.ne')
      have h3 : 0 ≤ piBall F (X i ω, Y i ω) (X j ω, Y j ω) := piBall_nonneg _ _ _
      have h4 : piBall F (X i ω, Y i ω) (X j ω, Y j ω) ≤ 1 := piBall_le_one _ _ _
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hsum : ∑ i : Fin n, ∑ j : Fin n,
        |empDeltaXY (fun k ↦ X k ω) (fun k ↦ Y k ω) i j -
          piBall F (X i ω, Y i ω) (X j ω, Y j ω)| ≤ (n : ℝ) ^ 2 := by
      have hrow (i : Fin n) : ∑ j : Fin n,
          |empDeltaXY (fun k ↦ X k ω) (fun k ↦ Y k ω) i j -
            piBall F (X i ω, Y i ω) (X j ω, Y j ω)| ≤ (n : ℝ) :=
        (Finset.sum_le_sum fun j _ ↦ hterm i j).trans_eq
          (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one])
      exact (Finset.sum_le_sum fun i _ ↦ hrow i).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sq])
    exact (mul_le_mul_of_nonneg_left hsum (sq_nonneg _)).trans_eq (by field_simp [hn_pos.ne'])
  have hZ_int : Integrable Z P := Integrable.of_bound hZ_meas.aestronglyMeasurable 1
    (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hZ_nn ω)]; exact hZ_le_one ω)
  have hmk := mul_meas_ge_le_integral_of_nonneg (ae_of_all P hZ_nn) hZ_int ε
  have hint_le := integral_avg_abs_empDeltaXY_sub_piBall_le hn hW_indep hW_law
  rw [le_div_iff₀ hε, mul_comm]
  exact hmk.trans hint_le

/-- Marginal $L^1$ rate bound for $\Delta^X_{ij}$:
$\mathbb{E}[n^{-2} \sum_{i,j} |\Delta^X_{ij} - \pi^X_{ij}|] \le (2\sqrt{n-2})^{-1} + 2/n$. -/
theorem integral_avg_abs_empDeltaX_sub_piBallX_le
    {Ω 𝓧 𝓨 : Type*} [MeasurableSpace Ω] [PseudoMetricSpace 𝓧] [MeasurableSpace 𝓧]
    [BorelSpace 𝓧] [SecondCountableTopology 𝓧] [MeasurableSpace 𝓨]
    {P : Measure Ω} {F : Measure (𝓧 × 𝓨)} [IsProbabilityMeasure F]
    {n : ℕ} (hn : 3 ≤ n) {X : Fin n → Ω → 𝓧}
    (hX_indep : iIndepFun X P) (hX_law : ∀ k, HasLaw (X k) F.fst P) :
    ∫ ω, (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
        |empDeltaX (fun k ↦ X k ω) i j - piBallX F (X i ω) (X j ω)| ∂P ≤
      1 / (2 * √((n - 2 : ℕ) : ℝ)) + 2 / (n : ℝ) := by
  let φ : 𝓧 → 𝓧 → 𝓧 → ℝ :=
    fun x₁ x₂ x ↦ (closedMetricBall x₁ x₂).indicator (fun _ ↦ (1 : ℝ)) x
  have hφ_meas : Measurable fun q : (𝓧 × 𝓧) × 𝓧 ↦ φ q.1.1 q.1.2 q.2 :=
    measurable_closedMetricBall_indicator
  have hφ_bd (u v w : 𝓧) : φ u v w ∈ Set.Icc (0 : ℝ) 1 := by
    classical
    dsimp [φ]
    by_cases h : w ∈ closedMetricBall u v <;> simp [h]
  have heq : (fun ω ↦ (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
        |empDeltaX (fun k ↦ X k ω) i j - piBallX F (X i ω) (X j ω)|) =
      fun ω ↦ (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
        |(n : ℝ)⁻¹ * ∑ k : Fin n, φ (X i ω) (X j ω) (X k ω) -
          ∫ x, φ (X i ω) (X j ω) x ∂F.fst| := by
    ext ω; refine congrArg ((n : ℝ)⁻¹ ^ 2 * ·) (Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [empDeltaX_def, piBallX_def,
      ← integral_indicator_one (measurableSet_closedMetricBall (X i ω) (X j ω))]
    rfl
  rw [heq]
  simpa using integral_abs_empKernelAvg_sub_integral_le_of_iIndepFun hn hX_indep hX_law
    hφ_meas hφ_bd

/-- Marginal $L^1$ rate bound for $\Delta^Y_{ij}$:
$\mathbb{E}[n^{-2} \sum_{i,j} |\Delta^Y_{ij} - \pi^Y_{ij}|] \le (2\sqrt{n-2})^{-1} + 2/n$. -/
theorem integral_avg_abs_empDeltaY_sub_piBallY_le
    {Ω 𝓧 𝓨 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓧]
    [PseudoMetricSpace 𝓨] [MeasurableSpace 𝓨] [BorelSpace 𝓨] [SecondCountableTopology 𝓨]
    {P : Measure Ω} {F : Measure (𝓧 × 𝓨)} [IsProbabilityMeasure F]
    {n : ℕ} (hn : 3 ≤ n) {Y : Fin n → Ω → 𝓨}
    (hY_indep : iIndepFun Y P) (hY_law : ∀ k, HasLaw (Y k) F.snd P) :
    ∫ ω, (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
        |empDeltaY (fun k ↦ Y k ω) i j - piBallY F (Y i ω) (Y j ω)| ∂P ≤
      1 / (2 * √((n - 2 : ℕ) : ℝ)) + 2 / (n : ℝ) := by
  let φ : 𝓨 → 𝓨 → 𝓨 → ℝ :=
    fun y₁ y₂ y ↦ (closedMetricBall y₁ y₂).indicator (fun _ ↦ (1 : ℝ)) y
  have hφ_meas : Measurable fun q : (𝓨 × 𝓨) × 𝓨 ↦ φ q.1.1 q.1.2 q.2 :=
    measurable_closedMetricBall_indicator
  have hφ_bd (u v w : 𝓨) : φ u v w ∈ Set.Icc (0 : ℝ) 1 := by
    classical
    dsimp [φ]
    by_cases h : w ∈ closedMetricBall u v <;> simp [h]
  have heq : (fun ω ↦ (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
        |empDeltaY (fun k ↦ Y k ω) i j - piBallY F (Y i ω) (Y j ω)|) =
      fun ω ↦ (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
        |(n : ℝ)⁻¹ * ∑ k : Fin n, φ (Y i ω) (Y j ω) (Y k ω) -
          ∫ y, φ (Y i ω) (Y j ω) y ∂F.snd| := by
    ext ω; refine congrArg ((n : ℝ)⁻¹ ^ 2 * ·) (Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [empDeltaY_def, piBallY_def,
      ← integral_indicator_one (measurableSet_closedMetricBall (Y i ω) (Y j ω))]
    rfl
  rw [heq]
  simpa using integral_abs_empKernelAvg_sub_integral_le_of_iIndepFun hn hY_indep hY_law
    hφ_meas hφ_bd

private lemma integral_avg_abs_empCosBall_sub_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {F : Measure (ℝ × ℝ)} [IsProbabilityMeasure F] {n : ℕ} (hn : 3 ≤ n)
    {X Y : Fin n → Ω → ℝ}
    (hW_indep : iIndepFun (fun k ω ↦ (X k ω, Y k ω)) P)
    (hW_law : ∀ k, HasLaw (fun ω ↦ (X k ω, Y k ω)) F P)
    {g : ℝ × ℝ → ℝ} (hg_meas : Measurable g) (hg_bd : ∀ w, |g w| ≤ 1) :
    ∫ ω, (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
        |(n : ℝ)⁻¹ * ∑ k : Fin n,
            deltaXY (fun k ↦ X k ω) (fun k ↦ Y k ω) i j k * g (X k ω, Y k ω) -
          ∫ w in prodMetricBall (X i ω, Y i ω) (X j ω, Y j ω), g w ∂F| ∂P ≤
      1 / √((n - 2 : ℕ) : ℝ) + 4 / (n : ℝ) := by
  let φ : (ℝ × ℝ) → (ℝ × ℝ) → (ℝ × ℝ) → ℝ :=
    fun w₁ w₂ w ↦ (prodMetricBall w₁ w₂).indicator (fun _ ↦ (1 : ℝ)) w * g w
  have hφ_meas : Measurable fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) ↦ φ q.1.1 q.1.2 q.2 :=
    ((measurable_prodMetricBall_indicator (𝓧 := ℝ) (𝓨 := ℝ)).comp
      ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).mul
      (hg_meas.comp measurable_snd)
  have hφ_bd (u v w : ℝ × ℝ) : φ u v w ∈ Set.Icc (-1 : ℝ) 1 := by
    classical
    dsimp [φ]
    by_cases h : w ∈ prodMetricBall u v
    · simp only [h, Set.indicator_of_mem, one_mul]; exact abs_le.mp (hg_bd w)
    · simp [h]
  have heq : (fun ω ↦ (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
        |(n : ℝ)⁻¹ * ∑ k : Fin n,
            deltaXY (fun k ↦ X k ω) (fun k ↦ Y k ω) i j k * g (X k ω, Y k ω) -
          ∫ w in prodMetricBall (X i ω, Y i ω) (X j ω, Y j ω), g w ∂F|) =
      fun ω ↦ (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
        |(n : ℝ)⁻¹ * ∑ k : Fin n, φ (X i ω, Y i ω) (X j ω, Y j ω) (X k ω, Y k ω) -
          ∫ w, φ (X i ω, Y i ω) (X j ω, Y j ω) w ∂F| := by
    ext ω; refine congrArg ((n : ℝ)⁻¹ ^ 2 * ·) (Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun j _ ↦ ?_)
    have hint_eq : ∫ w in prodMetricBall (X i ω, Y i ω) (X j ω, Y j ω), g w ∂F =
        ∫ w, φ (X i ω, Y i ω) (X j ω, Y j ω) w ∂F := by
      rw [← integral_indicator (measurableSet_prodMetricBall _ _)]
      refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
      classical
      dsimp [φ]
      by_cases h : w ∈ prodMetricBall (X i ω, Y i ω) (X j ω, Y j ω) <;> simp [h]
    rw [hint_eq]
    congr 1; congr 1; congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by rw [deltaXY_eq_indicator]
  rw [heq]
  have hmain := integral_abs_empKernelAvg_sub_integral_le_of_iIndepFun hn
    hW_indep hW_law hφ_meas hφ_bd
  refine hmain.trans_eq ?_
  have h1 : (1 - (-1 : ℝ)) / (2 * √((n - 2 : ℕ) : ℝ)) + 2 * (1 - (-1 : ℝ)) / (n : ℝ) =
      1 / √((n - 2 : ℕ) : ℝ) + 4 / (n : ℝ) := by ring
  exact h1

/-- $L^1$ concentration rate for $C^{(1)}_{ij}$ around $\int_{A_{ij}} \cos(x - y)\,\mathrm{d}F$. -/
theorem integral_avg_abs_empC1_sub_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {F : Measure (ℝ × ℝ)} [IsProbabilityMeasure F] {n : ℕ} (hn : 3 ≤ n)
    {X Y : Fin n → Ω → ℝ}
    (hW_indep : iIndepFun (fun k ω ↦ (X k ω, Y k ω)) P)
    (hW_law : ∀ k, HasLaw (fun ω ↦ (X k ω, Y k ω)) F P) :
    ∫ ω, (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
        |empC1 (fun k ↦ X k ω) (fun k ↦ Y k ω) i j -
          ∫ w in prodMetricBall (X i ω, Y i ω) (X j ω, Y j ω), Real.cos (w.1 - w.2) ∂F| ∂P ≤
      1 / √((n - 2 : ℕ) : ℝ) + 4 / (n : ℝ) := by
  simpa only [empC1_def] using integral_avg_abs_empCosBall_sub_le hn hW_indep hW_law
    (g := fun w : ℝ × ℝ ↦ Real.cos (w.1 - w.2)) (by fun_prop) fun w ↦ Real.abs_cos_le_one _

/-- $L^1$ concentration rate for $C^{(2)}_{ij}$ around $\int_{A_{ij}} \cos(x)\,\mathrm{d}F$. -/
theorem integral_avg_abs_empC2_sub_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {F : Measure (ℝ × ℝ)} [IsProbabilityMeasure F] {n : ℕ} (hn : 3 ≤ n)
    {X Y : Fin n → Ω → ℝ}
    (hW_indep : iIndepFun (fun k ω ↦ (X k ω, Y k ω)) P)
    (hW_law : ∀ k, HasLaw (fun ω ↦ (X k ω, Y k ω)) F P) :
    ∫ ω, (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
        |empC2 (fun k ↦ X k ω) (fun k ↦ Y k ω) i j -
          ∫ w in prodMetricBall (X i ω, Y i ω) (X j ω, Y j ω), Real.cos w.1 ∂F| ∂P ≤
      1 / √((n - 2 : ℕ) : ℝ) + 4 / (n : ℝ) := by
  simpa only [empC2_def] using integral_avg_abs_empCosBall_sub_le hn hW_indep hW_law
    (g := fun w : ℝ × ℝ ↦ Real.cos w.1) (by fun_prop) fun w ↦ Real.abs_cos_le_one _

/-- $L^1$ concentration rate for $C^{(3)}_{ij}$ around $\int_{A_{ij}} \cos(y)\,\mathrm{d}F$. -/
theorem integral_avg_abs_empC3_sub_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {F : Measure (ℝ × ℝ)} [IsProbabilityMeasure F] {n : ℕ} (hn : 3 ≤ n)
    {X Y : Fin n → Ω → ℝ}
    (hW_indep : iIndepFun (fun k ω ↦ (X k ω, Y k ω)) P)
    (hW_law : ∀ k, HasLaw (fun ω ↦ (X k ω, Y k ω)) F P) :
    ∫ ω, (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
        |empC3 (fun k ↦ X k ω) (fun k ↦ Y k ω) i j -
          ∫ w in prodMetricBall (X i ω, Y i ω) (X j ω, Y j ω), Real.cos w.2 ∂F| ∂P ≤
      1 / √((n - 2 : ℕ) : ℝ) + 4 / (n : ℝ) := by
  simpa only [empC3_def] using integral_avg_abs_empCosBall_sub_le hn hW_indep hW_law
    (g := fun w : ℝ × ℝ ↦ Real.cos w.2) (by fun_prop) fun w ↦ Real.abs_cos_le_one _

end LeaveTwoOutRates

end Papers.arxiv_2607_20821
