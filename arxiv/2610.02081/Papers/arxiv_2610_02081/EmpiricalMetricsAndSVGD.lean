module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel McBride, Pratik Khandagale, Cristina
   Garcia-Cardona, Yen Ting Lin, "Wasserstein Gradient Flows and Forward-Only Diffusion Are Not
   Enough for Multimodal Sampling", arXiv:2610.02081 (v1), https://arxiv.org/abs/2610.02081v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import PaperLib.MeasureTheory.OptimalTransport.DiscreteCoupling
public import Papers.arxiv_2610_02081.DiscretizedFPO
public import Papers.arxiv_2610_02081.MultimodalMixture

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Calculus.Gradient

/-!
# Empirical Evaluation Metrics, SVGD Stabilization, and Paper Benchmarks

Formalization under standard Lean axioms of the empirical evaluation metrics, deterministic SVGD
stabilization, basin trapping, and concrete numerical benchmarks of `arXiv:2610.02081v1`:

1. **Empirical evaluation metrics and optimal transport lower bounds**:
   `empiricalMeanLogProb`, `empiricalLeftModeFraction`, `empiricalWasserstein2Sq`, mode-mismatch
   transport lower bounds, and non-identifiability of mode weights from mean log-probability.
2. **Deterministic SVGD stabilization and basin trapping**:
   `rbfKernel` and `svgdField`, Grönwall ODE stabilization, global Lipschitz regularity of the
   bimodal score, and deterministic basin trapping across the watershed.
3. **Concrete paper parameter benchmarks**:
   Table 1, Appendix C ($N = 2000$, $L = 1.2$ Péclet and spectral gap), and Appendix D
   ($D \in \{1, 10\}$, $\sigma^2 = 0.012$, $w_1 = 1/11$, $w_2 = 10/11$) benchmarks.

## Main declarations

* `Papers.arxiv_2610_02081.empiricalMeanLogProb`,
  `Papers.arxiv_2610_02081.empiricalLeftModeFraction`,
  `Papers.arxiv_2610_02081.empiricalWasserstein2Sq`,
  `Papers.arxiv_2610_02081.empiricalMeanLogProb_nonidentifiable_bimodal`,
  `Papers.arxiv_2610_02081.rbfKernel`, `Papers.arxiv_2610_02081.svgdField`,
  `Papers.arxiv_2610_02081.svgd_trajectory_eq_of_eq_zero`,
  `Papers.arxiv_2610_02081.exists_watershed_bimodalGaussian1D`,
  `Papers.arxiv_2610_02081.fodp_deterministic_basin_trapping`,
  `Papers.arxiv_2610_02081.paperTarget`,
  `Papers.arxiv_2610_02081.msmMixingTime_paperTarget_endpoint_gt`,
  `Papers.arxiv_2610_02081.paperGrid_peclet_lt_two`,
  `Papers.arxiv_2610_02081.paperGrid_spectral_gap_and_decay`.

## Source correspondence

* Section 3.1--3.2, Section 4,
  Appendix C, and Appendix D of `arXiv:2610.02081v1`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology Real
open scoped ENNReal NNReal RealInnerProductSpace ContDiff

namespace Papers.arxiv_2610_02081

private def varNN (σ : ℝ) : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩

private lemma gaussianPDFReal_sq_eq' (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    ProbabilityTheory.gaussianPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ x =
      (√(2 * π) * σ)⁻¹ * Real.exp (-(x - μ) ^ 2 / (2 * σ ^ 2)) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hdef := congrFun (ProbabilityTheory.gaussianPDFReal_def μ v) x
  have hv : (v : ℝ) = σ ^ 2 := rfl
  rw [hv, Real.sqrt_mul (by positivity : 0 ≤ 2 * π), Real.sqrt_sq hσ.le] at hdef
  exact hdef

private lemma var_ne_zero_mm {σ : ℝ} (hσ : 0 < σ) : (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) ≠ 0 :=
  fun h ↦ (pow_ne_zero 2 hσ.ne') (congrArg NNReal.toReal h)

/-! ### 4. Empirical Evaluation Metrics, OT Lower Bounds, and Deterministic SVGD Stabilization -/

section EmpiricalMetricsAndSVGD

/-- Empirical mean log-probability $\frac{1}{N} \sum_{i=1}^N \log p(x_i)$. -/
def empiricalMeanLogProb {D N : ℕ} (p : EuclideanSpace ℝ (Fin D) → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin D)) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, Real.log (p (x i))

/-- Definitional unfolding of `empiricalMeanLogProb`. -/
theorem empiricalMeanLogProb_def {D N : ℕ} (p : EuclideanSpace ℝ (Fin D) → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin D)) :
    empiricalMeanLogProb p x = (N : ℝ)⁻¹ * ∑ i : Fin N, Real.log (p (x i)) := rfl

/-- Evaluation formula for `empiricalMeanLogProb`. -/
@[simp, grind =]
theorem empiricalMeanLogProb_apply {D N : ℕ} (p : EuclideanSpace ℝ (Fin D) → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin D)) :
    empiricalMeanLogProb p x = (N : ℝ)⁻¹ * ∑ i : Fin N, Real.log (p (x i)) := rfl

/-- Integral representation of `empiricalMeanLogProb` against `MeasureTheory.uniformProbMeasure`. -/
theorem empiricalMeanLogProb_eq_integral_uniformProbMeasure {D N : ℕ}
    (p : EuclideanSpace ℝ (Fin D) → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin D)) :
    empiricalMeanLogProb p x = ∫ z, Real.log (p z) ∂MeasureTheory.uniformProbMeasure x := by
  rw [MeasureTheory.integral_uniformProbMeasure, Fintype.card_fin, smul_eq_mul,
    empiricalMeanLogProb_apply]

/-- Empirical left-mode fraction $\frac{1}{N} \#\{i : x_{i,1} < 0\}$. -/
def empiricalLeftModeFraction {D N : ℕ} [NeZero D]
    (x : Fin N → EuclideanSpace ℝ (Fin D)) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, if x i 0 < 0 then (1 : ℝ) else 0

/-- Definitional unfolding of `empiricalLeftModeFraction`. -/
theorem empiricalLeftModeFraction_def {D N : ℕ} [NeZero D]
    (x : Fin N → EuclideanSpace ℝ (Fin D)) :
    empiricalLeftModeFraction x =
      (N : ℝ)⁻¹ * ∑ i : Fin N, if x i 0 < 0 then (1 : ℝ) else 0 := rfl

/-- Evaluation formula for `empiricalLeftModeFraction`. -/
@[simp, grind =]
theorem empiricalLeftModeFraction_apply {D N : ℕ} [NeZero D]
    (x : Fin N → EuclideanSpace ℝ (Fin D)) :
    empiricalLeftModeFraction x =
      (N : ℝ)⁻¹ * ∑ i : Fin N, if x i 0 < 0 then (1 : ℝ) else 0 := rfl

/-- Nonnegativity of `empiricalLeftModeFraction`. -/
theorem empiricalLeftModeFraction_nonneg {D N : ℕ} [NeZero D]
    (x : Fin N → EuclideanSpace ℝ (Fin D)) : 0 ≤ empiricalLeftModeFraction x := by
  rw [empiricalLeftModeFraction_apply]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ ?_)
  split_ifs <;> norm_num

/-- Upper bound `empiricalLeftModeFraction x ≤ 1`. -/
theorem empiricalLeftModeFraction_le_one {D N : ℕ} [NeZero D]
    (x : Fin N → EuclideanSpace ℝ (Fin D)) : empiricalLeftModeFraction x ≤ 1 := by
  rw [empiricalLeftModeFraction_apply]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hsum : (∑ i : Fin N, if x i 0 < 0 then (1 : ℝ) else 0) ≤ N :=
      (Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> norm_num : _ ≤ ∑ _i : Fin N, (1 : ℝ)).trans
        (by simp)
    calc (N : ℝ)⁻¹ * ∑ i : Fin N, (if x i 0 < 0 then (1 : ℝ) else 0)
        ≤ (N : ℝ)⁻¹ * N := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 1 := inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN.ne')

/-- Measure-theoretic representation of `empiricalLeftModeFraction`. -/
theorem empiricalLeftModeFraction_eq_toReal_uniformProbMeasure {D N : ℕ} [NeZero D]
    (x : Fin N → EuclideanSpace ℝ (Fin D)) :
    empiricalLeftModeFraction x =
      (MeasureTheory.uniformProbMeasure x {z : EuclideanSpace ℝ (Fin D) | z 0 < 0}).toReal := by
  have hs : MeasurableSet {z : EuclideanSpace ℝ (Fin D) | z 0 < 0} :=
    (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin D)).continuous continuous_const).measurableSet
  rw [MeasureTheory.uniformProbMeasure_def, MeasureTheory.finiteProbMeasure_apply x _ hs,
    Fintype.card_fin, ENNReal.toReal_sum fun i _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (by by_cases hx : x i ∈ {z : EuclideanSpace ℝ (Fin D) | z 0 < 0} <;> simp [hx]),
    empiricalLeftModeFraction_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  by_cases hi : x i 0 < 0 <;> simp [Set.mem_ofPred_eq, hi]

/-- Empirical squared 2-Wasserstein distance between uniform sample clouds in $\mathbb{R}^D$. -/
def empiricalWasserstein2Sq {D N Nref : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin D))
    (y : Fin Nref → EuclideanSpace ℝ (Fin D)) : ℝ :=
  (TauCeti.wassersteinEDist 2
    (MeasureTheory.uniformProbMeasure x) (MeasureTheory.uniformProbMeasure y)).toReal ^ 2

/-- Definitional unfolding of `empiricalWasserstein2Sq`. -/
theorem empiricalWasserstein2Sq_def {D N Nref : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin D))
    (y : Fin Nref → EuclideanSpace ℝ (Fin D)) :
    empiricalWasserstein2Sq x y =
      (TauCeti.wassersteinEDist 2
        (MeasureTheory.uniformProbMeasure x) (MeasureTheory.uniformProbMeasure y)).toReal ^ 2 := rfl

/-- Nonnegativity of `empiricalWasserstein2Sq`. -/
theorem empiricalWasserstein2Sq_nonneg {D N Nref : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin D))
    (y : Fin Nref → EuclideanSpace ℝ (Fin D)) : 0 ≤ empiricalWasserstein2Sq x y := sq_nonneg _

/-- Vanishing `empiricalWasserstein2Sq x x = 0`. -/
theorem empiricalWasserstein2Sq_self {D N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin D)) :
    empiricalWasserstein2Sq x x = 0 := by
  rw [empiricalWasserstein2Sq_def, TauCeti.wassersteinEDist_self, ENNReal.toReal_zero,
    zero_pow two_ne_zero]

/-- Symmetry `empiricalWasserstein2Sq x y = empiricalWasserstein2Sq y x`. -/
theorem empiricalWasserstein2Sq_comm {D N Nref : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin D))
    (y : Fin Nref → EuclideanSpace ℝ (Fin D)) :
    empiricalWasserstein2Sq x y = empiricalWasserstein2Sq y x := by
  rw [empiricalWasserstein2Sq_def, empiricalWasserstein2Sq_def,
    TauCeti.wassersteinEDist_comm continuous_edist.measurable]

/-- Discrete-coupling upper bound for `empiricalWasserstein2Sq`. -/
theorem empiricalWasserstein2Sq_le_of_isDiscreteCoupling {D N Nref : ℕ}
    (x : Fin N → EuclideanSpace ℝ (Fin D)) (y : Fin Nref → EuclideanSpace ℝ (Fin D))
    {W : Fin N → Fin Nref → ℝ}
    (hW : MeasureTheory.IsDiscreteCoupling
      (fun _ : Fin N ↦ (N : ℝ)⁻¹) (fun _ : Fin Nref ↦ (Nref : ℝ)⁻¹) W) :
    empiricalWasserstein2Sq x y ≤ ∑ i : Fin N, ∑ j : Fin Nref, W i j * ‖x i - y j‖ ^ 2 := by
  have hle :=
    MeasureTheory.wassersteinEDist_two_finiteProbMeasure_toReal_sq_le_of_isDiscreteCoupling x y hW
  simpa only [empiricalWasserstein2Sq_def, MeasureTheory.uniformProbMeasure_def, Fintype.card_fin,
    dist_eq_norm] using hle

/-- Attainment of `empiricalWasserstein2Sq` by an optimal discrete transport plan. -/
theorem exists_isDiscreteCoupling_empiricalWasserstein2Sq_eq {D N Nref : ℕ}
    (hN : 0 < N) (hNref : 0 < Nref)
    (x : Fin N → EuclideanSpace ℝ (Fin D)) (y : Fin Nref → EuclideanSpace ℝ (Fin D)) :
    ∃ W : Fin N → Fin Nref → ℝ,
      MeasureTheory.IsDiscreteCoupling
        (fun _ : Fin N ↦ (N : ℝ)⁻¹) (fun _ : Fin Nref ↦ (Nref : ℝ)⁻¹) W ∧
      empiricalWasserstein2Sq x y = ∑ i : Fin N, ∑ j : Fin Nref, W i j * ‖x i - y j‖ ^ 2 := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  have : Nonempty (Fin Nref) := Fin.pos_iff_nonempty.mp hNref
  obtain ⟨W, hW, heq⟩ := MeasureTheory.exists_isDiscreteCoupling_wassersteinDist_two_sq_eq x y
    (by simpa only [Fintype.card_fin] using MeasureTheory.isWeightVec_uniform (ι := Fin N))
    (by simpa only [Fintype.card_fin] using MeasureTheory.isWeightVec_uniform (ι := Fin Nref))
  exact ⟨W, hW, by simpa only [empiricalWasserstein2Sq_def, MeasureTheory.uniformProbMeasure_def,
    Fintype.card_fin, dist_eq_norm] using heq⟩

/-- **Mode-mismatch $W_2^2$ lower bound**: mass imbalance between separated partitions of `x` and
`y` forces `|frac x - frac y| * δ ^ 2 ≤ empiricalWasserstein2Sq x y`. -/
theorem empiricalWasserstein2Sq_ge_of_separated_partition {D N Nref : ℕ}
    (hN : 0 < N) (hNref : 0 < Nref)
    (x : Fin N → EuclideanSpace ℝ (Fin D)) (y : Fin Nref → EuclideanSpace ℝ (Fin D))
    (Ax : Fin N → Prop) (Ay : Fin Nref → Prop) [DecidablePred Ax] [DecidablePred Ay]
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hsep1 : ∀ i j, Ax i → ¬ Ay j → δ ≤ ‖x i - y j‖)
    (hsep2 : ∀ i j, ¬ Ax i → Ay j → δ ≤ ‖x i - y j‖) :
    |(N : ℝ)⁻¹ * (Finset.univ.filter Ax).card -
        (Nref : ℝ)⁻¹ * (Finset.univ.filter Ay).card| * δ ^ 2 ≤
      empiricalWasserstein2Sq x y := by
  obtain ⟨W, hW, heq⟩ := exists_isDiscreteCoupling_empiricalWasserstein2Sq_eq hN hNref x y
  rw [heq]
  let M_LL := ∑ i ∈ Finset.univ.filter Ax, ∑ j ∈ Finset.univ.filter Ay, W i j
  let M_LR := ∑ i ∈ Finset.univ.filter Ax, ∑ j ∈ Finset.univ.filter (fun j ↦ ¬ Ay j), W i j
  let M_RL := ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ Ax i), ∑ j ∈ Finset.univ.filter Ay, W i j
  have hp_x : (N : ℝ)⁻¹ * (Finset.univ.filter Ax).card = M_LL + M_LR := by
    calc (N : ℝ)⁻¹ * (Finset.univ.filter Ax).card
        = ∑ _i ∈ Finset.univ.filter Ax, (N : ℝ)⁻¹ := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ = ∑ i ∈ Finset.univ.filter Ax, ((∑ j ∈ Finset.univ.filter Ay, W i j) +
            (∑ j ∈ Finset.univ.filter (fun j ↦ ¬ Ay j), W i j)) := Finset.sum_congr rfl fun i _ ↦
          by rw [Finset.sum_filter_add_sum_filter_not, hW.sum_snd i]
      _ = M_LL + M_LR := Finset.sum_add_distrib
  have hp_y : (Nref : ℝ)⁻¹ * (Finset.univ.filter Ay).card = M_LL + M_RL := by
    calc (Nref : ℝ)⁻¹ * (Finset.univ.filter Ay).card
        = ∑ _j ∈ Finset.univ.filter Ay, (Nref : ℝ)⁻¹ := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ = ∑ j ∈ Finset.univ.filter Ay, ((∑ i ∈ Finset.univ.filter Ax, W i j) +
            (∑ i ∈ Finset.univ.filter (fun i ↦ ¬ Ax i), W i j)) := Finset.sum_congr rfl fun j _ ↦
          by rw [Finset.sum_filter_add_sum_filter_not, hW.sum_fst j]
      _ = (∑ j ∈ Finset.univ.filter Ay, ∑ i ∈ Finset.univ.filter Ax, W i j) +
            (∑ j ∈ Finset.univ.filter Ay, ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ Ax i), W i j) :=
          Finset.sum_add_distrib
      _ = M_LL + M_RL := by rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ.filter Ay)]
  have hdiff : |(N : ℝ)⁻¹ * (Finset.univ.filter Ax).card -
      (Nref : ℝ)⁻¹ * (Finset.univ.filter Ay).card| ≤ M_LR + M_RL := by
    rw [hp_x, hp_y, show M_LL + M_LR - (M_LL + M_RL) = M_LR - M_RL by ring]
    exact (abs_sub _ _).trans (by
      rw [abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hW.nonneg i j),
        abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hW.nonneg i j)])
  have hterm_LR : M_LR * δ ^ 2 ≤ ∑ i ∈ Finset.univ.filter Ax,
      ∑ j ∈ Finset.univ.filter (fun j ↦ ¬ Ay j), W i j * ‖x i - y j‖ ^ 2 := by
    simp only [M_LR, Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦
      mul_le_mul_of_nonneg_left ((sq_le_sq₀ hδ (norm_nonneg _)).2
        (hsep1 i j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2)) (hW.nonneg i j)
  have hterm_RL : M_RL * δ ^ 2 ≤ ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ Ax i),
      ∑ j ∈ Finset.univ.filter Ay, W i j * ‖x i - y j‖ ^ 2 := by
    simp only [M_RL, Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦
      mul_le_mul_of_nonneg_left ((sq_le_sq₀ hδ (norm_nonneg _)).2
        (hsep2 i j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2)) (hW.nonneg i j)
  have htotal :
      (∑ i ∈ Finset.univ.filter Ax, ∑ j ∈ Finset.univ.filter (fun j ↦ ¬ Ay j),
          W i j * ‖x i - y j‖ ^ 2) +
        (∑ i ∈ Finset.univ.filter (fun i ↦ ¬ Ax i), ∑ j ∈ Finset.univ.filter Ay,
          W i j * ‖x i - y j‖ ^ 2) ≤
      ∑ i : Fin N, ∑ j : Fin Nref, W i j * ‖x i - y j‖ ^ 2 := by
    let H : Fin N → ℝ := fun i ↦ ∑ j : Fin Nref, W i j * ‖x i - y j‖ ^ 2
    calc _ ≤ (∑ i ∈ Finset.univ.filter Ax, H i) +
            (∑ i ∈ Finset.univ.filter (fun i ↦ ¬ Ax i), H i) :=
          add_le_add
            (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.filter_subset _ _) fun j _ _ ↦ mul_nonneg (hW.nonneg i j) (sq_nonneg _))
            (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.filter_subset _ _) fun j _ _ ↦ mul_nonneg (hW.nonneg i j) (sq_nonneg _))
      _ = ∑ i : Fin N, H i := Finset.sum_filter_add_sum_filter_not _ _ _
  calc |(N : ℝ)⁻¹ * (Finset.univ.filter Ax).card -
          (Nref : ℝ)⁻¹ * (Finset.univ.filter Ay).card| * δ ^ 2
      ≤ (M_LR + M_RL) * δ ^ 2 := mul_le_mul_of_nonneg_right hdiff (sq_nonneg _)
    _ = M_LR * δ ^ 2 + M_RL * δ ^ 2 := add_mul _ _ _
    _ ≤ _ := (add_le_add hterm_LR hterm_RL).trans htotal

/-- **Non-identifiability of mixture weights from mean log-probability** (Appendix D). -/
theorem empiricalMeanLogProb_nonidentifiable_bimodal (D N : ℕ) [NeZero D] (hN : 0 < N)
    {d σ : ℝ} (hd : 0 < d) (_hσ : 0 < σ) :
    let p := bimodalGaussianMixture D (1 / 2) (1 / 2) d σ
    ∃ x y : Fin N → EuclideanSpace ℝ (Fin D),
      empiricalMeanLogProb p x = empiricalMeanLogProb p y ∧
        empiricalLeftModeFraction x = 1 ∧
        empiricalLeftModeFraction y = 0 ∧
        4 * d ^ 2 ≤ empiricalWasserstein2Sq x y := by
  intro p
  let x : Fin N → EuclideanSpace ℝ (Fin D) := fun _ ↦ (-d) • firstCoordUnit D
  let y : Fin N → EuclideanSpace ℝ (Fin D) := fun _ ↦ d • firstCoordUnit D
  have hp_eq : p ((-d) • firstCoordUnit D) = p (d • firstCoordUnit D) := by
    simp only [p, bimodalGaussianMixture_apply, isotropicGaussianDensity_apply]
    have hn1 : ‖(-d) • firstCoordUnit D - d • firstCoordUnit D‖ =
        ‖d • firstCoordUnit D - (-d) • firstCoordUnit D‖ := by rw [← norm_neg]; congr 1; abel
    have hn2 : ‖(-d) • firstCoordUnit D - (-d) • firstCoordUnit D‖ =
        ‖d • firstCoordUnit D - d • firstCoordUnit D‖ := by simp only [sub_self, norm_zero]
    rw [hn1, hn2]; ring
  have hx0 : ((-d) • firstCoordUnit D) 0 < 0 := by
    rw [PiLp.smul_apply, firstCoordUnit_apply, Fin.val_zero]; simp [hd]
  have hy0 : ¬ (d • firstCoordUnit D) 0 < 0 := by
    rw [PiLp.smul_apply, firstCoordUnit_apply, Fin.val_zero]; simp [hd.le]
  have hdist : 2 * d ≤ ‖(-d) • firstCoordUnit D - d • firstCoordUnit D‖ := by
    rw [show (-d) • firstCoordUnit D - d • firstCoordUnit D = (-2 * d) • firstCoordUnit D from by
        rw [← sub_smul]; congr 1; ring,
      norm_smul, norm_firstCoordUnit D, mul_one, Real.norm_eq_abs,
      show (-2 : ℝ) * d = -(2 * d) from by ring, abs_neg, abs_of_pos (by positivity)]
  have hsep := empiricalWasserstein2Sq_ge_of_separated_partition hN hN x y
    (fun _ ↦ True) (fun _ ↦ False) (by positivity : 0 ≤ 2 * d)
    (fun _ _ _ _ ↦ hdist) (fun _ _ h _ ↦ False.elim (h trivial))
  simp only [Finset.filter_true, Finset.filter_false, Finset.card_univ, Fintype.card_fin,
    Finset.card_empty, Nat.cast_zero, mul_zero, sub_zero] at hsep
  rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN.ne'), abs_one, one_mul] at hsep
  refine ⟨x, y, by simp only [empiricalMeanLogProb_apply, x, y, hp_eq], ?_, ?_, by linarith⟩
  · rw [empiricalLeftModeFraction_apply]
    simp only [x, hx0, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN.ne')
  · rw [empiricalLeftModeFraction_apply]
    simp only [y, hy0, ↓reduceIte, Finset.sum_const_zero, mul_zero]

/-- Gaussian RBF kernel $k(x, y) = \exp(-\|x - y\|^2 / h^2)$. -/
def rbfKernel {D : ℕ} (h : ℝ) (x y : EuclideanSpace ℝ (Fin D)) : ℝ :=
  Real.exp (-‖x - y‖ ^ 2 / h ^ 2)

/-- Definitional unfolding of `rbfKernel`. -/
theorem rbfKernel_def {D : ℕ} (h : ℝ) :
    rbfKernel (D := D) h = fun x y ↦ Real.exp (-‖x - y‖ ^ 2 / h ^ 2) := rfl

/-- Pointwise evaluation of `rbfKernel`. -/
@[simp, grind =]
theorem rbfKernel_apply {D : ℕ} (h : ℝ) (x y : EuclideanSpace ℝ (Fin D)) :
    rbfKernel h x y = Real.exp (-‖x - y‖ ^ 2 / h ^ 2) := rfl

/-- Symmetry `rbfKernel h x y = rbfKernel h y x`. -/
theorem rbfKernel_symm {D : ℕ} (h : ℝ) (x y : EuclideanSpace ℝ (Fin D)) :
    rbfKernel h x y = rbfKernel h y x := by rw [rbfKernel_apply, rbfKernel_apply, norm_sub_rev]

/-- Strict positivity `0 < rbfKernel h x y`. -/
theorem rbfKernel_pos {D : ℕ} (h : ℝ) (x y : EuclideanSpace ℝ (Fin D)) : 0 < rbfKernel h x y :=
  Real.exp_pos _

/-- Diagonal evaluation `rbfKernel h x x = 1`. -/
theorem rbfKernel_self {D : ℕ} (h : ℝ) (x : EuclideanSpace ℝ (Fin D)) : rbfKernel h x x = 1 := by
  simp [rbfKernel_apply]

/-- Upper bound `rbfKernel h x y ≤ 1`. -/
theorem rbfKernel_le_one {D : ℕ} (h : ℝ) (x y : EuclideanSpace ℝ (Fin D)) :
    rbfKernel h x y ≤ 1 := by
  rw [rbfKernel_apply, Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (sq_nonneg _)

/-- Smoothness ($C^\infty$) of `z ↦ rbfKernel h z y`. -/
theorem contDiff_rbfKernel_left {D : ℕ} (h : ℝ) (y : EuclideanSpace ℝ (Fin D)) :
    ContDiff ℝ ∞ (fun z ↦ rbfKernel h z y) :=
  (((contDiff_id.sub contDiff_const).norm_sq ℝ).neg.div_const (h ^ 2)).exp

/-- Exact gradient $\nabla_x k(x, y) = -\frac{2}{h^2} k(x, y)(x - y)$. -/
theorem eucGrad_rbfKernel_left {D : ℕ} (h : ℝ) (x y : EuclideanSpace ℝ (Fin D)) :
    ProbabilityTheory.eucGrad (fun z ↦ rbfKernel h z y) x =
      (-2 / h ^ 2 * rbfKernel h x y) • (x - y) := by
  have hsq : HasGradientAt (fun z : EuclideanSpace ℝ (Fin D) ↦ ‖z - y‖ ^ 2)
      ((2 : ℝ) • (x - y)) x := TauCeti.hasGradientAt_norm_sq_sub y x
  have hlin : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin D) ↦ -‖z - y‖ ^ 2 / h ^ 2)
      ((-1 / h ^ 2) • fderiv ℝ (fun z ↦ ‖z - y‖ ^ 2) x) x := by
    have hfun : (fun z : EuclideanSpace ℝ (Fin D) ↦ -‖z - y‖ ^ 2 / h ^ 2) =
        fun z ↦ (-1 / h ^ 2) * ‖z - y‖ ^ 2 := by ext z; ring
    rw [hfun, hsq.hasFDerivAt.fderiv]
    exact hsq.hasFDerivAt.const_mul (-1 / h ^ 2)
  have hexp := (Real.hasDerivAt_exp (-‖x - y‖ ^ 2 / h ^ 2)).hasFDerivAt.comp x hlin
  apply ext_inner_right ℝ; intro w
  rw [ProbabilityTheory.inner_eucGrad]
  change fderiv ℝ (Real.exp ∘ fun z ↦ -‖z - y‖ ^ 2 / h ^ 2) x w = _
  rw [hexp.fderiv, ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, smul_eq_mul,
    hsq.hasFDerivAt.fderiv, InnerProductSpace.toDual_apply_apply,
    inner_smul_left, inner_smul_left]
  simp only [RCLike.conj_to_real, rbfKernel_apply]; ring

/-- Stein variational gradient descent (SVGD) finite-particle velocity field. -/
def svgdField {D N : ℕ} (ν : EuclideanSpace ℝ (Fin D) → ℝ) (h : ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin D)) (i : Fin N) : EuclideanSpace ℝ (Fin D) :=
  (N : ℝ)⁻¹ • ∑ j : Fin N, (rbfKernel h (X j) (X i) • scoreField ν (X j) +
    ProbabilityTheory.eucGrad (fun z ↦ rbfKernel h z (X i)) (X j))

/-- Definitional unfolding of `svgdField`. -/
theorem svgdField_def {D N : ℕ} (ν : EuclideanSpace ℝ (Fin D) → ℝ) (h : ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin D)) :
    svgdField ν h X = fun i ↦ (N : ℝ)⁻¹ • ∑ j : Fin N,
      (rbfKernel h (X j) (X i) • scoreField ν (X j) +
        ProbabilityTheory.eucGrad (fun z ↦ rbfKernel h z (X i)) (X j)) := rfl

/-- Pointwise evaluation of `svgdField`. -/
@[simp, grind =]
theorem svgdField_apply {D N : ℕ} (ν : EuclideanSpace ℝ (Fin D) → ℝ) (h : ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin D)) (i : Fin N) :
    svgdField ν h X i = (N : ℝ)⁻¹ • ∑ j : Fin N,
      (rbfKernel h (X j) (X i) • scoreField ν (X j) +
        ProbabilityTheory.eucGrad (fun z ↦ rbfKernel h z (X i)) (X j)) := rfl

/-- Explicit attractive-plus-repulsive form of `svgdField`. -/
theorem svgdField_eq_explicit {D N : ℕ} (ν : EuclideanSpace ℝ (Fin D) → ℝ) (h : ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin D)) (i : Fin N) :
    svgdField ν h X i = (N : ℝ)⁻¹ • ∑ j : Fin N,
      rbfKernel h (X j) (X i) • (scoreField ν (X j) + (2 / h ^ 2) • (X i - X j)) := by
  rw [svgdField_apply]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [eucGrad_rbfKernel_left h (X j) (X i), smul_add, smul_smul]
  have hneg : (-2 / h ^ 2 * rbfKernel h (X j) (X i)) • (X j - X i) =
      (rbfKernel h (X j) (X i) * (2 / h ^ 2)) • (X i - X j) := by
    ext k; simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
  rw [hneg]

/-- Single-particle SVGD equals the target score `scoreField ν (X 0)`. -/
theorem svgdField_finOne_eq_scoreField {D : ℕ} (ν : EuclideanSpace ℝ (Fin D) → ℝ) (h : ℝ)
    (X : Fin 1 → EuclideanSpace ℝ (Fin D)) :
    svgdField ν h X 0 = scoreField ν (X 0) := by
  rw [svgdField_eq_explicit ν h X 0, Fin.sum_univ_one]; simp

/-- Constant trajectory from an SVGD equilibrium `svgdField ν h X₀ = 0`. -/
theorem svgd_const_trajectory_of_eq_zero {D N : ℕ} {ν : EuclideanSpace ℝ (Fin D) → ℝ} {h : ℝ}
    {X₀ : Fin N → EuclideanSpace ℝ (Fin D)} (heq : svgdField ν h X₀ = 0) (t : ℝ) :
    HasDerivWithinAt (fun _ : ℝ ↦ X₀) (svgdField ν h X₀) (Ici 0) t := by
  rw [heq]; exact hasDerivWithinAt_const t (Ici 0) X₀

/-- **Deterministic SVGD stabilization (Sec. 4)**: any differentiable SVGD trajectory starting
at an equilibrium `svgdField ν h (X 0) = 0` remains at `X 0` for all `t ≥ 0`. -/
theorem svgd_trajectory_eq_of_eq_zero {D N : ℕ} {ν : EuclideanSpace ℝ (Fin D) → ℝ} {h : ℝ}
    {X : ℝ → Fin N → EuclideanSpace ℝ (Fin D)}
    (hlip : ∀ R : ℝ, ∃ K : ℝ≥0, LipschitzOnWith K (svgdField ν h)
      (Metric.closedBall (0 : Fin N → EuclideanSpace ℝ (Fin D)) R))
    (hX_cont : ∀ T : ℝ, 0 ≤ T → ContinuousOn X (Icc 0 T))
    (hX_ode : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt X (svgdField ν h (X t)) (Ici t) t)
    (heq : svgdField ν h (X 0) = 0) {t : ℝ} (ht : 0 ≤ t) : X t = X 0 := by
  obtain ⟨R₀, hR₀⟩ :=
    (isCompact_Icc.image_of_continuousOn (hX_cont t ht)).isBounded.subset_closedBall 0
  let R : ℝ := max R₀ ‖X 0‖
  obtain ⟨K, hK⟩ := hlip R
  have hgron := dist_le_of_trajectories_ODE_of_mem
    (s := fun _ ↦ Metric.closedBall (0 : Fin N → EuclideanSpace ℝ (Fin D)) R)
    (v := fun _ ↦ svgdField ν h) (K := K) (fun _ _ ↦ hK) (hX_cont t ht)
    (fun s hs ↦ hX_ode s hs.1)
    (fun s hs ↦ Metric.closedBall_subset_closedBall (le_max_left R₀ ‖X 0‖)
      (hR₀ ⟨s, Set.mem_Icc_of_Ico hs, rfl⟩))
    continuousOn_const
    (fun s _ ↦ by rw [heq]; exact hasDerivWithinAt_const s (Ici s) (X 0))
    (fun _ _ ↦ by rw [mem_closedBall, dist_zero_right]; exact le_max_right R₀ ‖X 0‖)
    (by rw [dist_self] : dist (X 0) (X 0) ≤ 0) t ⟨ht, le_rfl⟩
  rw [zero_mul] at hgron
  exact dist_le_zero.mp hgron

private lemma bimodalScore1D_formula {w₁ w₂ : ℝ} (d : ℝ) {σ : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw : w₁ + w₂ = 1) (hσ : 0 < σ) (t : ℝ) :
    let ν₁ := bimodalGaussian1D w₁ w₂ d σ
    let α₁ := w₁ * ProbabilityTheory.gaussianPDFReal d ⟨σ ^ 2, sq_nonneg σ⟩ t / ν₁ t
    let α₂ := w₂ * ProbabilityTheory.gaussianPDFReal (-d) ⟨σ ^ 2, sq_nonneg σ⟩ t / ν₁ t
    deriv (fun s ↦ Real.log (ν₁ s)) t = (-t + (α₁ - α₂) * d) / σ ^ 2 := by
  intro ν₁ α₁ α₂
  have hgauss_d : ∀ μ : ℝ, HasDerivAt
      (fun s ↦ ProbabilityTheory.gaussianPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ s)
      ((-(t - μ) / σ ^ 2) * ProbabilityTheory.gaussianPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ t) t := by
    intro μ
    have hfun : (fun s ↦ ProbabilityTheory.gaussianPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ s) =
        fun s ↦ (√(2 * π) * σ)⁻¹ * Real.exp (-(s - μ) ^ 2 / (2 * σ ^ 2)) :=
      funext (gaussianPDFReal_sq_eq' μ hσ)
    have h1 : HasDerivAt (fun s : ℝ ↦ -((s - μ) ^ 2)) (-(2 * (t - μ))) t :=
      (((hasDerivAt_id t).sub_const μ).pow 2).neg.congr_deriv (by dsimp; ring)
    have hsq : HasDerivAt (fun s : ℝ ↦ -(s - μ) ^ 2 / (2 * σ ^ 2)) (-(t - μ) / σ ^ 2) t := by
      convert h1.div_const (2 * σ ^ 2) using 1
      field_simp [hσ.ne']
    rw [hfun]
    refine (hsq.exp.const_mul (√(2 * π) * σ)⁻¹).congr_deriv ?_
    rw [gaussianPDFReal_sq_eq' μ hσ t]; ring
  have hν_deriv : HasDerivAt ν₁
      (w₁ * ((-(t - d) / σ ^ 2) * ProbabilityTheory.gaussianPDFReal d ⟨σ ^ 2, sq_nonneg σ⟩ t) +
        w₂ * ((-(t - -d) / σ ^ 2) *
          ProbabilityTheory.gaussianPDFReal (-d) ⟨σ ^ 2, sq_nonneg σ⟩ t)) t := by
    rw [show ν₁ = fun s ↦ w₁ * ProbabilityTheory.gaussianPDFReal d ⟨σ ^ 2, sq_nonneg σ⟩ s +
        w₂ * ProbabilityTheory.gaussianPDFReal (-d) ⟨σ ^ 2, sq_nonneg σ⟩ s from
      bimodalGaussian1D_def w₁ w₂ d σ]
    exact ((hgauss_d d).const_mul w₁).add ((hgauss_d (-d)).const_mul w₂)
  have hν_pos : 0 < ν₁ t := bimodalGaussian1D_pos d hw₁ hw₂ hw hσ t
  rw [(hν_deriv.log hν_pos.ne').deriv]
  dsimp [α₁, α₂]
  have hν_eq : ν₁ t = w₁ * ProbabilityTheory.gaussianPDFReal d ⟨σ ^ 2, sq_nonneg σ⟩ t +
      w₂ * ProbabilityTheory.gaussianPDFReal (-d) ⟨σ ^ 2, sq_nonneg σ⟩ t :=
    bimodalGaussian1D_apply w₁ w₂ d σ t
  rw [hν_eq] at hν_pos ⊢
  field_simp [hν_pos.ne', hσ.ne']; ring

private lemma bimodalScore1D_abs_le {w₁ w₂ : ℝ} (d : ℝ) {σ : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw : w₁ + w₂ = 1) (hσ : 0 < σ) (t : ℝ) :
    |deriv (fun s ↦ Real.log (bimodalGaussian1D w₁ w₂ d σ s)) t| ≤ (|t| + |d|) / σ ^ 2 := by
  have hν_pos := bimodalGaussian1D_pos d hw₁ hw₂ hw hσ t
  let α₁ := w₁ * ProbabilityTheory.gaussianPDFReal d ⟨σ ^ 2, sq_nonneg σ⟩ t /
    bimodalGaussian1D w₁ w₂ d σ t
  let α₂ := w₂ * ProbabilityTheory.gaussianPDFReal (-d) ⟨σ ^ 2, sq_nonneg σ⟩ t /
    bimodalGaussian1D w₁ w₂ d σ t
  have hα₁_nn : 0 ≤ α₁ :=
    div_nonneg (mul_nonneg hw₁ (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _)) hν_pos.le
  have hα₂_nn : 0 ≤ α₂ :=
    div_nonneg (mul_nonneg hw₂ (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _)) hν_pos.le
  have hsum : α₁ + α₂ = 1 := by
    dsimp [α₁, α₂]; rw [← add_div, ← bimodalGaussian1D_apply w₁ w₂ d σ t, div_self hν_pos.ne']
  have habs_diff : |α₁ - α₂| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [bimodalScore1D_formula d hw₁ hw₂ hw hσ t, abs_div, abs_of_pos (sq_pos_of_pos hσ)]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg σ)
  calc |-t + (α₁ - α₂) * d| ≤ |-t| + |(α₁ - α₂) * d| := abs_add_le _ _
    _ = |t| + |α₁ - α₂| * |d| := by rw [abs_neg, abs_mul]
    _ ≤ |t| + 1 * |d| := add_le_add_right (mul_le_mul_of_nonneg_right habs_diff (abs_nonneg _)) |t|
    _ = |t| + |d| := by rw [one_mul]

/-- Global Lipschitz regularity of the 1D bimodal score. -/
theorem bimodalScore1D_lipschitzWith {w₁ w₂ : ℝ} (d : ℝ) {σ : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw : w₁ + w₂ = 1) (hσ : 0 < σ) :
    LipschitzWith ((1 / σ ^ 2 + 2 * d ^ 2 / σ ^ 4).toNNReal)
      (fun t ↦ deriv (fun s ↦ Real.log (bimodalGaussian1D w₁ w₂ d σ s)) t) := by
  let ν₁ := bimodalGaussian1D w₁ w₂ d σ
  let f : ℝ → ℝ := fun t ↦ deriv (fun s ↦ Real.log (ν₁ s)) t
  have hf_cd : ContDiff ℝ ∞ f :=
    (contDiff_infty_iff_deriv.mp ((contDiff_bimodalGaussian1D w₁ w₂ d hσ).log fun s ↦
      (bimodalGaussian1D_pos d hw₁.le hw₂.le hw hσ s).ne')).2
  refine lipschitzWith_of_nnNorm_deriv_le (hf_cd.differentiable (by simp)) fun t ↦ ?_
  have hα₁_eq : ∀ s : ℝ,
      w₁ * ProbabilityTheory.gaussianPDFReal d (varNN σ) s / ν₁ s =
        1 / (1 + (w₂ / w₁) * Real.exp (-2 * d * s / σ ^ 2)) := fun s ↦ by
    change w₁ * ProbabilityTheory.gaussianPDFReal d ⟨σ ^ 2, sq_nonneg σ⟩ s / ν₁ s = _
    rw [show ν₁ s = w₁ * ProbabilityTheory.gaussianPDFReal d ⟨σ ^ 2, sq_nonneg σ⟩ s +
        w₂ * ProbabilityTheory.gaussianPDFReal (-d) ⟨σ ^ 2, sq_nonneg σ⟩ s from
      bimodalGaussian1D_apply w₁ w₂ d σ s,
      gaussianPDFReal_sq_eq' d hσ s, gaussianPDFReal_sq_eq' (-d) hσ s]
    have hexp : Real.exp (-(s - -d) ^ 2 / (2 * σ ^ 2)) =
        Real.exp (-(s - d) ^ 2 / (2 * σ ^ 2)) * Real.exp (-2 * d * s / σ ^ 2) := by
      rw [← Real.exp_add]; congr 1; field_simp [hσ.ne']; ring
    rw [hexp]
    have hc_ne : (√(2 * π) * σ)⁻¹ ≠ 0 :=
      (inv_pos.mpr (mul_pos (Real.sqrt_pos.mpr (by positivity)) hσ)).ne'
    have hden_pos : 0 < 1 + (w₂ / w₁) * Real.exp (-2 * d * s / σ ^ 2) := by positivity
    field_simp [hw₁.ne', hc_ne, (Real.exp_pos _).ne', hden_pos.ne']
  have hf_eq : f = fun s ↦
      (-s + (2 / (1 + (w₂ / w₁) * Real.exp (-2 * d * s / σ ^ 2)) - 1) * d) / σ ^ 2 := by
    ext s
    have hsum1 :
        w₁ * ProbabilityTheory.gaussianPDFReal d (varNN σ) s / ν₁ s +
          w₂ * ProbabilityTheory.gaussianPDFReal (-d) (varNN σ) s / ν₁ s = 1 := by
      rw [← add_div]; change (w₁ * ProbabilityTheory.gaussianPDFReal d ⟨σ ^ 2, sq_nonneg σ⟩ s +
        w₂ * ProbabilityTheory.gaussianPDFReal (-d) ⟨σ ^ 2, sq_nonneg σ⟩ s) / ν₁ s = 1
      rw [← bimodalGaussian1D_apply w₁ w₂ d σ s,
        div_self (bimodalGaussian1D_pos d hw₁.le hw₂.le hw hσ s).ne']
    have h2 : w₂ * ProbabilityTheory.gaussianPDFReal (-d) (varNN σ) s / ν₁ s =
        1 - w₁ * ProbabilityTheory.gaussianPDFReal d (varNN σ) s / ν₁ s := by linarith
    have hf_s : f s = (-s + (w₁ * ProbabilityTheory.gaussianPDFReal d (varNN σ) s / ν₁ s -
        w₂ * ProbabilityTheory.gaussianPDFReal (-d) (varNN σ) s / ν₁ s) * d) / σ ^ 2 :=
      bimodalScore1D_formula d hw₁.le hw₂.le hw hσ s
    rw [hf_s, h2, hα₁_eq s]; ring
  have hden_ne : 1 + (w₂ / w₁) * Real.exp (-2 * d * t / σ ^ 2) ≠ 0 := by positivity
  have hden : HasDerivAt (fun s : ℝ ↦ 1 + (w₂ / w₁) * Real.exp (-2 * d * s / σ ^ 2))
      ((w₂ / w₁) * (Real.exp (-2 * d * t / σ ^ 2) * (-2 * d / σ ^ 2))) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ -2 * d * s / σ ^ 2) (-2 * d / σ ^ 2) t := by
      refine (((hasDerivAt_id t).const_mul (-2 * d)).div_const (σ ^ 2)).congr_deriv ?_
      ring
    simpa [add_comm] using (hlin.exp.const_mul (w₂ / w₁)).const_add 1
  have hd_val :
      HasDerivAt (fun s ↦
          (-s + (2 / (1 + (w₂ / w₁) * Real.exp (-2 * d * s / σ ^ 2)) - 1) * d) / σ ^ 2)
        ((-1 + (4 * d ^ 2 / σ ^ 2) * ((w₂ / w₁) * Real.exp (-2 * d * t / σ ^ 2)) /
          (1 + (w₂ / w₁) * Real.exp (-2 * d * t / σ ^ 2)) ^ 2) / σ ^ 2) t := by
    refine ((((hasDerivAt_id t).neg).add
      ((((hden.inv hden_ne).const_mul (2 : ℝ)).sub_const 1).mul_const d)).div_const
      (σ ^ 2)).congr_deriv ?_
    field_simp [hden_ne, hσ.ne']; ring
  have hd_val' : deriv f t =
      ((-1 + (4 * d ^ 2 / σ ^ 2) * ((w₂ / w₁) * Real.exp (-2 * d * t / σ ^ 2)) /
        (1 + (w₂ / w₁) * Real.exp (-2 * d * t / σ ^ 2)) ^ 2) / σ ^ 2) := by
    rw [hf_eq]; exact hd_val.deriv
  change ‖deriv f t‖₊ ≤ _
  rw [hd_val', ← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity), coe_nnNorm,
    Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos hσ)]
  set E := (w₂ / w₁) * Real.exp (-2 * d * t / σ ^ 2)
  have hE_frac : E / (1 + E) ^ 2 ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (sq_pos_of_pos (by positivity : 0 < 1 + E)) (by norm_num)]
    nlinarith [sq_nonneg (1 - E)]
  have hle_t : (4 * d ^ 2 / σ ^ 2) * E / (1 + E) ^ 2 ≤ d ^ 2 / σ ^ 2 := by
    rw [show (4 * d ^ 2 / σ ^ 2) * E / (1 + E) ^ 2 = (4 * d ^ 2 / σ ^ 2) * (E / (1 + E) ^ 2) by
      ring]
    calc _ ≤ (4 * d ^ 2 / σ ^ 2) * (1 / 4) := mul_le_mul_of_nonneg_left hE_frac (by positivity)
      _ = d ^ 2 / σ ^ 2 := by ring
  have hnum : |-1 + (4 * d ^ 2 / σ ^ 2) * E / (1 + E) ^ 2| ≤ 1 + d ^ 2 / σ ^ 2 := by
    have hnn : 0 ≤ (4 * d ^ 2 / σ ^ 2) * E / (1 + E) ^ 2 := by positivity
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hdsq : d ^ 2 / σ ^ 4 ≤ 2 * d ^ 2 / σ ^ 4 :=
    div_le_div_of_nonneg_right (by nlinarith [sq_nonneg d]) (by positivity)
  calc |-1 + (4 * d ^ 2 / σ ^ 2) * E / (1 + E) ^ 2| / σ ^ 2
      ≤ (1 + d ^ 2 / σ ^ 2) / σ ^ 2 := div_le_div_of_nonneg_right hnum (sq_nonneg σ)
    _ = 1 / σ ^ 2 + d ^ 2 / σ ^ 4 := by ring
    _ ≤ 1 / σ ^ 2 + 2 * d ^ 2 / σ ^ 4 := add_le_add_right hdsq (1 / σ ^ 2)

/-- Global Lipschitz regularity of `scoreField (bimodalGaussianMixture D w₁ w₂ d σ)`. -/
theorem scoreField_bimodalGaussianMixture_lipschitzWith (D : ℕ) [NeZero D] {w₁ w₂ : ℝ} (d : ℝ)
    {σ : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw : w₁ + w₂ = 1) (hσ : 0 < σ) :
    LipschitzWith ((1 / σ ^ 2 + 2 * d ^ 2 / σ ^ 4).toNNReal)
      (scoreField (bimodalGaussianMixture D w₁ w₂ d σ)) := by
  obtain ⟨D', hD'⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne D)
  subst hD'
  let K : ℝ≥0 := (1 / σ ^ 2 + 2 * d ^ 2 / σ ^ 4).toNNReal
  have hK1 := bimodalScore1D_lipschitzWith d hw₁ hw₂ hw hσ
  have hK_ge : 1 / σ ^ 2 ≤ K := by
    rw [Real.coe_toNNReal _ (by positivity)]; linarith [show 0 ≤ 2 * d ^ 2 / σ ^ 4 by positivity]
  rw [lipschitzWith_iff_dist_le_mul]; intro x y; rw [dist_eq_norm, dist_eq_norm]
  have hsq :
      ‖scoreField (bimodalGaussianMixture (D' + 1) w₁ w₂ d σ) x -
          scoreField (bimodalGaussianMixture (D' + 1) w₁ w₂ d σ) y‖ ^ 2 ≤
        ((K : ℝ) * ‖x - y‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    have h0 :
        (scoreField (bimodalGaussianMixture (D' + 1) w₁ w₂ d σ) x 0 -
            scoreField (bimodalGaussianMixture (D' + 1) w₁ w₂ d σ) y 0) ^ 2 ≤
          (K : ℝ) ^ 2 * (x 0 - y 0) ^ 2 := by
      rw [scoreField_bimodalGaussianMixture_zero d hw₁.le hw₂.le hw hσ x,
        scoreField_bimodalGaussianMixture_zero d hw₁.le hw₂.le hw hσ y]
      have hd0 := hK1.dist_le_mul (x 0) (y 0)
      rw [Real.dist_eq, Real.dist_eq] at hd0
      simpa only [sq_abs, mul_pow] using (sq_le_sq₀ (abs_nonneg _) (by positivity)).2 hd0
    have hrest :
        (∑ j : Fin D',
            (scoreField (bimodalGaussianMixture (D' + 1) w₁ w₂ d σ) x j.succ -
              scoreField (bimodalGaussianMixture (D' + 1) w₁ w₂ d σ) y j.succ) ^ 2) ≤
          ∑ j : Fin D', (K : ℝ) ^ 2 * (x j.succ - y j.succ) ^ 2 := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [scoreField_bimodalGaussianMixture_succ d hw₁.le hw₂.le hw hσ x j,
        scoreField_bimodalGaussianMixture_succ d hw₁.le hw₂.le hw hσ y j,
        show -x j.succ / σ ^ 2 - -y j.succ / σ ^ 2 = -(1 / σ ^ 2) * (x j.succ - y j.succ) by
          ring, mul_pow, neg_sq]
      exact mul_le_mul_of_nonneg_right ((sq_le_sq₀ (by positivity) K.2).2 hK_ge) (sq_nonneg _)
    calc _ ≤ (K : ℝ) ^ 2 * (x 0 - y 0) ^ 2 +
            ∑ j : Fin D', (K : ℝ) ^ 2 * (x j.succ - y j.succ) ^ 2 := add_le_add h0 hrest
      _ = (K : ℝ) ^ 2 * ((x 0 - y 0) ^ 2 + ∑ j : Fin D', (x j.succ - y j.succ) ^ 2) := by
          rw [← Finset.mul_sum, mul_add]
      _ = ((K : ℝ) * ‖x - y‖) ^ 2 := by
          rw [mul_pow, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ]; simp [Real.norm_eq_abs, sq_abs]
  exact (abs_le_of_sq_le_sq' hsq (by positivity)).2

/-- Local Lipschitz regularity of `svgdField (bimodalGaussianMixture D w₁ w₂ d σ) h` on closed
balls. -/
theorem svgdField_bimodalGaussianMixture_lipschitzOnWith_closedBall
    (D N : ℕ) {w₁ w₂ : ℝ} (d : ℝ) {σ : ℝ} (h : ℝ)
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw : w₁ + w₂ = 1) (hσ : 0 < σ) (R : ℝ) :
    ∃ K : ℝ≥0, LipschitzOnWith K
      (svgdField (bimodalGaussianMixture D w₁ w₂ d σ) h)
      (Metric.closedBall (0 : Fin N → EuclideanSpace ℝ (Fin D)) R) := by
  let ν := bimodalGaussianMixture D w₁ w₂ d σ
  have hscore_cd : ContDiff ℝ 1 (scoreField ν) := by
    have hlog_cd : ContDiff ℝ 2 (fun y ↦ Real.log (ν y)) :=
      ((contDiff_bimodalGaussianMixture D w₁ w₂ d σ).of_le (by norm_num)).log
        fun y ↦ (bimodalGaussianMixture_pos D d hw₁.le hw₂.le hw hσ y).ne'
    change ContDiff ℝ 1 ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin D))).symm ∘
      fderiv ℝ (fun y ↦ Real.log (ν y)))
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin D))).symm.contDiff.comp
      (hlog_cd.fderiv_right (by norm_num))
  have hk_cd : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin D) ↦
      rbfKernel h p.1 p.2) :=
    (((contDiff_fst.sub contDiff_snd).norm_sq ℝ).neg.div_const (h ^ 2)).exp
  have hsvgd_cd : ContDiff ℝ 1 (svgdField (N := N) ν h) := by
    rw [show svgdField (N := N) ν h = fun X i ↦ (N : ℝ)⁻¹ • ∑ j : Fin N,
        rbfKernel h (X j) (X i) • (scoreField ν (X j) + (2 / h ^ 2) • (X i - X j)) from
      funext fun X ↦ funext fun i ↦ svgdField_eq_explicit ν h X i]
    refine contDiff_pi.mpr fun i ↦ (ContDiff.sum fun j _ ↦ ?_).const_smul (N : ℝ)⁻¹
    have pj : ContDiff ℝ 1 (fun X : Fin N → EuclideanSpace ℝ (Fin D) ↦ X j) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ EuclideanSpace ℝ (Fin D)) j).contDiff
    have pi : ContDiff ℝ 1 (fun X : Fin N → EuclideanSpace ℝ (Fin D) ↦ X i) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ EuclideanSpace ℝ (Fin D)) i).contDiff
    exact (hk_cd.comp (pj.prodMk pi)).smul
      ((hscore_cd.comp pj).add ((pi.sub pj).const_smul (2 / h ^ 2)))
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Fin N → EuclideanSpace ℝ (Fin D))
    R).exists_bound_of_continuousOn (hsvgd_cd.continuous_fderiv one_ne_zero).continuousOn
  refine ⟨(max M 0).toNNReal, Convex.lipschitzOnWith_of_nnNorm_fderiv_le
    (fun X _ ↦ hsvgd_cd.differentiable one_ne_zero X) (fun X hX ↦ ?_) (convex_closedBall _ R)⟩
  rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (le_max_right M 0), coe_nnNorm]
  exact (hM X hX).trans (le_max_left M 0)

/-- Existence of three critical points (left mode, watershed $x^*$, right mode) on $(-d, d)$
whenever $3 \max(w_1/w_2, w_2/w_1) < \exp(d^2 / \sigma^2)$. -/
theorem exists_watershed_bimodalGaussian1D {w₁ w₂ d σ : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw : w₁ + w₂ = 1) (hσ : 0 < σ) (hd : 0 < d)
    (hsep : 3 * max (w₁ / w₂) (w₂ / w₁) < Real.exp (d ^ 2 / σ ^ 2)) :
    ∃ x_L ∈ Ioo (-d) (-(d / 2)), ∃ x_star ∈ Ioo (-(d / 2)) (d / 2),
      ∃ x_R ∈ Ioo (d / 2) d,
        deriv (fun t ↦ Real.log (bimodalGaussian1D w₁ w₂ d σ t)) x_L = 0 ∧
        deriv (fun t ↦ Real.log (bimodalGaussian1D w₁ w₂ d σ t)) x_star = 0 ∧
        deriv (fun t ↦ Real.log (bimodalGaussian1D w₁ w₂ d σ t)) x_R = 0 := by
  let ν₁ := bimodalGaussian1D w₁ w₂ d σ
  let s : ℝ → ℝ := fun t ↦ deriv (fun u ↦ Real.log (ν₁ u)) t
  have hs_cont : Continuous s :=
    (contDiff_infty_iff_deriv.mp ((contDiff_bimodalGaussian1D w₁ w₂ d hσ).log fun u ↦
      (bimodalGaussian1D_pos d hw₁.le hw₂.le hw hσ u).ne')).2.continuous
  have hν_decomp : ∀ t : ℝ, ν₁ t =
      w₁ * ProbabilityTheory.gaussianPDFReal d (varNN σ) t +
        w₂ * ProbabilityTheory.gaussianPDFReal (-d) (varNN σ) t :=
    fun t ↦ bimodalGaussian1D_apply w₁ w₂ d σ t
  have hα_sum : ∀ t : ℝ,
      w₁ * ProbabilityTheory.gaussianPDFReal d (varNN σ) t / ν₁ t +
        w₂ * ProbabilityTheory.gaussianPDFReal (-d) (varNN σ) t / ν₁ t = 1 :=
    fun t ↦ by
      rw [← add_div, ← hν_decomp t, div_self (bimodalGaussian1D_pos d hw₁.le hw₂.le hw hσ t).ne']
  have hs_form : ∀ t : ℝ, s t =
      (-t + (w₁ * ProbabilityTheory.gaussianPDFReal d (varNN σ) t / ν₁ t -
        w₂ * ProbabilityTheory.gaussianPDFReal (-d) (varNN σ) t / ν₁ t) * d) / σ ^ 2 :=
    fun t ↦ bimodalScore1D_formula d hw₁.le hw₂.le hw hσ t
  have hs_neg_d : 0 < s (-d) := by
    have hα₁ : 0 < w₁ * ProbabilityTheory.gaussianPDFReal d (varNN σ) (-d) / ν₁ (-d) :=
      div_pos (mul_pos hw₁ (ProbabilityTheory.gaussianPDFReal_pos d _ (-d) (var_ne_zero_mm hσ)))
        (bimodalGaussian1D_pos d hw₁.le hw₂.le hw hσ (-d))
    rw [hs_form (-d)]
    exact div_pos (by nlinarith [hα_sum (-d)]) (sq_pos_of_pos hσ)
  have hs_pos_d : s d < 0 := by
    have hα₂ : 0 < w₂ * ProbabilityTheory.gaussianPDFReal (-d) (varNN σ) d / ν₁ d :=
      div_pos (mul_pos hw₂ (ProbabilityTheory.gaussianPDFReal_pos (-d) _ d (var_ne_zero_mm hσ)))
        (bimodalGaussian1D_pos d hw₁.le hw₂.le hw hσ d)
    rw [hs_form d]
    exact div_neg_of_neg_of_pos (by nlinarith [hα_sum d]) (sq_pos_of_pos hσ)
  have hr_eq : ∀ t : ℝ,
      (w₁ * ProbabilityTheory.gaussianPDFReal d (varNN σ) t) /
          (w₂ * ProbabilityTheory.gaussianPDFReal (-d) (varNN σ) t) =
        (w₁ / w₂) * Real.exp (2 * d * t / σ ^ 2) := fun t ↦ by
    change (w₁ * ProbabilityTheory.gaussianPDFReal d ⟨σ ^ 2, sq_nonneg σ⟩ t) /
      (w₂ * ProbabilityTheory.gaussianPDFReal (-d) ⟨σ ^ 2, sq_nonneg σ⟩ t) = _
    rw [gaussianPDFReal_sq_eq' d hσ t, gaussianPDFReal_sq_eq' (-d) hσ t]
    have hc_ne : (√(2 * π) * σ)⁻¹ ≠ 0 :=
      (inv_pos.mpr (mul_pos (Real.sqrt_pos.mpr (by positivity)) hσ)).ne'
    have hexp_div :
        Real.exp (-(t - d) ^ 2 / (2 * σ ^ 2)) / Real.exp (-(t - -d) ^ 2 / (2 * σ ^ 2)) =
          Real.exp (2 * d * t / σ ^ 2) := by
      rw [← Real.exp_sub]; congr 1; field_simp [hσ.ne']; ring
    rw [← hexp_div]; field_simp [hw₂.ne', hc_ne]
  have hs_neg_half : s (-(d / 2)) < 0 := by
    have hratio : w₁ * ProbabilityTheory.gaussianPDFReal d (varNN σ) (-(d / 2)) /
        (w₂ * ProbabilityTheory.gaussianPDFReal (-d) (varNN σ) (-(d / 2))) < 1 / 3 := by
      rw [hr_eq (-(d / 2)), show 2 * d * (-(d / 2)) / σ ^ 2 = -(d ^ 2 / σ ^ 2) by ring,
        Real.exp_neg, ← div_eq_mul_inv, div_lt_div_iff₀ (Real.exp_pos _) (by norm_num)]
      linarith [lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)) hsep]
    have h1_lt := (div_lt_iff₀ (mul_pos hw₂ (ProbabilityTheory.gaussianPDFReal_pos (-d) _ (-(d / 2))
      (var_ne_zero_mm hσ)))).mp hratio
    have hν_pos := bimodalGaussian1D_pos d hw₁.le hw₂.le hw hσ (-(d / 2))
    have hα₁_lt : w₁ * ProbabilityTheory.gaussianPDFReal d (varNN σ) (-(d / 2)) /
        ν₁ (-(d / 2)) < 1 / 4 := by
      rw [div_lt_iff₀ hν_pos]
      change w₁ * ProbabilityTheory.gaussianPDFReal d (varNN σ) (-(d / 2)) <
        1 / 4 * ν₁ (-(d / 2))
      rw [hν_decomp (-(d / 2))]; dsimp [varNN] at h1_lt ⊢; linarith
    rw [hs_form (-(d / 2))]
    exact div_neg_of_neg_of_pos (by nlinarith [hα_sum (-(d / 2))]) (sq_pos_of_pos hσ)
  have hs_pos_half : 0 < s (d / 2) := by
    have hratio : (3 : ℝ) < w₁ * ProbabilityTheory.gaussianPDFReal d (varNN σ) (d / 2) /
        (w₂ * ProbabilityTheory.gaussianPDFReal (-d) (varNN σ) (d / 2)) := by
      rw [hr_eq (d / 2), show 2 * d * (d / 2) / σ ^ 2 = d ^ 2 / σ ^ 2 by ring]
      calc (3 : ℝ) = (w₁ / w₂) * (3 * (w₂ / w₁)) := by field_simp [hw₁.ne', hw₂.ne']
        _ < (w₁ / w₂) * Real.exp (d ^ 2 / σ ^ 2) := mul_lt_mul_of_pos_left
            (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)) hsep)
            (div_pos hw₁ hw₂)
    have h3_lt := (lt_div_iff₀ (mul_pos hw₂ (ProbabilityTheory.gaussianPDFReal_pos (-d) _ (d / 2)
      (var_ne_zero_mm hσ)))).mp hratio
    have hν_pos := bimodalGaussian1D_pos d hw₁.le hw₂.le hw hσ (d / 2)
    have hα₂_lt : w₂ * ProbabilityTheory.gaussianPDFReal (-d) (varNN σ) (d / 2) /
        ν₁ (d / 2) < 1 / 4 := by
      rw [div_lt_iff₀ hν_pos]
      change w₂ * ProbabilityTheory.gaussianPDFReal (-d) (varNN σ) (d / 2) <
        1 / 4 * ν₁ (d / 2)
      rw [hν_decomp (d / 2)]; dsimp [varNN] at h3_lt ⊢; linarith
    rw [hs_form (d / 2)]
    exact div_pos (by nlinarith [hα_sum (d / 2)]) (sq_pos_of_pos hσ)
  obtain ⟨x_L, hxL, hLx⟩ := intermediate_value_Ioo' (by linarith : -d ≤ -(d / 2))
    hs_cont.continuousOn ⟨hs_neg_half, hs_neg_d⟩
  obtain ⟨x_star, hxS, hSx⟩ := intermediate_value_Ioo (by linarith : -(d / 2) ≤ d / 2)
    hs_cont.continuousOn ⟨hs_neg_half, hs_pos_half⟩
  obtain ⟨x_R, hxR, hRx⟩ := intermediate_value_Ioo' (by linarith : d / 2 ≤ d)
    hs_cont.continuousOn ⟨hs_pos_d, hs_pos_half⟩
  exact ⟨x_L, hxL, x_star, hxS, x_R, hxR, hLx, hSx, hRx⟩

/-- **Deterministic basin trapping along the separation axis (Sec. 4)**:
a deterministic score-flow trajectory on $[0, \infty)$ cannot cross a watershed `x_star`. -/
theorem fodp_deterministic_basin_trapping (D : ℕ) [NeZero D] {w₁ w₂ d σ x_star : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw : w₁ + w₂ = 1) (hσ : 0 < σ)
    (hstar : deriv (fun t ↦ Real.log (bimodalGaussian1D w₁ w₂ d σ t)) x_star = 0)
    {x : ℝ → EuclideanSpace ℝ (Fin D)}
    (hx_cont : ∀ T : ℝ, 0 ≤ T → ContinuousOn x (Icc 0 T))
    (hx_ode : ∀ t : ℝ, 0 ≤ t →
      HasDerivWithinAt x (scoreField (bimodalGaussianMixture D w₁ w₂ d σ) (x t)) (Ici 0) t) :
    (x_star < x 0 0 → ∀ t : ℝ, 0 ≤ t → x_star < x t 0) ∧
      (x 0 0 < x_star → ∀ t : ℝ, 0 ≤ t → x t 0 < x_star) := by
  obtain ⟨D', hD'⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne D)
  subst hD'
  let s₁ : ℝ → ℝ := fun u ↦ deriv (fun r ↦ Real.log (bimodalGaussian1D w₁ w₂ d σ r)) u
  let K := (1 / σ ^ 2 + 2 * d ^ 2 / σ ^ 4).toNNReal
  have hs₁_lip : LipschitzWith K s₁ := bimodalScore1D_lipschitzWith d hw₁ hw₂ hw hσ
  have hx0_cont : ∀ T : ℝ, 0 ≤ T → ContinuousOn (fun t ↦ x t 0) (Icc 0 T) := fun T hT ↦
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (D' + 1))).continuous.comp_continuousOn (hx_cont T hT)
  have hx0_ode : ∀ t : ℝ, 0 < t → HasDerivAt (fun u ↦ x u 0) (s₁ (x t 0)) t := fun t ht ↦ by
    have hda :=
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (D' + 1))).hasFDerivAt).comp_hasDerivWithinAt
        t (hx_ode t ht.le)).hasDerivAt (Ici_mem_nhds ht)
    simpa only [Function.comp_def, ContinuousLinearMap.coe_coe, PiLp.proj_apply,
      scoreField_bimodalGaussianMixture_zero d hw₁.le hw₂.le hw hσ] using hda
  have hno_hit : ∀ T : ℝ, 0 ≤ T → x T 0 = x_star → x 0 0 = x_star := fun T hT hTx ↦ by
    rcases hT.eq_or_lt with rfl | hT_pos
    · exact hTx
    · let y : ℝ → ℝ := fun τ ↦ x (T - τ) 0
      have hy_cont : ContinuousOn y (Icc 0 T) :=
        (hx0_cont T hT).comp (continuous_const.sub continuous_id).continuousOn fun τ hτ ↦
          ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
      have hy_ode : ∀ τ ∈ Ico 0 T, HasDerivWithinAt y (-s₁ (y τ)) (Ici τ) τ := fun τ hτ ↦ by
        have hsub : HasDerivAt (fun u : ℝ ↦ T - u) (-1) τ := by
          have h1 := (hasDerivAt_const τ T).sub (hasDerivAt_id τ)
          change HasDerivAt (fun u : ℝ ↦ T - u) (0 - 1) τ at h1
          simpa using h1
        exact (((hx0_ode (T - τ) (by linarith [hτ.2])).comp τ hsub).congr_deriv (by
          dsimp [y]; ring)).hasDerivWithinAt
      have hconst_ode : ∀ τ ∈ Ico 0 T,
          HasDerivWithinAt (fun _ : ℝ ↦ x_star) (-s₁ x_star) (Ici τ) τ := fun τ _ ↦ by
        rw [show s₁ x_star = 0 from hstar, neg_zero]
        exact hasDerivWithinAt_const τ (Ici τ) x_star
      have hneg_lip : LipschitzWith K (fun u ↦ -s₁ u) :=
        LipschitzWith.of_dist_le_mul fun u v ↦ by simpa [dist_neg_neg] using hs₁_lip.dist_le_mul u v
      have hgron := dist_le_of_trajectories_ODE (v := fun _ u ↦ -s₁ u) (K := K)
        (fun _ ↦ hneg_lip) hy_cont hy_ode continuousOn_const hconst_ode
        (by simp [y, hTx] : dist (y 0) x_star ≤ 0) T ⟨hT, le_rfl⟩
      rw [zero_mul] at hgron
      simpa [y] using dist_le_zero.mp hgron
  refine ⟨fun hgt t ht ↦ ?_, fun hlt t ht ↦ ?_⟩
  · by_contra hle; push Not at hle
    obtain ⟨T, hT, hTx⟩ := intermediate_value_Icc' ht (hx0_cont t ht) ⟨hle, hgt.le⟩
    exact hgt.ne (hno_hit T hT.1 hTx).symm
  · by_contra hge; push Not at hge
    obtain ⟨T, hT, hTx⟩ := intermediate_value_Icc ht (hx0_cont t ht) ⟨hlt.le, hge⟩
    exact hlt.ne (hno_hit T hT.1 hTx)

end EmpiricalMetricsAndSVGD

/-! ### 5. Concrete Paper Parameter Benchmarks (Table 1, Appendix C, and Appendix D) -/

section PaperBenchmarks

/-- Baseline variance $\sigma^2 = 0.012$. -/
def paperSigmaSq : ℝ := 3 / 250
/-- Baseline standard deviation $\sigma = \sqrt{0.012}$. -/
def paperSigma : ℝ := √paperSigmaSq
/-- Right-mode weight $w_1 = 1 / 11$. -/
def paperWeightRight : ℝ := 1 / 11
/-- Left-mode weight $w_2 = 10 / 11$. -/
def paperWeightLeft : ℝ := 10 / 11
/-- Appendix C grid half-width $L = 1.2$. -/
def paperGridL : ℝ := 6 / 5
/-- Appendix C grid size $N = 2000$. -/
def paperGridN : ℕ := 2000

/-- Concrete $D$-dimensional bimodal Gaussian mixture target from Section 3 and Appendix D. -/
def paperTarget (D : ℕ) (d : ℝ) (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  bimodalGaussianMixture D paperWeightRight paperWeightLeft d paperSigma x

/-- Definitional unfolding of `paperTarget`. -/
theorem paperTarget_def (D : ℕ) (d : ℝ) :
    paperTarget D d = bimodalGaussianMixture D paperWeightRight paperWeightLeft d paperSigma := rfl

/-- Strict positivity `0 < paperSigma`. -/
lemma paperSigma_pos : 0 < paperSigma := Real.sqrt_pos.mpr (by norm_num [paperSigmaSq])

/-- Square identity `paperSigma ^ 2 = paperSigmaSq`. -/
lemma paperSigma_sq : paperSigma ^ 2 = paperSigmaSq := Real.sq_sqrt (by norm_num [paperSigmaSq])

/-- Normalization `paperWeightRight + paperWeightLeft = 1`. -/
lemma paperWeights_sum : paperWeightRight + paperWeightLeft = 1 := by
  norm_num [paperWeightRight, paperWeightLeft]

/-- Smoothness, positivity, and probability-density certification for `paperTarget D d`. -/
theorem isProbDensity_paperTarget (D : ℕ) (d : ℝ) :
    ContDiff ℝ ∞ (paperTarget D d) ∧ (∀ x, 0 < paperTarget D d x) ∧
      InformationTheory.IsProbDensity volume (paperTarget D d) :=
  ⟨contDiff_bimodalGaussianMixture D _ _ d paperSigma,
    bimodalGaussianMixture_pos D d (by norm_num [paperWeightRight])
      (by norm_num [paperWeightLeft]) paperWeights_sum paperSigma_pos,
    isProbDensity_bimodalGaussianMixture D d (by norm_num [paperWeightRight])
      (by norm_num [paperWeightLeft]) paperWeights_sum paperSigma_pos⟩

/-- At $d = 0$, the population left-mode fraction of `paperTarget D 0` equals `1 / 2`. -/
theorem populationLeftModeMass_paperTarget_zero (D : ℕ) [NeZero D] :
    populationLeftModeMass D paperWeightRight paperWeightLeft 0 paperSigma = 1 / 2 :=
  populationLeftModeMass_zero D paperWeights_sum paperSigma_pos

/-- As $d \to +\infty$, the population left-mode fraction of `paperTarget D d` converges to
`10 / 11`. -/
theorem tendsto_populationLeftModeMass_paperTarget_atTop (D : ℕ) [NeZero D] :
    Tendsto (fun d ↦ populationLeftModeMass D paperWeightRight paperWeightLeft d paperSigma)
      atTop (𝓝 (10 / 11)) :=
  tendsto_populationLeftModeMass_atTop D paperWeights_sum paperSigma_pos

/-- Sharp MSM mixing-time and Poincaré barrier bounds for `paperTarget` whenever `0.435 ≤ d`. -/
theorem paperTarget_sharp_barriers (D : ℕ) [NeZero D] {d : ℝ} (hd : 87 / 200 ≤ d) :
    2 * paperSigma ≤ d ∧
      (10 / 121) * √(2 * π) * paperSigmaSq *
          Real.exp ((d - paperSigma) ^ 2 / (2 * paperSigmaSq)) ≤
        msmMixingTime
          (mfptRightToLeft (bimodalGaussian1D paperWeightRight paperWeightLeft d paperSigma)
            (-d) d)
          (mfptLeftToRight (bimodalGaussian1D paperWeightRight paperWeightLeft d paperSigma)
            (-d) d) ∧
      ENNReal.ofReal
          ((√(2 * π) / (2 * 19 ^ 2)) * (10 / 121) * paperSigmaSq *
            Real.exp ((d - paperSigma) ^ 2 / (2 * paperSigmaSq))) ≤
        MeasureTheory.Measure.poincareConstant
          (ProbabilityTheory.lebesgueDensityMeasure (paperTarget D d)) := by
  have h2sig : 2 * paperSigma ≤ d := by
    have hsq : (2 * paperSigma) ^ 2 ≤ d ^ 2 := by
      rw [mul_pow, paperSigma_sq]; norm_num [paperSigmaSq] at hd ⊢; nlinarith
    exact (abs_le_of_sq_le_sq' hsq (by linarith)).2
  have hmsm := msmMixingTime_bimodalGaussian1D_ge_sharp
    (by norm_num [paperWeightRight] : 0 < paperWeightRight)
    (by norm_num [paperWeightLeft] : 0 < paperWeightLeft)
    paperWeights_sum paperSigma_pos h2sig
  have hpoinc := poincareConstant_bimodalGaussianMixture_ge_sharp D
    (by norm_num [paperWeightRight] : 0 < paperWeightRight)
    (by norm_num [paperWeightLeft] : 0 < paperWeightLeft)
    paperWeights_sum paperSigma_pos h2sig
  have hw_prod : paperWeightRight * paperWeightLeft = 10 / 121 := by
    norm_num [paperWeightRight, paperWeightLeft]
  rw [hw_prod, paperSigma_sq] at hmsm
  rw [mul_assoc (√(2 * π) / (2 * 19 ^ 2)) paperWeightRight paperWeightLeft, hw_prod,
    paperSigma_sq, ← paperTarget_def] at hpoinc
  exact ⟨h2sig, hmsm, by simpa only [mul_assoc] using hpoinc⟩

/-- Numerical mixing-time certificate at $2d = 1.5$ ($d = 3/4$): $T_{\mathrm{MSM}} \ge 10^4$. -/
theorem msmMixingTime_paperTarget_endpoint_gt :
    (10 : ℝ) ^ 4 ≤
      msmMixingTime
        (mfptRightToLeft (bimodalGaussian1D paperWeightRight paperWeightLeft (3 / 4) paperSigma)
          (-(3 / 4)) (3 / 4))
        (mfptLeftToRight (bimodalGaussian1D paperWeightRight paperWeightLeft (3 / 4) paperSigma)
          (-(3 / 4)) (3 / 4)) := by
  have h := (paperTarget_sharp_barriers 1 (by norm_num : (87 / 200 : ℝ) ≤ 3 / 4)).2.1
  have hsig_lt : paperSigma < 11 / 100 := by
    rw [paperSigma, Real.sqrt_lt' (by norm_num)]; norm_num [paperSigmaSq]
  have hexp_arg : 17 ≤ (3 / 4 - paperSigma) ^ 2 / (2 * paperSigmaSq) := by
    have hsq : (16 / 25 : ℝ) ^ 2 ≤ (3 / 4 - paperSigma) ^ 2 := by nlinarith
    norm_num [paperSigmaSq] at hsq ⊢; linarith
  have hexp_ge : (2.71 : ℝ) ^ 17 ≤ Real.exp ((3 / 4 - paperSigma) ^ 2 / (2 * paperSigmaSq)) := by
    have hpow : (2.71 : ℝ) ^ 17 ≤ Real.exp 17 := by
      rw [show (17 : ℝ) = ((17 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 17
    exact hpow.trans (Real.exp_le_exp.mpr hexp_arg)
  have hsqrt_ge : (2.5 : ℝ) ≤ √(2 * π) := by
    rw [Real.le_sqrt' (by norm_num)]; nlinarith [Real.pi_gt_d2]
  have hpre : (2.4 : ℝ) / 1000 ≤ (10 / 121) * √(2 * π) * paperSigmaSq := by
    calc (2.4 : ℝ) / 1000 ≤ (10 / 121) * 2.5 * (3 / 250) := by norm_num
      _ ≤ (10 / 121) * √(2 * π) * paperSigmaSq := by rw [paperSigmaSq]; gcongr
  have hnum : (10 : ℝ) ^ 4 ≤ (2.4 / 1000) * (2.71 : ℝ) ^ 17 := by norm_num
  have hprod := mul_le_mul hpre hexp_ge (by positivity) (by positivity)
  linarith

/-- **Appendix C Péclet verification** on the $L = 1.2$, $N = 2000$ grid ($0 \le d \le 0.75$). -/
theorem paperGrid_peclet_lt_two {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 3 / 4) (j : Fin paperGridN) :
    |gridDrift (bimodalGaussian1D paperWeightRight paperWeightLeft d paperSigma)
        paperGridL paperGridN j| * gridStep paperGridL paperGridN < 2 := by
  have hx_abs := abs_le.mpr (gridPoint_mem_Icc (by norm_num [paperGridL] : 0 < paperGridL)
    (by norm_num [paperGridN] : 2 ≤ paperGridN) j)
  have hv_le := bimodalScore1D_abs_le d (by norm_num [paperWeightRight] : 0 ≤ paperWeightRight)
    (by norm_num [paperWeightLeft] : 0 ≤ paperWeightLeft) paperWeights_sum paperSigma_pos
    (gridPoint paperGridL paperGridN j)
  rw [paperSigma_sq, abs_of_nonneg hd0] at hv_le
  have hdrift_le :
      |gridDrift (bimodalGaussian1D paperWeightRight paperWeightLeft d paperSigma)
          paperGridL paperGridN j| ≤ 325 / 2 := by
    rw [gridDrift_apply]
    have h1 : (|gridPoint paperGridL paperGridN j| + d) / paperSigmaSq ≤
        (6 / 5 + 3 / 4) / (3 / 250) :=
      div_le_div_of_nonneg_right (add_le_add (by simpa [paperGridL] using hx_abs) hd1)
        (by norm_num [paperSigmaSq])
    linarith [show ((6 / 5 + 3 / 4) / (3 / 250) : ℝ) = 325 / 2 by norm_num]
  rw [show gridStep paperGridL paperGridN = 12 / 9995 by norm_num [gridStep_def, paperGridL,
    paperGridN]]
  calc |gridDrift (bimodalGaussian1D paperWeightRight paperWeightLeft d paperSigma)
          paperGridL paperGridN j| * (12 / 9995)
      ≤ (325 / 2) * (12 / 9995) := by nlinarith
    _ < 2 := by norm_num

/-- **Appendix C spectral gap and exponential relaxation** on `paperTarget` ($N = 2000$). -/
theorem paperGrid_spectral_gap_and_decay {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 3 / 4) :
    let Δ := gridStep paperGridL paperGridN
    let v := gridDrift (bimodalGaussian1D paperWeightRight paperWeightLeft d paperSigma)
      paperGridL paperGridN
    ∃ (hΔ : 0 < Δ) (hv : ∀ j : Fin paperGridN, |v j| * Δ < 2),
      discreteFPOEigenvalues hΔ hv ⟨0, by norm_num [paperGridN]⟩ = 0 ∧
      discreteFPOEigenvalues hΔ hv ⟨1, by norm_num [paperGridN]⟩ < 0 ∧
      ∀ (p₀ : Fin paperGridN → ℝ), (∑ i, p₀ i = 1) → ∀ (t : ℝ), 0 ≤ t →
        let π₀ := discreteStationaryDist paperGridN Δ v
        let r₁ := discreteFPOEigenvalues hΔ hv ⟨1, by norm_num [paperGridN]⟩
        let p := discreteEigenExpansion (discreteFPOCoeffs hΔ hv p₀)
          (discreteFPOEigenvalues hΔ hv) (discreteFPOEigenbasis hΔ hv)
        discreteWeightedInner π₀ (p t - π₀) (p t - π₀) ≤
          Real.exp (-2 * t / discreteSpectralMixingTime r₁) *
            discreteWeightedInner π₀ (p₀ - π₀) (p₀ - π₀) := by
  intro Δ v
  have hΔ : 0 < Δ := by norm_num [Δ, gridStep_def, paperGridL, paperGridN]
  have hv : ∀ j : Fin paperGridN, |v j| * Δ < 2 := paperGrid_peclet_lt_two hd0 hd1
  have hgap := discreteFPOEigenvalues_zero_and_spectral_gap (by norm_num [paperGridN]) hΔ hv
  refine ⟨hΔ, hv, hgap.1, hgap.2, fun p₀ hp₀ t ht ↦ ?_⟩
  exact discreteEigenExpansion_weighted_dist_le (by norm_num [paperGridN]) hΔ hv hp₀ ht

end PaperBenchmarks

end Papers.arxiv_2610_02081
