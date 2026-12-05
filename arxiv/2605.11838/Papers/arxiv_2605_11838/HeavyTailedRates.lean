module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Yukhimchuk, Mladen Kolar, Martin
   Takáč, Sayantan Choudhury, "Gradient Clipping Beyond Vector Norms: A Spectral Approach for
   Matrix-Valued Parameters", arXiv:2605.11838 (v1), https://arxiv.org/abs/2605.11838v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2605_11838.HeavyTailedConvergence
public import Papers.arxiv_2605_11838.SGDConvergence
public import Papers.arxiv_2605_11838.SecondMoment
public import Papers.arxiv_2605_11838.SpectralClipping
public import Papers.arxiv_2605_11838.TechnicalLemmas
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def

/-!
# Heavy-Tailed Rates (Theorem 2 Part 2) and Joint Non-Vacuity Witness

This module formalizes Theorem 2 Part 2 (`eq:main_theorem_eq2`): the Case-1 counterexample to the
paper's one-sided parameter inequalities (`main_theorem_part2_counterexample`), the sharp repaired
convergence rate `O(K^((-2α+2)/(3α-2)))` under exact parameter equalities
(`main_theorem_part2_repaired`), and an explicit `2 × 2` fair-coin Rademacher witness satisfying all
hypotheses and conclusions of Theorems 1 and 2 simultaneously (`joint_nonvacuity_witness`).

## Main declarations

* `Papers.arxiv_2605_11838.main_theorem_part2_counterexample`: Case-1 counterexample refuting the
  one-sided parameter formulation `τ ≥ max {2, 8σ, σ K^{1/(3α-2)}}`, `η ≤ min {1/(4dL), 1/(τ^α L)}`
  of Theorem 2 Part 2 (`eq:main_theorem_eq2`).
* `Papers.arxiv_2605_11838.main_theorem_part2_repaired`: sharp repaired Theorem 2 Part 2 rate
  under exact equalities `τ = max {2, 8σ, σ K^{1/(3α-2)}}` and `η = min {1/(4dL), 1/(τ^α L)}`.
* `Papers.arxiv_2605_11838.joint_nonvacuity_witness`: explicit `2 × 2` problem with nonzero
  gradient (`‖∇f(X₀)‖ = 9`) and active clipping (`spectralClip 8 (G 0 true) ≠ G 0 true`).

## Source correspondence

Read against `neurips26_submission.tex` (`arXiv:2605.11838v1`):

* `\label{eq:main_theorem_eq2}` (lines 382--386, 1198--1210):
  `main_theorem_part2_counterexample`, `main_theorem_part2_repaired`.

## Formalization Notes

Theorem 2 Part 2 (`\label{eq:main_theorem_eq2}`, lines 382--386, 1198--1210): one-sided bounds
`η ≤ min {1/(4dL), 1/(τ^α L)}` and `τ ≥ max {2, 8σ, σ K^(1/(3α-2))}` allow arbitrarily large
`τ` and tiny `η`, preventing `O(K^((-2α+2)/(3α-2)))` convergence
(`main_theorem_part2_counterexample`); exact equality choices yield `main_theorem_part2_repaired`.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_11838

open Filter MeasureTheory Set
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace ENNReal Gradient Topology

/-! ### 1. Fair-Coin `2 × 2` Quadratic Construction -/

section CounterexampleModel

private def diagE00 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]

private lemma norm_diagE00 : ‖diagE00‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [frobenius_norm_sq_eq_sum_sq_entries, Fin.sum_univ_two, Fin.sum_univ_two]
  norm_num [diagE00, Matrix.diagonal]

private def quadObj (X : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := (1 / 2 : ℝ) * ‖X‖ ^ 2

private lemma hasGradientAt_quadObj (X : Matrix (Fin 2) (Fin 2) ℝ) :
    HasGradientAt quadObj X X := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine @HasFDerivAt.of_isLittleO ℝ _ (Matrix (Fin 2) (Fin 2) ℝ) _
    Matrix.frobeniusInnerProductSpace.toNormedSpace ℝ _ _ quadObj
    (InnerProductSpace.toDual ℝ (Matrix (Fin 2) (Fin 2) ℝ) X) X ?_
  rw [Asymptotics.isLittleO_iff]; intro c hc
  refine (Metric.nhds_basis_ball (x := X)).eventually_iff.mpr
    ⟨2 * c, by positivity, fun {Y} hY ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hY
  have hnsq := norm_add_sq_real X (Y - X); rw [add_sub_cancel] at hnsq
  have hdiff : quadObj Y - quadObj X -
      (InnerProductSpace.toDual ℝ (Matrix (Fin 2) (Fin 2) ℝ) X) (Y - X) =
      (1 / 2 : ℝ) * ‖Y - X‖ ^ 2 := by
    simp only [quadObj, InnerProductSpace.toDual_apply_apply]; linarith
  rw [hdiff, Real.norm_of_nonneg (by positivity),
    show (1 / 2 : ℝ) * ‖Y - X‖ ^ 2 = ((1 / 2 : ℝ) * ‖Y - X‖) * ‖Y - X‖ by ring]
  exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

private lemma quadObj_isLSmooth : IsLSmooth 1 quadObj :=
  IsLSmooth.of_hasGradientAt zero_le_one hasGradientAt_quadObj fun X Y ↦ by
    simp only [quadObj]; have hnsq := norm_add_sq_real Y (X - Y)
    rw [add_sub_cancel] at hnsq; linarith

private lemma quadObj_grad (X : Matrix (Fin 2) (Fin 2) ℝ) : ∇ quadObj X = X :=
  (hasGradientAt_quadObj X).gradient

private lemma quadObj_sInf : BddBelow (Set.range quadObj) ∧ sInf (Set.range quadObj) = 0 :=
  let hbdd : BddBelow (Set.range quadObj) :=
    ⟨0, by rintro _ ⟨Z, rfl⟩; dsimp only [quadObj]; positivity⟩
  ⟨hbdd, le_antisymm (csInf_le hbdd ⟨0, by simp [quadObj]⟩)
    (le_csInf (Set.range_nonempty _) fun _ ⟨Z, hZ⟩ ↦ hZ ▸ by dsimp only [quadObj]; positivity)⟩

private def fairCoin : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

private lemma fairCoin_isProbability : IsProbabilityMeasure fairCoin := ⟨by
  simp only [fairCoin, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  exact ENNReal.add_halves 1⟩

private lemma integrable_bool {E : Type*} [NormedAddCommGroup E]
    (F : Bool → E) (hFm : AEStronglyMeasurable F fairCoin) : Integrable F fairCoin :=
  let _ : IsProbabilityMeasure fairCoin := fairCoin_isProbability
  (integrable_const (max ‖F true‖ ‖F false‖)).mono' hFm
    (Eventually.of_forall fun b ↦ by cases b <;> simp)

private lemma integral_fairCoin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (F : Bool → E) :
    ∫ ω, F ω ∂fairCoin = (1 / 2 : ℝ) • F true + (1 / 2 : ℝ) • F false := by
  have hdir : ∀ b : Bool, Integrable F ((1 / 2 : ℝ≥0∞) • Measure.dirac b) := fun b ↦
    (integrable_dirac (by simp)).smul_measure (by norm_num)
  rw [fairCoin, integral_add_measure (hdir true) (hdir false),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  norm_num [ENNReal.toReal_div]

private def seqStep (X₀ : Matrix (Fin 2) (Fin 2) ℝ) (η τ : ℝ) :
    ℕ → Bool → Matrix (Fin 2) (Fin 2) ℝ
  | 0, _ => X₀
  | k + 1, ω =>
      let x := seqStep X₀ η τ k ω
      x - η • spectralClip τ (if k = 0 then x + (if ω then diagE00 else -diagE00) else x)

private def seqGrad (X₀ : Matrix (Fin 2) (Fin 2) ℝ) (η τ : ℝ) :
    ℕ → Bool → Matrix (Fin 2) (Fin 2) ℝ
  | 0, ω => X₀ + (if ω then diagE00 else -diagE00)
  | k + 1, ω => seqStep X₀ η τ (k + 1) ω

private lemma seq_isClippedSGD (X₀ : Matrix (Fin 2) (Fin 2) ℝ) (η τ : ℝ) :
    IsSpectralClippedSGD (seqStep X₀ η τ) (seqGrad X₀ η τ) (fun _ ↦ η) (fun _ ↦ τ) := by
  rw [isSpectralClippedSGD_def]; intro k ω; cases k <;> rfl

private lemma seq_assumptionBV (X₀ : Matrix (Fin 2) (Fin 2) ℝ) (η τ : ℝ) :
    @AssumptionBV Bool _ fairCoin 2 2 quadObj (seqStep X₀ η τ) (seqGrad X₀ η τ) 2 1 := by
  have : IsProbabilityMeasure fairCoin := fairCoin_isProbability
  refine ⟨by norm_num, le_rfl, one_pos, fun _ ↦ measurable_of_finite _,
    fun _ ↦ measurable_of_finite _,
    fun _ ↦ integrable_bool _ (aestronglyMeasurable_of_measurable_matrix (measurable_of_finite _)),
    fun _ ↦ integrable_bool _ (measurable_of_finite _).aestronglyMeasurable, ?_, ?_⟩
  · intro k; cases k with
    | zero =>
        dsimp only [seqStep]
        rw [MeasurableSpace.comap_const X₀, condExp_bot' (μ := fairCoin) (seqGrad X₀ η τ 0),
          integral_fairCoin, Measure.real_def, measure_univ, ENNReal.toReal_one, inv_one, one_smul]
        exact Eventually.of_forall fun _ ↦ by
          simp only [seqGrad, quadObj_grad, ite_true]; ext i j; simp; ring
    | succ k =>
        have hm := (measurable_of_finite (seqStep X₀ η τ (k + 1))).comap_le
        have hsm : StronglyMeasurable[MeasurableSpace.comap (seqStep X₀ η τ (k + 1)) inferInstance]
            (seqGrad X₀ η τ (k + 1)) :=
          stronglyMeasurable_of_measurable_matrix (measurable_iff_comap_le.mpr le_rfl)
        rw [condExp_of_stronglyMeasurable hm hsm
          (integrable_bool (seqGrad X₀ η τ (k + 1)) (hsm.mono hm).aestronglyMeasurable)]
        exact Eventually.of_forall fun _ ↦ by simp [seqGrad, quadObj_grad]
  · intro k; cases k with
    | zero =>
        have h1 : (fun ω ↦ ‖seqGrad X₀ η τ 0 ω - ∇ quadObj (seqStep X₀ η τ 0 ω)‖ ^ (2 : ℝ)) =
            fun _ ↦ (1 : ℝ) := by
          ext ω; simp only [seqGrad, seqStep, quadObj_grad, add_sub_cancel_left]
          cases ω <;> simp [norm_neg, norm_diagE00]
        rw [h1, condExp_const (measurable_of_finite (seqStep X₀ η τ 0)).comap_le (1 : ℝ)]
        exact Eventually.of_forall fun _ ↦ by norm_num
    | succ k =>
        rw [show (fun ω ↦ ‖seqGrad X₀ η τ (k + 1) ω -
              ∇ quadObj (seqStep X₀ η τ (k + 1) ω)‖ ^ (2 : ℝ)) = 0 from
            funext fun ω ↦ by simp [seqGrad, quadObj_grad], condExp_zero]
        exact Eventually.of_forall fun _ ↦ by norm_num

end CounterexampleModel

/-! ### 2. Theorem 2 Part 2 (`eq:main_theorem_eq2`): Counterexample, Repair, and Joint Witness -/

section Theorem2Part2AndWitness

/-- **Theorem 2 Part 2 Case-1 Counterexample (`eq:main_theorem_eq2`)**: under the paper's one-sided
inequalities `τ ≥ max {2, 8σ, σ K^(1/(3α-2))}` and `η ≤ min {1/(4dL), 1/(τ^α L)}`, taking `τ`
arbitrarily large (and `η` small) prevents `O(K^((-2α+2)/(3α-2)))` convergence. -/
theorem main_theorem_part2_counterexample :
    ∃ (X₀ : Matrix (Fin 2) (Fin 2) ℝ) (f : Matrix (Fin 2) (Fin 2) ℝ → ℝ)
      (L α σ : ℝ) (μ : Measure Bool) (_ : IsProbabilityMeasure μ),
      0 < L ∧ IsLSmooth L f ∧ BddBelow (Set.range f) ∧ 1 < α ∧ α ≤ 2 ∧ 0 < σ ∧
        ∀ C : ℝ, 0 < C →
          ∃ (K : ℕ) (hK : 1 ≤ K) (τ η : ℝ)
            (X G : ℕ → Bool → Matrix (Fin 2) (Fin 2) ℝ),
            max 2 (max (8 * σ) (σ * (K : ℝ) ^ (1 / (3 * α - 2)))) ≤ τ ∧
            0 < η ∧ η ≤ min (1 / (4 * (min 2 2 : ℝ) * L)) (1 / (τ ^ α * L)) ∧
            AssumptionBV μ f X G α σ ∧ (X 0 = fun _ ↦ X₀) ∧
            IsSpectralClippedSGD X G (fun _ ↦ η) (fun _ ↦ τ) ∧
            C * (K : ℝ) ^ ((-2 * α + 2) / (3 * α - 2)) <
              Finset.inf' (Finset.range K) ⟨0, Finset.mem_range.mpr hK⟩
                (fun k ↦ ∫ ω, phiPotential ‖∇ f (X k ω)‖ ∂μ) := by
  refine ⟨diagE00, quadObj, 1, 2, 1, fairCoin, fairCoin_isProbability, one_pos,
    quadObj_isLSmooth, quadObj_sInf.1, by norm_num, le_rfl, one_pos, fun C hC ↦ ?_⟩
  let K : ℕ := Nat.ceil ((4 * C) ^ 2) + 1
  have hK : 1 ≤ K := Nat.le_add_left 1 _
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  let τ : ℝ := max 8 (4 * (K : ℝ))
  have hτ_pos : 0 < τ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  let η : ℝ := min (1 / 8) (1 / τ ^ 2)
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  refine ⟨K, hK, τ, η, seqStep diagE00 η τ, seqGrad diagE00 η τ, ?_, hη_pos, ?_,
    seq_assumptionBV diagE00 η τ, rfl, seq_isClippedSGD diagE00 η τ, ?_⟩
  · have hK4 : 1 * (K : ℝ) ^ (1 / (3 * (2 : ℝ) - 2)) ≤ 4 * (K : ℝ) := by
      rw [one_mul]; exact ((Real.rpow_le_rpow_of_exponent_le hK_ge1 (by norm_num)).trans_eq
        (Real.rpow_one _)).trans (by linarith)
    exact max_le (le_trans (by norm_num) (le_max_left _ _))
      (max_le (by norm_num; exact le_max_left _ _) (hK4.trans (le_max_right _ _)))
  · rw [show (1 / (4 * (min 2 2 : ℝ) * 1) : ℝ) = 1 / 8 by norm_num,
      show (1 / (τ ^ (2 : ℝ) * 1) : ℝ) = 1 / τ ^ 2 by norm_num]
  · have hceil : (4 * C) ^ 2 < (K : ℝ) := by
      have := Nat.le_ceil ((4 * C) ^ 2)
      have h1 : ((Nat.ceil ((4 * C) ^ 2) : ℕ) : ℝ) + 1 = (K : ℝ) := by simp [K]
      linarith
    have h_sqrt : 4 * C < Real.sqrt K :=
      (Real.sqrt_sq (by positivity)).symm.trans_lt (Real.sqrt_lt_sqrt (sq_nonneg _) hceil)
    have hC_lt : C * (K : ℝ) ^ ((-2 * (2 : ℝ) + 2) / (3 * 2 - 2)) < 1 / 4 := by
      rw [show (-2 * (2 : ℝ) + 2) / (3 * 2 - 2) = -(1 / 2 : ℝ) by norm_num,
        Real.rpow_neg hK_pos.le, ← Real.sqrt_eq_rpow, mul_inv_lt_iff₀ (Real.sqrt_pos.mpr hK_pos)]
      linarith
    have : IsProbabilityMeasure fairCoin := fairCoin_isProbability
    refine hC_lt.trans_le (Finset.le_inf' _ _ fun k hk ↦ ?_)
    have hk_lt : k < K := Finset.mem_range.mp hk
    have h_all : ∀ ω : Bool, 1 / 4 ≤ phiPotential ‖∇ quadObj (seqStep diagE00 η τ k ω)‖ := by
      intro ω
      have hdist := norm_sub_init_le_of_clippedSGD (seq_isClippedSGD diagE00 η τ) rfl
        (fun _ ↦ hη_pos.le) (fun _ ↦ hτ_pos.le) k ω
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hdist
      have hsqrt2 : Real.sqrt (min 2 2 : ℝ) ≤ 2 :=
        (Real.sqrt_le_sqrt (by norm_num)).trans_eq (Real.sqrt_sq zero_le_two)
      have h_dist_half : ‖seqStep diagE00 η τ k ω - diagE00‖ ≤ 1 / 2 := by
        calc _ ≤ (k : ℝ) * (η * τ) * Real.sqrt (min 2 2 : ℝ) := hdist
          _ ≤ (K : ℝ) * ((1 / τ ^ 2) * τ) * 2 := mul_le_mul (mul_le_mul
              (by exact_mod_cast hk_lt.le) (mul_le_mul_of_nonneg_right (min_le_right _ _)
                hτ_pos.le) (by positivity) hK_pos.le) hsqrt2 (Real.sqrt_nonneg _) (by positivity)
          _ = 2 * (K : ℝ) / τ := by field_simp [hτ_pos.ne']
          _ ≤ 2 * (K : ℝ) / (4 * (K : ℝ)) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) (le_max_right _ _)
          _ = 1 / 2 := by field_simp [hK_pos.ne']; norm_num
      have htri : ‖diagE00‖ ≤ ‖seqStep diagE00 η τ k ω‖ + ‖seqStep diagE00 η τ k ω - diagE00‖ := by
        simpa [sub_sub_cancel] using norm_sub_le (seqStep diagE00 η τ k ω)
          (seqStep diagE00 η τ k ω - diagE00)
      have h_norm_ge : 1 / 2 ≤ ‖∇ quadObj (seqStep diagE00 η τ k ω)‖ := by
        rw [quadObj_grad]; linarith [norm_diagE00]
      rw [phiPotential_def]; exact le_min (by linarith) (by nlinarith)
    rw [integral_fairCoin]; simp only [smul_eq_mul]; linarith [h_all true, h_all false]

/-- **Repaired Theorem 2 Part 2 (`eq:main_theorem_eq2`)**: with exact choices
`τ = max {2, 8σ, σ K^(1 / (3α - 2))}` and `η = min {1 / (4dL), 1 / (τ^α L)}`, the explicit
rate `O(K^((-2α + 2) / (3α - 2)))` holds for all `K ≥ 1`. -/
theorem main_theorem_part2_repaired {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m n : ℕ} (hm_pos : 0 < m) (hn_pos : 0 < n) {L : ℝ}
    (hL : 0 < L) {f : Matrix (Fin m) (Fin n) ℝ → ℝ} (hf : IsLSmooth L f)
    (hbdd : BddBelow (Set.range f)) {X G : ℕ → Ω → Matrix (Fin m) (Fin n) ℝ} {α σ : ℝ}
    (hbv : AssumptionBV μ f X G α σ) {X₀ : Matrix (Fin m) (Fin n) ℝ}
    (hX₀ : X 0 = fun _ ↦ X₀) {K : ℕ} (hK : 1 ≤ K) {η τ : ℝ}
    (hτ : τ = max (max 2 (8 * σ)) (σ * (K : ℝ) ^ (1 / (3 * α - 2))))
    (hη : η = min (1 / (4 * (min m n : ℝ) * L)) (1 / (τ ^ α * L)))
    (hsgd : IsSpectralClippedSGD X G (fun _ ↦ η) (fun _ ↦ τ)) :
    Finset.inf' (Finset.range K) ⟨0, Finset.mem_range.mpr hK⟩
        (fun k ↦ ∫ ω, phiPotential ‖∇ f (X k ω)‖ ∂μ) ≤
      (16 * (min m n : ℝ) * L * (f X₀ - sInf (Set.range f)) +
        4 * L * (f X₀ - sInf (Set.range f)) * (max 2 (8 * σ)) ^ α +
        32 * σ ^ 2 + 8 * (min m n : ℝ) * σ ^ (2 - α)) *
        (K : ℝ) ^ ((-2 * α + 2) / (3 * α - 2)) := by
  have hd_ge1 : (1 : ℝ) ≤ (min m n : ℝ) := by
    have : 1 ≤ min m n := Nat.le_min.mpr ⟨hm_pos, hn_pos⟩; exact_mod_cast this
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hα_pos : 0 < α := lt_trans zero_lt_one hbv.alpha_gt_one
  have h3α2 : 0 < 3 * α - 2 := by linarith [hbv.alpha_gt_one]
  have hτ_ge_max : max 2 (8 * σ) ≤ τ := hτ ▸ le_max_left _ _
  have hτ_pos : 0 < τ := lt_of_lt_of_le zero_lt_two ((le_max_left _ _).trans hτ_ge_max)
  have hτ_ge_K : σ * (K : ℝ) ^ (1 / (3 * α - 2)) ≤ τ := hτ ▸ le_max_right _ _
  have hη_pos : 0 < η := hη.symm ▸ lt_min (by positivity)
    (one_div_pos.mpr (mul_pos (Real.rpow_pos_of_pos hτ_pos α) hL))
  have hη_le_d : η ≤ 1 / (4 * (min m n : ℝ) * L) := hη ▸ min_le_left _ _
  have hη_le_τ : η ≤ 1 / (τ ^ α * L) := hη ▸ min_le_right _ _
  have hmain := main_theorem_part1 hm_pos hn_pos hL hf hbdd hbv hX₀ hsgd hη_pos hη_le_d
    hτ_ge_max hK
  let r : ℝ := (-2 * α + 2) / (3 * α - 2); let M₀ : ℝ := max 2 (8 * σ)
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le zero_lt_two (le_max_left _ _)
  have hτ_le : τ ≤ M₀ * (K : ℝ) ^ (1 / (3 * α - 2)) := hτ.symm ▸ max_le
    (le_mul_of_one_le_right hM₀_pos.le (Real.one_le_rpow hK_ge1 (by positivity)))
    (mul_le_mul_of_nonneg_right ((by linarith [hbv.sigma_pos] : σ ≤ 8 * σ).trans
      (le_max_right _ _)) (by positivity))
  have hinv_η : η⁻¹ ≤ 4 * (min m n : ℝ) * L + τ ^ α * L := by
    rw [hη]; rcases le_total (1 / (4 * (min m n : ℝ) * L)) (1 / (τ ^ α * L)) with hle | hle
    · rw [min_eq_left hle, one_div, inv_inv]
      linarith [mul_nonneg (Real.rpow_nonneg hτ_pos.le α) hL.le]
    · rw [min_eq_right hle, one_div, inv_inv]
      linarith [show 0 ≤ 4 * (min m n : ℝ) * L by positivity]
  let Δf : ℝ := f X₀ - sInf (Set.range f)
  have hΔf_nn : 0 ≤ Δf := sub_nonneg.mpr (csInf_le hbdd (Set.mem_range_self X₀))
  have hK_inv_le : (K : ℝ)⁻¹ ≤ (K : ℝ) ^ r :=
    (Real.rpow_neg_one (K : ℝ)).symm ▸ Real.rpow_le_rpow_of_exponent_le hK_ge1
      (by rw [show r = _ from rfl, le_div_iff₀ h3α2]; linarith)
  have hτα_div : τ ^ α / (K : ℝ) ≤ M₀ ^ α * (K : ℝ) ^ r := by
    have hpow := Real.rpow_le_rpow hτ_pos.le hτ_le hα_pos.le
    rw [Real.mul_rpow hM₀_pos.le (Real.rpow_nonneg hK_pos.le _), ← Real.rpow_mul hK_pos.le,
      one_div_mul_eq_div] at hpow
    have h3 : (K : ℝ) ^ (α / (3 * α - 2)) / (K : ℝ) = (K : ℝ) ^ r := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one (K : ℝ), ← Real.rpow_add hK_pos]
      congr 1; dsimp only [r]; rw [← sub_eq_add_neg, div_sub_one h3α2.ne']; congr 1; ring
    exact (div_le_div_of_nonneg_right hpow hK_pos.le).trans_eq (by rw [← h3]; ring)
  have hterm1 : 4 * Δf / (η * (K : ℝ)) ≤
      (16 * (min m n : ℝ) * L * Δf + 4 * L * Δf * M₀ ^ α) * (K : ℝ) ^ r := by
    have hm := ((show 4 * Δf / (η * (K : ℝ)) = 4 * Δf * η⁻¹ * (K : ℝ)⁻¹ by ring).trans_le
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv_η (by positivity))
        (inv_nonneg.mpr hK_pos.le))).trans_eq (by ring :
      4 * Δf * (4 * (min m n : ℝ) * L + τ ^ α * L) * (K : ℝ)⁻¹ =
        16 * (min m n : ℝ) * L * Δf * (K : ℝ)⁻¹ + 4 * L * Δf * (τ ^ α / (K : ℝ)))
    linarith [mul_le_mul_of_nonneg_left hK_inv_le (by positivity : 0 ≤ 16 * (min m n : ℝ) * L * Δf),
      mul_le_mul_of_nonneg_left hτα_div (by positivity : 0 ≤ 4 * L * Δf)]
  have hτ_neg_le : τ ^ (-2 * (α - 1)) ≤ σ ^ (-2 * (α - 1)) * (K : ℝ) ^ r := by
    have h1 := Real.rpow_le_rpow_of_nonpos (z := -2 * (α - 1))
      (mul_pos hbv.sigma_pos (Real.rpow_pos_of_pos hK_pos (1 / (3 * α - 2))))
      hτ_ge_K (by linarith [hbv.alpha_gt_one])
    rw [Real.mul_rpow hbv.sigma_pos.le (Real.rpow_nonneg hK_pos.le _),
      ← Real.rpow_mul hK_pos.le] at h1
    exact h1.trans_eq (by congr 2; dsimp only [r]; ring)
  have hterm2 : 32 * τ ^ (-2 * (α - 1)) * σ ^ (2 * α) ≤ 32 * σ ^ 2 * (K : ℝ) ^ r := by
    have hσ_eq : σ ^ (-2 * (α - 1)) * σ ^ (2 * α) = σ ^ 2 := by
      rw [← Real.rpow_add hbv.sigma_pos, show -2 * (α - 1) + 2 * α = (2 : ℝ) by ring, Real.rpow_two]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hτ_neg_le (by norm_num))
      (Real.rpow_nonneg hbv.sigma_pos.le _)).trans_eq (by rw [← hσ_eq]; ring)
  have hterm3 : 8 * η * (min m n : ℝ) * L * τ ^ (2 - α) * σ ^ α ≤
      8 * (min m n : ℝ) * σ ^ (2 - α) * (K : ℝ) ^ r := by
    have h1 : 8 * η * (min m n : ℝ) * L * τ ^ (2 - α) * σ ^ α ≤
        8 * (min m n : ℝ) * τ ^ (-2 * (α - 1)) * σ ^ α := by
      have hc_nn : 0 ≤ 8 * (min m n : ℝ) * L * τ ^ (2 - α) * σ ^ α :=
        mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hτ_pos.le _))
          (Real.rpow_nonneg hbv.sigma_pos.le _)
      refine (show 8 * η * (min m n : ℝ) * L * τ ^ (2 - α) * σ ^ α =
          η * (8 * (min m n : ℝ) * L * τ ^ (2 - α) * σ ^ α) by ring).trans_le
        ((mul_le_mul_of_nonneg_right hη_le_τ hc_nn).trans_eq ?_)
      rw [show (1 / (τ ^ α * L)) * (8 * (min m n : ℝ) * L * τ ^ (2 - α) * σ ^ α) =
            8 * (min m n : ℝ) * (L / L) * (τ ^ (2 - α) / τ ^ α) * σ ^ α by ring,
        div_self hL.ne', mul_one, ← Real.rpow_sub hτ_pos,
        show (2 - α - α : ℝ) = -2 * (α - 1) by ring]
    have hσ_eq : σ ^ (-2 * (α - 1)) * σ ^ α = σ ^ (2 - α) := by
      rw [← Real.rpow_add hbv.sigma_pos]; congr 1; ring
    exact h1.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hτ_neg_le
      (by positivity)) (Real.rpow_nonneg hbv.sigma_pos.le _)).trans_eq (by rw [← hσ_eq]; ring))
  exact hmain.trans (by dsimp only [Δf, M₀, r] at hterm1 hterm2 hterm3 ⊢; linarith)

/-- **Joint Non-Vacuity Witness**: concrete `2 × 2` quadratic problem on `Bool` with fair-coin
Rademacher noise (`σ = 1`, `α = 2`), nonzero objective gradient (`‖∇f(X₀)‖ = 9`), and active
spectral clipping (`spectralClip 8 (G 0 true) ≠ G 0 true`) simultaneously satisfying all
hypotheses and conclusions of Theorem 1 (`sgd_clipping_convergence`) and Theorem 2 Part 1
(`main_theorem_part1`). -/
theorem joint_nonvacuity_witness :
    ∃ (μ : Measure Bool) (_ : IsProbabilityMeasure μ)
      (f : Matrix (Fin 2) (Fin 2) ℝ → ℝ)
      (X G : ℕ → Bool → Matrix (Fin 2) (Fin 2) ℝ)
      (X₀ : Matrix (Fin 2) (Fin 2) ℝ) (L α σ η τ : ℝ) (K : ℕ) (hK : 1 ≤ K),
      0 < L ∧ IsLSmooth L f ∧ BddBelow (Set.range f) ∧
      AssumptionBV μ f X G α σ ∧ (X 0 = fun _ ↦ X₀) ∧
      IsSpectralClippedSGD X G (fun _ ↦ η) (fun _ ↦ τ) ∧
      0 < η ∧ η ≤ 1 / (4 * (min 2 2 : ℝ) * L) ∧
      η = 1 / (4 * L * Real.sqrt K) ∧ max 2 (8 * σ) ≤ τ ∧
      0 < ‖∇ f X₀‖ ∧ spectralClip τ (G 0 true) ≠ G 0 true ∧
      Finset.inf' (Finset.range K) ⟨0, Finset.mem_range.mpr hK⟩
          (fun k ↦ ∫ ω, ‖∇ f (X k ω)‖ ^ 2 ∂μ) ≤
        16 * L * (f X₀ - sInf (Set.range f)) / Real.sqrt K +
          CAlphaD α 2 2 * τ ^ (2 - α) * σ ^ α / (8 * Real.sqrt K) +
          (2 / (K : ℝ)) * ∑ k ∈ Finset.range K, clipBias μ f X G τ k ∧
      Finset.inf' (Finset.range K) ⟨0, Finset.mem_range.mpr hK⟩
          (fun k ↦ ∫ ω, phiPotential ‖∇ f (X k ω)‖ ∂μ) ≤
        4 * (f X₀ - sInf (Set.range f)) / (η * (K : ℝ)) +
          32 * τ ^ (-2 * (α - 1)) * σ ^ (2 * α) +
          8 * η * (min 2 2 : ℝ) * L * τ ^ (2 - α) * σ ^ α := by
  let X₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![9, 0]
  let η : ℝ := 1 / 8; let τ : ℝ := 8; let K : ℕ := 4
  have hK : 1 ≤ K := by norm_num
  have : IsProbabilityMeasure fairCoin := fairCoin_isProbability
  have hbv := seq_assumptionBV X₀ η τ; have hsgd := seq_isClippedSGD X₀ η τ
  have hη_pos : (0 : ℝ) < η := by norm_num
  have hη_le : η ≤ 1 / (4 * (min 2 2 : ℝ) * 1) := by norm_num
  have hη_eq : η = 1 / (4 * 1 * Real.sqrt K) := by
    have h4 : Real.sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    simp [η, K, h4]; norm_num
  have hτ : max 2 (8 * (1 : ℝ)) ≤ τ := by norm_num [τ]
  have hgrad_pos : 0 < ‖∇ quadObj X₀‖ := by
    rw [quadObj_grad, norm_pos_iff]
    intro h0; have h9 := congrFun (congrFun h0 0) 0; norm_num [X₀, Matrix.diagonal] at h9
  have hclip_ne : spectralClip τ (seqGrad X₀ η τ 0 true) ≠ seqGrad X₀ η τ 0 true := by
    intro heq
    have hsn : Matrix.spectralNorm (seqGrad X₀ η τ 0 true) ≤ 8 :=
      heq ▸ spectralNorm_spectralClip_le (by norm_num) _
    let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    have he₀_norm : ‖e₀‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
      (by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num [e₀])
    have h0 : ((seqGrad X₀ η τ 0 true).toEuclideanLin e₀) 0 = 10 := by
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, seqGrad, X₀, diagE00, e₀, Matrix.diagonal, ite_true, WithLp.ofLp_toLp]
      norm_num
    have hact_norm : 10 ≤ ‖(seqGrad X₀ η τ 0 true).toEuclideanLin e₀‖ :=
      (by rw [h0]; norm_num : (10 : ℝ) = ‖((seqGrad X₀ η τ 0 true).toEuclideanLin e₀) 0‖).trans_le
        (PiLp.norm_apply_le _ 0)
    have hle := Matrix.norm_toEuclideanLin_le_spectralNorm (seqGrad X₀ η τ 0 true) e₀
    rw [he₀_norm, mul_one] at hle; linarith
  exact ⟨fairCoin, fairCoin_isProbability, quadObj, seqStep X₀ η τ, seqGrad X₀ η τ,
    X₀, 1, 2, 1, η, τ, K, hK, one_pos, quadObj_isLSmooth, quadObj_sInf.1, hbv, rfl, hsgd,
    hη_pos, hη_le, hη_eq, hτ, hgrad_pos, hclip_ne,
    sgd_clipping_convergence (μ := fairCoin) one_pos quadObj_isLSmooth quadObj_sInf.1 hbv rfl hK
      hη_eq (by norm_num : (0 : ℝ) ≤ τ) hsgd,
    main_theorem_part1 (μ := fairCoin) (by omega) (by omega) one_pos quadObj_isLSmooth
      quadObj_sInf.1 hbv rfl hsgd hη_pos hη_le hτ hK⟩

end Theorem2Part2AndWitness

end Papers.arxiv_2605_11838

end
