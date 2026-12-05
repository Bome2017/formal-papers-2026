module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huan Li, Zhouchen Lin, "Convergence Rate
   Analysis of SOAP with Arbitrary Orthogonal Projection Matrices", arXiv:2604.21616,
   https://arxiv.org/abs/2604.21616. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_21616.Convergence

import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def

/-!
# Stochastic Intended-Domain Witnesses and Lemma 1 Counterexample

Constructs a genuine multi-step stochastic matrix optimization environment on `Bool × Bool` with
uniform probability measure, strictly increasing filtration `ℱ₀ < ℱ₁ < ℱ₂`, quadratic objective
`f(X) = ‖X‖_F^2 / 2` (`L = 1`, `f^* = 0`), non-zero unbiased Rademacher matrix gradient noise
(`σ_F = 1`, `σ_op = 1`), and random adapted orthogonal projections, verifying joint satisfiability
of Theorem 1 (`gsoap_convergence_rate` and `soap_convergence_rate_of_countable`) as well as a
non-degenerate counterexample at `θ = 2` to standalone Lemma 1
when `0 ≤ θ < 1` is omitted.

## Main declarations

- `Papers.arxiv_2604_21616.gsoap_convergence_rate_nonvacuous_witness`
- `Papers.arxiv_2604_21616.soap_convergence_rate_nonvacuous_witness`
- `Papers.arxiv_2604_21616.lemma1_theta_range_counterexample`

## Source correspondence

- `SOAP.tex`:
  - Theorem 1 (`\label{main-theorem}`, lines 233–246) and Algorithm 1 / Algorithm 2.
  - Lemma 1 (`\label{momentum-bound-lemma}`, lines 384–392).

## Formalization Notes

- Standalone Lemma 1 (`\label{momentum-bound-lemma}`, `SOAP.tex:384-392`) states equation
  `\label{GM-dif-equ}` using Assumptions 1–3 without repeating the hyperparameter condition
  `0 ≤ θ < 1` from Theorem 1 (`SOAP.tex:233-245`); `lemma1_theta_range_counterexample` constructs a
  stochastic counterexample at `θ = 2` satisfying Assumptions 1–3 across every step `1 ≤ s ≤ 2`
  (see `README.md#formalization-notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2604_21616

open Filter MeasureTheory

/-! ### 1. Smooth Quadratic Matrix Objective -/

section SmoothQuadratic

open scoped Matrix.Norms.Frobenius

private lemma isFrobeniusSmooth_half_sq :
    IsFrobeniusSmooth 1 (fun X : Matrix (Fin 2) (Fin 2) ℝ ↦ frobeniusNorm X ^ 2 / 2) id := by
  rw [isFrobeniusSmooth_iff]
  simpa only [frobeniusNorm_eq_norm] using
    (TauCeti.hasLipschitzGrad_half_norm_sq (E := Matrix (Fin 2) (Fin 2) ℝ))

end SmoothQuadratic

/-! ### 2. Two-Step Coin-Flip Filtration and Stochastic Matrix Oracle -/

section StochasticModelAndWitnesses

open scoped Matrix Matrix.Norms.L2Operator

private instance instDiscreteMeasurableSpaceBoolProd :
    DiscreteMeasurableSpace (Bool × Bool) where
  forall_measurableSet S := by
    classical
    have heq : S =
        (if (true, true) ∈ S then ({true} : Set Bool) ×ˢ ({true} : Set Bool) else ∅) ∪
        (if (true, false) ∈ S then ({true} : Set Bool) ×ˢ ({false} : Set Bool) else ∅) ∪
        (if (false, true) ∈ S then ({false} : Set Bool) ×ˢ ({true} : Set Bool) else ∅) ∪
        (if (false, false) ∈ S then ({false} : Set Bool) ×ˢ ({false} : Set Bool) else ∅) := by
      ext ⟨b₁, b₂⟩; cases b₁ <;> cases b₂ <;> simp
    rw [heq]
    refine MeasurableSet.union (MeasurableSet.union (MeasurableSet.union ?_ ?_) ?_) ?_ <;>
      split_ifs <;> simp [MeasurableSet.empty]

private def coinTwoMeasure : Measure (Bool × Bool) :=
  (4 : ENNReal)⁻¹ •
    ((Measure.dirac (true, true) + Measure.dirac (true, false)) +
      (Measure.dirac (false, true) + Measure.dirac (false, false)))

private instance instIsProbabilityMeasureCoinTwo : IsProbabilityMeasure coinTwoMeasure where
  measure_univ := by
    simp only [coinTwoMeasure, smul_apply, add_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul]
    have hsum : ((1 : ENNReal) + 1) + (1 + 1) = 4 := by norm_num
    rw [hsum]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private lemma integral_coinTwoMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (g : Bool × Bool → E) :
    ∫ ω, g ω ∂coinTwoMeasure =
      (1 / 4 : ℝ) • ((g (true, true) + g (true, false)) +
        (g (false, true) + g (false, false))) := by
  rw [coinTwoMeasure, integral_smul_measure]
  have hc : ((4 : ENNReal)⁻¹).toReal = 1 / 4 := by
    rw [ENNReal.toReal_inv]; norm_num
  rw [hc]
  congr 1
  rw [integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_dirac, integral_dirac, integral_dirac, integral_dirac]

private lemma setIntegral_coinTwoMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (S : Set (Bool × Bool)) (g : Bool × Bool → E) :
    ∫ ω in S, g ω ∂coinTwoMeasure =
      (1 / 4 : ℝ) • ((S.indicator g (true, true) + S.indicator g (true, false)) +
        (S.indicator g (false, true) + S.indicator g (false, false))) := by
  rw [← integral_indicator MeasurableSet.of_discrete, integral_coinTwoMeasure]

private def coinTwoFiltration : Filtration ℕ (inferInstance : MeasurableSpace (Bool × Bool)) where
  seq
    | 0 => ⊥
    | 1 => MeasurableSpace.comap Prod.fst inferInstance
    | _ + 2 => inferInstance
  mono' := by
    intro i j hij
    match i, j with
    | 0, _ => exact bot_le
    | 1, 0 => omega
    | 1, 1 => exact le_rfl
    | 1, _ + 2 => exact measurable_fst.comap_le
    | _ + 2, 0 => omega
    | _ + 2, 1 => omega
    | _ + 2, _ + 2 => exact le_rfl
  le' := by
    intro i
    match i with
    | 0 => exact bot_le
    | 1 => exact measurable_fst.comap_le
    | _ + 2 => exact le_rfl

private lemma coinTwoFiltration_strictMono :
    coinTwoFiltration 0 < coinTwoFiltration 1 ∧ coinTwoFiltration 1 < coinTwoFiltration 2 := by
  refine ⟨lt_of_le_of_ne (coinTwoFiltration.mono (by omega)) ?_,
    lt_of_le_of_ne (coinTwoFiltration.mono (by omega)) ?_⟩
  · intro h_eq
    have hm : MeasurableSet[coinTwoFiltration 1] (Prod.fst ⁻¹' ({true} : Set Bool)) :=
      ⟨{true}, MeasurableSet.of_discrete, rfl⟩
    rw [← h_eq] at hm
    rcases MeasurableSpace.measurableSet_bot_iff.mp hm with h0 | huniv
    · have hmem : (true, true) ∈ Prod.fst ⁻¹' ({true} : Set Bool) := by simp
      rw [h0] at hmem; exact hmem
    · have hmem : (false, false) ∈ (Set.univ : Set (Bool × Bool)) := Set.mem_univ _
      rw [← huniv] at hmem; simp at hmem
  · intro h_eq
    have hm : MeasurableSet[coinTwoFiltration 2] ({(true, true)} : Set (Bool × Bool)) := by
      change MeasurableSet ({(true, true)} : Set (Bool × Bool))
      exact MeasurableSet.of_discrete
    rw [← h_eq] at hm
    rcases hm with ⟨B, _, hB⟩
    have h1 : (true, true) ∈ Prod.fst ⁻¹' B := by rw [hB]; simp
    have h2 : (true, false) ∈ Prod.fst ⁻¹' B := h1
    rw [hB] at h2
    simp at h2

private def witnessNoiseMat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![1, 0]

private def witnessNoise (s : ℕ) (ω : Bool × Bool) : Matrix (Fin 2) (Fin 2) ℝ :=
  if s = 1 then (if ω.1 then witnessNoiseMat else -witnessNoiseMat)
  else if s = 2 then (if ω.2 then witnessNoiseMat else -witnessNoiseMat)
  else 0

private def witnessStochOracle (s : ℕ) (X : Matrix (Fin 2) (Fin 2) ℝ) (ω : Bool × Bool) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  X + witnessNoise s ω

private def witnessSwapOrth : Matrix.orthogonalGroup (Fin 2) ℝ :=
  ⟨Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else 1, by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

private lemma frobeniusNorm_witnessNoiseMat_sq :
    frobeniusNorm witnessNoiseMat ^ 2 = 1 := by
  rw [frobeniusNorm_sq_eq_sum_sq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [witnessNoiseMat]

private lemma frobeniusNorm_witnessNoise_sq {s : ℕ} (hs1 : 1 ≤ s) (hs2 : s ≤ 2)
    (ω : Bool × Bool) :
    frobeniusNorm (witnessNoise s ω) ^ 2 = 1 := by
  have hs : s = 1 ∨ s = 2 := by omega
  have hneg : frobeniusNorm (-witnessNoiseMat) = frobeniusNorm witnessNoiseMat := by
    open scoped Matrix.Norms.Frobenius in
    rw [frobeniusNorm_eq_norm, norm_neg, ← frobeniusNorm_eq_norm]
  rcases hs with rfl | rfl
  · cases h : ω.1
    · simp only [witnessNoise, ↓reduceIte, h, Bool.false_eq_true]
      rw [hneg, frobeniusNorm_witnessNoiseMat_sq]
    · simp only [witnessNoise, ↓reduceIte, h]
      exact frobeniusNorm_witnessNoiseMat_sq
  · cases h : ω.2
    · simp only [witnessNoise, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, h, Bool.false_eq_true]
      rw [hneg, frobeniusNorm_witnessNoiseMat_sq]
    · simp only [witnessNoise, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, h]
      exact frobeniusNorm_witnessNoiseMat_sq

private lemma opNorm_witnessNoise_sq_eq {s : ℕ} (hs1 : 1 ≤ s) (hs2 : s ≤ 2) (ω : Bool × Bool) :
    (opNorm (witnessNoise s ω)) ^ 2 = (opNorm witnessNoiseMat) ^ 2 := by
  have hs : s = 1 ∨ s = 2 := by omega
  have hneg : opNorm (-witnessNoiseMat) = opNorm witnessNoiseMat := by
    rw [opNorm_eq_norm, norm_neg, ← opNorm_eq_norm]
  rcases hs with rfl | rfl
  · cases h : ω.1
    · simp only [witnessNoise, ↓reduceIte, h, Bool.false_eq_true]; rw [hneg]
    · simp only [witnessNoise, ↓reduceIte, h]
  · cases h : ω.2
    · simp only [witnessNoise, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, h, Bool.false_eq_true]
      rw [hneg]
    · simp only [witnessNoise, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, h]

private lemma opNorm_witnessNoiseMat_sq_le_one :
    (opNorm witnessNoiseMat) ^ 2 ≤ (1 : ℝ) ^ 2 := by
  have hle := opNorm_le_frobeniusNorm witnessNoiseMat
  have hnn : 0 ≤ opNorm witnessNoiseMat := by rw [opNorm_eq_norm]; exact norm_nonneg _
  calc (opNorm witnessNoiseMat) ^ 2
      ≤ frobeniusNorm witnessNoiseMat ^ 2 := pow_le_pow_left₀ hnn hle 2
    _ = (1 : ℝ) ^ 2 := by rw [frobeniusNorm_witnessNoiseMat_sq]; norm_num

private lemma measurable_witnessStochOracle {s : ℕ} (hs1 : 1 ≤ s) (hs2 : s ≤ 2) :
    @Measurable (Matrix (Fin 2) (Fin 2) ℝ × (Bool × Bool)) (Matrix (Fin 2) (Fin 2) ℝ)
      (@Prod.instMeasurableSpace _ _ inferInstance (coinTwoFiltration s)) inferInstance
      (Function.uncurry (witnessStochOracle s)) := by
  have hs : s = 1 ∨ s = 2 := by omega
  rcases hs with rfl | rfl
  · let m₁ : MeasurableSpace (Bool × Bool) := coinTwoFiltration 1
    let _ : MeasurableSpace (Matrix (Fin 2) (Fin 2) ℝ × (Bool × Bool)) :=
      @Prod.instMeasurableSpace _ _ inferInstance m₁
    refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
    have hfst : Measurable (fun p : Matrix (Fin 2) (Fin 2) ℝ × (Bool × Bool) ↦ p.1 i j) :=
      ((measurable_pi_apply j).comp
        (measurable_pi_apply i : Measurable fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M i)).comp
        (@measurable_fst _ _ inferInstance m₁)
    have hp2 : Measurable (fun p : Matrix (Fin 2) (Fin 2) ℝ × (Bool × Bool) ↦ p.2) :=
      @measurable_snd _ _ inferInstance m₁
    have hp1 : @Measurable (Bool × Bool) Bool m₁ inferInstance Prod.fst :=
      comap_measurable Prod.fst
    have hsnd : Measurable (fun p : Matrix (Fin 2) (Fin 2) ℝ × (Bool × Bool) ↦
        (if p.2.1 then witnessNoiseMat else -witnessNoiseMat) i j) :=
      (Measurable.of_discrete
        (f := fun b : Bool ↦ (if b then witnessNoiseMat else -witnessNoiseMat) i j)).comp
        (hp1.comp hp2)
    convert hfst.add hsnd using 1
    ext ⟨X, ω⟩
    simp [Function.uncurry, witnessStochOracle, witnessNoise]
  · change Measurable (Function.uncurry (witnessStochOracle 2))
    refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
    have hfst : Measurable (fun p : Matrix (Fin 2) (Fin 2) ℝ × (Bool × Bool) ↦ p.1 i j) :=
      ((measurable_pi_apply j).comp
        (measurable_pi_apply i : Measurable fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M i)).comp
        measurable_fst
    have hsnd : Measurable (fun p : Matrix (Fin 2) (Fin 2) ℝ × (Bool × Bool) ↦
        (if p.2.2 then witnessNoiseMat else -witnessNoiseMat) i j) :=
      (Measurable.of_discrete
        (f := fun b : Bool ↦ (if b then witnessNoiseMat else -witnessNoiseMat) i j)).comp
        (measurable_snd.comp measurable_snd)
    convert hfst.add hsnd using 1
    ext ⟨X, ω⟩
    simp [Function.uncurry, witnessStochOracle, witnessNoise]

private lemma setIntegral_witnessNoise_eq_zero {s : ℕ} (hs1 : 1 ≤ s) (hs2 : s ≤ 2)
    {S : Set (Bool × Bool)} (hS : MeasurableSet[coinTwoFiltration (s - 1)] S) :
    ∫ ω in S, witnessNoise s ω ∂coinTwoMeasure = 0 := by
  have hs : s = 1 ∨ s = 2 := by omega
  rcases hs with rfl | rfl
  · rcases MeasurableSpace.measurableSet_bot_iff.mp hS with rfl | rfl
    · simp
    · rw [setIntegral_coinTwoMeasure]
      simp [witnessNoise]
  · rcases hS with ⟨B, _, rfl⟩
    rw [setIntegral_coinTwoMeasure]
    by_cases ht : true ∈ B <;> by_cases hf : false ∈ B <;>
      simp [Set.indicator, ht, hf, witnessNoise]

private lemma condExp_witnessStochOracle_eq {s : ℕ} (hs1 : 1 ≤ s) (hs2 : s ≤ 2)
    {X : Bool × Bool → Matrix (Fin 2) (Fin 2) ℝ}
    (hX : StronglyMeasurable[coinTwoFiltration (s - 1)] X) :
    coinTwoMeasure[fun ω ↦ witnessStochOracle s (X ω) ω | coinTwoFiltration (s - 1)] =ᵐ[
        coinTwoMeasure] X := by
  refine (ae_eq_condExp_of_forall_setIntegral_eq (coinTwoFiltration.le (s - 1))
    Integrable.of_finite (fun _ _ _ ↦ Integrable.of_finite.integrableOn) ?_
    hX.aestronglyMeasurable).symm
  intro S hS _
  have hadd : ∫ ω in S, witnessStochOracle s (X ω) ω ∂coinTwoMeasure =
      (∫ ω in S, X ω ∂coinTwoMeasure) + ∫ ω in S, witnessNoise s ω ∂coinTwoMeasure :=
    integral_add Integrable.of_finite.integrableOn Integrable.of_finite.integrableOn
  rw [hadd, setIntegral_witnessNoise_eq_zero hs1 hs2 hS, add_zero]

private def witnessStochOracleTrunc :
    ℕ → Matrix (Fin 2) (Fin 2) ℝ → Bool × Bool → Matrix (Fin 2) (Fin 2) ℝ :=
  fun s X ω ↦ if 1 ≤ s ∧ s ≤ 2 then witnessStochOracle s X ω else 0

private lemma measurable_witnessStochOracleTrunc (s : ℕ) :
    @Measurable (Matrix (Fin 2) (Fin 2) ℝ × (Bool × Bool))
      (Matrix (Fin 2) (Fin 2) ℝ) (@Prod.instMeasurableSpace _ _ inferInstance
        (coinTwoFiltration s)) inferInstance
      (Function.uncurry (witnessStochOracleTrunc s)) := by
  by_cases hs : 1 ≤ s ∧ s ≤ 2
  · convert measurable_witnessStochOracle hs.1 hs.2 using 1
    ext ⟨X, ω⟩; simp [witnessStochOracleTrunc, hs]
  · have h0 : Function.uncurry (witnessStochOracleTrunc s) =
        fun _ ↦ (0 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext ⟨X, ω⟩; simp [witnessStochOracleTrunc, hs]
    rw [h0]
    exact @measurable_const (Matrix (Fin 2) (Fin 2) ℝ)
      (Matrix (Fin 2) (Fin 2) ℝ × (Bool × Bool)) inferInstance
      (@Prod.instMeasurableSpace _ _ inferInstance (coinTwoFiltration s)) 0

private lemma condExp_witnessNoise_frobeniusNorm_sq {s : ℕ} (hs1 : 1 ≤ s) (hs2 : s ≤ 2)
    (X : Bool × Bool → Matrix (Fin 2) (Fin 2) ℝ) :
    coinTwoMeasure[fun ω ↦ frobeniusNorm (witnessStochOracle s (X ω) ω - X ω) ^ 2 |
      coinTwoFiltration (s - 1)] ≤ᵐ[coinTwoMeasure] fun _ ↦ (1 : ℝ) ^ 2 := by
  have heq : (fun ω ↦ frobeniusNorm (witnessStochOracle s (X ω) ω - X ω) ^ 2) =
      fun _ ↦ (1 : ℝ) ^ 2 := by
    ext ω
    simp only [witnessStochOracle, add_sub_cancel_left, one_pow]
    exact frobeniusNorm_witnessNoise_sq hs1 hs2 ω
  rw [heq, condExp_const (coinTwoFiltration.le (s - 1))]

private lemma condExp_witnessNoise_opNorm_sq {s : ℕ} (hs1 : 1 ≤ s) (hs2 : s ≤ 2)
    (X : Bool × Bool → Matrix (Fin 2) (Fin 2) ℝ) :
    coinTwoMeasure[fun ω ↦ (opNorm (witnessStochOracle s (X ω) ω - X ω)) ^ 2 |
      coinTwoFiltration (s - 1)] ≤ᵐ[coinTwoMeasure] fun _ ↦ (1 : ℝ) ^ 2 := by
  have heq : (fun ω ↦ (opNorm (witnessStochOracle s (X ω) ω - X ω)) ^ 2) =
      fun _ ↦ (opNorm witnessNoiseMat) ^ 2 := by
    ext ω
    simp only [witnessStochOracle, add_sub_cancel_left]
    exact opNorm_witnessNoise_sq_eq hs1 hs2 ω
  rw [heq, condExp_const (coinTwoFiltration.le (s - 1))]
  exact ae_of_all _ fun _ ↦ opNorm_witnessNoiseMat_sq_le_one

/-! ### 3. Main Non-Vacuity Witnesses and Counterexample -/

/-- **Stochastic non-vacuity check for Generalized SOAP**: instantiates `gsoap_convergence_rate` on
a genuine 2-step stochastic optimization problem over `2 × 2` matrices with sample space
`Ω = Bool × Bool`, uniform probability measure, strictly increasing filtration `ℱ₀ < ℱ₁ < ℱ₂`,
quadratic objective `f(X) = ‖X‖_F^2 / 2` (`L = 1`, `f^* = 0`, `f(X₁) = 1 > f^*`), non-zero unbiased
Rademacher gradient noise (`σ_F = 1`, `σ_op = 1`), and random `ℱ₁`-adapted orthogonal projection
`P₁`, verifying that all hypotheses and both rate bounds hold jointly. -/
theorem gsoap_convergence_rate_nonvacuous_witness :
    ∃ (Ω : Type) (m₀ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (ℱ : Filtration ℕ m₀) (cfg : GSOAP) (X₁ : Matrix (Fin 2) (Fin 2) ℝ)
      (gradOracle : ℕ → Matrix (Fin 2) (Fin 2) ℝ → Ω → Matrix (Fin 2) (Fin 2) ℝ)
      (P Q : ℕ → Ω → Matrix.orthogonalGroup (Fin 2) ℝ)
      (f : Matrix (Fin 2) (Fin 2) ℝ → ℝ)
      (gradF : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ),
      ℱ 0 < ℱ 1 ∧ ℱ 1 < ℱ 2 ∧
      0 < f X₁ ∧
      (∃ ω₁ ω₂, P 1 ω₁ ≠ P 1 ω₂) ∧
      IsFrobeniusSmooth 1 f gradF ∧
      (∀ Y, (0 : ℝ) ≤ f Y) ∧
      (0 : ℝ) ≤ cfg.beta ∧ cfg.beta < 1 ∧
      cfg.eps = (1 : ℝ) ^ 2 ∧
      1 - cfg.theta = Real.sqrt (1 * (f X₁ - 0) /
        ((2 : ℝ) * max ((1 : ℝ) ^ 2) (1 * (f X₁ - 0) / ((2 : ℝ) * (1 : ℝ) ^ 2)))) ∧
      cfg.eta = Real.sqrt (cfg.eps * (f X₁ - 0) /
        (4 * 1 * (2 : ℝ) * max ((1 : ℝ) ^ 2) (1 * (f X₁ - 0) / ((2 : ℝ) * (1 : ℝ) ^ 2)))) ∧
      (∀ s < 2, StronglyMeasurable[ℱ s] (fun ω ↦ (P s ω : Matrix (Fin 2) (Fin 2) ℝ))) ∧
      (∀ s < 2, StronglyMeasurable[ℱ s] (fun ω ↦ (Q s ω : Matrix (Fin 2) (Fin 2) ℝ))) ∧
      (∀ s, 1 ≤ s → s ≤ 2 →
        @Measurable (Matrix (Fin 2) (Fin 2) ℝ × Ω) (Matrix (Fin 2) (Fin 2) ℝ)
          (@Prod.instMeasurableSpace _ _ inferInstance (ℱ s)) inferInstance
          (Function.uncurry (gradOracle s))) ∧
      (∀ s, 1 ≤ s → s ≤ 2 → Integrable (fun ω ↦ frobeniusNorm
        (gsoapG cfg X₁ gradOracle P Q s ω -
          gradF (gsoapX cfg X₁ gradOracle P Q s ω)) ^ 2) μ) ∧
      (∀ s, 1 ≤ s → s ≤ 2 →
        μ[gsoapG cfg X₁ gradOracle P Q s | ℱ (s - 1)] =ᵐ[μ]
          fun ω ↦ gradF (gsoapX cfg X₁ gradOracle P Q s ω)) ∧
      (∀ s, 1 ≤ s → s ≤ 2 →
        μ[fun ω ↦ frobeniusNorm
          (gsoapG cfg X₁ gradOracle P Q s ω -
            gradF (gsoapX cfg X₁ gradOracle P Q s ω)) ^ 2 | ℱ (s - 1)] ≤ᵐ[μ]
          fun _ ↦ (1 : ℝ) ^ 2) ∧
      (∀ s, 1 ≤ s → s ≤ 2 →
        μ[fun ω ↦ (opNorm (gsoapG cfg X₁ gradOracle P Q s ω -
          gradF (gsoapX cfg X₁ gradOracle P Q s ω))) ^ 2 | ℱ (s - 1)] ≤ᵐ[μ]
          fun _ ↦ (1 : ℝ) ^ 2) ∧
      ((1 / (2 : ℝ)) * ∑ k ∈ Finset.Icc 1 2,
        ∫ ω, Matrix.nuclearNorm (gradF (gsoapX cfg X₁ gradOracle P Q k ω)) ∂μ ≤
        10 * Real.sqrt (max ((1 : ℝ) ^ 2) (1 * (f X₁ - 0) / ((2 : ℝ) * (1 : ℝ) ^ 2)) *
          1 * (f X₁ - 0) / ((2 : ℝ) * (1 : ℝ) ^ 2)) +
          4 * Real.sqrt ((2 : ℝ) * (2 : ℝ)) *
            (max ((1 : ℝ) ^ 2) (1 * (f X₁ - 0) / ((2 : ℝ) * (1 : ℝ) ^ 2)) *
              1 * (f X₁ - 0) / (2 : ℝ)) ^ ((1 : ℝ) / 4)) := by
  let f : Matrix (Fin 2) (Fin 2) ℝ → ℝ := fun X ↦ frobeniusNorm X ^ 2 / 2
  let gradF : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ := id
  let X₁ : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hfX₁ : f X₁ = 1 := by
    dsimp only [f]
    rw [frobeniusNorm_sq_eq_sum_sq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [X₁]
  let sigmaFHatSq : ℝ := max ((1 : ℝ) ^ 2) (1 * (f X₁ - 0) / ((2 : ℝ) * (1 : ℝ) ^ 2))
  let cfg : GSOAP :=
    { eta := Real.sqrt ((1 : ℝ) ^ 2 * (f X₁ - 0) / (4 * 1 * (2 : ℝ) * sigmaFHatSq)),
      theta := 1 - Real.sqrt (1 * (f X₁ - 0) / ((2 : ℝ) * sigmaFHatSq)),
      beta := 1 / 2,
      eps := (1 : ℝ) ^ 2 }
  let P : ℕ → Bool × Bool → Matrix.orthogonalGroup (Fin 2) ℝ :=
    fun s ω ↦ if s = 1 ∧ ω.1 = true then witnessSwapOrth else 1
  let Q : ℕ → Bool × Bool → Matrix.orthogonalGroup (Fin 2) ℝ := fun _ _ ↦ 1
  have hP_sm_all : ∀ s, StronglyMeasurable[coinTwoFiltration s]
      (fun ω ↦ (P s ω : Matrix (Fin 2) (Fin 2) ℝ)) := by
    intro s
    by_cases hs : s = 1
    · subst hs
      have hset : MeasurableSet[coinTwoFiltration 1] {ω : Bool × Bool | ω.1 = true} :=
        ⟨{true}, MeasurableSet.of_discrete, rfl⟩
      have heq : (fun ω : Bool × Bool ↦ (P 1 ω : Matrix (Fin 2) (Fin 2) ℝ)) =
          fun ω ↦ if ω ∈ {ω : Bool × Bool | ω.1 = true} then
            (witnessSwapOrth : Matrix (Fin 2) (Fin 2) ℝ) else 1 := by
        ext ω i j; simp [P]; split_ifs <;> rfl
      rw [heq]
      exact StronglyMeasurable.ite hset stronglyMeasurable_const stronglyMeasurable_const
    · have heq : (fun ω : Bool × Bool ↦ (P s ω : Matrix (Fin 2) (Fin 2) ℝ)) = fun _ ↦ 1 := by
        ext ω i j; simp [P, hs]
      rw [heq]; exact stronglyMeasurable_const
  have hQ_sm_all : ∀ s, StronglyMeasurable[coinTwoFiltration s]
      (fun ω ↦ (Q s ω : Matrix (Fin 2) (Fin 2) ℝ)) := fun _ ↦ stronglyMeasurable_const
  have hX_sm : ∀ s, 1 ≤ s → s ≤ 2 →
      StronglyMeasurable[coinTwoFiltration (s - 1)]
        (gsoapX cfg X₁ witnessStochOracle P Q s) := by
    intro s hs1 hs2
    have hcongr : gsoapX cfg X₁ witnessStochOracle P Q s =
        gsoapX cfg X₁ witnessStochOracleTrunc P Q s :=
      (gsoapX_congr (K := 2) cfg X₁ (by omega) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
        (fun r hr1 hr2 ↦ by ext X ω i j; simp [witnessStochOracleTrunc, hr1, hr2])).symm
    rw [hcongr]
    exact gsoapX_stronglyMeasurable hP_sm_all hQ_sm_all measurable_witnessStochOracleTrunc hs1
  have hUnb : ∀ s, 1 ≤ s → s ≤ 2 →
      coinTwoMeasure[gsoapG cfg X₁ witnessStochOracle P Q s | coinTwoFiltration (s - 1)] =ᵐ[
        coinTwoMeasure] fun ω ↦ gradF (gsoapX cfg X₁ witnessStochOracle P Q s ω) := by
    intro s hs1 hs2
    rw [funext (gsoapG_def cfg X₁ witnessStochOracle P Q s)]
    exact condExp_witnessStochOracle_eq hs1 hs2 (hX_sm s hs1 hs2)
  have hVF : ∀ s, 1 ≤ s → s ≤ 2 →
      coinTwoMeasure[fun ω ↦ frobeniusNorm (gsoapG cfg X₁ witnessStochOracle P Q s ω -
        gradF (gsoapX cfg X₁ witnessStochOracle P Q s ω)) ^ 2 | coinTwoFiltration (s - 1)] ≤ᵐ[
        coinTwoMeasure] fun _ ↦ (1 : ℝ) ^ 2 := fun s hs1 hs2 ↦ by
    simpa only [gsoapG_def, gradF, id_eq] using
      condExp_witnessNoise_frobeniusNorm_sq hs1 hs2 (gsoapX cfg X₁ witnessStochOracle P Q s)
  have hVOp : ∀ s, 1 ≤ s → s ≤ 2 →
      coinTwoMeasure[fun ω ↦ (opNorm (gsoapG cfg X₁ witnessStochOracle P Q s ω -
        gradF (gsoapX cfg X₁ witnessStochOracle P Q s ω))) ^ 2 | coinTwoFiltration (s - 1)] ≤ᵐ[
        coinTwoMeasure] fun _ ↦ (1 : ℝ) ^ 2 := fun s hs1 hs2 ↦ by
    simpa only [gsoapG_def, gradF, id_eq] using
      condExp_witnessNoise_opNorm_sq hs1 hs2 (gsoapX cfg X₁ witnessStochOracle P Q s)
  have hP_ne : P 1 (true, true) ≠ P 1 (false, false) := by
    intro h
    have h00 := congr_fun (congr_fun (congr_arg Subtype.val h) 0) 0
    simp [P, witnessSwapOrth] at h00
  have hrate := gsoap_convergence_rate (K := 2) (ℱ := coinTwoFiltration) (μ := coinTwoMeasure)
    cfg X₁ witnessStochOracle P Q isFrobeniusSmooth_half_sq
    (fun Y ↦ div_nonneg (sq_nonneg _) zero_le_two) 1 1 1 (by omega) zero_lt_one le_rfl one_ne_zero
    (by norm_num [cfg]) (by norm_num [cfg]) rfl (sub_sub_cancel 1 _) rfl
    (fun s _ ↦ hP_sm_all s) (fun s _ ↦ hQ_sm_all s)
    (fun s hs1 hs2 ↦ measurable_witnessStochOracle hs1 hs2)
    (fun _ _ _ ↦ Integrable.of_finite) hUnb hVF hVOp
  exact ⟨Bool × Bool, inferInstance, coinTwoMeasure, inferInstance, coinTwoFiltration,
    cfg, X₁, witnessStochOracle, P, Q, f, gradF,
    coinTwoFiltration_strictMono.1, coinTwoFiltration_strictMono.2,
    by linarith, ⟨(true, true), (false, false), hP_ne⟩,
    isFrobeniusSmooth_half_sq, fun Y ↦ div_nonneg (sq_nonneg _) zero_le_two,
    by norm_num [cfg], by norm_num [cfg], rfl, sub_sub_cancel 1 _, rfl,
    fun s _ ↦ hP_sm_all s, fun s _ ↦ hQ_sm_all s,
    fun s hs1 hs2 ↦ measurable_witnessStochOracle hs1 hs2,
    fun _ _ _ ↦ Integrable.of_finite, hUnb, hVF, hVOp, hrate.2⟩

/-- **Stochastic non-vacuity check for Original SOAP**: instantiates
`soap_convergence_rate_of_countable` with canonical `Matrix.IsHermitian.eigenvectorUnitary`
(`soapEigenvectorUnitary 2`) and preconditioner update frequency `T = 1` on the same 2-step
stochastic `Bool × Bool` matrix optimization problem (`f(X) = ‖X‖_F^2 / 2`, `X₁ = I₂`,
`σ_F = σ_op = 1`, `ℱ₀ < ℱ₁ < ℱ₂`). -/
theorem soap_convergence_rate_nonvacuous_witness :
    ∃ (Ω : Type) (_ : Countable Ω) (m₀ : MeasurableSpace Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ) (ℱ : Filtration ℕ m₀) (cfg : SOAP)
      (X₁ L₀ R₀ : Matrix (Fin 2) (Fin 2) ℝ) (P₀ Q₀ : Matrix.orthogonalGroup (Fin 2) ℝ)
      (gradOracle : ℕ → Matrix (Fin 2) (Fin 2) ℝ → Ω → Matrix (Fin 2) (Fin 2) ℝ)
      (f : Matrix (Fin 2) (Fin 2) ℝ → ℝ)
      (gradF : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ),
      ℱ 0 < ℱ 1 ∧ ℱ 1 < ℱ 2 ∧
      cfg.freq = 1 ∧ 0 < f X₁ ∧ L₀.IsHermitian ∧ R₀.IsHermitian ∧
      IsFrobeniusSmooth 1 f gradF ∧
      (∀ Y, (0 : ℝ) ≤ f Y) ∧
      ((1 / (2 : ℝ)) * ∑ k ∈ Finset.Icc 1 2,
        ∫ ω, Matrix.nuclearNorm (gradF (soapX cfg X₁ L₀ R₀ P₀ Q₀ gradOracle
          (soapEigenvectorUnitary 2) (soapEigenvectorUnitary 2) k ω)) ∂μ ≤
        10 * Real.sqrt (max ((1 : ℝ) ^ 2) (1 * (f X₁ - 0) / ((2 : ℝ) * (1 : ℝ) ^ 2)) *
          1 * (f X₁ - 0) / ((2 : ℝ) * (1 : ℝ) ^ 2)) +
          4 * Real.sqrt ((2 : ℝ) * (2 : ℝ)) *
            (max ((1 : ℝ) ^ 2) (1 * (f X₁ - 0) / ((2 : ℝ) * (1 : ℝ) ^ 2)) *
              1 * (f X₁ - 0) / (2 : ℝ)) ^ ((1 : ℝ) / 4)) := by
  let f : Matrix (Fin 2) (Fin 2) ℝ → ℝ := fun X ↦ frobeniusNorm X ^ 2 / 2
  let gradF : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ := id
  let X₁ : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hfX₁ : f X₁ = 1 := by
    dsimp only [f]
    rw [frobeniusNorm_sq_eq_sum_sq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [X₁]
  let sigmaFHatSq : ℝ := max ((1 : ℝ) ^ 2) (1 * (f X₁ - 0) / ((2 : ℝ) * (1 : ℝ) ^ 2))
  let cfg : SOAP :=
    { eta := Real.sqrt ((1 : ℝ) ^ 2 * (f X₁ - 0) / (4 * 1 * (2 : ℝ) * sigmaFHatSq)),
      theta := 1 - Real.sqrt (1 * (f X₁ - 0) / ((2 : ℝ) * sigmaFHatSq)),
      beta := 1 / 2,
      eps := (1 : ℝ) ^ 2,
      freq := 1 }
  let eig2 := soapEigenvectorUnitary 2
  let P := soapP cfg X₁ 0 0 1 1 witnessStochOracle eig2 eig2
  let Q := soapQ cfg X₁ 0 0 1 1 witnessStochOracle eig2 eig2
  let P' : ℕ → Bool × Bool → Matrix.orthogonalGroup (Fin 2) ℝ :=
    fun s ↦ if s < 2 then P s else fun _ ↦ 1
  let Q' : ℕ → Bool × Bool → Matrix.orthogonalGroup (Fin 2) ℝ :=
    fun s ↦ if s < 2 then Q s else fun _ ↦ 1
  have hP'_sm : ∀ s, StronglyMeasurable[coinTwoFiltration s]
      (fun ω ↦ (P' s ω : Matrix (Fin 2) (Fin 2) ℝ)) := by
    intro s
    by_cases hs : s < 2
    · simp only [P', hs, ↓reduceIte]
      exact soapP_stronglyMeasurable_of_countable (ℱ := coinTwoFiltration) cfg X₁ 0 0 1 1
        fun r hr1 hrs ↦ measurable_witnessStochOracle hr1 (hrs.trans hs.le)
    · simp only [P', hs, ↓reduceIte]; exact stronglyMeasurable_const
  have hQ'_sm : ∀ s, StronglyMeasurable[coinTwoFiltration s]
      (fun ω ↦ (Q' s ω : Matrix (Fin 2) (Fin 2) ℝ)) := by
    intro s
    by_cases hs : s < 2
    · simp only [Q', hs, ↓reduceIte]
      exact soapQ_stronglyMeasurable_of_countable (ℱ := coinTwoFiltration) cfg X₁ 0 0 1 1
        fun r hr1 hrs ↦ measurable_witnessStochOracle hr1 (hrs.trans hs.le)
    · simp only [Q', hs, ↓reduceIte]; exact stronglyMeasurable_const
  have hX_sm : ∀ s, 1 ≤ s → s ≤ 2 →
      StronglyMeasurable[coinTwoFiltration (s - 1)]
        (soapX cfg X₁ 0 0 1 1 witnessStochOracle eig2 eig2 s) := by
    intro s hs1 hs2
    have hcongr : soapX cfg X₁ 0 0 1 1 witnessStochOracle eig2 eig2 s =
        gsoapX cfg.toGSOAP X₁ witnessStochOracleTrunc P' Q' s :=
      (funext (soapX_eq_gsoapX cfg X₁ 0 0 1 1 witnessStochOracle eig2 eig2 s)).trans
        (gsoapX_congr (K := 2) cfg.toGSOAP X₁ (by omega)
          (fun r hr ↦ by simp only [P', hr, ↓reduceIte]; rfl)
          (fun r hr ↦ by simp only [Q', hr, ↓reduceIte]; rfl)
          (fun r hr1 hr2 ↦ by ext X ω i j; simp [witnessStochOracleTrunc, hr1, hr2])).symm
    rw [hcongr]
    exact gsoapX_stronglyMeasurable hP'_sm hQ'_sm measurable_witnessStochOracleTrunc hs1
  have hUnb : ∀ s, 1 ≤ s → s ≤ 2 →
      coinTwoMeasure[soapG cfg X₁ 0 0 1 1 witnessStochOracle eig2 eig2 s |
        coinTwoFiltration (s - 1)] =ᵐ[coinTwoMeasure]
        fun ω ↦ gradF (soapX cfg X₁ 0 0 1 1 witnessStochOracle eig2 eig2 s ω) := by
    intro s hs1 hs2
    rw [funext (soapG_def cfg X₁ 0 0 1 1 witnessStochOracle eig2 eig2 s)]
    exact condExp_witnessStochOracle_eq hs1 hs2 (hX_sm s hs1 hs2)
  have hVF : ∀ s, 1 ≤ s → s ≤ 2 →
      coinTwoMeasure[fun ω ↦ frobeniusNorm
        (soapG cfg X₁ 0 0 1 1 witnessStochOracle eig2 eig2 s ω -
          gradF (soapX cfg X₁ 0 0 1 1 witnessStochOracle eig2 eig2 s ω)) ^ 2 |
        coinTwoFiltration (s - 1)] ≤ᵐ[coinTwoMeasure] fun _ ↦ (1 : ℝ) ^ 2 := fun s hs1 hs2 ↦ by
    simpa only [soapG_def, gradF, id_eq] using
      condExp_witnessNoise_frobeniusNorm_sq hs1 hs2
        (soapX cfg X₁ 0 0 1 1 witnessStochOracle eig2 eig2 s)
  have hVOp : ∀ s, 1 ≤ s → s ≤ 2 →
      coinTwoMeasure[fun ω ↦ (opNorm
        (soapG cfg X₁ 0 0 1 1 witnessStochOracle eig2 eig2 s ω -
          gradF (soapX cfg X₁ 0 0 1 1 witnessStochOracle eig2 eig2 s ω))) ^ 2 |
        coinTwoFiltration (s - 1)] ≤ᵐ[coinTwoMeasure] fun _ ↦ (1 : ℝ) ^ 2 := fun s hs1 hs2 ↦ by
    simpa only [soapG_def, gradF, id_eq] using
      condExp_witnessNoise_opNorm_sq hs1 hs2
        (soapX cfg X₁ 0 0 1 1 witnessStochOracle eig2 eig2 s)
  have hrate := soap_convergence_rate_of_countable (K := 2) (ℱ := coinTwoFiltration)
    (μ := coinTwoMeasure) cfg X₁ 0 0 1 1 witnessStochOracle isFrobeniusSmooth_half_sq
    (fun Y ↦ div_nonneg (sq_nonneg _) zero_le_two) 1 1 1 (by omega) zero_lt_one le_rfl one_ne_zero
    (by norm_num [cfg]) (by norm_num [cfg]) rfl (sub_sub_cancel 1 _) rfl
    (fun s hs1 hs2 ↦ measurable_witnessStochOracle hs1 hs2)
    (fun _ _ _ ↦ Integrable.of_finite) hUnb hVF hVOp
  exact ⟨Bool × Bool, inferInstance, inferInstance, coinTwoMeasure, inferInstance,
    coinTwoFiltration, cfg, X₁, 0, 0, 1, 1, witnessStochOracle, f, gradF,
    coinTwoFiltration_strictMono.1, coinTwoFiltration_strictMono.2,
    rfl, by linarith, Matrix.isHermitian_zero, Matrix.isHermitian_zero,
    isFrobeniusSmooth_half_sq, fun Y ↦ div_nonneg (sq_nonneg _) zero_le_two, hrate.2⟩

/-- **Non-degenerate stochastic counterexample to the unguarded conditional momentum error bound
when `0 ≤ θ < 1` is omitted**: On the 2-step stochastic probability space
`(Bool × Bool, coinTwoMeasure, coinTwoFiltration)` with quadratic objective
`f(X) = ‖X‖_F^2 / 2` (`L = 1 > 0`), `η = 1 > 0`, `β = 1/2 ∈ (0, 1)`, `ε = 1 > 0`,
`σ_F = 1 > 0`, `σ_op = 1 > 0`, and `θ = 2`, all smoothness, unbiasedness, and conditional
variance hypotheses hold across every step `1 ≤ s ≤ 2`, yet the conditional squared momentum
estimation error inequality fails at `k = 2`. -/
theorem lemma1_theta_range_counterexample :
    ∃ (Ω : Type) (m₀ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (ℱ : Filtration ℕ m₀) (cfg : GSOAP) (X₁ : Matrix (Fin 2) (Fin 2) ℝ)
      (gradOracle : ℕ → Matrix (Fin 2) (Fin 2) ℝ → Ω → Matrix (Fin 2) (Fin 2) ℝ)
      (P Q : ℕ → Ω → Matrix.orthogonalGroup (Fin 2) ℝ)
      (f : Matrix (Fin 2) (Fin 2) ℝ → ℝ)
      (gradF : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ),
      ℱ 0 < ℱ 1 ∧ ℱ 1 < ℱ 2 ∧
      IsFrobeniusSmooth 1 f gradF ∧
      (∀ Y, (0 : ℝ) ≤ f Y) ∧
      (0 : ℝ) < cfg.eta ∧ (0 : ℝ) < cfg.beta ∧ cfg.beta < 1 ∧ (0 : ℝ) < cfg.eps ∧
      (∀ s ≤ 1, StronglyMeasurable[ℱ s] (fun ω ↦ (P s ω : Matrix (Fin 2) (Fin 2) ℝ))) ∧
      (∀ s ≤ 1, StronglyMeasurable[ℱ s] (fun ω ↦ (Q s ω : Matrix (Fin 2) (Fin 2) ℝ))) ∧
      (∀ s, 1 ≤ s → s ≤ 2 →
        @Measurable (Matrix (Fin 2) (Fin 2) ℝ × Ω) (Matrix (Fin 2) (Fin 2) ℝ)
          (@Prod.instMeasurableSpace _ _ inferInstance (ℱ s)) inferInstance
          (Function.uncurry (gradOracle s))) ∧
      (∀ s, 1 ≤ s → s ≤ 2 → Integrable (fun ω ↦ frobeniusNorm
        (gsoapG cfg X₁ gradOracle P Q s ω -
           gradF (gsoapX cfg X₁ gradOracle P Q s ω)) ^ 2) μ) ∧
      (∀ s, 1 ≤ s → s ≤ 2 →
        μ[gsoapG cfg X₁ gradOracle P Q s | ℱ (s - 1)] =ᵐ[μ]
          fun ω ↦ gradF (gsoapX cfg X₁ gradOracle P Q s ω)) ∧
      (∀ s, 1 ≤ s → s ≤ 2 →
        μ[fun ω ↦ frobeniusNorm
          (gsoapG cfg X₁ gradOracle P Q s ω -
            gradF (gsoapX cfg X₁ gradOracle P Q s ω)) ^ 2 | ℱ (s - 1)] ≤ᵐ[μ]
          fun _ ↦ (1 : ℝ) ^ 2) ∧
      (∀ s, 1 ≤ s → s ≤ 2 →
        μ[fun ω ↦ (opNorm (gsoapG cfg X₁ gradOracle P Q s ω -
          gradF (gsoapX cfg X₁ gradOracle P Q s ω))) ^ 2 | ℱ (s - 1)] ≤ᵐ[μ]
          fun _ ↦ (1 : ℝ) ^ 2) ∧
      ¬ (μ[fun ω ↦ frobeniusNorm
          (gradF (gsoapX cfg X₁ gradOracle P Q 2 ω) -
            gsoapM cfg X₁ gradOracle P Q 2 ω) ^ 2 | ℱ 1] ≤ᵐ[μ]
        fun ω ↦ cfg.theta * frobeniusNorm
          (gsoapM cfg X₁ gradOracle P Q 1 ω -
            gradF (gsoapX cfg X₁ gradOracle P Q 1 ω)) ^ 2 +
          (1 : ℝ) ^ 2 * cfg.eta ^ 2 / ((1 - cfg.theta) * Real.sqrt cfg.eps) *
            frobeniusNorm (entryDiv
              (gsoapMProj cfg X₁ gradOracle P Q 1 ω)
              (entryFourthRoot (entryAddConst
                (gsoapV cfg X₁ gradOracle P Q 1 ω) cfg.eps))) ^ 2 +
          (1 - cfg.theta) ^ 2 * (1 : ℝ) ^ 2) := by
  let cfg : GSOAP := { eta := 1, theta := 2, beta := 1 / 2, eps := 1 }
  let X₁ : Matrix (Fin 2) (Fin 2) ℝ := 0
  let P : ℕ → Bool × Bool → Matrix.orthogonalGroup (Fin 2) ℝ := fun _ _ ↦ 1
  let Q : ℕ → Bool × Bool → Matrix.orthogonalGroup (Fin 2) ℝ := fun _ _ ↦ 1
  let f : Matrix (Fin 2) (Fin 2) ℝ → ℝ := fun X ↦ frobeniusNorm X ^ 2 / 2
  let gradF : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ := id
  have hX_sm : ∀ s, 1 ≤ s → s ≤ 2 →
      StronglyMeasurable[coinTwoFiltration (s - 1)]
        (gsoapX cfg X₁ witnessStochOracle P Q s) := by
    intro s hs1 hs2
    have hcongr : gsoapX cfg X₁ witnessStochOracle P Q s =
        gsoapX cfg X₁ witnessStochOracleTrunc P Q s :=
      (gsoapX_congr (K := 2) cfg X₁ (by omega) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
        (fun r hr1 hr2 ↦ by ext X ω i j; simp [witnessStochOracleTrunc, hr1, hr2])).symm
    rw [hcongr]
    exact gsoapX_stronglyMeasurable (fun _ ↦ stronglyMeasurable_const)
      (fun _ ↦ stronglyMeasurable_const) measurable_witnessStochOracleTrunc hs1
  have hUnb : ∀ s, 1 ≤ s → s ≤ 2 →
      coinTwoMeasure[gsoapG cfg X₁ witnessStochOracle P Q s | coinTwoFiltration (s - 1)] =ᵐ[
        coinTwoMeasure] fun ω ↦ gradF (gsoapX cfg X₁ witnessStochOracle P Q s ω) := by
    intro s hs1 hs2
    rw [funext (gsoapG_def cfg X₁ witnessStochOracle P Q s)]
    exact condExp_witnessStochOracle_eq hs1 hs2 (hX_sm s hs1 hs2)
  have hVF : ∀ s, 1 ≤ s → s ≤ 2 →
      coinTwoMeasure[fun ω ↦ frobeniusNorm (gsoapG cfg X₁ witnessStochOracle P Q s ω -
        gradF (gsoapX cfg X₁ witnessStochOracle P Q s ω)) ^ 2 | coinTwoFiltration (s - 1)] ≤ᵐ[
        coinTwoMeasure] fun _ ↦ (1 : ℝ) ^ 2 := fun s hs1 hs2 ↦ by
    simpa only [gsoapG_def, gradF, id_eq] using
      condExp_witnessNoise_frobeniusNorm_sq hs1 hs2 (gsoapX cfg X₁ witnessStochOracle P Q s)
  have hVOp : ∀ s, 1 ≤ s → s ≤ 2 →
      coinTwoMeasure[fun ω ↦ (opNorm (gsoapG cfg X₁ witnessStochOracle P Q s ω -
        gradF (gsoapX cfg X₁ witnessStochOracle P Q s ω))) ^ 2 | coinTwoFiltration (s - 1)] ≤ᵐ[
        coinTwoMeasure] fun _ ↦ (1 : ℝ) ^ 2 := fun s hs1 hs2 ↦ by
    simpa only [gsoapG_def, gradF, id_eq] using
      condExp_witnessNoise_opNorm_sq hs1 hs2 (gsoapX cfg X₁ witnessStochOracle P Q s)
  refine ⟨Bool × Bool, inferInstance, coinTwoMeasure, inferInstance, coinTwoFiltration,
    cfg, X₁, witnessStochOracle, P, Q, f, gradF,
    coinTwoFiltration_strictMono.1, coinTwoFiltration_strictMono.2,
    isFrobeniusSmooth_half_sq, fun Y ↦ div_nonneg (sq_nonneg _) zero_le_two,
    by norm_num [cfg], by norm_num [cfg], by norm_num [cfg], by norm_num [cfg],
    fun _ _ ↦ stronglyMeasurable_const, fun _ _ ↦ stronglyMeasurable_const,
    fun s hs1 hs2 ↦ measurable_witnessStochOracle hs1 hs2,
    fun _ _ _ ↦ Integrable.of_finite, hUnb, hVF, hVOp, ?_⟩
  intro h_le
  set c : ℝ := 1 / Real.sqrt (1 / 2 + 1)
  have hc_nn : 0 ≤ c := by positivity
  have hG1_true : ∀ b : Bool,
      gsoapG cfg X₁ witnessStochOracle P Q 1 (true, b) = witnessNoiseMat := fun b ↦ by
    rw [gsoapG_def, gsoapX_one]
    simp [X₁, witnessStochOracle, witnessNoise]
  have hM1_true : ∀ b : Bool,
      gsoapM cfg X₁ witnessStochOracle P Q 1 (true, b) = -witnessNoiseMat := fun b ↦ by
    rw [gsoapM_step cfg X₁ witnessStochOracle P Q le_rfl (true, b), Nat.sub_self, gsoapM_zero,
      hG1_true b]
    ext i j
    dsimp only [cfg]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, Matrix.neg_apply,
      smul_eq_mul]
    ring
  have hV1_true : ∀ b : Bool,
      gsoapV cfg X₁ witnessStochOracle P Q 1 (true, b) = (1 / 2 : ℝ) • witnessNoiseMat := fun b ↦ by
    rw [gsoapV_step cfg X₁ witnessStochOracle P Q le_rfl (true, b), Nat.sub_self, gsoapV_zero,
      gsoapGProj_def, hG1_true b]
    have hsq_eq : entrySq ((P 0 (true, b) : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * witnessNoiseMat *
        (Q 0 (true, b) : Matrix (Fin 2) (Fin 2) ℝ)) = witnessNoiseMat := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [P, Q, entrySq_apply, witnessNoiseMat]
    rw [hsq_eq]
    ext i j
    dsimp only [cfg]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
    ring
  have hX2_true : ∀ b : Bool,
      gsoapX cfg X₁ witnessStochOracle P Q 2 (true, b) = c • witnessNoiseMat := fun b ↦ by
    rw [gsoapX_step cfg X₁ witnessStochOracle P Q le_rfl (true, b), gsoapX_one, gsoapMProj_def,
      hM1_true b, hV1_true b]
    simp only [Nat.sub_self, P, Q, OneMemClass.coe_one, Matrix.transpose_one, Matrix.one_mul,
      Matrix.mul_one]
    ext i j
    fin_cases i <;> fin_cases j
    · dsimp only [cfg, X₁, c, witnessNoiseMat]
      simp only [Matrix.sub_apply, Matrix.zero_apply, Matrix.smul_apply, entryDiv_apply,
        entrySqrt_apply, entryAddConst_apply, Matrix.neg_apply, Matrix.diagonal_apply_eq,
        Fin.zero_eta, Matrix.cons_val_zero, smul_eq_mul, mul_one]
      ring
    · simp [cfg, X₁, c, entryDiv_apply, entrySqrt_apply, entryAddConst_apply, witnessNoiseMat]
    · simp [cfg, X₁, c, entryDiv_apply, entrySqrt_apply, entryAddConst_apply, witnessNoiseMat]
    · simp [cfg, X₁, c, entryDiv_apply, entrySqrt_apply, entryAddConst_apply, witnessNoiseMat]
  have hdiff_tt : gradF (gsoapX cfg X₁ witnessStochOracle P Q 2 (true, true)) -
      gsoapM cfg X₁ witnessStochOracle P Q 2 (true, true) =
      (3 + 2 * c) • witnessNoiseMat := by
    rw [gsoapM_step cfg X₁ witnessStochOracle P Q (by omega) (true, true),
      show (2 - 1 : ℕ) = 1 from rfl, hM1_true true, gsoapG_def, hX2_true true]
    ext i j
    dsimp only [cfg, gradF, witnessStochOracle, witnessNoise]
    simp only [id_eq, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
    ring
  have hdiff_tf : gradF (gsoapX cfg X₁ witnessStochOracle P Q 2 (true, false)) -
      gsoapM cfg X₁ witnessStochOracle P Q 2 (true, false) =
      (1 + 2 * c) • witnessNoiseMat := by
    rw [gsoapM_step cfg X₁ witnessStochOracle P Q (by omega) (true, false),
      show (2 - 1 : ℕ) = 1 from rfl, hM1_true false, gsoapG_def, hX2_true false]
    ext i j
    dsimp only [cfg, gradF, witnessStochOracle, witnessNoise]
    simp only [id_eq, show (2 : ℕ) ≠ 1 by decide, Bool.false_eq_true, ↓reduceIte, Matrix.sub_apply,
      Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
    ring
  let lhsFn : Bool × Bool → ℝ := fun ω ↦
    frobeniusNorm (gradF (gsoapX cfg X₁ witnessStochOracle P Q 2 ω) -
      gsoapM cfg X₁ witnessStochOracle P Q 2 ω) ^ 2
  let rhsFn : Bool × Bool → ℝ := fun ω ↦
    cfg.theta * frobeniusNorm (gsoapM cfg X₁ witnessStochOracle P Q 1 ω -
      gradF (gsoapX cfg X₁ witnessStochOracle P Q 1 ω)) ^ 2 +
    (1 : ℝ) ^ 2 * cfg.eta ^ 2 / ((1 - cfg.theta) * Real.sqrt cfg.eps) *
      frobeniusNorm (entryDiv (gsoapMProj cfg X₁ witnessStochOracle P Q 1 ω)
        (entryFourthRoot (entryAddConst
          (gsoapV cfg X₁ witnessStochOracle P Q 1 ω) cfg.eps))) ^ 2 +
    (1 - cfg.theta) ^ 2 * (1 : ℝ) ^ 2
  have hsmul_sq : ∀ r : ℝ, frobeniusNorm (r • witnessNoiseMat) ^ 2 = r ^ 2 := fun r ↦ by
    open scoped Matrix.Norms.Frobenius in
    have h1 : frobeniusNorm (r • witnessNoiseMat) = |r| * frobeniusNorm witnessNoiseMat := by
      rw [frobeniusNorm_eq_norm, norm_smul, Real.norm_eq_abs, ← frobeniusNorm_eq_norm]
    rw [h1, mul_pow, sq_abs, frobeniusNorm_witnessNoiseMat_sq, mul_one]
  have hlhs_tt : 9 ≤ lhsFn (true, true) := by
    dsimp only [lhsFn]
    rw [hdiff_tt, hsmul_sq]
    nlinarith
  have hlhs_tf : 1 ≤ lhsFn (true, false) := by
    dsimp only [lhsFn]
    rw [hdiff_tf, hsmul_sq]
    nlinarith
  have hrhs_true : ∀ b : Bool, rhsFn (true, b) ≤ 3 := fun b ↦ by
    dsimp only [rhsFn]
    rw [hM1_true b, gsoapX_one]
    have hm1_sq : frobeniusNorm (-witnessNoiseMat - gradF X₁) ^ 2 = 1 := by
      have hsub : -witnessNoiseMat - gradF X₁ = (-1 : ℝ) • witnessNoiseMat := by
        ext i j; simp [gradF, X₁]
      rw [hsub, hsmul_sq]; norm_num
    rw [hm1_sq]
    have hcoeff : (1 : ℝ) ^ 2 * cfg.eta ^ 2 / ((1 - cfg.theta) * Real.sqrt cfg.eps) = -1 := by
      dsimp only [cfg]; rw [Real.sqrt_one]; norm_num
    rw [hcoeff]
    have hsq_nn : 0 ≤ frobeniusNorm (entryDiv
        (gsoapMProj cfg X₁ witnessStochOracle P Q 1 (true, b))
        (entryFourthRoot (entryAddConst
          (gsoapV cfg X₁ witnessStochOracle P Q 1 (true, b)) cfg.eps))) ^ 2 := sq_nonneg _
    have htheta_val : cfg.theta = 2 := rfl
    rw [htheta_val]
    linarith
  let S₁ : Set (Bool × Bool) := Prod.fst ⁻¹' {true}
  have hS₁_meas : MeasurableSet[coinTwoFiltration 1] S₁ := ⟨{true}, MeasurableSet.of_discrete, rfl⟩
  have hlhs_int_ge : (5 / 2 : ℝ) ≤ ∫ ω in S₁, lhsFn ω ∂coinTwoMeasure := by
    rw [setIntegral_coinTwoMeasure]
    have htt : (true, true) ∈ S₁ := by simp [S₁]
    have htf : (true, false) ∈ S₁ := by simp [S₁]
    have hft : (false, true) ∉ S₁ := by simp [S₁]
    have hff : (false, false) ∉ S₁ := by simp [S₁]
    simp only [Set.indicator_of_mem htt, Set.indicator_of_mem htf, Set.indicator_of_notMem hft,
      Set.indicator_of_notMem hff, smul_eq_mul, add_zero]
    linarith
  have hrhs_int_le : ∫ ω in S₁, rhsFn ω ∂coinTwoMeasure ≤ 3 / 2 := by
    rw [setIntegral_coinTwoMeasure]
    have htt : (true, true) ∈ S₁ := by simp [S₁]
    have htf : (true, false) ∈ S₁ := by simp [S₁]
    have hft : (false, true) ∉ S₁ := by simp [S₁]
    have hff : (false, false) ∉ S₁ := by simp [S₁]
    simp only [Set.indicator_of_mem htt, Set.indicator_of_mem htf, Set.indicator_of_notMem hft,
      Set.indicator_of_notMem hff, smul_eq_mul, add_zero]
    linarith [hrhs_true true, hrhs_true false]
  have hce_eq : ∫ ω in S₁, coinTwoMeasure[lhsFn | coinTwoFiltration 1] ω ∂coinTwoMeasure =
      ∫ ω in S₁, lhsFn ω ∂coinTwoMeasure :=
    setIntegral_condExp (coinTwoFiltration.le 1) Integrable.of_finite hS₁_meas
  have hce_le : ∫ ω in S₁, coinTwoMeasure[lhsFn | coinTwoFiltration 1] ω ∂coinTwoMeasure ≤
      ∫ ω in S₁, rhsFn ω ∂coinTwoMeasure :=
    setIntegral_mono_ae_restrict integrable_condExp.integrableOn Integrable.of_finite.integrableOn
      (ae_restrict_of_ae h_le)
  linarith

end StochasticModelAndWitnesses

end Papers.arxiv_2604_21616

end
