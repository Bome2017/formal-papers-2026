module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Sharma, "Switching Hamiltonian Monte
   Carlo for sampling from mixture distributions", arXiv:2606.13234 (v1),
   https://arxiv.org/abs/2606.13234v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovProcess.MatrixUniformization
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Papers.arxiv_2606_13234.Defs
public import Papers.arxiv_2606_13234.Integrators
public import Papers.arxiv_2606_13234.MinorizationMaps
public import Papers.arxiv_2606_13234.SplittingSchemes

import PaperLib.Probability.MarkovProcess.PoissonSemigroup
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Papers.arxiv_2606_13234.OrderStats
import Papers.arxiv_2606_13234.SwitchingIntegrators
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Switching-Rate Bounds and Two-Jump `[SEBES]` Trajectory Lower Bounds

This module establishes the matrix-exponential switching bounds and the discrete-time two-jump
trajectory decomposition used in the uniform minorization proof of Lemma 4.2
(`lemma_uniform_minor_sebes`) of A. Sharma, *Switching Hamiltonian Monte Carlo for sampling from
mixture distributions* (`arXiv:2606.13234v1`), under standard Lean axioms:

1. **Matrix-exponential survival and single-jump lower bounds**: `exp_smul_diag_ge`,
   `exp_smul_offDiag_ge`, `departureRate_le_max_mul_qBound`, and `exists_offDiag_min_pos`.
2. **Single-step `[SEBES]` lower bounds**: `sebesHalf0`, `sebesHalf1`, `sebesStep00`,
   `sebesStep10`, `sebesStep01`, `switchStepFactor`, and `lintegral_sebesKernel_step_ge`.
3. **Two-jump `[SEBES]` trajectory decomposition**: `potSeq`, `noJumpIter`, `oneJumpIter`,
   `prevRegime`, `lastRegime`, `switchTrajWeight`, `sebesKernel_pow_one_jump_bound`,
   `twoJumpDensity`, `measurable_twoJumpDensity`, and `sebesKernel_pow_two_jump_bound`.

## Source correspondence

`main.tex` (`arXiv:2606.13234v1`):
* Section 5 (lines 676–979): Poisson two-jump decomposition and switching-rate bounds in the
  proof of Lemma `lemma_uniform_minor_sebes`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2606_13234

/-- Standard Gaussian probability measure on `EuclideanSpace ℝ (Fin d)`. -/
abbrev phaseGauss₁ (d : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  stdGaussian (EuclideanSpace ℝ (Fin d))

/-- Product standard Gaussian probability measure on `PhaseSpace d`. -/
abbrev phaseGauss₂ (d : ℕ) : Measure (PhaseSpace d) :=
  (phaseGauss₁ d).prod (phaseGauss₁ d)

/-! ### 1. Matrix-Exponential Survival, Single-Jump, and Uniform Rate Bounds -/

section SwitchingBounds

/-- Diagonal survival lower bound `exp (-qStar * t) ≤ exp (t • Q₀) i i` for a Markov
generator `Q₀` with departure rates bounded by `qStar > 0`. -/
lemma exp_smul_diag_ge {m : ℕ} {Q₀ : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q₀.IsMarkovGenerator) {qStar t : ℝ} (hqStar : 0 < qStar)
    (hbound : ∀ j, Matrix.departureRate Q₀ j ≤ qStar) (ht : 0 ≤ t) (i : Fin m) :
    Real.exp (-qStar * t) ≤ NormedSpace.exp (t • Q₀) i i := by
  have h0 := le_hasSum (Matrix.hasSum_exp_smul_uniformizedChain_apply Q₀ hqStar.ne' t i i) 0
    fun n _ ↦ mul_nonneg (mul_nonneg (Real.exp_pos _).le (div_nonneg
      (pow_nonneg (mul_nonneg hqStar.le ht) n) (Nat.cast_nonneg _)))
      ((Matrix.isStochasticMatrix_uniformizedChain_pow hQ hqStar hbound n).nonneg i i)
  simpa only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one, Matrix.one_apply_eq,
    neg_mul] using h0

/-- Off-diagonal single-jump lower bound `exp (-qStar * t) * t * Q₀ i k ≤ exp (t • Q₀) i k`
for `i ≠ k`. -/
lemma exp_smul_offDiag_ge {m : ℕ} {Q₀ : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q₀.IsMarkovGenerator) {qStar t : ℝ} (hqStar : 0 < qStar)
    (hbound : ∀ j, Matrix.departureRate Q₀ j ≤ qStar) (ht : 0 ≤ t) {i k : Fin m}
    (hik : i ≠ k) :
    Real.exp (-qStar * t) * t * Q₀ i k ≤ NormedSpace.exp (t • Q₀) i k := by
  have h1 := le_hasSum (Matrix.hasSum_exp_smul_uniformizedChain_apply Q₀ hqStar.ne' t i k) 1
    fun n _ ↦ mul_nonneg (mul_nonneg (Real.exp_pos _).le (div_nonneg
      (pow_nonneg (mul_nonneg hqStar.le ht) n) (Nat.cast_nonneg _)))
      ((Matrix.isStochasticMatrix_uniformizedChain_pow hQ hqStar hbound n).nonneg i k)
  rw [pow_one, Nat.factorial_one, Nat.cast_one, div_one, pow_one,
    Matrix.uniformizedChain_of_ne Q₀ qStar hik] at h1
  refine le_trans (le_of_eq ?_) h1
  rw [show -qStar * t = -(qStar * t) by ring]; field_simp [hqStar.ne']

/-- Uniform upper bound `departureRate (Q x) i ≤ max 1 (m * qBound)` under `IsAssumption1`. -/
lemma departureRate_le_max_mul_qBound {d m : ℕ}
    {U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ} {L Lq qBound : ℝ}
    (h1 : IsAssumption1 U Q L Lq qBound) (x : EuclideanSpace ℝ (Fin d)) (i : Fin m) :
    Matrix.departureRate (Q x) i ≤ max 1 ((m : ℝ) * qBound) := by
  classical
  rw [Matrix.departureRate_def]
  have hle : ∑ j ∈ Finset.univ.erase i, Q x i j ≤ ∑ _j ∈ Finset.univ.erase i, qBound :=
    Finset.sum_le_sum fun j _ ↦ (le_abs_self _).trans (h1.Q_bound i j x)
  rw [Finset.sum_const, nsmul_eq_mul] at hle
  have hcard : ((Finset.univ.erase i).card : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)
  exact (hle.trans (mul_le_mul_of_nonneg_right hcard h1.qBound_nonneg)).trans
    (le_max_right 1 ((m : ℝ) * qBound))

/-- Strict uniform off-diagonal rate positivity `q_min > 0` on `closedBall 0 R_pos` under
`IsAssumption1` and `IsAssumption2`. -/
lemma exists_offDiag_min_pos {d m : ℕ} {U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ} {L Lq qBound κ ℓ : ℝ}
    (h1 : IsAssumption1 U Q L Lq qBound) (h2 : IsAssumption2 U Q κ ℓ) (R_pos : ℝ) :
    ∃ q_min : ℝ, 0 < q_min ∧ ∀ (i k : Fin m), i ≠ k →
      ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R_pos, q_min ≤ Q x i k := by
  classical
  let K_ball : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 R_pos
  by_cases hne : K_ball.Nonempty
  · have hpair : ∀ S : Finset (Fin m × Fin m), (∀ p ∈ S, p.1 ≠ p.2) →
        ∃ q > 0, ∀ p ∈ S, ∀ x ∈ K_ball, q ≤ Q x p.1 p.2 := by
      intro S; induction S using Finset.induction_on with
      | empty => intro _; exact ⟨1, zero_lt_one, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
      | @insert p S _ ih =>
        intro hne_S
        obtain ⟨q₁, hq₁, hS⟩ := ih fun q hq ↦ hne_S q (Finset.mem_insert_of_mem hq)
        obtain ⟨x₀, _, hx₀⟩ := (isCompact_closedBall 0 R_pos).exists_isMinOn hne
          (h1.continuous_Q p.1 p.2).continuousOn
        refine ⟨min q₁ (Q x₀ p.1 p.2), lt_min hq₁ (h2.Q_offDiag_pos
          (hne_S p (Finset.mem_insert_self p S)) x₀), fun q hq x hx ↦ ?_⟩
        rcases Finset.mem_insert.mp hq with rfl | hq'
        exacts [(min_le_right _ _).trans (hx₀ hx), (min_le_left _ _).trans (hS q hq' x hx)]
    obtain ⟨q_min, hq_pos, hq_bd⟩ := hpair (Finset.univ.filter fun p : Fin m × Fin m ↦ p.1 ≠ p.2)
      fun p hp ↦ (Finset.mem_filter.mp hp).2
    exact ⟨q_min, hq_pos, fun i k hik x hx ↦
      hq_bd (i, k) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hik⟩) x hx⟩
  · exact ⟨1, zero_lt_one, fun _ _ _ x hx ↦ False.elim (hne ⟨x, hx⟩)⟩

private lemma measurable_matrix_pow_apply_local {d m : ℕ}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ}
    (hAm : ∀ i j, Measurable (fun x ↦ A x i j)) (n : ℕ) (i j : Fin m) :
    Measurable (fun x ↦ (A x ^ n) i j) := by
  induction n generalizing i j with
  | zero => simpa only [pow_zero] using measurable_const
  | succ n ih =>
    simp only [pow_succ, Matrix.mul_apply]
    exact Finset.measurable_sum _ fun k _ ↦ (ih i k).mul (hAm k j)

private lemma measurable_exp_smul_apply_local {d m : ℕ}
    {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ}
    (hQm : ∀ i j, Measurable (fun x ↦ Q x i j)) (t : ℝ) (i j : Fin m) :
    Measurable (fun x ↦ NormedSpace.exp (t • Q x) i j) := by
  let term : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n x ↦
    Real.exp (-t) * (t ^ n / (n.factorial : ℝ)) * (Matrix.uniformizedChain (Q x) 1 ^ n) i j
  have hsum : ∀ x, HasSum (fun n : ℕ ↦ term n x) (NormedSpace.exp (t • Q x) i j) := fun x ↦ by
    simpa [term, one_mul] using
      Matrix.hasSum_exp_smul_uniformizedChain_apply (Q x) one_ne_zero t i j
  rw [show (fun x ↦ NormedSpace.exp (t • Q x) i j) = fun x ↦ ∑' n : ℕ, term n x from
    funext fun x ↦ (hsum x).tsum_eq.symm]
  refine measurable_of_tendsto_metrizable (f := fun N x ↦ ∑ n ∈ Finset.range N, term n x)
    (fun N ↦ Finset.measurable_sum _ fun n _ ↦ measurable_const.mul
      (measurable_matrix_pow_apply_local (fun a b ↦ by
        simp_rw [Matrix.uniformizedChain_apply]
        exact measurable_const.add ((hQm a b).const_mul _)) n i j))
    (tendsto_pi_nhds.mpr fun x ↦ ((hsum x).tsum_eq ▸ hsum x).tendsto_sum_nat)

end SwitchingBounds

/-! ### 2. Single-Step and `E`-Step Lower Bounds -/

section StepLowerBounds

private lemma measure_pi_fin_one {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] :
    μ.map (fun x : α ↦ ![x]) = Measure.pi fun _ : Fin 1 ↦ μ := by
  have hm : Measurable (fun x : α ↦ ![x]) :=
    measurable_pi_iff.mpr fun i ↦ by rw [Subsingleton.elim i 0]; exact measurable_id
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs),
    show (fun x : α ↦ ![x]) ⁻¹' Set.univ.pi s = s 0 by ext x; simp [Fin.forall_fin_one],
    Fin.prod_univ_one]

private lemma orderStatMeasure_one (t : ℝ) :
    orderStatMeasure 1 t = (uniformIntervalMeasure t).map (fun s : ℝ ↦ ![s]) := by
  have hord : orderStatTuple (n := 1) = id := by
    funext u i; rw [orderStatTuple_apply, Subsingleton.elim (Tuple.sort u i) i]; rfl
  rw [orderStatMeasure_def, hord, Measure.map_id, measure_pi_fin_one]

private lemma eJumpStep_zero_apply {d : ℕ} (φ t : ℝ) (τ : Fin 0 → ℝ) (p : PhaseSpace d)
    (Z : Fin 0 → EuclideanSpace ℝ (Fin d)) : eJumpStep φ t τ p Z = (p.1 + t • p.2, p.2) := by
  have hA : coeffA φ t τ = t := by
    rw [coeffA_def, Finset.sum_range_one, pow_zero, one_mul, jumpSpacing_def, jumpBoundary_zero,
      jumpBoundary_succ_self 0 t τ, sub_zero]
  rw [eJumpStep_def, hA, show coeffB φ 0 = 1 by rw [coeffB_def, pow_zero], one_smul]; simp

/-- Explicit formula for `eJumpStep` conditioned on a single jump at time `s` with Gaussian
velocity refresh `z`. -/
lemma eJumpStep_one_apply {d : ℕ} (φ t s : ℝ) (p : PhaseSpace d)
    (z : EuclideanSpace ℝ (Fin d)) :
    eJumpStep φ t ![s] p ![z] =
      (p.1 + (s + Real.cos φ * (t - s)) • p.2 + (Real.sin φ * (t - s)) • z,
        Real.cos φ • p.2 + Real.sin φ • z) := by
  have hb1 : jumpBoundary 1 t ![s] 1 = s := by
    simpa using jumpBoundary_succ_fin t ![s] (0 : Fin 1)
  have hA : coeffA φ t ![s] = s + Real.cos φ * (t - s) := by
    rw [coeffA_def, Finset.sum_range_succ, Finset.sum_range_one]; simp [jumpSpacing_def, hb1]
  have ha : aCoeff φ t ![s] 1 = t - s := by
    rw [aCoeff_def, Finset.Icc_self, Finset.sum_singleton]; simp [jumpSpacing_def, hb1]
  rw [eJumpStep_def, hA, show coeffB φ 1 = Real.cos φ by simp [coeffB_def]]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
    Matrix.cons_val_zero, smul_smul]
  rw [show aCoeff φ t ![s] ((0 : Fin 1).1 + 1) = t - s from ha,
    show (1 - ((0 : Fin 1).1 + 1)) = 0 by decide, pow_zero, mul_one]

private lemma measurable_eJumpStep_one {d : ℕ} (φ t : ℝ) (p : PhaseSpace d) :
    Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ eJumpStep φ t ![q.1] p ![q.2]) := by
  rw [show (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ eJumpStep φ t ![q.1] p ![q.2]) = fun q ↦
    (p.1 + (q.1 + Real.cos φ * (t - q.1)) • p.2 + (Real.sin φ * (t - q.1)) • q.2,
      Real.cos φ • p.2 + Real.sin φ • q.2) from funext fun q ↦ eJumpStep_one_apply φ t q.1 p q.2]
  exact (by fun_prop : Continuous _).measurable

private lemma lintegral_eKernelPhase_ge_zero_add_one {d : ℕ} {lam φ t : ℝ}
    (hlam : 0 < lam) (ht : 0 < t) (p : PhaseSpace d)
    {G : PhaseSpace d → ℝ≥0∞} (hG : Measurable G) (b : ℕ) (A : Finset ℕ) :
    ENNReal.ofReal (Real.exp (-(lam * t))) * G (p.1 + t • p.2, p.2) +
      (if b ∈ A then ENNReal.ofReal (Real.exp (-(lam * t)) * lam) *
        ∫⁻ s in Set.Ioo 0 t, ∫⁻ z, G (eJumpStep φ t ![s] p ![z]) ∂phaseGauss₁ d ∂volume
      else 0) ≤
      ∫⁻ q, G q ∂eKernelPhase (d := d) lam φ t p := by
  have hrhs : ∫⁻ q, G q ∂eKernelPhase (d := d) lam φ t p = ∑' n : ℕ,
      poissonMeasure (lam * t).toNNReal {n} * ∫⁻ q, G q ∂eCountCondKernel (d := d) φ t n p := by
    rw [eKernelPhase_apply, Measure.lintegral_bind Measurable.of_discrete.aemeasurable
      hG.aemeasurable, lintegral_countable']; simp_rw [mul_comm]
  have hsum_ge : poissonMeasure (lam * t).toNNReal {0} *
        (∫⁻ q, G q ∂eCountCondKernel (d := d) φ t 0 p) +
      poissonMeasure (lam * t).toNNReal {1} *
        (∫⁻ q, G q ∂eCountCondKernel (d := d) φ t 1 p) ≤
      ∫⁻ q, G q ∂eKernelPhase (d := d) lam φ t p := by
    rw [hrhs]
    have h2 := sum_le_tsum (Finset.range 2) (f := fun n : ℕ ↦
      poissonMeasure (lam * t).toNNReal {n} * ∫⁻ q, G q ∂eCountCondKernel (d := d) φ t n p)
    rwa [Finset.sum_range_succ, Finset.sum_range_one] at h2
  have hr : ((lam * t).toNNReal : ℝ) = lam * t := Real.coe_toNNReal _ (mul_pos hlam ht).le
  have h0_eval : poissonMeasure (lam * t).toNNReal {0} *
      (∫⁻ q, G q ∂eCountCondKernel (d := d) φ t 0 p) =
      ENNReal.ofReal (Real.exp (-(lam * t))) * G (p.1 + t • p.2, p.2) := by
    rw [ProbabilityTheory.poissonMeasure_singleton, hr, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, mul_one, eCountCondKernel_apply, Measure.lintegral_bind
        (measurable_eJumpCondKernel_curried φ t 0 p).aemeasurable hG.aemeasurable]
    have hconst : ∀ τ : Fin 0 → ℝ,
        (∫⁻ q, G q ∂eJumpCondKernel (d := d) φ t τ p) = G (p.1 + t • p.2, p.2) := fun τ ↦ by
      rw [eJumpCondKernel_apply]
      have hm0 : Measurable (fun Z : Fin 0 → EuclideanSpace ℝ (Fin d) ↦ eJumpStep φ t τ p Z) :=
        (measurable_eJumpStep (d := d) φ t 0).comp
          (measurable_const.prodMk (measurable_const.prodMk measurable_id))
      rw [lintegral_map hG hm0]; simp_rw [eJumpStep_zero_apply]; simp [lintegral_const]
    simp_rw [hconst, lintegral_const, measure_univ, mul_one]
  have h1_eval : ENNReal.ofReal (Real.exp (-(lam * t)) * lam) *
      (∫⁻ s in Set.Ioo 0 t, ∫⁻ z, G (eJumpStep φ t ![s] p ![z]) ∂phaseGauss₁ d ∂volume) ≤
      poissonMeasure (lam * t).toNNReal {1} *
        ∫⁻ q, G q ∂eCountCondKernel (d := d) φ t 1 p := by
    rw [ProbabilityTheory.poissonMeasure_singleton, hr, pow_one, Nat.factorial_one,
      Nat.cast_one, div_one, eCountCondKernel_apply, Measure.lintegral_bind
        (measurable_eJumpCondKernel_curried φ t 1 p).aemeasurable hG.aemeasurable,
      orderStatMeasure_one t]
    have hm_s : Measurable (fun s : ℝ ↦ ![s]) :=
      measurable_pi_iff.mpr fun i ↦ by rw [Subsingleton.elim i 0]; exact measurable_id
    have hm_outer : Measurable (fun τ : Fin 1 → ℝ ↦
        ∫⁻ q, G q ∂eJumpCondKernel (d := d) φ t τ p) := hG.lintegral_kernel (κ :=
      ⟨fun τ ↦ eJumpCondKernel (d := d) φ t τ p, measurable_eJumpCondKernel_curried φ t 1 p⟩)
    rw [lintegral_map hm_outer hm_s]
    have hinner : ∀ s : ℝ, (∫⁻ q, G q ∂eJumpCondKernel (d := d) φ t ![s] p) =
        ∫⁻ z, G (eJumpStep φ t ![s] p ![z]) ∂phaseGauss₁ d := fun s ↦ by
      rw [eJumpCondKernel_apply, show eJumpNoiseMeasure d 1 = (phaseGauss₁ d).map (fun z ↦ ![z])
          from (measure_pi_fin_one (phaseGauss₁ d)).symm]
      have hm_z : Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦ ![z]) :=
        measurable_pi_iff.mpr fun i ↦ by rw [Subsingleton.elim i 0]; exact measurable_id
      have hm_step : Measurable (fun Z : Fin 1 → EuclideanSpace ℝ (Fin d) ↦
          eJumpStep φ t ![s] p Z) := (measurable_eJumpStep (d := d) φ t 1).comp
        (measurable_const.prodMk (measurable_const.prodMk measurable_id))
      have hm_comp : Measurable (fun Z : Fin 1 → EuclideanSpace ℝ (Fin d) ↦
          G (eJumpStep φ t ![s] p Z)) := hG.comp hm_step
      rw [lintegral_map hG hm_step, lintegral_map hm_comp hm_z]
    simp_rw [hinner]
    rw [uniformIntervalMeasure_def, ite_eq_left ht, lintegral_smul_measure, smul_eq_mul,
      ← mul_assoc]
    have hcoef : ENNReal.ofReal (Real.exp (-(lam * t)) * (lam * t)) * (ENNReal.ofReal t)⁻¹ =
        ENNReal.ofReal (Real.exp (-(lam * t)) * lam) := by
      rw [show Real.exp (-(lam * t)) * (lam * t) = (Real.exp (-(lam * t)) * lam) * t by ring,
        ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le hlam.le), mul_assoc,
        ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr ht).ne' ENNReal.ofReal_ne_top, mul_one]
    rw [hcoef]
    exact mul_le_mul_right (lintegral_mono' (Measure.restrict_mono Set.Ioo_subset_Ioc_self le_rfl)
      le_rfl) _
  by_cases hb : b ∈ A
  · simp only [hb, ↓reduceIte]; exact (add_le_add h0_eval.symm.le h1_eval).trans hsum_ge
  · simp only [hb, ↓reduceIte, add_zero]; exact (h0_eval.symm.le.trans le_self_add).trans hsum_ge

/-- Zero-jump `E`-step over a half-step `h / 2`. -/
@[expose] def sebesHalf0 {d : ℕ} (h : ℝ) (p : PhaseSpace d) : PhaseSpace d :=
  (p.1 + (h / 2) • p.2, p.2)

/-- Definitional unfolding of `sebesHalf0`. -/
lemma sebesHalf0_def {d : ℕ} (h : ℝ) (p : PhaseSpace d) :
    sebesHalf0 h p = (p.1 + (h / 2) • p.2, p.2) := rfl

/-- Single-jump `E`-step over a half-step `h / 2` with jump time `s` and noise `z`. -/
@[expose] def sebesHalf1 {d : ℕ} (φ h s : ℝ) (z : EuclideanSpace ℝ (Fin d)) (p : PhaseSpace d) :
    PhaseSpace d := eJumpStep φ (h / 2) ![s] p ![z]

/-- Definitional unfolding of `sebesHalf1`. -/
lemma sebesHalf1_def {d : ℕ} (φ h s : ℝ) (z : EuclideanSpace ℝ (Fin d)) (p : PhaseSpace d) :
    sebesHalf1 φ h s z p = eJumpStep φ (h / 2) ![s] p ![z] := rfl

/-- Zero-jump `[EBE]` phase-space step `sebesHalf0 ∘ bStep ∘ sebesHalf0`. -/
@[expose] def sebesStep00 {d : ℕ} (U₀ : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ)
    (p : PhaseSpace d) : PhaseSpace d := sebesHalf0 h (bStep U₀ h (sebesHalf0 h p))

/-- Definitional unfolding of `sebesStep00`. -/
lemma sebesStep00_def {d : ℕ} (U₀ : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ) (p : PhaseSpace d) :
    sebesStep00 U₀ h p = sebesHalf0 h (bStep U₀ h (sebesHalf0 h p)) := rfl

/-- First-half single-jump `[EBE]` step `sebesHalf0 ∘ bStep ∘ sebesHalf1`. -/
@[expose] def sebesStep10 {d : ℕ} (U₀ : EuclideanSpace ℝ (Fin d) → ℝ) (φ h s : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) (p : PhaseSpace d) : PhaseSpace d :=
  sebesHalf0 h (bStep U₀ h (sebesHalf1 φ h s z p))

/-- Definitional unfolding of `sebesStep10`. -/
lemma sebesStep10_def {d : ℕ} (U₀ : EuclideanSpace ℝ (Fin d) → ℝ) (φ h s : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) (p : PhaseSpace d) :
    sebesStep10 U₀ φ h s z p = sebesHalf0 h (bStep U₀ h (sebesHalf1 φ h s z p)) := rfl

/-- Second-half single-jump `[EBE]` step `sebesHalf1 ∘ bStep ∘ sebesHalf0`. -/
@[expose] def sebesStep01 {d : ℕ} (U₀ : EuclideanSpace ℝ (Fin d) → ℝ) (φ h s : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) (p : PhaseSpace d) : PhaseSpace d :=
  sebesHalf1 φ h s z (bStep U₀ h (sebesHalf0 h p))

/-- Definitional unfolding of `sebesStep01`. -/
lemma sebesStep01_def {d : ℕ} (U₀ : EuclideanSpace ℝ (Fin d) → ℝ) (φ h s : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) (p : PhaseSpace d) :
    sebesStep01 U₀ φ h s z p = sebesHalf1 φ h s z (bStep U₀ h (sebesHalf0 h p)) := rfl

/-- One-step switching weight `exp((h/2) Q(x₀))_{i₀, j₁} * exp((h/2) Q(x₁))_{j₁, i₁}`. -/
@[expose] def switchStepFactor {d m : ℕ} (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ)
    (h : ℝ) (x₀ x₁ : EuclideanSpace ℝ (Fin d)) (i₀ j₁ i₁ : Fin m) : ℝ :=
  NormedSpace.exp ((h / 2) • Q x₀) i₀ j₁ * NormedSpace.exp ((h / 2) • Q x₁) j₁ i₁

/-- Definitional unfolding of `switchStepFactor`. -/
lemma switchStepFactor_def {d m : ℕ} (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ)
    (h : ℝ) (x₀ x₁ : EuclideanSpace ℝ (Fin d)) (i₀ j₁ i₁ : Fin m) :
    switchStepFactor Q h x₀ x₁ i₀ j₁ i₁ =
      NormedSpace.exp ((h / 2) • Q x₀) i₀ j₁ *
        NormedSpace.exp ((h / 2) • Q x₁) j₁ i₁ := rfl

private lemma measurable_sebesHalf0 {d : ℕ} (h : ℝ) : Measurable (sebesHalf0 (d := d) h) :=
  (by fun_prop : Continuous fun p : PhaseSpace d ↦ (p.1 + (h / 2) • p.2, p.2)).measurable

private lemma measurable_sebesStep10 {d : ℕ} (U₀ : EuclideanSpace ℝ (Fin d) → ℝ) (φ h : ℝ)
    (p : PhaseSpace d) :
    Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ sebesStep10 U₀ φ h q.1 q.2 p) :=
  (measurable_sebesHalf0 h).comp
    ((measurable_bStep U₀ h).comp (measurable_eJumpStep_one φ (h / 2) p))

private lemma measurable_sebesStep01 {d : ℕ} (U₀ : EuclideanSpace ℝ (Fin d) → ℝ) (φ h : ℝ)
    (p : PhaseSpace d) :
    Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ sebesStep01 U₀ φ h q.1 q.2 p) :=
  measurable_eJumpStep_one φ (h / 2) (bStep U₀ h (sebesHalf0 h p))

/-- Interchange finite `Fintype` summation with `(Ioo 0 t) × phaseGauss₁ d` Lebesgue
integration. -/
lemma lintegral_Ioo_phaseGauss₁_fintype_sum {d : ℕ} {ι : Type*} [Fintype ι] (t : ℝ)
    {F : ι → ℝ → EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (hF : ∀ k, Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ F k q.1 q.2)) :
    ∫⁻ s in Set.Ioo 0 t, ∫⁻ z, (∑ k : ι, F k s z) ∂phaseGauss₁ d ∂volume =
      ∑ k : ι, ∫⁻ s in Set.Ioo 0 t, ∫⁻ z, F k s z ∂phaseGauss₁ d ∂volume := by
  have h1 (s : ℝ) : (∫⁻ z, (∑ k : ι, F k s z) ∂phaseGauss₁ d) =
      ∑ k : ι, ∫⁻ z, F k s z ∂phaseGauss₁ d :=
    lintegral_finsetSum Finset.univ fun k _ ↦ (hF k).comp (measurable_const.prodMk measurable_id)
  simp_rw [h1]
  exact lintegral_finsetSum Finset.univ fun k _ ↦ (hF k).lintegral_prod_right'

private lemma lintegral_switch_sum_pull {d m : ℕ}
    {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ}
    (hQm : ∀ a b, Measurable (fun x ↦ Q x a b)) (hQ : IsMarkovSwitchingMatrix Q)
    {h : ℝ} (hh : 0 ≤ h) (p : PhaseSpace d) (i j : Fin m)
    {step : ℝ → EuclideanSpace ℝ (Fin d) → PhaseSpace d}
    (hstep : Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ step q.1 q.2))
    {G : RegimeState d m → ℝ≥0∞} (hG : Measurable G) :
    ENNReal.ofReal (NormedSpace.exp ((h / 2) • Q p.1) i j) *
      ∫⁻ s in Set.Ioo 0 (h / 2), ∫⁻ z,
        (∑ i' : Fin m, ENNReal.ofReal (NormedSpace.exp ((h / 2) • Q (step s z).1) j i') *
          G (step s z, i')) ∂phaseGauss₁ d ∂volume =
      ∑ i' : Fin m, ∫⁻ s in Set.Ioo 0 (h / 2), ∫⁻ z,
        ENNReal.ofReal (switchStepFactor Q h p.1 (step s z).1 i j i') * G (step s z, i')
        ∂phaseGauss₁ d ∂volume := by
  let c₁ := ENNReal.ofReal (NormedSpace.exp ((h / 2) • Q p.1) i j)
  have hnn : 0 ≤ NormedSpace.exp ((h / 2) • Q p.1) i j :=
    (Matrix.isStochasticMatrix_exp_smul (hQ p.1) (div_nonneg hh zero_le_two)).nonneg i j
  have hm : ∀ i' : Fin m, Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (switchStepFactor Q h p.1 (step q.1 q.2).1 i j i') * G (step q.1 q.2, i')) :=
    fun i' ↦ (ENNReal.continuous_ofReal.measurable.comp (measurable_const.mul
      ((measurable_exp_smul_apply_local hQm (h / 2) j i').comp
        (measurable_fst.comp hstep)))).mul (hG.comp (hstep.prodMk measurable_const))
  rw [← lintegral_const_mul' c₁ _ ENNReal.ofReal_ne_top]
  have hpt (s : ℝ) (z : EuclideanSpace ℝ (Fin d)) : c₁ * (∑ i' : Fin m, ENNReal.ofReal
      (NormedSpace.exp ((h / 2) • Q (step s z).1) j i') * G (step s z, i')) =
      ∑ i' : Fin m, ENNReal.ofReal (switchStepFactor Q h p.1 (step s z).1 i j i') *
        G (step s z, i') := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i' _ ↦ ?_
    dsimp only [c₁, switchStepFactor]; rw [← mul_assoc, ← ENNReal.ofReal_mul hnn]
  have heq : (∫⁻ s in Set.Ioo 0 (h / 2), c₁ * ∫⁻ z, (∑ i' : Fin m, ENNReal.ofReal
        (NormedSpace.exp ((h / 2) • Q (step s z).1) j i') * G (step s z, i')) ∂phaseGauss₁ d
          ∂volume) =
      ∫⁻ s in Set.Ioo 0 (h / 2), ∫⁻ z, (∑ i' : Fin m, ENNReal.ofReal
        (switchStepFactor Q h p.1 (step s z).1 i j i') * G (step s z, i')) ∂phaseGauss₁ d
          ∂volume := setLIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by
    rw [← lintegral_const_mul' c₁ _ ENNReal.ofReal_ne_top]; exact lintegral_congr (hpt s)
  exact heq.trans (lintegral_Ioo_phaseGauss₁_fintype_sum (h / 2) hm)

/-- Single-step `[SEBES]` lower bound separating the zero-jump event and optional first-half /
second-half single-jump events `b₀, b₁ ∈ A`. -/
lemma lintegral_sebesKernel_step_ge {d m : ℕ}
    {U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ}
    (hQm : ∀ i j, Measurable (fun x ↦ Q x i j)) (hQ : IsMarkovSwitchingMatrix Q)
    {lam φ h : ℝ} (hlam : 0 < lam) (hh : 0 < h) (p : PhaseSpace d) (i : Fin m)
    (b₀ b₁ : ℕ) (A : Finset ℕ) {G : RegimeState d m → ℝ≥0∞} (hG : Measurable G) :
    (∑ j : Fin m, ∑ i' : Fin m,
      ENNReal.ofReal (Real.exp (-lam * h) *
        switchStepFactor Q h p.1 (sebesStep00 (U j) h p).1 i j i') *
          G (sebesStep00 (U j) h p, i')) +
    (if b₀ ∈ A then ∑ j : Fin m, ∑ i' : Fin m,
      ENNReal.ofReal (Real.exp (-lam * h) * lam) *
        ∫⁻ s in Set.Ioo 0 (h / 2), ∫⁻ z,
          ENNReal.ofReal (switchStepFactor Q h p.1 (sebesStep10 (U j) φ h s z p).1 i j i') *
            G (sebesStep10 (U j) φ h s z p, i') ∂phaseGauss₁ d ∂volume else 0) +
    (if b₁ ∈ A then ∑ j : Fin m, ∑ i' : Fin m,
      ENNReal.ofReal (Real.exp (-lam * h) * lam) *
        ∫⁻ s in Set.Ioo 0 (h / 2), ∫⁻ z,
          ENNReal.ofReal (switchStepFactor Q h p.1 (sebesStep01 (U j) φ h s z p).1 i j i') *
            G (sebesStep01 (U j) φ h s z p, i') ∂phaseGauss₁ d ∂volume else 0) ≤
      ∫⁻ z', G z' ∂sebesKernel U Q hQm lam φ h (p, i) := by
  have hh2 : 0 < h / 2 := half_pos hh
  have hs_exp_nn : ∀ x a b, 0 ≤ NormedSpace.exp ((h / 2) • Q x) a b := fun x a b ↦
    (Matrix.isStochasticMatrix_exp_smul (hQ x) hh2.le).nonneg a b
  let G_s : RegimeState d m → ℝ≥0∞ := fun z ↦
    ∑ i' : Fin m, ENNReal.ofReal (NormedSpace.exp ((h / 2) • Q z.1.1) z.2 i') * G (z.1, i')
  have hG_s_eq : ∀ z, ∫⁻ z', G z' ∂sKernel Q hQm (h / 2) z = G_s z := fun ⟨q, j⟩ ↦ by
    rw [sKernel_apply_of_isMarkov hQm hQ hh2.le q j, lintegral_sum_measure, tsum_fintype]
    exact Finset.sum_congr rfl fun i' _ ↦ by
      rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
  have hG_s_meas : Measurable G_s := (measurable_regimeState_iff G_s).mpr fun j ↦
    Finset.measurable_sum Finset.univ fun i' _ ↦
      (ENNReal.continuous_ofReal.measurable.comp
        ((measurable_exp_smul_apply_local hQm (h / 2) j i').comp measurable_fst)).mul
        (hG.comp (measurable_id.prodMk measurable_const))
  have hG_e2 : ∀ j : Fin m, Measurable (fun q₂ : PhaseSpace d ↦
      ∫⁻ q₃, G_s (q₃, j) ∂eKernelPhase (d := d) lam φ (h / 2) q₂) := fun j ↦
    (hG_s_meas.comp (measurable_id.prodMk measurable_const)).lintegral_kernel
  have hstep_rewrite : ∫⁻ z', G z' ∂sebesKernel U Q hQm lam φ h (p, i) =
      ∑ j : Fin m, ENNReal.ofReal (NormedSpace.exp ((h / 2) • Q p.1) i j) *
        ∫⁻ q₁, (∫⁻ q₃, G_s (q₃, j) ∂eKernelPhase (d := d) lam φ (h / 2) (bStep (U j) h q₁))
          ∂eKernelPhase (d := d) lam φ (h / 2) p := by
    rw [sebesKernel_eq_sKernel_comp_ebeKernel_comp_sKernel, Kernel.lintegral_comp _ _ _ hG]
    simp_rw [Kernel.lintegral_comp _ _ _ hG, hG_s_eq]
    rw [sKernel_apply_of_isMarkov hQm hQ hh2.le p i, lintegral_sum_measure, tsum_fintype]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [lintegral_smul_measure, smul_eq_mul, lintegral_dirac]; congr 1
    have hGsj : Measurable (fun x : PhaseSpace d ↦ G_s (x, j)) :=
      hG_s_meas.comp (measurable_id.prodMk measurable_const)
    rw [ebeKernel_apply_eq_ebePhaseKernel, lintegral_prod_symm' G_s hG_s_meas, lintegral_dirac,
      ebePhaseKernel_def, Kernel.lintegral_comp _ _ _ hGsj]
    exact lintegral_congr fun q₁ ↦ by rw [Kernel.lintegral_comp _ _ _ hGsj, bKernelPhase_apply,
      lintegral_dirac]
  have hhalf_e2_all (j : Fin m) (q₂ : PhaseSpace d) :
      ENNReal.ofReal (Real.exp (-(lam * (h / 2)))) * G_s (sebesHalf0 h q₂, j) +
        (if b₁ ∈ A then ENNReal.ofReal (Real.exp (-(lam * (h / 2))) * lam) *
          ∫⁻ s in Set.Ioo 0 (h / 2), ∫⁻ z, G_s (sebesHalf1 φ h s z q₂, j) ∂phaseGauss₁ d ∂volume
        else 0) ≤ ∫⁻ q₃, G_s (q₃, j) ∂eKernelPhase (d := d) lam φ (h / 2) q₂ :=
    lintegral_eKernelPhase_ge_zero_add_one hlam hh2 q₂
      (hG_s_meas.comp (measurable_id.prodMk measurable_const)) b₁ A
  have hexp_mul : Real.exp (-(lam * (h / 2))) * Real.exp (-(lam * (h / 2))) =
      Real.exp (-lam * h) := by rw [← Real.exp_add]; congr 1; ring
  have hbranch_j (j : Fin m) :
      (∑ i' : Fin m, ENNReal.ofReal (Real.exp (-lam * h) *
          switchStepFactor Q h p.1 (sebesStep00 (U j) h p).1 i j i') *
          G (sebesStep00 (U j) h p, i')) +
        (if b₁ ∈ A then ∑ i' : Fin m, ENNReal.ofReal (Real.exp (-lam * h) * lam) *
          ∫⁻ s in Set.Ioo 0 (h / 2), ∫⁻ z,
            ENNReal.ofReal (switchStepFactor Q h p.1 (sebesStep01 (U j) φ h s z p).1 i j i') *
              G (sebesStep01 (U j) φ h s z p, i') ∂phaseGauss₁ d ∂volume else 0) +
        (if b₀ ∈ A then ∑ i' : Fin m, ENNReal.ofReal (Real.exp (-lam * h) * lam) *
          ∫⁻ s in Set.Ioo 0 (h / 2), ∫⁻ z,
            ENNReal.ofReal (switchStepFactor Q h p.1 (sebesStep10 (U j) φ h s z p).1 i j i') *
              G (sebesStep10 (U j) φ h s z p, i') ∂phaseGauss₁ d ∂volume else 0) ≤
        ENNReal.ofReal (NormedSpace.exp ((h / 2) • Q p.1) i j) *
          ∫⁻ q₁, (∫⁻ q₃, G_s (q₃, j) ∂eKernelPhase (d := d) lam φ (h / 2) (bStep (U j) h q₁))
            ∂eKernelPhase (d := d) lam φ (h / 2) p := by
    let H : PhaseSpace d → ℝ≥0∞ := fun q₁ ↦
      ∫⁻ q₃, G_s (q₃, j) ∂eKernelPhase (d := d) lam φ (h / 2) (bStep (U j) h q₁)
    have he1 := lintegral_eKernelPhase_ge_zero_add_one (φ := φ) hlam hh2 p
      ((hG_e2 j).comp (measurable_bStep (U j) h)) b₀ A
    let c₁ := ENNReal.ofReal (NormedSpace.exp ((h / 2) • Q p.1) i j)
    let c₂ := ENNReal.ofReal (Real.exp (-(lam * (h / 2))))
    let c₃ := ENNReal.ofReal (Real.exp (-(lam * (h / 2))) * lam)
    have hcoef_mul : c₂ * c₃ = ENNReal.ofReal (Real.exp (-lam * h) * lam) := by
      dsimp only [c₂, c₃]; rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_assoc, hexp_mul]
    have h0_part : (∑ i' : Fin m, ENNReal.ofReal (Real.exp (-lam * h) *
          switchStepFactor Q h p.1 (sebesStep00 (U j) h p).1 i j i') *
          G (sebesStep00 (U j) h p, i')) +
        (if b₁ ∈ A then ∑ i' : Fin m, ENNReal.ofReal (Real.exp (-lam * h) * lam) *
          ∫⁻ s in Set.Ioo 0 (h / 2), ∫⁻ z,
            ENNReal.ofReal (switchStepFactor Q h p.1 (sebesStep01 (U j) φ h s z p).1 i j i') *
              G (sebesStep01 (U j) φ h s z p, i') ∂phaseGauss₁ d ∂volume else 0) ≤
        c₁ * (c₂ * H (sebesHalf0 h p)) := by
      have hmul := mul_le_mul_right (hhalf_e2_all j (bStep (U j) h (sebesHalf0 h p))) (c₁ * c₂)
      refine le_trans ?_ (hmul.trans_eq (by ring)); rw [mul_add]; refine add_le_add ?_ ?_
      · dsimp only [c₁, c₂]
        rw [mul_assoc (ENNReal.ofReal _), ← mul_assoc (ENNReal.ofReal (Real.exp _)),
          ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_assoc (ENNReal.ofReal _),
          ← ENNReal.ofReal_mul (hs_exp_nn _ _ _)]
        dsimp only [G_s]; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i' _ ↦ le_of_eq ?_
        rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg (hs_exp_nn _ _ _)
          (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))]
        congr 2; dsimp only [sebesStep00, switchStepFactor]; rw [hexp_mul]; ring
      · by_cases hb1 : b₁ ∈ A
        · simp only [hb1, ↓reduceIte]
          have hGs_01 (s : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
              G_s (sebesHalf1 φ h s z (bStep (U j) h (sebesHalf0 h p)), j) = ∑ i' : Fin m,
                ENNReal.ofReal (NormedSpace.exp ((h / 2) • Q (sebesStep01 (U j) φ h s z p).1)
                  j i') * G (sebesStep01 (U j) φ h s z p, i') := rfl
          simp_rw [hGs_01]
          rw [mul_assoc c₁ c₂, ← mul_assoc c₂,
            show c₂ * ENNReal.ofReal (Real.exp (-(lam * (h / 2))) * lam) =
              ENNReal.ofReal (Real.exp (-lam * h) * lam) from hcoef_mul, mul_left_comm c₁,
            lintegral_switch_sum_pull hQm hQ hh.le p i j (measurable_sebesStep01 (U j) φ h p) hG,
            Finset.mul_sum]
        · simp [hb1]
    have h1_part : (if b₀ ∈ A then ∑ i' : Fin m, ENNReal.ofReal (Real.exp (-lam * h) * lam) *
          ∫⁻ s in Set.Ioo 0 (h / 2), ∫⁻ z,
            ENNReal.ofReal (switchStepFactor Q h p.1 (sebesStep10 (U j) φ h s z p).1 i j i') *
              G (sebesStep10 (U j) φ h s z p, i') ∂phaseGauss₁ d ∂volume else 0) ≤
        c₁ * (if b₀ ∈ A then c₃ *
          ∫⁻ s in Set.Ioo 0 (h / 2), ∫⁻ z, H (sebesHalf1 φ h s z p) ∂phaseGauss₁ d ∂volume
          else 0) := by
      by_cases hb0 : b₀ ∈ A
      · simp only [hb0, ↓reduceIte]
        have hmono : c₁ * (c₃ * ∫⁻ s in Set.Ioo 0 (h / 2), ∫⁻ z,
              c₂ * G_s (sebesStep10 (U j) φ h s z p, j) ∂phaseGauss₁ d ∂volume) ≤
            c₁ * (c₃ * ∫⁻ s in Set.Ioo 0 (h / 2), ∫⁻ z,
              H (sebesHalf1 φ h s z p) ∂phaseGauss₁ d ∂volume) := by
          gcongr with s z; exact le_self_add.trans (hhalf_e2_all j _)
        refine le_trans (le_of_eq ?_) hmono
        simp_rw [lintegral_const_mul' c₂ _ ENNReal.ofReal_ne_top]
        rw [← mul_assoc c₃ c₂, mul_comm c₃ c₂, hcoef_mul, mul_left_comm c₁,
          lintegral_switch_sum_pull hQm hQ hh.le p i j (measurable_sebesStep10 (U j) φ h p) hG,
          Finset.mul_sum]
      · simp [hb0]
    have hmul_e1 := mul_le_mul_right he1 c₁; rw [mul_add] at hmul_e1
    exact (add_le_add h0_part h1_part).trans (by dsimp only [c₁, H] at hmul_e1; exact hmul_e1)
  rw [hstep_rewrite]
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun j _ ↦ hbranch_j j)
  simp_rw [Finset.sum_add_distrib]
  by_cases hb0 : b₀ ∈ A <;> by_cases hb1 : b₁ ∈ A <;> simp [hb0, hb1]; ring

/-- Zero-jump single-step lower bound for `sebesKernel`. -/
lemma lintegral_sebesKernel_step_zero_ge {d m : ℕ}
    {U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ}
    (hQm : ∀ i j, Measurable (fun x ↦ Q x i j)) (hQ : IsMarkovSwitchingMatrix Q)
    {lam φ h : ℝ} (hlam : 0 < lam) (hh : 0 < h) (p : PhaseSpace d) (i : Fin m)
    {G : RegimeState d m → ℝ≥0∞} (hG : Measurable G) :
    ∑ j : Fin m, ∑ i' : Fin m,
      ENNReal.ofReal (Real.exp (-lam * h) *
        switchStepFactor Q h p.1 (sebesStep00 (U j) h p).1 i j i') *
          G (sebesStep00 (U j) h p, i') ≤
      ∫⁻ z', G z' ∂sebesKernel U Q hQm lam φ h (p, i) := by
  simpa using lintegral_sebesKernel_step_ge (U := U) (Q := Q) hQm hQ (φ := φ) hlam hh p i 0 0 ∅ hG

end StepLowerBounds

/-! ### 3. `n`-Step Induction and Two-Stage Two-Jump Trajectory Lower Bound -/

section TrajectoryBounds

/-- Extend a finite regime-selection tuple `j : Fin n → Fin m` to a `ℕ`-indexed potential
sequence `ℕ → EuclideanSpace ℝ (Fin d) → ℝ`. -/
@[expose] def potSeq {d m : ℕ} (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    {n : ℕ} (j : Fin n → Fin m) : ℕ → EuclideanSpace ℝ (Fin d) → ℝ :=
  fun r ↦ if hr : r < n then U (j ⟨r, hr⟩) else fun _ ↦ 0

/-- Definitional unfolding of `potSeq`. -/
lemma potSeq_def {d m : ℕ} (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    {n : ℕ} (j : Fin n → Fin m) (r : ℕ) :
    potSeq U j r = if hr : r < n then U (j ⟨r, hr⟩) else fun _ ↦ 0 := rfl

/-- Deterministic zero-jump `[EBE]` trajectory along potential sequence `U_seq`. -/
@[expose] def noJumpIter {d : ℕ} (U_seq : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ)
    (p₀ : PhaseSpace d) : ℕ → PhaseSpace d
  | 0 => p₀
  | r + 1 => sebesStep00 (U_seq r) h (noJumpIter U_seq h p₀ r)

/-- Base case `r = 0` for `noJumpIter`. -/
@[simp] lemma noJumpIter_zero {d : ℕ} (U_seq : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ)
    (p₀ : PhaseSpace d) : noJumpIter U_seq h p₀ 0 = p₀ := rfl

/-- Step equation for `noJumpIter`. -/
@[simp] lemma noJumpIter_succ {d : ℕ} (U_seq : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ)
    (p₀ : PhaseSpace d) (r : ℕ) :
    noJumpIter U_seq h p₀ (r + 1) =
      sebesStep00 (U_seq r) h (noJumpIter U_seq h p₀ r) := rfl

/-- Single-jump `[EBE]` trajectory with jump at half-step index `a`, offset `s`, and
refresh `z`. -/
@[expose] def oneJumpIter {d : ℕ} (U_seq : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (φ h : ℝ)
    (a : ℕ) (s : ℝ) (z : EuclideanSpace ℝ (Fin d)) (p₀ : PhaseSpace d) : ℕ → PhaseSpace d
  | 0 => p₀
  | r + 1 =>
    if 2 * r = a then sebesStep10 (U_seq r) φ h s z (oneJumpIter U_seq φ h a s z p₀ r)
    else if 2 * r + 1 = a then sebesStep01 (U_seq r) φ h s z (oneJumpIter U_seq φ h a s z p₀ r)
    else sebesStep00 (U_seq r) h (oneJumpIter U_seq φ h a s z p₀ r)

/-- Base case `r = 0` for `oneJumpIter`. -/
@[simp] lemma oneJumpIter_zero {d : ℕ} (U_seq : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (φ h : ℝ)
    (a : ℕ) (s : ℝ) (z : EuclideanSpace ℝ (Fin d)) (p₀ : PhaseSpace d) :
    oneJumpIter U_seq φ h a s z p₀ 0 = p₀ := rfl

/-- Step equation for `oneJumpIter`. -/
lemma oneJumpIter_succ {d : ℕ} (U_seq : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (φ h : ℝ)
    (a : ℕ) (s : ℝ) (z : EuclideanSpace ℝ (Fin d)) (p₀ : PhaseSpace d) (r : ℕ) :
    oneJumpIter U_seq φ h a s z p₀ (r + 1) =
      if 2 * r = a then sebesStep10 (U_seq r) φ h s z (oneJumpIter U_seq φ h a s z p₀ r)
      else if 2 * r + 1 = a then sebesStep01 (U_seq r) φ h s z (oneJumpIter U_seq φ h a s z p₀ r)
      else sebesStep00 (U_seq r) h (oneJumpIter U_seq φ h a s z p₀ r) := rfl

/-- Regime immediately preceding step `r : Fin n`. -/
@[expose] def prevRegime {m n : ℕ} (i₀ : Fin m) (i_tail : Fin n → Fin m) (r : Fin n) : Fin m :=
  if r.1 = 0 then i₀ else i_tail ⟨r.1 - 1, by omega⟩

/-- Definitional unfolding of `prevRegime`. -/
lemma prevRegime_def {m n : ℕ} (i₀ : Fin m) (i_tail : Fin n → Fin m) (r : Fin n) :
    prevRegime i₀ i_tail r = if r.1 = 0 then i₀ else i_tail ⟨r.1 - 1, by omega⟩ := rfl

/-- Final regime after `n` steps starting from `i₀` along `i_tail : Fin n → Fin m`. -/
@[expose] def lastRegime {m n : ℕ} (i₀ : Fin m) (i_tail : Fin n → Fin m) : Fin m :=
  if hn : n = 0 then i₀ else i_tail ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero hn) zero_lt_one⟩

/-- Definitional unfolding of `lastRegime`. -/
lemma lastRegime_def {m n : ℕ} (i₀ : Fin m) (i_tail : Fin n → Fin m) :
    lastRegime i₀ i_tail =
      if hn : n = 0 then i₀ else i_tail ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero hn) zero_lt_one⟩ :=
  rfl

/-- Product of switching transition factors along trajectory `traj` with midpoint regimes `j` and
endpoint regimes `i_tail`. -/
@[expose] def switchTrajWeight {d m : ℕ}
    (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ)
    (h : ℝ) (traj : ℕ → PhaseSpace d) (i₀ : Fin m) {n : ℕ} (j i_tail : Fin n → Fin m) : ℝ :=
  ∏ r : Fin n, switchStepFactor Q h (traj r.1).1 (traj (r.1 + 1)).1
    (prevRegime i₀ i_tail r) (j r) (i_tail r)

/-- Definitional unfolding of `switchTrajWeight`. -/
lemma switchTrajWeight_def {d m : ℕ} (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ)
    (h : ℝ) (traj : ℕ → PhaseSpace d) (i₀ : Fin m) {n : ℕ} (j i_tail : Fin n → Fin m) :
    switchTrajWeight Q h traj i₀ j i_tail =
      ∏ r : Fin n, switchStepFactor Q h (traj r.1).1 (traj (r.1 + 1)).1
        (prevRegime i₀ i_tail r) (j r) (i_tail r) := rfl

/-- Nonnegativity of `switchTrajWeight` for Markov switching matrices and `0 ≤ h`. -/
lemma switchTrajWeight_nonneg {d m : ℕ}
    {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ}
    (hQ : IsMarkovSwitchingMatrix Q) {h : ℝ} (hh : 0 ≤ h)
    (traj : ℕ → PhaseSpace d) (i₀ : Fin m) {n : ℕ} (j i_tail : Fin n → Fin m) :
    0 ≤ switchTrajWeight Q h traj i₀ j i_tail :=
  Finset.prod_nonneg fun _ _ ↦ mul_nonneg
    ((Matrix.isStochasticMatrix_exp_smul (hQ _) (div_nonneg hh zero_le_two)).nonneg _ _)
    ((Matrix.isStochasticMatrix_exp_smul (hQ _) (div_nonneg hh zero_le_two)).nonneg _ _)

private lemma potSeq_snoc_lt {d m n : ℕ} (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (j : Fin n → Fin m) (j_n : Fin m) {r : ℕ} (hr : r < n) :
    potSeq U (Fin.snoc j j_n : Fin (n + 1) → Fin m) r = potSeq U j r := by
  simp only [potSeq, hr, hr.trans (Nat.lt_succ_self n), ↓reduceDIte]
  rw [show (⟨r, hr.trans (Nat.lt_succ_self n)⟩ : Fin (n + 1)) =
      (⟨r, hr⟩ : Fin n).castSucc from rfl, Fin.snoc_castSucc]

private lemma potSeq_snoc_self {d m n : ℕ} (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (j : Fin n → Fin m) (j_n : Fin m) :
    potSeq U (Fin.snoc j j_n : Fin (n + 1) → Fin m) n = U j_n := by
  simp only [potSeq, Nat.lt_succ_self n, ↓reduceDIte]
  rw [show (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = Fin.last n from rfl, Fin.snoc_last]

private lemma noJumpIter_snoc {d m : ℕ} (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ)
    (p₀ : PhaseSpace d) {n : ℕ} (j : Fin n → Fin m) (j_n : Fin m) :
    ∀ r ≤ n, noJumpIter (potSeq U (Fin.snoc j j_n : Fin (n + 1) → Fin m)) h p₀ r =
      noJumpIter (potSeq U j) h p₀ r := by
  intro r hr; induction r with
  | zero => rfl
  | succ r ih => rw [noJumpIter, noJumpIter, ih (Nat.le_of_succ_le hr), potSeq_snoc_lt U j j_n hr]

private lemma oneJumpIter_snoc {d m : ℕ} (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (φ h : ℝ)
    (a : ℕ) (s : ℝ) (z : EuclideanSpace ℝ (Fin d)) (p₀ : PhaseSpace d)
    {n : ℕ} (j : Fin n → Fin m) (j_n : Fin m) :
    ∀ r ≤ n, oneJumpIter (potSeq U (Fin.snoc j j_n : Fin (n + 1) → Fin m)) φ h a s z p₀ r =
      oneJumpIter (potSeq U j) φ h a s z p₀ r := by
  intro r hr; induction r with
  | zero => rfl
  | succ r ih =>
    rw [oneJumpIter, oneJumpIter, ih (Nat.le_of_succ_le hr), potSeq_snoc_lt U j j_n hr]

private lemma oneJumpIter_eq_noJumpIter_of_ge {d : ℕ}
    (U_seq : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (φ h : ℝ) {a : ℕ}
    (s : ℝ) (z : EuclideanSpace ℝ (Fin d)) (p₀ : PhaseSpace d) :
    ∀ r : ℕ, 2 * r ≤ a → oneJumpIter U_seq φ h a s z p₀ r = noJumpIter U_seq h p₀ r := by
  intro r hr; induction r with
  | zero => rfl
  | succ r ih =>
    rw [oneJumpIter, ite_eq_right (by omega), ite_eq_right (by omega), ih (by omega), noJumpIter]

private lemma lastRegime_snoc {m n : ℕ} (i₀ : Fin m) (i_tail : Fin n → Fin m) (i_n : Fin m) :
    lastRegime i₀ (Fin.snoc i_tail i_n : Fin (n + 1) → Fin m) = i_n := by
  dsimp only [lastRegime]
  have hcast : (⟨n + 1 - 1, Nat.sub_lt (Nat.pos_of_ne_zero (Nat.succ_ne_zero n)) zero_lt_one⟩ :
      Fin (n + 1)) = Fin.last n := Fin.ext (by simp)
  rw [dite_eq_right (Nat.succ_ne_zero n), hcast, Fin.snoc_last]

private lemma prevRegime_snoc_castSucc {m n : ℕ} (i₀ : Fin m) (i_tail : Fin n → Fin m)
    (i_n : Fin m) (r : Fin n) :
    prevRegime i₀ (Fin.snoc i_tail i_n : Fin (n + 1) → Fin m) r.castSucc =
      prevRegime i₀ i_tail r := by
  dsimp only [prevRegime, Fin.val_castSucc]; split_ifs with h0
  · rfl
  · have hidx : (⟨r.1 - 1, by have := r.isLt; omega⟩ : Fin (n + 1)) =
        (⟨r.1 - 1, by have := r.isLt; omega⟩ : Fin n).castSucc := rfl
    rw [hidx, Fin.snoc_castSucc]

private lemma prevRegime_snoc_last {m n : ℕ} (i₀ : Fin m) (i_tail : Fin n → Fin m)
    (i_n : Fin m) :
    prevRegime i₀ (Fin.snoc i_tail i_n : Fin (n + 1) → Fin m) (Fin.last n) =
      lastRegime i₀ i_tail := by
  dsimp only [prevRegime, lastRegime, Fin.val_last]
  by_cases h0 : n = 0
  · simp [h0]
  · have hcast : (⟨n - 1, by omega⟩ : Fin (n + 1)) =
        (⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero h0) zero_lt_one⟩ : Fin n).castSucc := rfl
    rw [ite_eq_right h0, dite_eq_right h0, hcast, Fin.snoc_castSucc]

private lemma switchTrajWeight_snoc_of_traj {d m n : ℕ}
    (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ) (h : ℝ)
    (traj traj' : ℕ → PhaseSpace d) (i₀ : Fin m) (j i_tail : Fin n → Fin m) (j_n i_n : Fin m)
    (htraj : ∀ r ≤ n, traj' r = traj r) :
    switchTrajWeight Q h traj' i₀ (Fin.snoc j j_n : Fin (n + 1) → Fin m)
        (Fin.snoc i_tail i_n : Fin (n + 1) → Fin m) =
      switchTrajWeight Q h traj i₀ j i_tail *
        switchStepFactor Q h (traj n).1 (traj' (n + 1)).1 (lastRegime i₀ i_tail) j_n i_n := by
  dsimp only [switchTrajWeight]; rw [Fin.prod_univ_castSucc]; congr 1
  · exact Finset.prod_congr rfl fun r _ ↦ by
      rw [Fin.val_castSucc, htraj r.1 r.isLt.le, htraj (r.1 + 1) r.isLt,
        prevRegime_snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
  · rw [Fin.val_last, htraj n le_rfl, prevRegime_snoc_last, Fin.snoc_last, Fin.snoc_last]

private def snocEquivFin (n : ℕ) (α : Type*) : (Fin n → α) × α ≃ (Fin (n + 1) → α) where
  toFun p := Fin.snoc p.1 p.2
  invFun g := (Fin.init g, g (Fin.last n))
  left_inv _ := Prod.ext (by simp) (by simp)
  right_inv g := Fin.snoc_init_self g

private lemma sum_snoc_fin {n : ℕ} {α M : Type*} [Fintype α] [AddCommMonoid M]
    (f : (Fin (n + 1) → α) → M) :
    (∑ g : Fin (n + 1) → α, f g) = ∑ p : Fin n → α, ∑ x : α, f (Fin.snoc p x) := by
  rw [← Fintype.sum_equiv (snocEquivFin n α) (fun p ↦ f (snocEquivFin n α p)) f (fun _ ↦ rfl),
    Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ rfl

private lemma continuous_oneJumpIter {d : ℕ} {U_seq : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hU : ∀ r, ContDiff ℝ 2 (U_seq r)) (φ h : ℝ) (a : ℕ) (p₀ : PhaseSpace d) (r : ℕ) :
    Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ oneJumpIter U_seq φ h a q.1 q.2 p₀ r) := by
  have hb (k : ℕ) : Continuous (bStep (U_seq k) h) := continuous_bStep ((hU k).of_le one_le_two) h
  have h0 : Continuous (sebesHalf0 (d := d) h) := by
    change Continuous fun p : PhaseSpace d ↦ (p.1 + (h / 2) • p.2, p.2); fun_prop
  induction r with
  | zero => exact continuous_const
  | succ r ih =>
    change Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      if 2 * r = a then sebesStep10 (U_seq r) φ h q.1 q.2 (oneJumpIter U_seq φ h a q.1 q.2 p₀ r)
      else if 2 * r + 1 = a then
        sebesStep01 (U_seq r) φ h q.1 q.2 (oneJumpIter U_seq φ h a q.1 q.2 p₀ r)
      else sebesStep00 (U_seq r) h (oneJumpIter U_seq φ h a q.1 q.2 p₀ r))
    split_ifs
    · have heq : (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ sebesStep10 (U_seq r) φ h q.1 q.2
          (oneJumpIter U_seq φ h a q.1 q.2 p₀ r)) = fun q ↦ sebesHalf0 h (bStep (U_seq r) h
            (((oneJumpIter U_seq φ h a q.1 q.2 p₀ r).1 + (q.1 + Real.cos φ * (h / 2 - q.1)) •
              (oneJumpIter U_seq φ h a q.1 q.2 p₀ r).2 + (Real.sin φ * (h / 2 - q.1)) • q.2,
              Real.cos φ • (oneJumpIter U_seq φ h a q.1 q.2 p₀ r).2 + Real.sin φ • q.2))) :=
        funext fun q ↦ congrArg (sebesHalf0 h ∘ bStep (U_seq r) h)
          (eJumpStep_one_apply φ (h / 2) q.1 _ q.2)
      rw [heq]; exact h0.comp ((hb r).comp (by fun_prop))
    · have heq : (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ sebesStep01 (U_seq r) φ h q.1 q.2
          (oneJumpIter U_seq φ h a q.1 q.2 p₀ r)) = fun q ↦
            let p' := bStep (U_seq r) h (sebesHalf0 h (oneJumpIter U_seq φ h a q.1 q.2 p₀ r))
            (p'.1 + (q.1 + Real.cos φ * (h / 2 - q.1)) • p'.2 +
                (Real.sin φ * (h / 2 - q.1)) • q.2, Real.cos φ • p'.2 + Real.sin φ • q.2) :=
        funext fun q ↦ eJumpStep_one_apply φ (h / 2) q.1 _ q.2
      rw [heq]; have hp' := (hb r).comp (h0.comp ih); fun_prop
    · exact h0.comp ((hb r).comp (h0.comp ih))

private lemma measurable_oneJump_integrand {d m : ℕ}
    {U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ}
    (hU : ∀ k, ContDiff ℝ 2 (U k)) (hQm : ∀ i j, Measurable (fun x ↦ Q x i j))
    (φ h : ℝ) (a : ℕ) (p₀ : PhaseSpace d) (i₀ : Fin m) {n : ℕ}
    (j i_tail : Fin n → Fin m) {G : RegimeState d m → ℝ≥0∞} (hG : Measurable G) :
    Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (switchTrajWeight Q h (oneJumpIter (potSeq U j) φ h a q.1 q.2 p₀)
        i₀ j i_tail) *
        G (oneJumpIter (potSeq U j) φ h a q.1 q.2 p₀ n, lastRegime i₀ i_tail)) := by
  have hpot : ∀ r, ContDiff ℝ 2 (potSeq U j r) := fun r ↦ by
    by_cases hr : r < n <;> simp only [potSeq, hr, ↓reduceDIte]
    exacts [hU _, contDiff_const]
  have htraj : ∀ r, Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      oneJumpIter (potSeq U j) φ h a q.1 q.2 p₀ r) :=
    fun r ↦ (continuous_oneJumpIter hpot φ h a p₀ r).measurable
  refine (ENNReal.continuous_ofReal.measurable.comp (Finset.measurable_prod _ fun r _ ↦
    ((measurable_exp_smul_apply_local hQm (h / 2) _ _).comp (measurable_fst.comp (htraj r.1))).mul
      ((measurable_exp_smul_apply_local hQm (h / 2) _ _).comp
        (measurable_fst.comp (htraj (r.1 + 1)))))).mul
    (hG.comp ((htraj n).prodMk measurable_const))

private lemma lintegral_Ioo_gaussian_sum_pull {d m : ℕ} (h c : ℝ)
    {F : Fin m → Fin m → ℝ → EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (hF : ∀ j i', Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ F j i' q.1 q.2)) :
    ∫⁻ s in Set.Ioo 0 (h / 2), ∫⁻ z,
        (∑ j : Fin m, ∑ i' : Fin m, ENNReal.ofReal c * F j i' s z) ∂phaseGauss₁ d ∂volume =
      ∑ j : Fin m, ∑ i' : Fin m, ENNReal.ofReal c *
        ∫⁻ s in Set.Ioo 0 (h / 2), ∫⁻ z, F j i' s z ∂phaseGauss₁ d ∂volume := by
  have hlhs (s : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
      (∑ j : Fin m, ∑ i' : Fin m, ENNReal.ofReal c * F j i' s z) =
        ∑ p : Fin m × Fin m, ENNReal.ofReal c * F p.1 p.2 s z :=
    (Fintype.sum_prod_type fun p : Fin m × Fin m ↦ ENNReal.ofReal c * F p.1 p.2 s z).symm
  have hrhs : (∑ j : Fin m, ∑ i' : Fin m, ENNReal.ofReal c *
        ∫⁻ s in Set.Ioo 0 (h / 2), ∫⁻ z, F j i' s z ∂phaseGauss₁ d ∂volume) =
      ∑ p : Fin m × Fin m, ENNReal.ofReal c *
        ∫⁻ s in Set.Ioo 0 (h / 2), ∫⁻ z, F p.1 p.2 s z ∂phaseGauss₁ d ∂volume :=
    (Fintype.sum_prod_type fun p : Fin m × Fin m ↦ ENNReal.ofReal c *
      ∫⁻ s in Set.Ioo 0 (h / 2), ∫⁻ z, F p.1 p.2 s z ∂phaseGauss₁ d ∂volume).symm
  simp_rw [hlhs]
  rw [hrhs, lintegral_Ioo_phaseGauss₁_fintype_sum (h / 2) fun p ↦
    measurable_const.mul (hF p.1 p.2)]
  exact Finset.sum_congr rfl fun p _ ↦ by
    rw [setLIntegral_congr_fun measurableSet_Ioo fun s _ ↦
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- Interchange finite `Fintype` summation with double `(Ioo 0 t) × (Ioo 0 t)` Lebesgue
integration. -/
lemma lintegral_Ioo_Ioo_fintype_sum {ι : Type*} [Fintype ι] (t : ℝ)
    {F : ι → ℝ → ℝ → ℝ≥0∞} (hF : ∀ k, Measurable (fun q : ℝ × ℝ ↦ F k q.1 q.2)) :
    (∑ k : ι, ∫⁻ s₁ in Set.Ioo 0 t, ∫⁻ s₂ in Set.Ioo 0 t, F k s₁ s₂ ∂volume ∂volume) =
      ∫⁻ s₁ in Set.Ioo 0 t, ∫⁻ s₂ in Set.Ioo 0 t, (∑ k : ι, F k s₁ s₂) ∂volume ∂volume := by
  rw [← lintegral_finsetSum Finset.univ fun k _ ↦ (hF k).lintegral_prod_right']
  exact setLIntegral_congr_fun measurableSet_Ioo fun s₁ _ ↦ (lintegral_finsetSum Finset.univ
    fun k _ ↦ (hF k).comp (measurable_const.prodMk measurable_id)).symm

private lemma lintegral_Ioo_prod_swap_phaseGauss₂ {d : ℕ} (t : ℝ)
    {F : ℝ → PhaseSpace d → ℝ≥0∞} (hF : Measurable (Function.uncurry F)) :
    (∫⁻ z₁, ∫⁻ s₂ in Set.Ioo 0 t, ∫⁻ z₂, F s₂ (z₁, z₂) ∂phaseGauss₁ d ∂volume ∂phaseGauss₁ d) =
      ∫⁻ s₂ in Set.Ioo 0 t, ∫⁻ Z : PhaseSpace d, F s₂ Z ∂phaseGauss₂ d ∂volume := by
  have hm : Measurable (Function.uncurry fun z₁ s₂ ↦ ∫⁻ z₂, F s₂ (z₁, z₂) ∂phaseGauss₁ d) :=
    (hF.comp ((measurable_snd.comp measurable_fst).prodMk
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd))).lintegral_prod_right'
  have hs₂_fin : IsFiniteMeasure (volume.restrict (Set.Ioo 0 t)) := ⟨by simp⟩
  rw [lintegral_lintegral_swap hm.aemeasurable]
  exact setLIntegral_congr_fun measurableSet_Ioo fun s₂ _ ↦
    (lintegral_prod _ (hF.comp (measurable_const.prodMk measurable_id)).aemeasurable).symm

/-- Single-jump cell integral over half-step `a` along regime path `(j, i_tail)`. -/
@[expose] def oneJumpCell {d m : ℕ}
    (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ)
    (φ h lam : ℝ) (p₀ : PhaseSpace d) (i₀ : Fin m) (n a : ℕ)
    (j i_tail : Fin n → Fin m) (G : RegimeState d m → ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-lam * (n : ℝ) * h) * lam) *
    ∫⁻ s in Set.Ioo 0 (h / 2), ∫⁻ z,
      ENNReal.ofReal (switchTrajWeight Q h (oneJumpIter (potSeq U j) φ h a s z p₀) i₀ j i_tail) *
        G (oneJumpIter (potSeq U j) φ h a s z p₀ n, lastRegime i₀ i_tail)
          ∂phaseGauss₁ d ∂volume

/-- Definitional unfolding of `oneJumpCell`. -/
lemma oneJumpCell_def {d m : ℕ}
    (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ)
    (φ h lam : ℝ) (p₀ : PhaseSpace d) (i₀ : Fin m) (n a : ℕ)
    (j i_tail : Fin n → Fin m) (G : RegimeState d m → ℝ≥0∞) :
    oneJumpCell U Q φ h lam p₀ i₀ n a j i_tail G =
      ENNReal.ofReal (Real.exp (-lam * (n : ℝ) * h) * lam) *
        ∫⁻ s in Set.Ioo 0 (h / 2), ∫⁻ z,
          ENNReal.ofReal (switchTrajWeight Q h (oneJumpIter (potSeq U j) φ h a s z p₀)
            i₀ j i_tail) *
            G (oneJumpIter (potSeq U j) φ h a s z p₀ n, lastRegime i₀ i_tail)
              ∂phaseGauss₁ d ∂volume := rfl

/-- `n`-step zero-plus-single-jump lower bound for `(sebesKernel U Q hQm lam φ h)^n`. -/
lemma sebesKernel_pow_one_jump_bound {d m : ℕ}
    {U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ}
    (hU : ∀ k, ContDiff ℝ 2 (U k)) (hQm : ∀ i j, Measurable (fun x ↦ Q x i j))
    (hQ : IsMarkovSwitchingMatrix Q) {lam φ h : ℝ} (hlam : 0 < lam) (hh : 0 < h)
    (A : Finset ℕ) (p₀ : PhaseSpace d) (i₀ : Fin m) :
    ∀ (n : ℕ) {G : RegimeState d m → ℝ≥0∞}, Measurable G →
      (∑ j : Fin n → Fin m, ∑ i_tail : Fin n → Fin m,
        ENNReal.ofReal (Real.exp (-lam * (n : ℝ) * h) *
          switchTrajWeight Q h (noJumpIter (potSeq U j) h p₀) i₀ j i_tail) *
          G (noJumpIter (potSeq U j) h p₀ n, lastRegime i₀ i_tail)) +
      (∑ a ∈ A.filter (· < 2 * n), ∑ j : Fin n → Fin m, ∑ i_tail : Fin n → Fin m,
        oneJumpCell U Q φ h lam p₀ i₀ n a j i_tail G) ≤
        ∫⁻ z', G z' ∂((sebesKernel U Q hQm lam φ h ^ n) (p₀, i₀)) := by
  intro n; induction n with
  | zero =>
    intro G _
    have h0 : (sebesKernel U Q hQm lam φ h ^ 0 : Kernel (RegimeState d m) (RegimeState d m))
        (p₀, i₀) = Measure.dirac (p₀, i₀) := by rw [pow_zero, Kernel.one_def, Kernel.id_apply]
    rw [h0, lintegral_dirac]; simp [oneJumpCell, switchTrajWeight, noJumpIter, lastRegime]
  | succ n ih =>
    intro G hG
    let κ := sebesKernel U Q hQm lam φ h
    let G' : RegimeState d m → ℝ≥0∞ := fun z ↦ ∫⁻ z', G z' ∂κ z
    rw [show ∫⁻ z', G z' ∂((κ ^ (n + 1)) (p₀, i₀)) = ∫⁻ z, G' z ∂((κ ^ n) (p₀, i₀)) from by
      rw [Nat.add_comm n 1, Kernel.pow_add κ 1 n, pow_one, Kernel.lintegral_comp _ _ _ hG]]
    have hih := ih (G := G') (hG.lintegral_kernel (κ := κ))
    have hexp_succ : Real.exp (-lam * ((n + 1 : ℕ) : ℝ) * h) =
        Real.exp (-lam * (n : ℝ) * h) * Real.exp (-lam * h) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    have h1_prop : ∀ a ∈ A.filter (· < 2 * n), ∀ (j i_tail : Fin n → Fin m),
        ∑ j_n : Fin m, ∑ i_n : Fin m,
          oneJumpCell U Q φ h lam p₀ i₀ (n + 1) a (Fin.snoc j j_n) (Fin.snoc i_tail i_n) G ≤
          oneJumpCell U Q φ h lam p₀ i₀ n a j i_tail G' := by
      intro a ha j i_tail
      have ha_lt : a < 2 * n := (Finset.mem_filter.mp ha).2
      have hmono : ENNReal.ofReal (Real.exp (-lam * (n : ℝ) * h) * lam) *
            ∫⁻ s in Set.Ioo 0 (h / 2), ∫⁻ z,
              ENNReal.ofReal (switchTrajWeight Q h (oneJumpIter (potSeq U j) φ h a s z p₀)
                i₀ j i_tail) *
                (∑ j_n : Fin m, ∑ i_n : Fin m, ENNReal.ofReal (Real.exp (-lam * h) *
                  switchStepFactor Q h (oneJumpIter (potSeq U j) φ h a s z p₀ n).1
                    (sebesStep00 (U j_n) h (oneJumpIter (potSeq U j) φ h a s z p₀ n)).1
                    (lastRegime i₀ i_tail) j_n i_n) *
                  G (sebesStep00 (U j_n) h (oneJumpIter (potSeq U j) φ h a s z p₀ n), i_n))
              ∂phaseGauss₁ d ∂volume ≤ oneJumpCell U Q φ h lam p₀ i₀ n a j i_tail G' := by
        dsimp only [oneJumpCell]; gcongr with s z
        exact lintegral_sebesKernel_step_zero_ge hQm hQ hlam hh _ _ hG
      refine le_trans (le_of_eq ?_) hmono
      have hpt (s : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
          ENNReal.ofReal (switchTrajWeight Q h (oneJumpIter (potSeq U j) φ h a s z p₀)
              i₀ j i_tail) *
            (∑ j_n : Fin m, ∑ i_n : Fin m, ENNReal.ofReal (Real.exp (-lam * h) *
              switchStepFactor Q h (oneJumpIter (potSeq U j) φ h a s z p₀ n).1
                (sebesStep00 (U j_n) h (oneJumpIter (potSeq U j) φ h a s z p₀ n)).1
                (lastRegime i₀ i_tail) j_n i_n) *
              G (sebesStep00 (U j_n) h (oneJumpIter (potSeq U j) φ h a s z p₀ n), i_n)) =
          ∑ j_n : Fin m, ∑ i_n : Fin m, ENNReal.ofReal (Real.exp (-lam * h)) *
            (ENNReal.ofReal (switchTrajWeight Q h (oneJumpIter (potSeq U (Fin.snoc j j_n)) φ h a
                s z p₀) i₀ (Fin.snoc j j_n) (Fin.snoc i_tail i_n)) *
              G (oneJumpIter (potSeq U (Fin.snoc j j_n)) φ h a s z p₀ (n + 1),
                lastRegime i₀ (Fin.snoc i_tail i_n))) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j_n _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i_n _ ↦ ?_
        have hstep_n : oneJumpIter (potSeq U (Fin.snoc j j_n)) φ h a s z p₀ (n + 1) =
            sebesStep00 (U j_n) h (oneJumpIter (potSeq U j) φ h a s z p₀ n) := by
          rw [oneJumpIter, ite_eq_right (by omega), ite_eq_right (by omega),
            potSeq_snoc_self, oneJumpIter_snoc U φ h a s z p₀ j j_n n le_rfl]
        have hsw_n := switchTrajWeight_snoc_of_traj Q h (oneJumpIter (potSeq U j) φ h a s z p₀)
          (oneJumpIter (potSeq U (Fin.snoc j j_n)) φ h a s z p₀) i₀ j i_tail j_n i_n
          (oneJumpIter_snoc U φ h a s z p₀ j j_n)
        rw [hstep_n] at hsw_n; rw [hsw_n, hstep_n, lastRegime_snoc,
          ENNReal.ofReal_mul (switchTrajWeight_nonneg hQ hh.le _ i₀ j i_tail),
          ENNReal.ofReal_mul (Real.exp_pos _).le]; ring
      simp_rw [hpt]; dsimp only [oneJumpCell]
      rw [lintegral_Ioo_gaussian_sum_pull h (Real.exp (-lam * h)) fun j_n i_n ↦
        measurable_oneJump_integrand hU hQm φ h a p₀ i₀ (Fin.snoc j j_n) (Fin.snoc i_tail i_n) hG,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun j_n _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i_n _ ↦ by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le hlam.le),
            show (Real.exp (-lam * (n : ℝ) * h) * lam) * Real.exp (-lam * h) =
              Real.exp (-lam * ((n + 1 : ℕ) : ℝ) * h) * lam by rw [hexp_succ]; ring]
    have h0_prop (j i_tail : Fin n → Fin m) :
        (∑ j_n : Fin m, ∑ i_n : Fin m, ENNReal.ofReal (Real.exp (-lam * ((n + 1 : ℕ) : ℝ) * h) *
            switchTrajWeight Q h (noJumpIter (potSeq U (Fin.snoc j j_n)) h p₀) i₀
              (Fin.snoc j j_n) (Fin.snoc i_tail i_n)) *
            G (noJumpIter (potSeq U (Fin.snoc j j_n)) h p₀ (n + 1),
              lastRegime i₀ (Fin.snoc i_tail i_n))) +
        (if 2 * n ∈ A then ∑ j_n : Fin m, ∑ i_n : Fin m,
            oneJumpCell U Q φ h lam p₀ i₀ (n + 1) (2 * n)
              (Fin.snoc j j_n) (Fin.snoc i_tail i_n) G else 0) +
        (if 2 * n + 1 ∈ A then ∑ j_n : Fin m, ∑ i_n : Fin m,
            oneJumpCell U Q φ h lam p₀ i₀ (n + 1) (2 * n + 1)
              (Fin.snoc j j_n) (Fin.snoc i_tail i_n) G else 0) ≤
          ENNReal.ofReal (Real.exp (-lam * (n : ℝ) * h) *
            switchTrajWeight Q h (noJumpIter (potSeq U j) h p₀) i₀ j i_tail) *
            G' (noJumpIter (potSeq U j) h p₀ n, lastRegime i₀ i_tail) := by
      let w₀ := switchTrajWeight Q h (noJumpIter (potSeq U j) h p₀) i₀ j i_tail
      let c₀ := ENNReal.ofReal (Real.exp (-lam * (n : ℝ) * h) * w₀)
      have hw₀_nn : 0 ≤ w₀ := switchTrajWeight_nonneg hQ hh.le _ i₀ j i_tail
      have hst := mul_le_mul_right (lintegral_sebesKernel_step_ge (U := U) (φ := φ) hQm hQ hlam hh
        (noJumpIter (potSeq U j) h p₀ n) (lastRegime i₀ i_tail) (2 * n) (2 * n + 1) A hG) c₀
      refine le_trans (le_of_eq ?_) hst; rw [mul_add, mul_add]
      have hpull_br : ∀ (b : ℕ) (step : Fin m → ℝ → EuclideanSpace ℝ (Fin d) → PhaseSpace d),
          (∀ j_n s z,
            oneJumpIter (potSeq U (Fin.snoc j j_n)) φ h b s z p₀ (n + 1) = step j_n s z) →
          (∀ j_n s z r, r ≤ n →
            oneJumpIter (potSeq U (Fin.snoc j j_n)) φ h b s z p₀ r =
              noJumpIter (potSeq U j) h p₀ r) →
          (if b ∈ A then ∑ j_n : Fin m, ∑ i_n : Fin m,
            oneJumpCell U Q φ h lam p₀ i₀ (n + 1) b (Fin.snoc j j_n) (Fin.snoc i_tail i_n) G
          else 0) = c₀ * (if b ∈ A then ∑ j_n : Fin m, ∑ i_n : Fin m,
            ENNReal.ofReal (Real.exp (-lam * h) * lam) *
              ∫⁻ s in Set.Ioo 0 (h / 2), ∫⁻ z,
                ENNReal.ofReal (switchStepFactor Q h (noJumpIter (potSeq U j) h p₀ n).1
                  (step j_n s z).1 (lastRegime i₀ i_tail) j_n i_n) *
                  G (step j_n s z, i_n) ∂phaseGauss₁ d ∂volume else 0) := by
        intro b step hstep hpref; by_cases hb : b ∈ A
        · simp only [hb, ↓reduceIte, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j_n _ ↦ Finset.sum_congr rfl fun i_n _ ↦ ?_
          have hcoef : ENNReal.ofReal (Real.exp (-lam * ((n + 1 : ℕ) : ℝ) * h) * lam) *
              ENNReal.ofReal w₀ = c₀ * ENNReal.ofReal (Real.exp (-lam * h) * lam) := by
            dsimp only [c₀]; rw [← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le hlam.le),
              ← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le hw₀_nn)]
            congr 1; rw [hexp_succ]; ring
          dsimp only [oneJumpCell]
          rw [← mul_assoc c₀, ← hcoef, mul_assoc (ENNReal.ofReal _),
            ← lintegral_const_mul' (ENNReal.ofReal w₀) _ ENNReal.ofReal_ne_top]
          refine congrArg _ (setLIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_)
          rw [← lintegral_const_mul' (ENNReal.ofReal w₀) _ ENNReal.ofReal_ne_top]
          refine lintegral_congr fun z ↦ ?_
          have hsw := switchTrajWeight_snoc_of_traj Q h (noJumpIter (potSeq U j) h p₀)
            (oneJumpIter (potSeq U (Fin.snoc j j_n)) φ h b s z p₀) i₀ j i_tail j_n i_n
            (hpref j_n s z)
          rw [hstep j_n s z] at hsw
          rw [hsw, hstep j_n s z, lastRegime_snoc, ← mul_assoc, ← ENNReal.ofReal_mul hw₀_nn]
        · simp [hb]
      congr 1
      · congr 1
        · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j_n _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i_n _ ↦ ?_
          have hst0 : noJumpIter (potSeq U (Fin.snoc j j_n)) h p₀ (n + 1) =
              sebesStep00 (U j_n) h (noJumpIter (potSeq U j) h p₀ n) := by
            rw [noJumpIter, potSeq_snoc_self, noJumpIter_snoc U h p₀ j j_n n le_rfl]
          have hsw0 := switchTrajWeight_snoc_of_traj Q h (noJumpIter (potSeq U j) h p₀)
            (noJumpIter (potSeq U (Fin.snoc j j_n)) h p₀) i₀ j i_tail j_n i_n
            (noJumpIter_snoc U h p₀ j j_n)
          rw [hst0] at hsw0; dsimp only [c₀]
          rw [hsw0, hst0, lastRegime_snoc, ← mul_assoc (ENNReal.ofReal _)]
          congr 1; rw [← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le hw₀_nn)]
          congr 1; dsimp only [w₀]; rw [hexp_succ]; ring
        · exact hpull_br (2 * n) (fun j_n s z ↦ sebesStep10 (U j_n) φ h s z
            (noJumpIter (potSeq U j) h p₀ n))
            (fun j_n s z ↦ by rw [oneJumpIter, ite_eq_left rfl, potSeq_snoc_self,
              oneJumpIter_snoc U φ h (2 * n) s z p₀ j j_n n le_rfl,
              oneJumpIter_eq_noJumpIter_of_ge _ φ h s z p₀ n le_rfl])
            fun j_n s z r hr ↦ by rw [oneJumpIter_snoc U φ h (2 * n) s z p₀ j j_n r hr,
              oneJumpIter_eq_noJumpIter_of_ge _ φ h s z p₀ r (by omega)]
      · exact hpull_br (2 * n + 1) (fun j_n s z ↦ sebesStep01 (U j_n) φ h s z
          (noJumpIter (potSeq U j) h p₀ n))
          (fun j_n s z ↦ by rw [oneJumpIter, ite_eq_right (by omega), ite_eq_left rfl,
            potSeq_snoc_self, oneJumpIter_snoc U φ h (2 * n + 1) s z p₀ j j_n n le_rfl,
            oneJumpIter_eq_noJumpIter_of_ge _ φ h s z p₀ n (Nat.le_succ _)])
          fun j_n s z r hr ↦ by rw [oneJumpIter_snoc U φ h (2 * n + 1) s z p₀ j j_n r hr,
            oneJumpIter_eq_noJumpIter_of_ge _ φ h s z p₀ r (by omega)]
    have hsplit_sum (F : ℕ → ℝ≥0∞) : (∑ a ∈ A.filter (· < 2 * (n + 1)), F a) =
        (∑ a ∈ A.filter (· < 2 * n), F a) + (if 2 * n ∈ A then F (2 * n) else 0) +
          (if 2 * n + 1 ∈ A then F (2 * n + 1) else 0) := by
      have hfilt (M : ℕ) : A.filter (· < M) = (Finset.range M).filter (· ∈ A) := by
        ext; simp [and_comm]
      rw [hfilt, hfilt, Finset.sum_filter, Finset.sum_filter,
        show 2 * (n + 1) = 2 * n + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ]
    have hreidx (F : (Fin (n + 1) → Fin m) → (Fin (n + 1) → Fin m) → ℝ≥0∞) :
        (∑ j : Fin (n + 1) → Fin m, ∑ i_tail : Fin (n + 1) → Fin m, F j i_tail) =
          ∑ j : Fin n → Fin m, ∑ i_tail : Fin n → Fin m, ∑ j_n : Fin m, ∑ i_n : Fin m,
            F (Fin.snoc j j_n) (Fin.snoc i_tail i_n) := by
      rw [sum_snoc_fin]; exact Finset.sum_congr rfl fun j _ ↦ by
        simp_rw [sum_snoc_fin (n := n) (α := Fin m)]; exact Finset.sum_comm
    have h1_sum : (∑ a ∈ A.filter (· < 2 * n), ∑ j : Fin (n + 1) → Fin m,
          ∑ i_tail : Fin (n + 1) → Fin m, oneJumpCell U Q φ h lam p₀ i₀ (n + 1) a j i_tail G) ≤
        ∑ a ∈ A.filter (· < 2 * n), ∑ j : Fin n → Fin m, ∑ i_tail : Fin n → Fin m,
          oneJumpCell U Q φ h lam p₀ i₀ n a j i_tail G' :=
      Finset.sum_le_sum fun a ha ↦ (hreidx _).trans_le
        (Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i_tail _ ↦ h1_prop a ha j i_tail)
    have h0_sum :
        (∑ j : Fin n → Fin m, ∑ i_tail : Fin n → Fin m,
          ((∑ j_n : Fin m, ∑ i_n : Fin m, ENNReal.ofReal (Real.exp (-lam * ((n + 1 : ℕ) : ℝ) * h) *
              switchTrajWeight Q h (noJumpIter (potSeq U (Fin.snoc j j_n)) h p₀) i₀
                (Fin.snoc j j_n) (Fin.snoc i_tail i_n)) *
              G (noJumpIter (potSeq U (Fin.snoc j j_n)) h p₀ (n + 1),
                lastRegime i₀ (Fin.snoc i_tail i_n))) +
          (if 2 * n ∈ A then ∑ j_n : Fin m, ∑ i_n : Fin m,
              oneJumpCell U Q φ h lam p₀ i₀ (n + 1) (2 * n)
                (Fin.snoc j j_n) (Fin.snoc i_tail i_n) G else 0) +
          (if 2 * n + 1 ∈ A then ∑ j_n : Fin m, ∑ i_n : Fin m,
              oneJumpCell U Q φ h lam p₀ i₀ (n + 1) (2 * n + 1)
                (Fin.snoc j j_n) (Fin.snoc i_tail i_n) G else 0))) ≤
        ∑ j : Fin n → Fin m, ∑ i_tail : Fin n → Fin m,
          ENNReal.ofReal (Real.exp (-lam * (n : ℝ) * h) *
            switchTrajWeight Q h (noJumpIter (potSeq U j) h p₀) i₀ j i_tail) *
            G' (noJumpIter (potSeq U j) h p₀ n, lastRegime i₀ i_tail) :=
      Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i_tail _ ↦ h0_prop j i_tail
    simp_rw [Finset.sum_add_distrib] at h0_sum
    have hsum_ite (P : Prop) [Decidable P] (f : (Fin n → Fin m) → (Fin n → Fin m) → ℝ≥0∞) :
        (if P then ∑ j : Fin n → Fin m, ∑ i_tail : Fin n → Fin m, f j i_tail else 0) =
          ∑ j : Fin n → Fin m, ∑ i_tail : Fin n → Fin m, if P then f j i_tail else 0 := by
      split_ifs <;> simp
    rw [← hsum_ite (2 * n ∈ A), ← hsum_ite (2 * n + 1 ∈ A)] at h0_sum
    have hbranch (b : ℕ) :
        (if b ∈ A then ∑ j : Fin (n + 1) → Fin m, ∑ i_tail : Fin (n + 1) → Fin m,
            oneJumpCell U Q φ h lam p₀ i₀ (n + 1) b j i_tail G else 0) =
          if b ∈ A then ∑ j : Fin n → Fin m, ∑ i_tail : Fin n → Fin m,
            ∑ j_n : Fin m, ∑ i_n : Fin m,
              oneJumpCell U Q φ h lam p₀ i₀ (n + 1) b
                (Fin.snoc j j_n) (Fin.snoc i_tail i_n) G else 0 := by
      split_ifs <;> [exact hreidx _; rfl]
    rw [hsplit_sum, hbranch (2 * n), hbranch (2 * n + 1), hreidx]
    exact (le_trans (le_of_eq (by ac_rfl)) (add_le_add h0_sum h1_sum)).trans hih

/-- Prefix agreement between `oneJumpIter` on stage 1 and concatenated two-jump `ebeIter`. -/
lemma oneJumpIter_append_left {d m : ℕ} (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (φ h : ℝ) {K₁ K₂ a₁ a₂ : ℕ} (_ha₁ : a₁ < 2 * K₁) (ha₂ : 2 * K₁ ≤ a₂)
    (s₁ s₂ : ℝ) (Z : PhaseSpace d) (p₀ : PhaseSpace d)
    (j₁ : Fin K₁ → Fin m) (j₂ : Fin K₂ → Fin m) :
    ∀ r ≤ K₁, oneJumpIter (potSeq U j₁) φ h a₁ s₁ Z.1 p₀ r =
      ebeIter (U ∘ Fin.addCases j₁ j₂) φ h a₁ a₂ s₁ s₂ Z p₀ r := by
  intro r hr; induction r with
  | zero => rw [oneJumpIter, ebeIter_zero]
  | succ r ih =>
    have hr1 : r < K₁ := hr; have hrK : r < K₁ + K₂ := by omega
    rw [ebeIter_succ_lt (hk := hrK), ← ih (by omega), oneJumpIter]
    have hpot : potSeq U j₁ r = (U ∘ Fin.addCases j₁ j₂) ⟨r, hrK⟩ := by
      simp only [potSeq, hr1, ↓reduceDIte, Function.comp_apply]
      rw [show (⟨r, hrK⟩ : Fin (K₁ + K₂)) = Fin.castAdd K₂ ⟨r, hr1⟩ from rfl,
        Fin.addCases_left]
    rw [hpot, eHalfStep_def, eHalfStep_def]
    simp only [sebesStep10, sebesStep01, sebesStep00, sebesHalf1, sebesHalf0]
    split_ifs <;> first | rfl | omega

/-- Suffix agreement between `oneJumpIter` on stage 2 and concatenated two-jump `ebeIter`. -/
lemma oneJumpIter_append_right {d m : ℕ} (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (φ h : ℝ) {K₁ K₂ a₁ a₂' : ℕ} (ha₁ : a₁ < 2 * K₁) (_ha₂' : a₂' < 2 * K₂)
    (s₁ s₂ : ℝ) (Z : PhaseSpace d) (p₀ : PhaseSpace d)
    (j₁ : Fin K₁ → Fin m) (j₂ : Fin K₂ → Fin m) :
    ∀ r ≤ K₂,
      oneJumpIter (potSeq U j₂) φ h a₂' s₂ Z.2
          (oneJumpIter (potSeq U j₁) φ h a₁ s₁ Z.1 p₀ K₁) r =
        ebeIter (U ∘ Fin.addCases j₁ j₂) φ h a₁ (2 * K₁ + a₂') s₁ s₂ Z p₀ (K₁ + r) := by
  intro r hr; induction r with
  | zero =>
    rw [Nat.add_zero, oneJumpIter]
    exact oneJumpIter_append_left U φ h ha₁ (Nat.le_add_right _ _) s₁ s₂ Z p₀ j₁ j₂ K₁ le_rfl
  | succ r ih =>
    have hr2 : r < K₂ := hr; have hrK : K₁ + r < K₁ + K₂ := by omega
    rw [show K₁ + (r + 1) = (K₁ + r) + 1 by omega, ebeIter_succ_lt (hk := hrK),
      ← ih (by omega), oneJumpIter]
    have hpot : potSeq U j₂ r = (U ∘ Fin.addCases j₁ j₂) ⟨K₁ + r, hrK⟩ := by
      simp only [potSeq, hr2, ↓reduceDIte, Function.comp_apply]
      rw [show (⟨K₁ + r, hrK⟩ : Fin (K₁ + K₂)) = Fin.natAdd K₁ ⟨r, hr2⟩ from rfl,
        Fin.addCases_right]
    rw [hpot, eHalfStep_def, eHalfStep_def]
    simp only [sebesStep10, sebesStep01, sebesStep00, sebesHalf1, sebesHalf0]
    split_ifs <;> first | rfl | omega

private lemma prevRegime_addCases_left {m K₁ K₂ : ℕ} (i₀ : Fin m)
    (i_tail₁ : Fin K₁ → Fin m) (i_tail₂ : Fin K₂ → Fin m) (r : Fin K₁) :
    prevRegime i₀ (Fin.addCases i_tail₁ i_tail₂) (Fin.castAdd K₂ r) =
      prevRegime i₀ i_tail₁ r := by
  dsimp only [prevRegime, Fin.val_castAdd]; split_ifs with h0
  · rfl
  · have hcast : (⟨r.1 - 1, by have := r.isLt; omega⟩ : Fin (K₁ + K₂)) =
        Fin.castAdd K₂ ⟨r.1 - 1, by have := r.isLt; omega⟩ := rfl
    rw [hcast, Fin.addCases_left]

private lemma prevRegime_addCases_right {m K₁ K₂ : ℕ} (i₀ : Fin m)
    (i_tail₁ : Fin K₁ → Fin m) (i_tail₂ : Fin K₂ → Fin m) (r : Fin K₂) :
    prevRegime i₀ (Fin.addCases i_tail₁ i_tail₂) (Fin.natAdd K₁ r) =
      prevRegime (lastRegime i₀ i_tail₁) i_tail₂ r := by
  dsimp only [prevRegime, lastRegime, Fin.val_natAdd]
  by_cases hr0 : r.1 = 0
  · rcases Nat.eq_zero_or_pos K₁ with rfl | hK
    · simp [hr0]
    · have hcast : (⟨K₁ + r.1 - 1, by have := r.isLt; omega⟩ : Fin (K₁ + K₂)) =
          Fin.castAdd K₂ ⟨K₁ - 1, Nat.sub_lt hK zero_lt_one⟩ := Fin.ext (by simp [hr0])
      rw [ite_eq_right (by omega), dite_eq_right hK.ne', hcast, Fin.addCases_left]
      simp only [hr0, ↓reduceIte]
  · have hcast : (⟨K₁ + r.1 - 1, by have := r.isLt; omega⟩ : Fin (K₁ + K₂)) =
        Fin.natAdd K₁ ⟨r.1 - 1, by have := r.isLt; omega⟩ := Fin.ext (by simp; omega)
    rw [ite_eq_right (by omega), ite_eq_right hr0, hcast, Fin.addCases_right]

private lemma switchTrajWeight_append {d m : ℕ}
    (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ)
    (φ h : ℝ) {K₁ K₂ a₁ a₂' : ℕ} (ha₁ : a₁ < 2 * K₁) (ha₂' : a₂' < 2 * K₂)
    (s₁ s₂ : ℝ) (Z : PhaseSpace d) (p₀ : PhaseSpace d) (i₀ : Fin m)
    (j₁ i_tail₁ : Fin K₁ → Fin m) (j₂ i_tail₂ : Fin K₂ → Fin m) :
    switchTrajWeight Q h (ebeIter (U ∘ Fin.addCases j₁ j₂) φ h a₁ (2 * K₁ + a₂') s₁ s₂ Z p₀)
        i₀ (Fin.addCases j₁ j₂) (Fin.addCases i_tail₁ i_tail₂) =
      switchTrajWeight Q h (oneJumpIter (potSeq U j₁) φ h a₁ s₁ Z.1 p₀) i₀ j₁ i_tail₁ *
        switchTrajWeight Q h (oneJumpIter (potSeq U j₂) φ h a₂' s₂ Z.2
          (oneJumpIter (potSeq U j₁) φ h a₁ s₁ Z.1 p₀ K₁))
          (lastRegime i₀ i_tail₁) j₂ i_tail₂ := by
  dsimp only [switchTrajWeight]; rw [Fin.prod_univ_add]; congr 1
  · exact Finset.prod_congr rfl fun r _ ↦ by
      rw [Fin.val_castAdd, Fin.addCases_left, Fin.addCases_left, prevRegime_addCases_left,
        oneJumpIter_append_left U φ h ha₁ (Nat.le_add_right _ _) s₁ s₂ Z p₀ j₁ j₂ r.1
          r.isLt.le,
        oneJumpIter_append_left U φ h ha₁ (Nat.le_add_right _ _) s₁ s₂ Z p₀ j₁ j₂ (r.1 + 1)
          r.isLt]
  · exact Finset.prod_congr rfl fun r _ ↦ by
      rw [Fin.val_natAdd, Fin.addCases_right, Fin.addCases_right, prevRegime_addCases_right,
        oneJumpIter_append_right U φ h ha₁ ha₂' s₁ s₂ Z p₀ j₁ j₂ r.1 r.isLt.le,
        oneJumpIter_append_right U φ h ha₁ ha₂' s₁ s₂ Z p₀ j₁ j₂ (r.1 + 1) r.isLt, Nat.add_assoc]

/-- Concatenation law for `lastRegime` across `Fin.addCases` when `0 < K₂`. -/
lemma lastRegime_append {m K₁ K₂ : ℕ} (hK₂ : 0 < K₂) (i₀ : Fin m)
    (i_tail₁ : Fin K₁ → Fin m) (i_tail₂ : Fin K₂ → Fin m) :
    lastRegime i₀ (Fin.addCases i_tail₁ i_tail₂) =
      lastRegime (lastRegime i₀ i_tail₁) i_tail₂ := by
  dsimp only [lastRegime]
  simp only [show ¬ (K₁ + K₂ = 0) by omega, hK₂.ne', ↓reduceDIte]
  have hcast : (⟨K₁ + K₂ - 1, by omega⟩ : Fin (K₁ + K₂)) =
      Fin.natAdd K₁ ⟨K₂ - 1, Nat.sub_lt hK₂ zero_lt_one⟩ := Fin.ext (by simp; omega)
  rw [hcast, Fin.addCases_right]

/-- Joint continuity of `((s₁, s₂), Z) ↦ ebeIter U_seq φ h a₁ a₂ s₁ s₂ Z p₀ r` for `r ≤ K`. -/
lemma continuous_ebeIter_joint_le {d K a₁ a₂ : ℕ}
    {U_seq : Fin K → EuclideanSpace ℝ (Fin d) → ℝ} (hU : ∀ k, ContDiff ℝ 2 (U_seq k))
    (φ h : ℝ) (p₀ : PhaseSpace d) : ∀ r ≤ K,
    Continuous (fun q : (ℝ × ℝ) × PhaseSpace d ↦
      ebeIter U_seq φ h a₁ a₂ q.1.1 q.1.2 q.2 p₀ r) := by
  have hstep : ∀ (a : ℕ) {f : (ℝ × ℝ) × PhaseSpace d → PhaseSpace d}, Continuous f →
      Continuous (fun q ↦ eHalfStep a a₁ a₂ φ h q.1.1 q.1.2 q.2 (f q)) := fun a f hf ↦ by
    have heq : (fun q : (ℝ × ℝ) × PhaseSpace d ↦ eHalfStep a a₁ a₂ φ h q.1.1 q.1.2 q.2 (f q)) =
        fun q ↦ if a = a₁ then ((f q).1 + (q.1.1 + Real.cos φ * (h / 2 - q.1.1)) • (f q).2 +
            (Real.sin φ * (h / 2 - q.1.1)) • q.2.1, Real.cos φ • (f q).2 + Real.sin φ • q.2.1)
          else if a = a₂ then ((f q).1 + (q.1.2 + Real.cos φ * (h / 2 - q.1.2)) • (f q).2 +
            (Real.sin φ * (h / 2 - q.1.2)) • q.2.2, Real.cos φ • (f q).2 + Real.sin φ • q.2.2)
          else ((f q).1 + (h / 2) • (f q).2, (f q).2) := by
      ext1 q; rw [eHalfStep_def]; split_ifs <;> simp only [eJumpStep_one_apply]
    rw [heq]; split_ifs <;> fun_prop
  intro r hr; induction r with
  | zero =>
    rw [show (fun q : (ℝ × ℝ) × PhaseSpace d ↦ ebeIter U_seq φ h a₁ a₂ q.1.1 q.1.2 q.2 p₀ 0) =
      fun _ ↦ p₀ from funext fun _ ↦ ebeIter_zero _ _ _ _ _ _ _ _ _]; exact continuous_const
  | succ r ih =>
    simp_rw [ebeIter_succ_lt (hk := hr)]
    exact hstep (2 * r + 1) ((continuous_bStep ((hU ⟨r, hr⟩).of_le one_le_two) h).comp
      (hstep (2 * r) (ih (Nat.le_of_succ_le hr))))

/-- Weighted two-jump `[SEBES]` integrand evaluated at jump offsets `(s₁, s₂)` and Gaussian
refreshments `Z : PhaseSpace d`. -/
@[expose] def twoJumpDensity {d m K₁ K₂ : ℕ}
    (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ)
    (φ h : ℝ) (p₀ : PhaseSpace d) (i₀ : Fin m) (a₁ a₂' : ℕ)
    (j₁ i_tail₁ : Fin K₁ → Fin m) (j₂ i_tail₂ : Fin K₂ → Fin m)
    (G : RegimeState d m → ℝ≥0∞) (s₁ s₂ : ℝ) (Z : PhaseSpace d) : ℝ≥0∞ :=
  ENNReal.ofReal (switchTrajWeight Q h (ebeIter (U ∘ Fin.addCases j₁ j₂) φ h a₁
    (2 * K₁ + a₂') s₁ s₂ Z p₀) i₀ (Fin.addCases j₁ j₂) (Fin.addCases i_tail₁ i_tail₂)) *
    G (phiMap (U ∘ Fin.addCases j₁ j₂) φ h a₁ (2 * K₁ + a₂') s₁ s₂ p₀ Z,
      lastRegime i₀ (Fin.addCases i_tail₁ i_tail₂))

/-- Definitional unfolding of `twoJumpDensity`. -/
lemma twoJumpDensity_def {d m K₁ K₂ : ℕ}
    (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ)
    (φ h : ℝ) (p₀ : PhaseSpace d) (i₀ : Fin m) (a₁ a₂' : ℕ)
    (j₁ i_tail₁ : Fin K₁ → Fin m) (j₂ i_tail₂ : Fin K₂ → Fin m)
    (G : RegimeState d m → ℝ≥0∞) (s₁ s₂ : ℝ) (Z : PhaseSpace d) :
    twoJumpDensity U Q φ h p₀ i₀ a₁ a₂' j₁ i_tail₁ j₂ i_tail₂ G s₁ s₂ Z =
      ENNReal.ofReal (switchTrajWeight Q h (ebeIter (U ∘ Fin.addCases j₁ j₂) φ h a₁
        (2 * K₁ + a₂') s₁ s₂ Z p₀) i₀ (Fin.addCases j₁ j₂) (Fin.addCases i_tail₁ i_tail₂)) *
        G (phiMap (U ∘ Fin.addCases j₁ j₂) φ h a₁ (2 * K₁ + a₂') s₁ s₂ p₀ Z,
          lastRegime i₀ (Fin.addCases i_tail₁ i_tail₂)) := rfl

/-- Joint measurability of `twoJumpDensity` in `((s₁, s₂), Z)`. -/
lemma measurable_twoJumpDensity {d m K₁ K₂ : ℕ}
    {U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ}
    (hU : ∀ k, ContDiff ℝ 2 (U k)) (hQm : ∀ i j, Measurable (fun x ↦ Q x i j))
    (φ h : ℝ) (p₀ : PhaseSpace d) (i₀ : Fin m) (a₁ a₂' : ℕ)
    (j₁ i_tail₁ : Fin K₁ → Fin m) (j₂ i_tail₂ : Fin K₂ → Fin m)
    {G : RegimeState d m → ℝ≥0∞} (hG : Measurable G) :
    Measurable (fun q : (ℝ × ℝ) × PhaseSpace d ↦
      twoJumpDensity U Q φ h p₀ i₀ a₁ a₂' j₁ i_tail₁ j₂ i_tail₂ G q.1.1 q.1.2 q.2) := by
  have hΦ_m : ∀ r ≤ K₁ + K₂, Measurable (fun q : (ℝ × ℝ) × PhaseSpace d ↦
      ebeIter (U ∘ Fin.addCases j₁ j₂) φ h a₁ (2 * K₁ + a₂') q.1.1 q.1.2 q.2 p₀ r) :=
    fun r hr ↦ (continuous_ebeIter_joint_le (fun k ↦ hU _) φ h p₀ r hr).measurable
  simp_rw [twoJumpDensity, switchTrajWeight, switchStepFactor, phiMap_apply]
  refine (ENNReal.continuous_ofReal.measurable.comp (Finset.measurable_prod _ fun r _ ↦
    ((measurable_exp_smul_apply_local hQm (h / 2) _ _).comp (measurable_fst.comp
      (hΦ_m r.1 r.isLt.le))).mul ((measurable_exp_smul_apply_local hQm (h / 2) _ _).comp
        (measurable_fst.comp (hΦ_m (r.1 + 1) r.isLt))))).mul
    (hG.comp ((hΦ_m (K₁ + K₂) le_rfl).prodMk measurable_const))

private lemma sum_twoJump_swap {ι₁ ι₂ ι₃ ι₄ ι₅ M : Type*}
    [Fintype ι₂] [Fintype ι₃] [Fintype ι₄] [Fintype ι₅] [AddCommMonoid M]
    (s : Finset ι₁) (f : ι₁ → ι₂ → ι₃ → ι₄ → ι₅ → M) :
    (∑ a₂' ∈ s, ∑ j₁ : ι₂, ∑ j₂ : ι₃, ∑ i_tail₁ : ι₄, ∑ i_tail₂ : ι₅,
      f a₂' j₁ j₂ i_tail₁ i_tail₂) =
      ∑ j₁ : ι₂, ∑ i_tail₁ : ι₄, ∑ a₂' ∈ s, ∑ j₂ : ι₃, ∑ i_tail₂ : ι₅,
        f a₂' j₁ j₂ i_tail₁ i_tail₂ := by
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
  calc (∑ a₂' ∈ s, ∑ j₂ : ι₃, ∑ i_tail₁ : ι₄, ∑ i_tail₂ : ι₅, f a₂' j₁ j₂ i_tail₁ i_tail₂)
      = ∑ a₂' ∈ s, ∑ i_tail₁ : ι₄, ∑ j₂ : ι₃, ∑ i_tail₂ : ι₅, f a₂' j₁ j₂ i_tail₁ i_tail₂ :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ i_tail₁ : ι₄, ∑ a₂' ∈ s, ∑ j₂ : ι₃, ∑ i_tail₂ : ι₅, f a₂' j₁ j₂ i_tail₁ i_tail₂ :=
          Finset.sum_comm

private lemma lintegral_sum3 {α ι₁ ι₂ ι₃ : Type*} [MeasurableSpace α] {μ : Measure α}
    [Fintype ι₂] [Fintype ι₃] (A : Finset ι₁) (f : ι₁ → ι₂ → ι₃ → α → ℝ≥0∞)
    (hf : ∀ a j i', Measurable (f a j i')) :
    ∫⁻ x, (∑ a ∈ A, ∑ j : ι₂, ∑ i' : ι₃, f a j i' x) ∂μ =
      ∑ a ∈ A, ∑ j : ι₂, ∑ i' : ι₃, ∫⁻ x, f a j i' x ∂μ := by
  rw [lintegral_finsetSum A fun _ _ ↦ Finset.measurable_sum _ fun _ _ ↦
    Finset.measurable_sum _ fun _ _ ↦ hf _ _ _]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [lintegral_finsetSum _ fun _ _ ↦ Finset.measurable_sum _ fun _ _ ↦ hf _ _ _]
  exact Finset.sum_congr rfl fun j _ ↦ lintegral_finsetSum _ fun i' _ ↦ hf a j i'

private lemma twoJump_fubini_pull {d : ℕ} {ι₂ ι₃ : Type*} [Fintype ι₂] [Fintype ι₃]
    (h : ℝ) (A₂ : Finset ℕ) (c₁ c₂ cprod : ℝ≥0∞) (hc₂ : c₂ ≠ ⊤) (hc : c₁ * c₂ = cprod)
    (w : ℝ → EuclideanSpace ℝ (Fin d) → ℝ≥0∞)
    (G' : ℕ → ι₂ → ι₃ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ≥0∞)
    (F : ℕ → ι₂ → ι₃ → ℝ → ℝ → PhaseSpace d → ℝ≥0∞)
    (hF_m : ∀ a j i', Measurable (fun q : (ℝ × ℝ) × PhaseSpace d ↦ F a j i' q.1.1 q.1.2 q.2))
    (hpt : ∀ s₁ z₁, ∀ a ∈ A₂, ∀ j i',
      w s₁ z₁ * ∫⁻ s₂ in Set.Ioo 0 (h / 2), ∫⁻ z₂,
          G' a j i' s₁ z₁ s₂ z₂ ∂phaseGauss₁ d ∂volume =
        ∫⁻ s₂ in Set.Ioo 0 (h / 2), ∫⁻ z₂, F a j i' s₁ s₂ (z₁, z₂) ∂phaseGauss₁ d ∂volume) :
    cprod * ∑ a ∈ A₂, ∑ j : ι₂, ∑ i' : ι₃,
        ∫⁻ s₁ in Set.Ioo 0 (h / 2), ∫⁻ s₂ in Set.Ioo 0 (h / 2), ∫⁻ Z : PhaseSpace d,
          F a j i' s₁ s₂ Z ∂phaseGauss₂ d ∂volume ∂volume =
      c₁ * ∫⁻ s₁ in Set.Ioo 0 (h / 2), ∫⁻ z₁, w s₁ z₁ *
        (c₂ * ∑ a ∈ A₂, ∑ j : ι₂, ∑ i' : ι₃,
          ∫⁻ s₂ in Set.Ioo 0 (h / 2), ∫⁻ z₂,
            G' a j i' s₁ z₁ s₂ z₂ ∂phaseGauss₁ d ∂volume) ∂phaseGauss₁ d ∂volume := by
  have hm_z1 (s₁ : ℝ) (a : ℕ) (j : ι₂) (i' : ι₃) : Measurable (fun z₁ ↦ ∫⁻ s₂ in Set.Ioo 0
      (h / 2), ∫⁻ z₂, F a j i' s₁ s₂ (z₁, z₂) ∂phaseGauss₁ d ∂volume) :=
    ((hF_m a j i').comp ((measurable_const.prodMk (measurable_snd.comp measurable_fst)).prodMk
      ((measurable_fst.comp measurable_fst).prodMk
        measurable_snd))).lintegral_prod_right'.lintegral_prod_right'
  have hm_s1 (a : ℕ) (j : ι₂) (i' : ι₃) : Measurable (fun s₁ ↦ ∫⁻ s₂ in Set.Ioo 0 (h / 2),
      ∫⁻ Z : PhaseSpace d, F a j i' s₁ s₂ Z ∂phaseGauss₂ d ∂volume) :=
    (hF_m a j i').lintegral_prod_right'.lintegral_prod_right'
  have hpull_in (s₁ : ℝ) (z₁ : EuclideanSpace ℝ (Fin d)) :
      w s₁ z₁ * (c₂ * ∑ a ∈ A₂, ∑ j : ι₂, ∑ i' : ι₃,
          ∫⁻ s₂ in Set.Ioo 0 (h / 2), ∫⁻ z₂, G' a j i' s₁ z₁ s₂ z₂ ∂phaseGauss₁ d ∂volume) =
        c₂ * ∑ a ∈ A₂, ∑ j : ι₂, ∑ i' : ι₃,
          ∫⁻ s₂ in Set.Ioo 0 (h / 2), ∫⁻ z₂, F a j i' s₁ s₂ (z₁, z₂) ∂phaseGauss₁ d ∂volume := by
    rw [mul_left_comm, Finset.mul_sum]; congr 1
    refine Finset.sum_congr rfl fun a ha ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i' _ ↦ hpt s₁ z₁ a ha j i'
  have h_out_z1 (s₁ : ℝ) :
      (∫⁻ z₁, c₂ * ∑ a ∈ A₂, ∑ j : ι₂, ∑ i' : ι₃, ∫⁻ s₂ in Set.Ioo 0 (h / 2), ∫⁻ z₂,
          F a j i' s₁ s₂ (z₁, z₂) ∂phaseGauss₁ d ∂volume ∂phaseGauss₁ d) =
        c₂ * ∑ a ∈ A₂, ∑ j : ι₂, ∑ i' : ι₃, ∫⁻ s₂ in Set.Ioo 0 (h / 2), ∫⁻ Z : PhaseSpace d,
          F a j i' s₁ s₂ Z ∂phaseGauss₂ d ∂volume := by
    rw [lintegral_const_mul' c₂ _ hc₂, lintegral_sum3 A₂ _ (hm_z1 s₁)]
    exact congrArg (c₂ * ·) (Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun i' _ ↦ lintegral_Ioo_prod_swap_phaseGauss₂ (h / 2)
        ((hF_m a j i').comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)))
  symm; simp_rw [hpull_in, h_out_z1]
  rw [lintegral_const_mul' c₂ _ hc₂, ← mul_assoc, hc, lintegral_sum3 A₂ _ hm_s1]

private lemma twoJump_pull_stage2 {d m K₁ K₂ : ℕ}
    {U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ}
    (hU : ∀ k, ContDiff ℝ 2 (U k)) (hQm : ∀ i j, Measurable (fun x ↦ Q x i j))
    (hQ : IsMarkovSwitchingMatrix Q) {lam φ h : ℝ} (hh : 0 ≤ h)
    (hK₂ : 0 < K₂) (A₂_shift : Finset ℕ) {a₁ : ℕ} (ha₁ : a₁ < 2 * K₁)
    (hA₂ : ∀ a₂' ∈ A₂_shift, a₂' < 2 * K₂) (p₀ : PhaseSpace d) (i₀ : Fin m)
    (j₁ i_tail₁ : Fin K₁ → Fin m) {G : RegimeState d m → ℝ≥0∞} (hG : Measurable G)
    {c₁ c₂ : ℝ} (hc_prod : ENNReal.ofReal c₁ * ENNReal.ofReal c₂ =
      ENNReal.ofReal (Real.exp (-lam * ((K₁ + K₂ : ℕ) : ℝ) * h) * lam ^ 2)) :
    ENNReal.ofReal (Real.exp (-lam * ((K₁ + K₂ : ℕ) : ℝ) * h) * lam ^ 2) *
      ∑ a₂' ∈ A₂_shift, ∑ j₂ : Fin K₂ → Fin m, ∑ i_tail₂ : Fin K₂ → Fin m,
        ∫⁻ s₁ in Set.Ioo 0 (h / 2), ∫⁻ s₂ in Set.Ioo 0 (h / 2), ∫⁻ Z : PhaseSpace d,
          twoJumpDensity U Q φ h p₀ i₀ a₁ a₂' j₁ i_tail₁ j₂ i_tail₂ G s₁ s₂ Z
            ∂phaseGauss₂ d ∂volume ∂volume =
      ENNReal.ofReal c₁ * ∫⁻ s₁ in Set.Ioo 0 (h / 2), ∫⁻ z₁,
        ENNReal.ofReal (switchTrajWeight Q h (oneJumpIter (potSeq U j₁) φ h a₁ s₁ z₁ p₀)
            i₀ j₁ i_tail₁) *
          (ENNReal.ofReal c₂ * ∑ a₂' ∈ A₂_shift, ∑ j₂ : Fin K₂ → Fin m,
            ∑ i_tail₂ : Fin K₂ → Fin m, ∫⁻ s₂ in Set.Ioo 0 (h / 2), ∫⁻ z₂,
              ENNReal.ofReal (switchTrajWeight Q h (oneJumpIter (potSeq U j₂) φ h a₂' s₂ z₂
                  (oneJumpIter (potSeq U j₁) φ h a₁ s₁ z₁ p₀ K₁))
                (lastRegime i₀ i_tail₁) j₂ i_tail₂) *
                G (oneJumpIter (potSeq U j₂) φ h a₂' s₂ z₂
                    (oneJumpIter (potSeq U j₁) φ h a₁ s₁ z₁ p₀ K₁) K₂,
                  lastRegime (lastRegime i₀ i_tail₁) i_tail₂) ∂phaseGauss₁ d ∂volume)
        ∂phaseGauss₁ d ∂volume := by
  refine twoJump_fubini_pull h A₂_shift (ENNReal.ofReal c₁) (ENNReal.ofReal c₂) _
    ENNReal.ofReal_ne_top hc_prod _ _ _ (fun a₂' j₂ i_tail₂ ↦
      measurable_twoJumpDensity hU hQm φ h p₀ i₀ a₁ a₂' j₁ i_tail₁ j₂ i_tail₂ hG)
    fun s₁ z₁ a₂' ha₂' j₂ i_tail₂ ↦ ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioo fun s₂ _ ↦ ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun z₂ ↦ ?_; have hwa₂' := hA₂ a₂' ha₂'
  rw [← mul_assoc, ← ENNReal.ofReal_mul (switchTrajWeight_nonneg hQ hh _ i₀ j₁ i_tail₁),
    ← switchTrajWeight_append U Q φ h ha₁ hwa₂' s₁ s₂ (z₁, z₂) p₀ i₀ j₁ i_tail₁ j₂ i_tail₂,
    oneJumpIter_append_right U φ h ha₁ hwa₂' s₁ s₂ (z₁, z₂) p₀ j₁ j₂ K₂ le_rfl,
    ← lastRegime_append hK₂ i₀ i_tail₁ i_tail₂, twoJumpDensity_def, phiMap_apply]

/-- Two-stage `(K₁, K₂)` two-jump lower bound for `(sebesKernel U Q hQm lam φ h)^(K₁ + K₂)`. -/
lemma sebesKernel_pow_two_jump_bound {d m : ℕ}
    {U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ}
    (hU : ∀ k, ContDiff ℝ 2 (U k)) (hQm : ∀ i j, Measurable (fun x ↦ Q x i j))
    (hQ : IsMarkovSwitchingMatrix Q) {lam φ h : ℝ} (hlam : 0 < lam) (hh : 0 < h)
    {K₁ K₂ : ℕ} (hK₂ : 0 < K₂) (A₁ A₂_shift : Finset ℕ)
    (hA₁ : ∀ a₁ ∈ A₁, a₁ < 2 * K₁) (hA₂ : ∀ a₂' ∈ A₂_shift, a₂' < 2 * K₂)
    (p₀ : PhaseSpace d) (i₀ : Fin m) {G : RegimeState d m → ℝ≥0∞} (hG : Measurable G) :
    ENNReal.ofReal (Real.exp (-lam * ((K₁ + K₂ : ℕ) : ℝ) * h) * lam ^ 2) *
      ∑ a₁ ∈ A₁, ∑ a₂' ∈ A₂_shift,
        ∑ j₁ : Fin K₁ → Fin m, ∑ j₂ : Fin K₂ → Fin m,
        ∑ i_tail₁ : Fin K₁ → Fin m, ∑ i_tail₂ : Fin K₂ → Fin m,
          ∫⁻ s₁ in Set.Ioo 0 (h / 2), ∫⁻ s₂ in Set.Ioo 0 (h / 2), ∫⁻ Z : PhaseSpace d,
            twoJumpDensity U Q φ h p₀ i₀ a₁ a₂' j₁ i_tail₁ j₂ i_tail₂ G s₁ s₂ Z
              ∂phaseGauss₂ d ∂volume ∂volume ≤
      ∫⁻ z', G z' ∂((sebesKernel U Q hQm lam φ h ^ (K₁ + K₂)) (p₀, i₀)) := by
  let κ := sebesKernel U Q hQm lam φ h
  let H : RegimeState d m → ℝ≥0∞ := fun z ↦ ∫⁻ z', G z' ∂((κ ^ K₂) z)
  rw [show ∫⁻ z', G z' ∂((κ ^ (K₁ + K₂)) (p₀, i₀)) = ∫⁻ z, H z ∂((κ ^ K₁) (p₀, i₀)) from by
    rw [add_comm K₁ K₂, Kernel.pow_add κ K₂ K₁, Kernel.lintegral_comp _ _ _ hG]]
  have hstage1 := le_trans le_add_self (sebesKernel_pow_one_jump_bound (φ := φ) hU hQm hQ hlam hh
    A₁ p₀ i₀ K₁ (hG.lintegral_kernel (κ := κ ^ K₂)))
  rw [Finset.filter_true_of_mem fun a₁ ha₁ ↦ hA₁ a₁ ha₁] at hstage1
  refine le_trans ?_ hstage1
  have hfilt2 : A₂_shift.filter (· < 2 * K₂) = A₂_shift :=
    Finset.filter_true_of_mem fun a₂' ha₂' ↦ hA₂ a₂' ha₂'
  let c₁ := Real.exp (-lam * (K₁ : ℝ) * h) * lam
  let c₂ := Real.exp (-lam * (K₂ : ℝ) * h) * lam
  have hc_prod : ENNReal.ofReal c₁ * ENNReal.ofReal c₂ =
      ENNReal.ofReal (Real.exp (-lam * ((K₁ + K₂ : ℕ) : ℝ) * h) * lam ^ 2) := by
    rw [← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le hlam.le)]; congr 1
    dsimp only [c₁, c₂]
    rw [show (Real.exp (-lam * (K₁ : ℝ) * h) * lam) * (Real.exp (-lam * (K₂ : ℝ) * h) * lam) =
        (Real.exp (-lam * (K₁ : ℝ) * h) * Real.exp (-lam * (K₂ : ℝ) * h)) * lam ^ 2 by ring,
      ← Real.exp_add]; congr 2; push_cast; ring
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun a₁ ha₁ ↦ ?_
  rw [sum_twoJump_swap A₂_shift, Finset.mul_sum]; refine Finset.sum_le_sum fun j₁ _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i_tail₁ _ ↦ ?_
  change _ ≤ oneJumpCell U Q φ h lam p₀ i₀ K₁ a₁ j₁ i_tail₁ H; dsimp only [oneJumpCell]
  have hstage2 (s₁ : ℝ) (z₁ : EuclideanSpace ℝ (Fin d)) :
      ENNReal.ofReal c₂ * ∑ a₂' ∈ A₂_shift, ∑ j₂ : Fin K₂ → Fin m, ∑ i_tail₂ : Fin K₂ → Fin m,
        ∫⁻ s₂ in Set.Ioo 0 (h / 2), ∫⁻ z₂,
          ENNReal.ofReal (switchTrajWeight Q h (oneJumpIter (potSeq U j₂) φ h a₂' s₂ z₂
            (oneJumpIter (potSeq U j₁) φ h a₁ s₁ z₁ p₀ K₁))
            (lastRegime i₀ i_tail₁) j₂ i_tail₂) *
            G (oneJumpIter (potSeq U j₂) φ h a₂' s₂ z₂
                (oneJumpIter (potSeq U j₁) φ h a₁ s₁ z₁ p₀ K₁) K₂,
              lastRegime (lastRegime i₀ i_tail₁) i_tail₂) ∂phaseGauss₁ d ∂volume ≤
        H (oneJumpIter (potSeq U j₁) φ h a₁ s₁ z₁ p₀ K₁, lastRegime i₀ i_tail₁) := by
    have h2 := le_trans le_add_self (sebesKernel_pow_one_jump_bound (φ := φ) hU hQm hQ hlam hh
      A₂_shift (oneJumpIter (potSeq U j₁) φ h a₁ s₁ z₁ p₀ K₁) (lastRegime i₀ i_tail₁) K₂ hG)
    rw [hfilt2] at h2; simpa only [c₂, oneJumpCell, Finset.mul_sum] using h2
  refine (twoJump_pull_stage2 hU hQm hQ hh.le hK₂ A₂_shift (hA₁ a₁ ha₁) hA₂ p₀ i₀ j₁ i_tail₁ hG
    hc_prod).trans_le ?_
  change ENNReal.ofReal c₁ * _ ≤ ENNReal.ofReal c₁ * _
  gcongr with s₁ z₁; exact hstage2 s₁ z₁

end TrajectoryBounds

end Papers.arxiv_2606_13234
