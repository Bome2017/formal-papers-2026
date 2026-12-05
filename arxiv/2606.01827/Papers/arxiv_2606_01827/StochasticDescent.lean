module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Oikonomou, Nicolas Loizou,
   "Adaptive Sharpness-Aware Minimization with a Polyak-type Step size: A Theory-Grounded
   Scheduler", arXiv:2606.01827 (main.tex), https://arxiv.org/abs/2606.01827.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2606_01827.StochasticStepsize

import Mathlib.Probability.Independence.Integration

/-!
# Probabilistic Mini-Batch Engine and Stochastic Descent Inequality for USAM

Formalization of the finite-history measurability and integrability properties of random mini-batch
trajectories, the probabilistic expectation representation of the variance measure
`usamVarianceMeasure` (`\eqref{eq:variance}`), and the expected one-step stochastic descent
inequality (`\eqref{eq:stoch-descent-final}`) from Appendix D.2 of *Adaptive Sharpness-Aware
Minimization with a Polyak-type Step size* (`arXiv:2606.01827`).

## Main declarations

- Probabilistic mini-batch engine:
  `Papers.arxiv_2606_01827.batchTraj`, `Papers.arxiv_2606_01827.batchIter_eq_batchTraj`,
  `Papers.arxiv_2606_01827.ae_mem_powersetCard_of_uniform`,
  `Papers.arxiv_2606_01827.integral_sub_ellStar_eq_usamVarianceMeasure`,
  `Papers.arxiv_2606_01827.integrable_batchTraj_comp`,
  `Papers.arxiv_2606_01827.integrable_batchIter_norm_sq`,
  `Papers.arxiv_2606_01827.integrable_batchIter_obj_sub`,
  `Papers.arxiv_2606_01827.integral_batchStep_avg_le`.
- Expected stochastic descent inequality:
  `Papers.arxiv_2606_01827.usamStochPolyak_stochastic_descent`.

## Source correspondence

Formalizes Section 3.2 expectation identity `\eqref{eq:variance}` and Appendix D.2 Proposition D.4
Stochastic descent inequality (`\eqref{eq:stoch-descent-final}`) of
`main.tex` (`arXiv:2606.01827`).

## Formalization Notes

None for the declarations in this file (`0 ≤ ρ ≤ 1 / L_max` suffices here).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal Gradient InnerProductSpace MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2606_01827

section ProbabilisticEngine

/-- Finite-history formulation of `batchIter`: given a single-step operator `step`, initial point
`x₀`, and step index `t`, evaluates the `t`-th iterate as a function of the finite mini-batch
prefix `h : Fin t → Finset (Fin n)`. -/
def batchTraj {n : ℕ} {E : Type*} (step : Finset (Fin n) → E → E) (x₀ : E) :
    (t : ℕ) → (Fin t → Finset (Fin n)) → E
  | 0, _ => x₀
  | t + 1, h => step (h (Fin.last t)) (batchTraj step x₀ t (fun k ↦ h k.castSucc))

/-- At `t = 0`, `batchTraj` equals the initial point `x₀`. -/
@[simp, grind =]
theorem batchTraj_zero {n : ℕ} {E : Type*} (step : Finset (Fin n) → E → E) (x₀ : E)
    (h : Fin 0 → Finset (Fin n)) : batchTraj step x₀ 0 h = x₀ := by
  rfl

/-- One-step recurrence for `batchTraj`. -/
@[simp, grind =]
theorem batchTraj_succ {n : ℕ} {E : Type*} (step : Finset (Fin n) → E → E) (x₀ : E) (t : ℕ)
    (h : Fin (t + 1) → Finset (Fin n)) :
    batchTraj step x₀ (t + 1) h =
      step (h (Fin.last t)) (batchTraj step x₀ t (fun k ↦ h k.castSucc)) := by
  rfl

/-- Equivalence between `batchIter` and `batchTraj` evaluated on the first `t` mini-batches. -/
theorem batchIter_eq_batchTraj {n : ℕ} {E : Type*}
    (step : Finset (Fin n) → E → E) (S : ℕ → Finset (Fin n)) (x₀ : E) (t : ℕ) :
    batchIter step S x₀ t = batchTraj step x₀ t (fun k : Fin t ↦ S k) := by
  induction t with
  | zero => simp
  | succ m ih =>
    rw [batchIter_succ, ih]
    rfl

private lemma measurable_batchHistory {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {S : ℕ → Ω → Finset (Fin n)} (hS_meas : ∀ t, Measurable (S t)) (t : ℕ) :
    Measurable (fun ω (k : Fin t) ↦ S k ω) :=
  measurable_pi_iff.mpr fun k ↦ hS_meas k.1

private lemma indepFun_batchHistory_step {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} {S : ℕ → Ω → Finset (Fin n)} (hS_meas : ∀ t, Measurable (S t))
    (hS_indep : iIndepFun S μ) (t : ℕ) :
    IndepFun (fun ω (k : Fin t) ↦ S k ω) (S t) μ := by
  have hdisj : Disjoint (Finset.range t) ({t} : Finset ℕ) := by simp
  have hind := hS_indep.indepFun_finset (Finset.range t) {t} hdisj hS_meas
  let φ : (↥(Finset.range t) → Finset (Fin n)) → (Fin t → Finset (Fin n)) :=
    fun u k ↦ u ⟨k.1, Finset.mem_range.mpr k.isLt⟩
  let ψ : (↥({t} : Finset ℕ) → Finset (Fin n)) → Finset (Fin n) :=
    fun u ↦ u ⟨t, Finset.mem_singleton_self t⟩
  exact hind.comp (Measurable.of_discrete (f := φ)) (Measurable.of_discrete (f := ψ))

/-- A measurable random mini-batch distributed uniformly on the `τ`-element subsets of `Fin n`
almost surely takes values in `(Finset.univ : Finset (Fin n)).powersetCard τ`. -/
theorem ae_mem_powersetCard_of_uniform {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n τ : ℕ} {B : Ω → Finset (Fin n)} (hB_meas : Measurable B)
    (hB_law : μ.map B =
      Measure.uniformOfFinset ((Finset.univ : Finset (Fin n)).powersetCard τ)) :
    ∀ᵐ ω ∂μ, B ω ∈ (Finset.univ : Finset (Fin n)).powersetCard τ := by
  classical
  set Bset := (Finset.univ : Finset (Fin n)).powersetCard τ
  have hnull : μ {ω | B ω ∉ Bset} = 0 := by
    have hm : MeasurableSet ((Bset : Set (Finset (Fin n)))ᶜ) := .of_discrete
    rw [show {ω | B ω ∉ Bset} = B ⁻¹' (Bset : Set (Finset (Fin n)))ᶜ by rfl,
      ← Measure.map_apply hB_meas hm, hB_law, Measure.uniformOfFinset_apply]
    simp
  exact measure_mono_null (fun ω h ↦ h) hnull

/-- Probabilistic expectation representation of `usamVarianceMeasure`: for a measurable random
mini-batch `S : Ω → Finset (Fin n)` on a probability space `(Ω, μ)` with uniform law on
`(Finset.univ : Finset (Fin n)).powersetCard τ` (`τ ≤ n`),
`∫ ω, (miniBatchObj f_comp (S ω) xStar - ellStar (S ω)) ∂μ =`
`usamVarianceMeasure n τ f_comp ellStar xStar`. -/
theorem integral_sub_ellStar_eq_usamVarianceMeasure {Ω E : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n τ : ℕ} (hτn : τ ≤ n)
    {S : Ω → Finset (Fin n)} (hS_meas : Measurable S)
    (hS_law : μ.map S =
      Measure.uniformOfFinset ((Finset.univ : Finset (Fin n)).powersetCard τ))
    (f_comp : Fin n → E → ℝ) (ellStar : Finset (Fin n) → ℝ) (xStar : E) :
    ∫ ω, (miniBatchObj f_comp (S ω) xStar - ellStar (S ω)) ∂μ =
      usamVarianceMeasure n τ f_comp ellStar xStar := by
  classical
  set Bset := (Finset.univ : Finset (Fin n)).powersetCard τ
  have hB_card : #Bset = Nat.choose n τ := by simp [Bset]
  have hcard_pos : (0 : ℝ) < Nat.choose n τ := Nat.cast_pos.mpr (Nat.choose_pos hτn)
  have hae : ∀ᵐ ω ∂μ, S ω ∈ Bset := ae_mem_powersetCard_of_uniform hS_meas hS_law
  let g : Finset (Fin n) → ℝ := fun B ↦ miniBatchObj f_comp B xStar - ellStar B
  have hsplit_ae : (fun ω ↦ g (S ω)) =ᵐ[μ]
      fun ω ↦ ∑ B ∈ Bset, (S ⁻¹' {B}).indicator (fun _ ↦ g B) ω := by
    filter_upwards [hae] with ω hω
    rw [Finset.sum_eq_single (S ω)]
    · simp
    · intro B _ hBS
      simp [Set.indicator, hBS.symm]
    · intro hnot
      exact absurd hω hnot
  have hterm_int : ∀ B ∈ Bset, Integrable ((S ⁻¹' {B}).indicator (fun _ ↦ g B)) μ :=
    fun B _ ↦ (integrable_const (g B)).indicator (hS_meas (measurableSet_singleton B))
  have hterm_eq : ∀ B ∈ Bset,
      ∫ ω, (S ⁻¹' {B}).indicator (fun _ ↦ g B) ω ∂μ = (Nat.choose n τ : ℝ)⁻¹ * g B :=
    fun B hB ↦ by
      rw [integral_indicator_const (g B) (hS_meas (measurableSet_singleton B)), smul_eq_mul,
        measureReal_def, ← Measure.map_apply hS_meas (measurableSet_singleton B), hS_law,
        Measure.uniformOfFinset_apply_singleton_of_mem hB, hB_card, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_inv_of_pos hcard_pos,
        ENNReal.toReal_ofReal (inv_nonneg.mpr hcard_pos.le)]
  change ∫ ω, g (S ω) ∂μ = _
  rw [integral_congr_ae hsplit_ae, integral_finsetSum Bset hterm_int,
    Finset.sum_congr rfl hterm_eq, ← Finset.mul_sum, usamVarianceMeasure_def]

/-- Any real-valued function of the first `t` measurable random mini-batches is integrable with
respect to a finite measure `μ` (because `Fin t → Finset (Fin n)` is finite). -/
theorem integrable_batchTraj_comp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {n : ℕ} {S : ℕ → Ω → Finset (Fin n)}
    (hS_meas : ∀ t, Measurable (S t)) (t : ℕ) (g : (Fin t → Finset (Fin n)) → ℝ) :
    Integrable (fun ω ↦ g (fun k : Fin t ↦ S k ω)) μ := by
  have hm : Measurable (fun ω ↦ g (fun k : Fin t ↦ S k ω)) :=
    (Measurable.of_discrete (f := g)).comp (measurable_batchHistory hS_meas t)
  obtain ⟨M, hM⟩ := Finite.exists_le (fun u : Fin t → Finset (Fin n) ↦ ‖g u‖)
  exact (integrable_const M).mono' hm.aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ hM _)

private lemma integral_batchStep_eq_avg {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n τ : ℕ} (hτn : τ ≤ n)
    {S : ℕ → Ω → Finset (Fin n)} (hS_meas : ∀ t, Measurable (S t))
    (hS_indep : iIndepFun S μ)
    (hS_law : ∀ t, μ.map (S t) =
      Measure.uniformOfFinset ((Finset.univ : Finset (Fin n)).powersetCard τ))
    (step : Finset (Fin n) → E → E) (x₀ : E) (t : ℕ) (G : E → Finset (Fin n) → ℝ) :
    Integrable (fun ω ↦ G (batchIter step (fun k ↦ S k ω) x₀ t) (S t ω)) μ ∧
      ∫ ω, G (batchIter step (fun k ↦ S k ω) x₀ t) (S t ω) ∂μ =
        ∫ ω, ((Nat.choose n τ : ℝ)⁻¹ *
          ∑ B ∈ (Finset.univ : Finset (Fin n)).powersetCard τ,
            G (batchIter step (fun k ↦ S k ω) x₀ t) B) ∂μ := by
  classical
  set Bset := (Finset.univ : Finset (Fin n)).powersetCard τ
  have hB_card : #Bset = Nat.choose n τ := by simp [Bset]
  have hcard_pos : (0 : ℝ) < Nat.choose n τ := Nat.cast_pos.mpr (Nat.choose_pos hτn)
  let H : Ω → (Fin t → Finset (Fin n)) := fun ω k ↦ S k ω
  let X : (Fin t → Finset (Fin n)) → E := batchTraj step x₀ t
  have hX_eq : ∀ ω, batchIter step (fun k ↦ S k ω) x₀ t = X (H ω) :=
    fun ω ↦ batchIter_eq_batchTraj step (fun k ↦ S k ω) x₀ t
  have hint_main : Integrable (fun ω ↦ G (batchIter step (fun k ↦ S k ω) x₀ t) (S t ω)) μ := by
    let G' : (Fin (t + 1) → Finset (Fin n)) → ℝ :=
      fun h ↦ G (X (fun k : Fin t ↦ h k.castSucc)) (h (Fin.last t))
    have heq : (fun ω ↦ G (batchIter step (fun k ↦ S k ω) x₀ t) (S t ω)) =
        fun ω ↦ G' (fun k : Fin (t + 1) ↦ S k ω) := by
      ext ω
      rw [hX_eq ω]
      rfl
    rw [heq]
    exact integrable_batchTraj_comp hS_meas (t + 1) G'
  have hae_mem : ∀ᵐ ω ∂μ, S t ω ∈ Bset := ae_mem_powersetCard_of_uniform (hS_meas t) (hS_law t)
  let ind : Finset (Fin n) → Ω → ℝ :=
    fun B ω ↦ ({B} : Set (Finset (Fin n))).indicator (fun _ ↦ (1 : ℝ)) (S t ω)
  have hind_meas : ∀ B, Measurable (ind B) := fun B ↦
    (measurable_const.indicator (measurableSet_singleton B)).comp (hS_meas t)
  have hsplit_ae : (fun ω ↦ G (batchIter step (fun k ↦ S k ω) x₀ t) (S t ω)) =ᵐ[μ]
      fun ω ↦ ∑ B ∈ Bset, ind B ω * G (X (H ω)) B := by
    filter_upwards [hae_mem] with ω hω
    rw [hX_eq ω, Finset.sum_eq_single (S t ω)]
    · simp [ind]
    · intro B _ hBS
      simp [ind, hBS.symm]
    · intro hnot
      exact absurd hω hnot
  have hindep : IndepFun H (S t) μ := indepFun_batchHistory_step hS_meas hS_indep t
  have hterm_int : ∀ B ∈ Bset, Integrable (fun ω ↦ ind B ω * G (X (H ω)) B) μ := fun B _ ↦ by
    have h1 : IndepFun (ind B) (fun ω ↦ G (X (H ω)) B) μ :=
      hindep.symm.comp (measurable_const.indicator (measurableSet_singleton B))
        (Measurable.of_discrete (f := fun u ↦ G (X u) B))
    have hi1 : Integrable (ind B) μ :=
      (integrable_const (1 : ℝ)).mono' (hind_meas B).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by dsimp only [ind]; by_cases h : S t ω = B <;> simp [h])
    have hi2 : Integrable (fun ω ↦ G (X (H ω)) B) μ :=
      integrable_batchTraj_comp hS_meas t (fun u ↦ G (X u) B)
    exact h1.integrable_mul hi1 hi2
  have hterm_eq : ∀ B ∈ Bset, ∫ ω, ind B ω * G (X (H ω)) B ∂μ =
      (Nat.choose n τ : ℝ)⁻¹ * ∫ ω, G (X (H ω)) B ∂μ := fun B hB ↦ by
    have h1 : IndepFun (ind B) (fun ω ↦ G (X (H ω)) B) μ :=
      hindep.symm.comp (measurable_const.indicator (measurableSet_singleton B))
        (Measurable.of_discrete (f := fun u ↦ G (X u) B))
    have hm2 : Measurable (fun ω ↦ G (X (H ω)) B) :=
      (Measurable.of_discrete (f := fun u ↦ G (X u) B)).comp (measurable_batchHistory hS_meas t)
    rw [h1.integral_fun_mul_eq_mul_integral (hind_meas B).aestronglyMeasurable
        hm2.aestronglyMeasurable]
    congr 1
    have hpre : ind B = (S t ⁻¹' {B}).indicator (1 : Ω → ℝ) := by
      ext ω
      by_cases h : S t ω = B <;> simp [ind, h]
    rw [hpre, integral_indicator_one (hS_meas t (measurableSet_singleton B)), measureReal_def,
      ← Measure.map_apply (hS_meas t) (measurableSet_singleton B), hS_law t,
      Measure.uniformOfFinset_apply_singleton_of_mem hB, hB_card, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_inv_of_pos hcard_pos,
      ENNReal.toReal_ofReal (inv_nonneg.mpr hcard_pos.le)]
  have havg_int : ∀ B ∈ Bset, Integrable (fun ω ↦ G (batchIter step (fun k ↦ S k ω) x₀ t) B) μ :=
    fun B _ ↦ by
      simpa only [hX_eq] using integrable_batchTraj_comp hS_meas t (fun u ↦ G (X u) B)
  refine ⟨hint_main, ?_⟩
  rw [integral_congr_ae hsplit_ae, integral_finsetSum Bset hterm_int]
  calc ∑ B ∈ Bset, ∫ ω, ind B ω * G (X (H ω)) B ∂μ
      = ∑ B ∈ Bset, (Nat.choose n τ : ℝ)⁻¹ * ∫ ω, G (X (H ω)) B ∂μ :=
        Finset.sum_congr rfl hterm_eq
    _ = (Nat.choose n τ : ℝ)⁻¹ * ∑ B ∈ Bset, ∫ ω, G (batchIter step (fun k ↦ S k ω) x₀ t) B ∂μ := by
        rw [← Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun B _ ↦ ?_
        simp only [hX_eq]
    _ = (Nat.choose n τ : ℝ)⁻¹ * ∫ ω, ∑ B ∈ Bset, G (batchIter step (fun k ↦ S k ω) x₀ t) B ∂μ := by
        rw [integral_finsetSum Bset havg_int]
    _ = ∫ ω, ((Nat.choose n τ : ℝ)⁻¹ *
          ∑ B ∈ Bset, G (batchIter step (fun k ↦ S k ω) x₀ t) B) ∂μ := by
        rw [← integral_const_mul]

/-- Integrability of the squared distance `‖batchIter step (fun k ↦ S k ω) x₀ t - xStar‖ ^ 2`
with respect to a finite measure `μ`. -/
theorem integrable_batchIter_norm_sq {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] [NormedAddCommGroup E] {n : ℕ}
    {S : ℕ → Ω → Finset (Fin n)} (hS_meas : ∀ t, Measurable (S t))
    (step : Finset (Fin n) → E → E) (x₀ xStar : E) (t : ℕ) :
    Integrable (fun ω ↦ ‖batchIter step (fun k ↦ S k ω) x₀ t - xStar‖ ^ 2) μ := by
  have heq : (fun ω ↦ ‖batchIter step (fun k ↦ S k ω) x₀ t - xStar‖ ^ 2) =
      fun ω ↦ ‖batchTraj step x₀ t (fun k : Fin t ↦ S k ω) - xStar‖ ^ 2 := by
    ext ω
    rw [batchIter_eq_batchTraj]
  rw [heq]
  exact integrable_batchTraj_comp hS_meas t (fun u ↦ ‖batchTraj step x₀ t u - xStar‖ ^ 2)

/-- Integrability of the optimality gap `f (batchIter step (fun k ↦ S k ω) x₀ t) - f xStar` with
respect to a finite measure `μ`. -/
theorem integrable_batchIter_obj_sub {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {n : ℕ} {S : ℕ → Ω → Finset (Fin n)}
    (hS_meas : ∀ t, Measurable (S t)) (step : Finset (Fin n) → E → E)
    (f : E → ℝ) (x₀ xStar : E) (t : ℕ) :
    Integrable (fun ω ↦ f (batchIter step (fun k ↦ S k ω) x₀ t) - f xStar) μ := by
  have heq : (fun ω ↦ f (batchIter step (fun k ↦ S k ω) x₀ t) - f xStar) =
      fun ω ↦ f (batchTraj step x₀ t (fun k : Fin t ↦ S k ω)) - f xStar := by
    ext ω
    rw [batchIter_eq_batchTraj]
  rw [heq]
  exact integrable_batchTraj_comp hS_meas t (fun u ↦ f (batchTraj step x₀ t u) - f xStar)

/-- Tower-property comparison for one-step stochastic mini-batch updates: if the uniform average
of `‖step B x - xStar‖ ^ 2` over all `τ`-element mini-batches `B` is bounded pointwise by `rhs x`,
then the expected next squared distance is bounded by the expectation of `rhs` at the current
iterate. -/
theorem integral_batchStep_avg_le {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [NormedAddCommGroup E] {n τ : ℕ} (hτn : τ ≤ n)
    {S : ℕ → Ω → Finset (Fin n)} (hS_meas : ∀ t, Measurable (S t))
    (hS_indep : iIndepFun S μ)
    (hS_law : ∀ t, μ.map (S t) =
      Measure.uniformOfFinset ((Finset.univ : Finset (Fin n)).powersetCard τ))
    (step : Finset (Fin n) → E → E) (x₀ xStar : E) (k : ℕ)
    {rhs : E → ℝ} (hint_rhs : Integrable (fun ω ↦ rhs (batchIter step (fun j ↦ S j ω) x₀ k)) μ)
    (havg_pt : ∀ x : E, (Nat.choose n τ : ℝ)⁻¹ *
      ∑ B ∈ (Finset.univ : Finset (Fin n)).powersetCard τ, ‖step B x - xStar‖ ^ 2 ≤ rhs x) :
    ∫ ω, ‖batchIter step (fun j ↦ S j ω) x₀ (k + 1) - xStar‖ ^ 2 ∂μ ≤
      ∫ ω, rhs (batchIter step (fun j ↦ S j ω) x₀ k) ∂μ := by
  have havg := integral_batchStep_eq_avg hτn hS_meas hS_indep hS_law step x₀ k
    (fun x B ↦ ‖step B x - xStar‖ ^ 2)
  have hsucc : (fun ω ↦ ‖batchIter step (fun j ↦ S j ω) x₀ (k + 1) - xStar‖ ^ 2) =
      fun ω ↦ ‖step (S k ω) (batchIter step (fun j ↦ S j ω) x₀ k) - xStar‖ ^ 2 := by
    ext ω
    rw [batchIter_succ]
  rw [hsucc, havg.2]
  have hint_lhs : Integrable (fun ω ↦ (Nat.choose n τ : ℝ)⁻¹ *
      ∑ B ∈ (Finset.univ : Finset (Fin n)).powersetCard τ,
        ‖step B (batchIter step (fun j ↦ S j ω) x₀ k) - xStar‖ ^ 2) μ := by
    have heq : (fun ω ↦ (Nat.choose n τ : ℝ)⁻¹ *
        ∑ B ∈ (Finset.univ : Finset (Fin n)).powersetCard τ,
          ‖step B (batchIter step (fun j ↦ S j ω) x₀ k) - xStar‖ ^ 2) =
        fun ω ↦ (Nat.choose n τ : ℝ)⁻¹ *
          ∑ B ∈ (Finset.univ : Finset (Fin n)).powersetCard τ,
            ‖step B (batchTraj step x₀ k (fun j : Fin k ↦ S j ω)) - xStar‖ ^ 2 := by
      ext ω
      rw [batchIter_eq_batchTraj]
    rw [heq]
    exact integrable_batchTraj_comp (μ := μ) hS_meas k fun u ↦
      (Nat.choose n τ : ℝ)⁻¹ *
        ∑ B ∈ (Finset.univ : Finset (Fin n)).powersetCard τ,
          ‖step B (batchTraj step x₀ k u) - xStar‖ ^ 2
  exact integral_mono hint_lhs hint_rhs fun ω ↦ havg_pt (batchIter step (fun j ↦ S j ω) x₀ k)

end ProbabilisticEngine

section StochasticDescent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Expected one-step stochastic USAM descent inequality: for i.i.d. uniform size-`τ` mini-batches
(`1 ≤ τ ≤ n`), componentwise convex `L_comp i`-smooth objectives (`L_comp i ≤ L_max`, `0 < L_max`),
valid lower bounds `ellStar`, `0 ≤ ρ ≤ 1 / L_max`, and `0 ≤ γ_b`:
`E‖x^{t+1} - xStar‖^2 - E‖x^t - xStar‖^2 ≤`
`-usamAlpha L_max ρ γ_b * E[f(x^t) - f(xStar)] +`
`(2 * γ_b - usamAlpha L_max ρ γ_b) * usamVarianceMeasure n τ f_comp ellStar xStar`. -/
theorem usamStochPolyak_stochastic_descent {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n τ : ℕ} (hτ1 : 1 ≤ τ) (hτn : τ ≤ n)
    {S : ℕ → Ω → Finset (Fin n)} (hS_meas : ∀ t, Measurable (S t))
    (hS_indep : iIndepFun S μ)
    (hS_law : ∀ t, μ.map (S t) =
      Measure.uniformOfFinset ((Finset.univ : Finset (Fin n)).powersetCard τ))
    {f_comp : Fin n → E → ℝ} {L_comp : Fin n → ℝ} {ellStar : Finset (Fin n) → ℝ}
    {L_max ρ γ_b : ℝ} (x₀ : E) (hL_max : 0 < L_max)
    (hf_conv : ∀ i, ConvexOn ℝ univ (f_comp i))
    (hL : ∀ i, TauCeti.HasLipschitzGrad (L_comp i) (f_comp i) (∇ (f_comp i)))
    (hle : ∀ i, L_comp i ≤ L_max)
    (hlow : ∀ S' ∈ (Finset.univ : Finset (Fin n)).powersetCard τ,
      ∀ y : E, ellStar S' ≤ miniBatchObj f_comp S' y)
    (hρ0 : 0 ≤ ρ) (hρL : ρ ≤ 1 / L_max) (hγb : 0 ≤ γ_b) (xStar : E) (t : ℕ) :
    ∫ ω, ‖usamStochPolyakIter f_comp ellStar ρ γ_b (fun k ↦ S k ω) x₀ (t + 1) - xStar‖ ^ 2 ∂μ -
        ∫ ω, ‖usamStochPolyakIter f_comp ellStar ρ γ_b (fun k ↦ S k ω) x₀ t - xStar‖ ^ 2 ∂μ ≤
      -usamAlpha L_max ρ γ_b *
          ∫ ω, (finiteSumObj f_comp
            (usamStochPolyakIter f_comp ellStar ρ γ_b (fun k ↦ S k ω) x₀ t) -
            finiteSumObj f_comp xStar) ∂μ +
        (2 * γ_b - usamAlpha L_max ρ γ_b) * usamVarianceMeasure n τ f_comp ellStar xStar := by
  let step := usamStochPolyakStep f_comp ellStar ρ γ_b
  have hint_norm := integrable_batchIter_norm_sq (μ := μ) hS_meas step x₀ xStar t
  have hint_obj := integrable_batchIter_obj_sub (μ := μ) hS_meas step (finiteSumObj f_comp) x₀
    xStar t
  set C := (2 * γ_b - usamAlpha L_max ρ γ_b) * usamVarianceMeasure n τ f_comp ellStar xStar
  have hint_tail : Integrable (fun ω ↦ -usamAlpha L_max ρ γ_b *
      (finiteSumObj f_comp (batchIter step (fun k ↦ S k ω) x₀ t) - finiteSumObj f_comp xStar) +
      C) μ :=
    (hint_obj.const_mul (-usamAlpha L_max ρ γ_b)).add (integrable_const C)
  have hint_rhs : Integrable (fun ω ↦ ‖batchIter step (fun k ↦ S k ω) x₀ t - xStar‖ ^ 2 +
      (-usamAlpha L_max ρ γ_b * (finiteSumObj f_comp (batchIter step (fun k ↦ S k ω) x₀ t) -
        finiteSumObj f_comp xStar) + C)) μ :=
    hint_norm.add hint_tail
  have hmono := integral_batchStep_avg_le hτn hS_meas hS_indep hS_law step x₀ xStar t
    (rhs := fun x ↦ ‖x - xStar‖ ^ 2 +
      (-usamAlpha L_max ρ γ_b * (finiteSumObj f_comp x - finiteSumObj f_comp xStar) + C))
    hint_rhs
    fun x ↦ by
      have hdesc := usamStochPolyakStep_avg_descent hτ1 hτn hL_max hf_conv hL hle hlow hρ0 hρL hγb
        x xStar
      dsimp only [C]
      linarith
  rw [integral_add hint_norm hint_tail,
    integral_add (hint_obj.const_mul (-usamAlpha L_max ρ γ_b)) (integrable_const C),
    integral_const_mul, integral_const, probReal_univ, one_smul] at hmono
  change ∫ ω, ‖batchIter step (fun k ↦ S k ω) x₀ (t + 1) - xStar‖ ^ 2 ∂μ ≤ _ at hmono
  have hXt_eq : ∀ j ω, usamStochPolyakIter f_comp ellStar ρ γ_b (fun k ↦ S k ω) x₀ j =
      batchIter step (fun k ↦ S k ω) x₀ j :=
    fun j ω ↦ usamStochPolyakIter_def f_comp ellStar ρ γ_b (fun k ↦ S k ω) x₀ j
  simp_rw [hXt_eq]
  linarith

end StochasticDescent

end Papers.arxiv_2606_01827
