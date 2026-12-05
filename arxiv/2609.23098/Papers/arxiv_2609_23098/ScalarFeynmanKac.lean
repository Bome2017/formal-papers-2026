module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksii Kachaiev, "A short operator proof
   of Hoeffding inequalities for Markov chains", arXiv:2609.23098 (v1),
   https://arxiv.org/abs/2609.23098. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_23098.ScalarMulOperators
public import TauCeti.Probability.MarkovChain.Filtered.Basic

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Integral

/-!
# Discrete-Time Feynman–Kac Formula and León–Perron Operator Domination

Formalization of the discrete-time Feynman–Kac MGF representation (`\label{eq:feynman-kac}`)
and León–Perron operator domination (`\label{lem:op-bound}`) from Section 2 of Oleksii Kachaiev,
*"A short operator proof of Hoeffding inequalities for Markov chains"* (`arXiv:2609.23098v1`).

## Main declarations

* `map_X_eq_invariant`: time-shift stationarity `μ.map (X t) = π` for a stationary Markov chain.
* `feynmanKacProductFrom` and `feynmanKacProduct`: discrete-time Feynman–Kac operator products
  `M_{t₀} P M_{t₀+1} P ⋯ P M_{t₀+n-1}` and `M_1 P M_2 P ⋯ P M_n` on `Lp ℂ 2 π`.
* `feynmanKac_eq` and `feynmanKac_zero_eq`: discrete-time Feynman–Kac representation of the
  exponential moment generating function via backward induction.
* `norm_adjoint_mul_self_eq_mul_adjoint`: C*-norm identity `‖A† * A‖ = ‖A * A†‖`.
* `leon_perron_op_domination` and `leon_perron_op_domination_shift`: León–Perron operator
  domination (`\label{lem:op-bound}`), bounding the Markov-chain MGF by a product of symmetrized
  one-step operator norms `‖M_{e^{θ f_t}}^{1/2} Q_λ M_{e^{θ f_t}}^{1/2}‖`.

## Source correspondence

* Section 2, León–Perron operator domination (`main.tex`,
  lines 305–360, `\label{lem:op-bound}`, `\label{eq:feynman-kac}`,
  `\label{eq:lemma6-inequality}`): `map_X_eq_invariant`, `feynmanKacProductFrom`,
  `feynmanKacProduct`, `feynmanKac_eq`, `feynmanKac_zero_eq`,
  `norm_adjoint_mul_self_eq_mul_adjoint`, `leon_perron_op_domination`,
  `leon_perron_op_domination_shift`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_23098

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal InnerProduct

section ScalarFeynmanKac

variable {𝒳 : Type*} [MeasurableSpace 𝒳]
variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Time-shift stationarity: if `X` is a Markov chain with transition kernel `P`, invariant
measure `π`, and initial distribution `μ.map (X 0) = π`, then `μ.map (X t) = π` for all `t`. -/
theorem map_X_eq_invariant {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → 𝒳}
    {P : Kernel 𝒳 𝒳} [IsMarkovKernel P] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hMC : TauCeti.Probability.IsMarkovChain ℱ X P μ)
    {π : Measure 𝒳} (hπ : P.Invariant π)
    (h0 : μ.map (X 0) = π) (t : ℕ) :
    μ.map (X t) = π := by
  have hX_meas : ∀ n, Measurable (X n) := fun n ↦ hMC.adapted.measurable
  induction t with
  | zero => exact h0
  | succ t ih =>
    have hstep : μ.map (X (t + 1)) = P ∘ₘ (μ.map (X t)) := by
      ext A hA
      have hmeas_real : Measurable (fun x : 𝒳 ↦ (P x).real A) :=
        (P.measurable_coe hA).ennreal_toReal
      have hint_real : Integrable (fun x : 𝒳 ↦ (P x).real A) (μ.map (X t)) := by
        refine Integrable.mono' (integrable_const (1 : ℝ)) hmeas_real.aestronglyMeasurable
          (Eventually.of_forall fun x ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
        exact (measureReal_mono (Set.subset_univ A)).trans_eq probReal_univ
      have hcond := hMC.condExp_indicator_add t 1 hA
      rw [pow_one] at hcond
      have hint_cond : ∫ ω, (X (t + 1) ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ =
          ∫ ω, (P (X t ω)).real A ∂μ := by
        rw [← integral_condExp (ℱ.le t)]
        exact integral_congr_ae hcond
      rw [integral_indicator_const (1 : ℝ) ((hX_meas (t + 1)) hA), smul_eq_mul, mul_one,
        ← integral_map (hX_meas t).aemeasurable hmeas_real.aestronglyMeasurable] at hint_cond
      have hbind_real : (P ∘ₘ (μ.map (X t))).real A = ∫ x, (P x).real A ∂(μ.map (X t)) := by
        rw [measureReal_def, Measure.bind_apply hA P.aemeasurable]
        have hae_eq : (fun x ↦ (P x).real A) = fun x ↦ (P x A).toReal := funext fun x ↦
          measureReal_def (P x) A
        rw [hae_eq, integral_toReal (P.measurable_coe hA).aemeasurable
          (Eventually.of_forall fun x ↦ measure_lt_top (P x) A)]
      have hreal_eq : (μ.map (X (t + 1))).real A = (P ∘ₘ (μ.map (X t))).real A := by
        rw [measureReal_def, Measure.map_apply (hX_meas (t + 1)) hA, ← measureReal_def,
          hint_cond, hbind_real]
      rw [← ENNReal.ofReal_toReal (measure_ne_top (μ.map (X (t + 1))) A),
        ← ENNReal.ofReal_toReal (measure_ne_top (P ∘ₘ (μ.map (X t))) A)]
      exact congrArg ENNReal.ofReal hreal_eq
    rw [hstep, ih]
    exact hπ.def

private lemma integrable_comp_of_invariant {P : Kernel 𝒳 𝒳} {π : Measure 𝒳}
    (hπ : P.Invariant π) {E : Type*} [NormedAddCommGroup E] {g : 𝒳 → E}
    (hg : Integrable g π) : Integrable g (P ∘ₘ π) := by
  have hdef : P ∘ₘ π = π := hπ.def
  rwa [hdef]

private lemma measurable_exp_mul {g : 𝒳 → ℝ} (hg : Measurable g) (θ : ℝ) :
    Measurable (fun x ↦ Real.exp (θ * g x)) :=
  Real.measurable_exp.comp (measurable_const.mul hg)

private lemma measurable_exp_mul_half {g : 𝒳 → ℝ} (hg : Measurable g) (θ : ℝ) :
    Measurable (fun x ↦ Real.exp (θ * g x / 2)) :=
  Real.measurable_exp.comp ((measurable_const.mul hg).div_const 2)

private def fkStep (P : Kernel 𝒳 𝒳) (f : ℕ → 𝒳 → ℝ) (θ : ℝ) : ℕ → ℕ → 𝒳 → ℝ
  | t, 0, x => Real.exp (θ * f t x)
  | t, k + 1, x => Real.exp (θ * f t x) * ∫ x', fkStep P f θ (t + 1) k x' ∂P x

private lemma fkStep_measurable_and_bounded (P : Kernel 𝒳 𝒳) [IsMarkovKernel P]
    {f : ℕ → 𝒳 → ℝ} (hf : ∀ t, Measurable (f t)) (hb : ∀ t, ∃ C : ℝ, ∀ x, |f t x| ≤ C)
    (θ : ℝ) (t k : ℕ) :
    Measurable (fkStep P f θ t k) ∧
      ∃ B : ℝ, ∀ x, ‖fkStep P f θ t k x‖ ≤ B := by
  induction k generalizing t with
  | zero =>
    refine ⟨measurable_exp_mul (hf t) θ, ?_⟩
    obtain ⟨B, hB⟩ := bounded_exp_mul (hb t) θ
    exact ⟨B, fun x ↦ by simpa [fkStep, Real.norm_eq_abs] using hB x⟩
  | succ k ih =>
    obtain ⟨hm_next, B_next, hB_next⟩ := ih (t + 1)
    obtain ⟨B_cur, hB_cur⟩ := bounded_exp_mul (hb t) θ
    have hm_int : Measurable (fun x ↦ ∫ x', fkStep P f θ (t + 1) k x' ∂P x) :=
      hm_next.stronglyMeasurable.integral_kernel.measurable
    refine ⟨(measurable_exp_mul (hf t) θ).mul hm_int, ?_⟩
    have hB_next0 : 0 ≤ max B_next 0 := le_max_right B_next 0
    have hB_cur0 : 0 ≤ max B_cur 0 := le_max_right B_cur 0
    refine ⟨max B_cur 0 * max B_next 0, fun x ↦ ?_⟩
    rw [fkStep, Real.norm_eq_abs, abs_mul]
    have hB_next' : ∀ y, ‖fkStep P f θ (t + 1) k y‖ ≤ max B_next 0 := fun y ↦
      (hB_next y).trans (le_max_left B_next 0)
    have hint_le : |∫ x', fkStep P f θ (t + 1) k x' ∂P x| ≤ max B_next 0 := by
      simpa [Real.norm_eq_abs] using
        norm_integral_le_of_norm_le_const (μ := P x) (Eventually.of_forall hB_next')
    exact mul_le_mul ((hB_cur x).trans (le_max_left B_cur 0)) hint_le (abs_nonneg _) hB_cur0

private lemma condExp_fkStep {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → 𝒳}
    {P : Kernel 𝒳 𝒳} [IsMarkovKernel P] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hMC : TauCeti.Probability.IsMarkovChain ℱ X P μ)
    {f : ℕ → 𝒳 → ℝ} (hf : ∀ t, Measurable (f t)) (hb : ∀ t, ∃ C : ℝ, ∀ x, |f t x| ≤ C)
    (θ : ℝ) (t k : ℕ) :
    μ[fun ω ↦ Real.exp (θ * ∑ s ∈ Finset.range (k + 1), f (t + s) (X (t + s) ω)) | ℱ t] =ᵐ[μ]
      fun ω ↦ fkStep P f θ t k (X t ω) := by
  have hX_meas : ∀ n, Measurable (X n) := fun n ↦ hMC.adapted.measurable
  induction k generalizing t with
  | zero =>
    obtain ⟨B, hB⟩ := bounded_exp_mul (hb t) θ
    have hsm : StronglyMeasurable[ℱ t] (fun ω ↦ Real.exp (θ * f t (X t ω))) :=
      ((measurable_exp_mul (hf t) θ).comp (hMC.adapted t)).stronglyMeasurable
    have hint : Integrable (fun ω ↦ Real.exp (θ * f t (X t ω))) μ :=
      ⟨(hsm.mono (ℱ.le t)).aestronglyMeasurable,
        .of_bounded (Eventually.of_forall fun ω ↦ by
          simpa [Real.norm_eq_abs] using hB (X t ω))⟩
    simpa [fkStep] using (condExp_of_stronglyMeasurable (ℱ.le t) hsm hint).eventuallyEq
  | succ k ih =>
    have hsplit : (fun ω ↦ Real.exp (θ * ∑ s ∈ Finset.range (k + 2), f (t + s) (X (t + s) ω))) =
        (fun ω ↦ Real.exp (θ * f t (X t ω))) *
          (fun ω ↦ Real.exp (θ * ∑ s ∈ Finset.range (k + 1),
            f ((t + 1) + s) (X ((t + 1) + s) ω))) := by
      ext ω
      rw [Pi.mul_apply, Finset.sum_range_succ', Nat.add_zero, add_comm, mul_add, Real.exp_add]
      congr 3
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hid : t + (s + 1) = (t + 1) + s := by omega
      rw [hid]
    obtain ⟨B_cur, hB_cur⟩ := bounded_exp_mul (hb t) θ
    obtain ⟨hm_next, B_next, hB_next⟩ := fkStep_measurable_and_bounded P hf hb θ (t + 1) k
    have hsm_t : StronglyMeasurable[ℱ t] (fun ω ↦ Real.exp (θ * f t (X t ω))) :=
      ((measurable_exp_mul (hf t) θ).comp (hMC.adapted t)).stronglyMeasurable
    have hsm_t1 : StronglyMeasurable[ℱ (t + 1)] (fun ω ↦ Real.exp (θ * f t (X t ω))) :=
      hsm_t.mono (ℱ.mono (Nat.le_succ t))
    have htail_bound : ∃ M : ℝ, ∀ ω,
        ‖Real.exp (θ * ∑ s ∈ Finset.range (k + 1),
          f ((t + 1) + s) (X ((t + 1) + s) ω))‖ ≤ M := by
      refine ⟨Real.exp (|θ| * ∑ s ∈ Finset.range (k + 1),
        (Classical.choose (hb ((t + 1) + s)) : ℝ)), fun ω ↦ ?_⟩
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
      calc
        θ * ∑ s ∈ Finset.range (k + 1), f ((t + 1) + s) (X ((t + 1) + s) ω) ≤
            |θ * ∑ s ∈ Finset.range (k + 1), f ((t + 1) + s) (X ((t + 1) + s) ω)| :=
          le_abs_self _
        _ = |θ| * |∑ s ∈ Finset.range (k + 1), f ((t + 1) + s) (X ((t + 1) + s) ω)| :=
          abs_mul _ _
        _ ≤ |θ| * ∑ s ∈ Finset.range (k + 1), |f ((t + 1) + s) (X ((t + 1) + s) ω)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg θ)
        _ ≤ |θ| * ∑ s ∈ Finset.range (k + 1), (Classical.choose (hb ((t + 1) + s)) : ℝ) := by
          gcongr with s _
          exact Classical.choose_spec (hb ((t + 1) + s)) _
    obtain ⟨M_tail, hM_tail⟩ := htail_bound
    have hint_tail : Integrable (fun ω ↦ Real.exp (θ * ∑ s ∈ Finset.range (k + 1),
        f ((t + 1) + s) (X ((t + 1) + s) ω))) μ := by
      refine ⟨?_, .of_bounded (Eventually.of_forall hM_tail)⟩
      refine (Real.measurable_exp.comp (measurable_const.mul ?_)).aestronglyMeasurable
      exact Finset.measurable_sum _ fun s _ ↦
        (hf ((t + 1) + s)).comp (hX_meas ((t + 1) + s))
    have hpull1 := condExp_stronglyMeasurable_mul_of_bound (ℱ.le (t + 1)) hsm_t1 hint_tail
      B_cur (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hB_cur (X t ω))
    have htower := condExp_condExp_of_le (μ := μ) (ℱ.mono (Nat.le_succ t)) (ℱ.le (t + 1))
      (f := (fun ω ↦ Real.exp (θ * f t (X t ω))) *
        (fun ω ↦ Real.exp (θ * ∑ s ∈ Finset.range (k + 1),
          f ((t + 1) + s) (X ((t + 1) + s) ω))))
    have hstep1 : μ[(fun ω ↦ Real.exp (θ * f t (X t ω))) *
        (fun ω ↦ Real.exp (θ * ∑ s ∈ Finset.range (k + 1),
          f ((t + 1) + s) (X ((t + 1) + s) ω))) | ℱ t] =ᵐ[μ]
        μ[(fun ω ↦ Real.exp (θ * f t (X t ω))) *
          (fun ω ↦ fkStep P f θ (t + 1) k (X (t + 1) ω)) | ℱ t] := by
      refine htower.symm.trans (condExp_congr_ae ?_)
      filter_upwards [hpull1, ih (t + 1)] with ω h1 h2
      rw [h1, Pi.mul_apply, Pi.mul_apply, h2]
    have hint_fk : Integrable (fun ω ↦ fkStep P f θ (t + 1) k (X (t + 1) ω)) μ :=
      ⟨(hm_next.comp (hX_meas (t + 1))).aestronglyMeasurable,
        .of_bounded (Eventually.of_forall fun ω ↦ hB_next (X (t + 1) ω))⟩
    have hpull2 := condExp_stronglyMeasurable_mul_of_bound (ℱ.le t) hsm_t hint_fk
      B_cur (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hB_cur (X t ω))
    have hmarkov := hMC.condExp_add t 1 hm_next ⟨B_next, hB_next⟩
    rw [hsplit]
    refine hstep1.trans (hpull2.trans ?_)
    filter_upwards [hmarkov] with ω hmω
    rw [Pi.mul_apply, hmω, pow_one]
    rfl

/-- Discrete-time Feynman–Kac operator product `M_{t₀} P M_{t₀+1} P ⋯ P M_{t₀+n-1}` on `Lp ℂ 2 π`
for `n` steps starting at time offset `t₀` (with the `0`-step product equal to the identity). -/
def feynmanKacProductFrom (P : Kernel 𝒳 𝒳) [IsMarkovKernel P]
    (π : Measure 𝒳) [IsProbabilityMeasure π] (hπ : P.Invariant π)
    (f : ℕ → 𝒳 → ℝ) {hf : ∀ t, Measurable (f t)} {hb : ∀ t, ∃ C : ℝ, ∀ x, |f t x| ≤ C}
    (θ : ℝ) : ℕ → ℕ → Lp ℂ 2 π →L[ℂ] Lp ℂ 2 π
  | _, 0 => 1
  | t₀, 1 =>
    realMulOp π (fun x ↦ Real.exp (θ * f t₀ x))
      (hf := Real.measurable_exp.comp (measurable_const.mul (hf t₀)))
      (hb := bounded_exp_mul (hb t₀) θ)
  | t₀, n + 2 =>
    realMulOp π (fun x ↦ Real.exp (θ * f t₀ x))
      (hf := Real.measurable_exp.comp (measurable_const.mul (hf t₀)))
      (hb := bounded_exp_mul (hb t₀) θ) *
      markovOp P π hπ *
      feynmanKacProductFrom P π hπ f (hf := hf) (hb := hb) θ (t₀ + 1) (n + 1)

/-- Zero-step evaluation of `feynmanKacProductFrom`. -/
@[simp]
theorem feynmanKacProductFrom_zero (P : Kernel 𝒳 𝒳) [IsMarkovKernel P]
    (π : Measure 𝒳) [IsProbabilityMeasure π] (hπ : P.Invariant π)
    (f : ℕ → 𝒳 → ℝ) {hf : ∀ t, Measurable (f t)} {hb : ∀ t, ∃ C : ℝ, ∀ x, |f t x| ≤ C}
    (θ : ℝ) (t₀ : ℕ) :
    feynmanKacProductFrom P π hπ f (hf := hf) (hb := hb) θ t₀ 0 = 1 :=
  (rfl)

/-- One-step evaluation of `feynmanKacProductFrom`. -/
@[simp]
theorem feynmanKacProductFrom_one (P : Kernel 𝒳 𝒳) [IsMarkovKernel P]
    (π : Measure 𝒳) [IsProbabilityMeasure π] (hπ : P.Invariant π)
    (f : ℕ → 𝒳 → ℝ) {hf : ∀ t, Measurable (f t)} {hb : ∀ t, ∃ C : ℝ, ∀ x, |f t x| ≤ C}
    (θ : ℝ) (t₀ : ℕ) :
    feynmanKacProductFrom P π hπ f (hf := hf) (hb := hb) θ t₀ 1 =
      realMulOp π (fun x ↦ Real.exp (θ * f t₀ x))
        (hf := Real.measurable_exp.comp (measurable_const.mul (hf t₀)))
        (hb := bounded_exp_mul (hb t₀) θ) :=
  (rfl)

/-- Recursive unfolding of `feynmanKacProductFrom` for `n + 2` steps. -/
theorem feynmanKacProductFrom_succ_succ (P : Kernel 𝒳 𝒳) [IsMarkovKernel P]
    (π : Measure 𝒳) [IsProbabilityMeasure π] (hπ : P.Invariant π)
    (f : ℕ → 𝒳 → ℝ) {hf : ∀ t, Measurable (f t)} {hb : ∀ t, ∃ C : ℝ, ∀ x, |f t x| ≤ C}
    (θ : ℝ) (t₀ n : ℕ) :
    feynmanKacProductFrom P π hπ f (hf := hf) (hb := hb) θ t₀ (n + 2) =
      realMulOp π (fun x ↦ Real.exp (θ * f t₀ x))
        (hf := Real.measurable_exp.comp (measurable_const.mul (hf t₀)))
        (hb := bounded_exp_mul (hb t₀) θ) *
      markovOp P π hπ *
      feynmanKacProductFrom P π hπ f (hf := hf) (hb := hb) θ (t₀ + 1) (n + 1) :=
  (rfl)

/-- `1`-indexed discrete-time Feynman–Kac operator product `M_1 P M_2 P ⋯ P M_n` on `Lp ℂ 2 π`. -/
def feynmanKacProduct (P : Kernel 𝒳 𝒳) [IsMarkovKernel P]
    (π : Measure 𝒳) [IsProbabilityMeasure π] (hπ : P.Invariant π)
    (f : ℕ → 𝒳 → ℝ) {hf : ∀ t, Measurable (f t)} {hb : ∀ t, ∃ C : ℝ, ∀ x, |f t x| ≤ C}
    (θ : ℝ) (n : ℕ) : Lp ℂ 2 π →L[ℂ] Lp ℂ 2 π :=
  feynmanKacProductFrom P π hπ f (hf := hf) (hb := hb) θ 1 n

/-- Definition lemma for `feynmanKacProduct`. -/
theorem feynmanKacProduct_def (P : Kernel 𝒳 𝒳) [IsMarkovKernel P]
    (π : Measure 𝒳) [IsProbabilityMeasure π] (hπ : P.Invariant π)
    (f : ℕ → 𝒳 → ℝ) {hf : ∀ t, Measurable (f t)} {hb : ∀ t, ∃ C : ℝ, ∀ x, |f t x| ≤ C}
    (θ : ℝ) (n : ℕ) :
    feynmanKacProduct P π hπ f (hf := hf) (hb := hb) θ n =
      feynmanKacProductFrom P π hπ f (hf := hf) (hb := hb) θ 1 n :=
  (rfl)

private lemma feynmanKacProductFrom_constOne_ae_eq (P : Kernel 𝒳 𝒳) [IsMarkovKernel P]
    (π : Measure 𝒳) [IsProbabilityMeasure π] (hπ : P.Invariant π)
    (f : ℕ → 𝒳 → ℝ) {hf : ∀ t, Measurable (f t)} {hb : ∀ t, ∃ C : ℝ, ∀ x, |f t x| ≤ C}
    (θ : ℝ) (t₀ k : ℕ) :
    (feynmanKacProductFrom P π hπ f (hf := hf) (hb := hb) θ t₀ (k + 1) (constOne π) : 𝒳 → ℂ) =ᵐ[π]
      fun x ↦ (fkStep P f θ t₀ k x : ℂ) := by
  induction k generalizing t₀ with
  | zero =>
    rw [feynmanKacProductFrom]
    filter_upwards [realMulOp_ae_eq π (fun x ↦ Real.exp (θ * f t₀ x))
      (hf := measurable_exp_mul (hf t₀) θ) (hb := bounded_exp_mul (hb t₀) θ) (constOne π),
      constOne_ae_eq π] with x hx1 hx2
    rw [hx1, hx2, mul_one]
    rfl
  | succ k ih =>
    rw [feynmanKacProductFrom]
    set v := feynmanKacProductFrom P π hπ f (hf := hf) (hb := hb) θ (t₀ + 1) (k + 1) (constOne π)
    obtain ⟨hm_next, B_next, hB_next⟩ := fkStep_measurable_and_bounded P hf hb θ (t₀ + 1) k
    have hae_comp : (v : 𝒳 → ℂ) =ᵐ[P ∘ₘ π] fun x' ↦ (fkStep P f θ (t₀ + 1) k x' : ℂ) := by
      have hdef : P ∘ₘ π = π := hπ.def
      rw [hdef]
      exact ih (t₀ + 1)
    have hint_fk : Integrable (fkStep P f θ (t₀ + 1) k) (P ∘ₘ π) :=
      integrable_comp_of_invariant hπ
        ⟨hm_next.aestronglyMeasurable, .of_bounded (Eventually.of_forall hB_next)⟩
    have hae_int := Measure.ae_integrable_of_integrable_comp hint_fk
    change ((realMulOp π (fun x ↦ Real.exp (θ * f t₀ x))
      (hf := measurable_exp_mul (hf t₀) θ) (hb := bounded_exp_mul (hb t₀) θ)
      (markovOp P π hπ v) : Lp ℂ 2 π) : 𝒳 → ℂ) =ᵐ[π]
      fun x ↦ (fkStep P f θ t₀ (k + 1) x : ℂ)
    filter_upwards [realMulOp_ae_eq π (fun x ↦ Real.exp (θ * f t₀ x))
        (hf := measurable_exp_mul (hf t₀) θ) (hb := bounded_exp_mul (hb t₀) θ)
        (markovOp P π hπ v),
      markovOp_ae_eq P π hπ v, Measure.ae_ae_of_ae_comp hae_comp, hae_int] with x hmx hPx hvx hix
    rw [hmx, hPx, integral_congr_ae hvx, integral_complex_ofReal, ← Complex.ofReal_mul]
    rfl

/-- Discrete-time Feynman–Kac representation (`\label{eq:feynman-kac}`) for `1`-indexed sums
`∑_{t=1}^n f_t(X_t)`:
`𝔼_π[exp(θ ∑_{t=1}^n f_t(X_t))] = Re ⟪1, M_1 P M_2 P ⋯ P M_n 1⟫`. -/
theorem feynmanKac_eq {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → 𝒳}
    {P : Kernel 𝒳 𝒳} [IsMarkovKernel P] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hMC : TauCeti.Probability.IsMarkovChain ℱ X P μ)
    {π : Measure 𝒳} [IsProbabilityMeasure π] (hπ : P.Invariant π)
    (h0 : μ.map (X 0) = π)
    (f : ℕ → 𝒳 → ℝ) (hf : ∀ t, Measurable (f t)) (hb : ∀ t, ∃ C : ℝ, ∀ x, |f t x| ≤ C)
    (θ : ℝ) (n : ℕ) :
    ∫ ω, Real.exp (θ * ∑ t ∈ Finset.range n, f (t + 1) (X (t + 1) ω)) ∂μ =
      (inner ℂ (constOne π)
        (feynmanKacProduct P π hπ f (hf := hf) (hb := hb) θ n (constOne π))).re := by
  have hX_meas : ∀ m, Measurable (X m) := fun m ↦ hMC.adapted.measurable
  cases n with
  | zero =>
    simp [feynmanKacProduct, feynmanKacProductFrom]
  | succ k =>
    have hsum : (fun ω ↦ Real.exp (θ * ∑ t ∈ Finset.range (k + 1), f (t + 1) (X (t + 1) ω))) =
        fun ω ↦ Real.exp (θ * ∑ s ∈ Finset.range (k + 1), f (1 + s) (X (1 + s) ω)) := by
      ext ω
      congr 2
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Nat.add_comm s 1]
    obtain ⟨hm_fk, B_fk, hB_fk⟩ := fkStep_measurable_and_bounded P hf hb θ 1 k
    rw [hsum, ← integral_condExp (ℱ.le 1), integral_congr_ae (condExp_fkStep hMC hf hb θ 1 k),
      ← integral_map (hX_meas 1).aemeasurable hm_fk.aestronglyMeasurable,
      map_X_eq_invariant hMC hπ h0 1]
    rw [feynmanKacProduct, inner_constOne_eq_integral,
      integral_congr_ae (feynmanKacProductFrom_constOne_ae_eq P π hπ f
        (hf := hf) (hb := hb) θ 1 k),
      integral_complex_ofReal, Complex.ofReal_re]

/-- Discrete-time Feynman–Kac representation for `0`-indexed sums `∑_{t=0}^{n-1} f_t(X_t)`:
`𝔼_π[exp(θ ∑_{t=0}^{n-1} f_t(X_t))] = Re ⟪1, M_0 P M_1 P ⋯ P M_{n-1} 1⟫`. -/
theorem feynmanKac_zero_eq {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → 𝒳}
    {P : Kernel 𝒳 𝒳} [IsMarkovKernel P] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hMC : TauCeti.Probability.IsMarkovChain ℱ X P μ)
    {π : Measure 𝒳} [IsProbabilityMeasure π] (hπ : P.Invariant π)
    (h0 : μ.map (X 0) = π)
    (f : ℕ → 𝒳 → ℝ) (hf : ∀ t, Measurable (f t)) (hb : ∀ t, ∃ C : ℝ, ∀ x, |f t x| ≤ C)
    (θ : ℝ) (n : ℕ) :
    ∫ ω, Real.exp (θ * ∑ t ∈ Finset.range n, f t (X t ω)) ∂μ =
      (inner ℂ (constOne π)
        (feynmanKacProductFrom P π hπ f (hf := hf) (hb := hb) θ 0 n (constOne π))).re := by
  have hX_meas : ∀ m, Measurable (X m) := fun m ↦ hMC.adapted.measurable
  cases n with
  | zero =>
    simp [feynmanKacProductFrom]
  | succ k =>
    have hsum : (fun ω ↦ Real.exp (θ * ∑ t ∈ Finset.range (k + 1), f t (X t ω))) =
        fun ω ↦ Real.exp (θ * ∑ s ∈ Finset.range (k + 1), f (0 + s) (X (0 + s) ω)) := by
      simp
    obtain ⟨hm_fk, B_fk, hB_fk⟩ := fkStep_measurable_and_bounded P hf hb θ 0 k
    rw [hsum, ← integral_condExp (ℱ.le 0), integral_congr_ae (condExp_fkStep hMC hf hb θ 0 k),
      ← integral_map (hX_meas 0).aemeasurable hm_fk.aestronglyMeasurable, h0]
    rw [inner_constOne_eq_integral,
      integral_congr_ae (feynmanKacProductFrom_constOne_ae_eq P π hπ f
        (hf := hf) (hb := hb) θ 0 k),
      integral_complex_ofReal, Complex.ofReal_re]

/-! ### C*-identity and León–Perron operator domination (`lem:op-bound`) -/

/-- C*-norm identity `‖A† * A‖ = ‖A * A†‖` for bounded operators on `Lp ℂ 2 π`. -/
theorem norm_adjoint_mul_self_eq_mul_adjoint (π : Measure 𝒳)
    (A : Lp ℂ 2 π →L[ℂ] Lp ℂ 2 π) :
    ‖ContinuousLinearMap.adjoint A * A‖ = ‖A * ContinuousLinearMap.adjoint A‖ := by
  have h1 : ‖ContinuousLinearMap.adjoint A * A‖ = ‖A‖ * ‖A‖ :=
    ContinuousLinearMap.norm_adjoint_comp_self A
  have h2 : ‖A * ContinuousLinearMap.adjoint A‖ =
      ‖ContinuousLinearMap.adjoint A‖ * ‖ContinuousLinearMap.adjoint A‖ := by
    have h := ContinuousLinearMap.norm_adjoint_comp_self (ContinuousLinearMap.adjoint A)
    rw [ContinuousLinearMap.adjoint_adjoint] at h
    exact h
  rw [h1, h2, LinearIsometryEquiv.norm_map]

private lemma norm_symmetrized_step_eq (π : Measure 𝒳) [IsProbabilityMeasure π]
    (g : 𝒳 → ℝ) (hg : Measurable g) (hb : ∃ C : ℝ, ∀ x, |g x| ≤ C)
    (θ lam : ℝ) (hlam0 : 0 ≤ lam) :
    ‖leonPerronSqrt π lam *
        realMulOp π (fun x ↦ Real.exp (θ * g x))
          (hf := measurable_exp_mul hg θ) (hb := bounded_exp_mul hb θ) *
        leonPerronSqrt π lam‖ =
      ‖realMulOp π (fun x ↦ Real.exp (θ * g x / 2))
          (hf := measurable_exp_mul_half hg θ)
          (hb := bounded_exp_mul_half hb θ) *
        leonPerronOp π lam *
        realMulOp π (fun x ↦ Real.exp (θ * g x / 2))
          (hf := measurable_exp_mul_half hg θ)
          (hb := bounded_exp_mul_half hb θ)‖ := by
  set M_half := realMulOp π (fun x ↦ Real.exp (θ * g x / 2))
    (hf := measurable_exp_mul_half hg θ) (hb := bounded_exp_mul_half hb θ)
  set M_full := realMulOp π (fun x ↦ Real.exp (θ * g x))
    (hf := measurable_exp_mul hg θ) (hb := bounded_exp_mul hb θ)
  set Q_half := leonPerronSqrt π lam
  set A := M_half * Q_half
  have hA_adj : ContinuousLinearMap.adjoint A = Q_half * M_half := by
    change ContinuousLinearMap.adjoint (M_half ∘L Q_half) = Q_half ∘L M_half
    rw [ContinuousLinearMap.adjoint_comp, (isSelfAdjoint_realMulOp π _).adjoint_eq,
      (isSelfAdjoint_leonPerronSqrt π lam).adjoint_eq]
  have hM_sq : M_half * M_half = M_full :=
    realMulOp_exp_half_sq π g θ
      (hf_half := measurable_exp_mul_half hg θ) (hb_half := bounded_exp_mul_half hb θ)
      (hf_full := measurable_exp_mul hg θ) (hb_full := bounded_exp_mul hb θ)
  have hQ_sq : Q_half * Q_half = leonPerronOp π lam :=
    leonPerronSqrt_mul_leonPerronSqrt π hlam0
  have hAA1 : ContinuousLinearMap.adjoint A * A = Q_half * M_full * Q_half := by
    calc
      ContinuousLinearMap.adjoint A * A = (Q_half * M_half) * (M_half * Q_half) := by rw [hA_adj]
      _ = Q_half * (M_half * M_half) * Q_half := by simp [mul_assoc]
      _ = Q_half * M_full * Q_half := by rw [hM_sq]
  have hAA2 : A * ContinuousLinearMap.adjoint A = M_half * leonPerronOp π lam * M_half := by
    calc
      A * ContinuousLinearMap.adjoint A = (M_half * Q_half) * (Q_half * M_half) := by rw [hA_adj]
      _ = M_half * (Q_half * Q_half) * M_half := by simp [mul_assoc]
      _ = M_half * leonPerronOp π lam * M_half := by rw [hQ_sq]
  have hnorm := norm_adjoint_mul_self_eq_mul_adjoint π A
  rw [hAA1, hAA2] at hnorm
  exact hnorm

private def contractedTailOp (P : Kernel 𝒳 𝒳) [IsMarkovKernel P]
    (π : Measure 𝒳) [IsProbabilityMeasure π] (hπ : P.Invariant π)
    (f : ℕ → 𝒳 → ℝ) {hf : ∀ t, Measurable (f t)} {hb : ∀ t, ∃ C : ℝ, ∀ x, |f t x| ≤ C}
    (θ lam : ℝ) : ℕ → ℕ → Lp ℂ 2 π →L[ℂ] Lp ℂ 2 π
  | t₀, 0 =>
    leonPerronSqrt π lam *
      realMulOp π (fun x ↦ Real.exp (θ * f t₀ x))
        (hf := measurable_exp_mul (hf t₀) θ) (hb := bounded_exp_mul (hb t₀) θ) *
      leonPerronSqrt π lam
  | t₀, k + 1 =>
    leonPerronSqrt π lam *
      realMulOp π (fun x ↦ Real.exp (θ * f t₀ x))
        (hf := measurable_exp_mul (hf t₀) θ) (hb := bounded_exp_mul (hb t₀) θ) *
      leonPerronSqrt π lam *
      contractionFactorOp P π hπ lam *
      contractedTailOp P π hπ f (hf := hf) (hb := hb) θ lam (t₀ + 1) k

private lemma leonPerronSqrt_feynmanKacProductFrom_constOne (P : Kernel 𝒳 𝒳) [IsMarkovKernel P]
    (π : Measure 𝒳) [IsProbabilityMeasure π] (hπ : P.Invariant π)
    (f : ℕ → 𝒳 → ℝ) {hf : ∀ t, Measurable (f t)} {hb : ∀ t, ∃ C : ℝ, ∀ x, |f t x| ≤ C}
    (θ lam : ℝ) (h0 : 0 ≤ lam) (hlam : ‖markovOp P π hπ - constProj π‖ ≤ lam)
    (t₀ k : ℕ) :
    leonPerronSqrt π lam
        (feynmanKacProductFrom P π hπ f (hf := hf) (hb := hb) θ t₀ (k + 1) (constOne π)) =
      contractedTailOp P π hπ f (hf := hf) (hb := hb) θ lam t₀ k (constOne π) := by
  have hP := markovOp_eq_leonPerronSqrt_mul_contractionFactorOp P π hπ h0 hlam
  induction k generalizing t₀ with
  | zero =>
    rw [feynmanKacProductFrom, contractedTailOp]
    change leonPerronSqrt π lam
        (realMulOp π (fun x ↦ Real.exp (θ * f t₀ x))
          (hf := measurable_exp_mul (hf t₀) θ) (hb := bounded_exp_mul (hb t₀) θ)
          (constOne π)) =
      leonPerronSqrt π lam
        (realMulOp π (fun x ↦ Real.exp (θ * f t₀ x))
          (hf := measurable_exp_mul (hf t₀) θ) (hb := bounded_exp_mul (hb t₀) θ)
          (leonPerronSqrt π lam (constOne π)))
    rw [leonPerronSqrt_constOne]
  | succ k ih =>
    rw [feynmanKacProductFrom, contractedTailOp, hP]
    change leonPerronSqrt π lam
        (realMulOp π (fun x ↦ Real.exp (θ * f t₀ x))
          (hf := measurable_exp_mul (hf t₀) θ) (hb := bounded_exp_mul (hb t₀) θ)
          (leonPerronSqrt π lam
            (contractionFactorOp P π hπ lam
              (leonPerronSqrt π lam
                (feynmanKacProductFrom P π hπ f (hf := hf) (hb := hb) θ (t₀ + 1) (k + 1)
                  (constOne π)))))) =
      leonPerronSqrt π lam
        (realMulOp π (fun x ↦ Real.exp (θ * f t₀ x))
          (hf := measurable_exp_mul (hf t₀) θ) (hb := bounded_exp_mul (hb t₀) θ)
          (leonPerronSqrt π lam
            (contractionFactorOp P π hπ lam
              (contractedTailOp P π hπ f (hf := hf) (hb := hb) θ lam (t₀ + 1) k (constOne π)))))
    rw [ih (t₀ + 1)]

private lemma norm_contractedTailOp_le (P : Kernel 𝒳 𝒳) [IsMarkovKernel P]
    (π : Measure 𝒳) [IsProbabilityMeasure π] (hπ : P.Invariant π)
    (f : ℕ → 𝒳 → ℝ) {hf : ∀ t, Measurable (f t)} {hb : ∀ t, ∃ C : ℝ, ∀ x, |f t x| ≤ C}
    (θ lam : ℝ) (h0 : 0 ≤ lam) (hlam : ‖markovOp P π hπ - constProj π‖ ≤ lam)
    (t₀ k : ℕ) :
    ‖contractedTailOp P π hπ f (hf := hf) (hb := hb) θ lam t₀ k‖ ≤
      ∏ s ∈ Finset.range (k + 1),
        ‖leonPerronSqrt π lam *
          realMulOp π (fun x ↦ Real.exp (θ * f (t₀ + s) x))
            (hf := measurable_exp_mul (hf (t₀ + s)) θ)
            (hb := bounded_exp_mul (hb (t₀ + s)) θ) *
          leonPerronSqrt π lam‖ := by
  have hK : ‖contractionFactorOp P π hπ lam‖ ≤ 1 :=
    norm_contractionFactorOp_le_one P π hπ h0 hlam
  induction k generalizing t₀ with
  | zero =>
    simp [contractedTailOp]
  | succ k ih =>
    rw [contractedTailOp, Finset.prod_range_succ', Nat.add_zero]
    set C₀ := leonPerronSqrt π lam *
      realMulOp π (fun x ↦ Real.exp (θ * f t₀ x))
        (hf := measurable_exp_mul (hf t₀) θ) (hb := bounded_exp_mul (hb t₀) θ) *
      leonPerronSqrt π lam
    set T := contractedTailOp P π hπ f (hf := hf) (hb := hb) θ lam (t₀ + 1) k
    have hprod : ∏ s ∈ Finset.range (k + 1),
        ‖leonPerronSqrt π lam *
          realMulOp π (fun x ↦ Real.exp (θ * f (t₀ + (s + 1)) x))
            (hf := measurable_exp_mul (hf (t₀ + (s + 1))) θ)
            (hb := bounded_exp_mul (hb (t₀ + (s + 1))) θ) *
          leonPerronSqrt π lam‖ =
        ∏ s ∈ Finset.range (k + 1),
        ‖leonPerronSqrt π lam *
          realMulOp π (fun x ↦ Real.exp (θ * f ((t₀ + 1) + s) x))
            (hf := measurable_exp_mul (hf ((t₀ + 1) + s)) θ)
            (hb := bounded_exp_mul (hb ((t₀ + 1) + s)) θ) *
          leonPerronSqrt π lam‖ := by
      refine Finset.prod_congr rfl fun s _ ↦ ?_
      have hid : t₀ + (s + 1) = (t₀ + 1) + s := by omega
      simp [hid]
    rw [hprod, mul_comm]
    calc
      ‖C₀ * contractionFactorOp P π hπ lam * T‖ ≤
          ‖C₀ * contractionFactorOp P π hπ lam‖ * ‖T‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (‖C₀‖ * ‖contractionFactorOp P π hπ lam‖) * ‖T‖ :=
        mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
      _ ≤ (‖C₀‖ * 1) * ‖T‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hK (norm_nonneg _)) (norm_nonneg _)
      _ = ‖C₀‖ * ‖T‖ := by rw [mul_one]
      _ ≤ ‖C₀‖ * ∏ s ∈ Finset.range (k + 1),
          ‖leonPerronSqrt π lam *
            realMulOp π (fun x ↦ Real.exp (θ * f ((t₀ + 1) + s) x))
              (hf := measurable_exp_mul (hf ((t₀ + 1) + s)) θ)
              (hb := bounded_exp_mul (hb ((t₀ + 1) + s)) θ) *
            leonPerronSqrt π lam‖ :=
        mul_le_mul_of_nonneg_left (ih (t₀ + 1)) (norm_nonneg _)

/-- León–Perron operator domination (`\label{lem:op-bound}`): for any stationary Markov chain
`(X_t)` with invariant probability measure `π`, any `lam ≥ ‖P - Π‖` with `0 ≤ lam`, and every
`θ : ℝ`, the exponential moment generating function is bounded by the product of symmetrized
one-step operator norms:
`𝔼_π[exp(θ ∑_{t=1}^n f_t(X_t))] ≤ ∏_{t=1}^n ‖M_{e^{θ f_t}}^{1/2} Q_λ M_{e^{θ f_t}}^{1/2}‖`. -/
theorem leon_perron_op_domination {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → 𝒳}
    {P : Kernel 𝒳 𝒳} [IsMarkovKernel P] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hMC : TauCeti.Probability.IsMarkovChain ℱ X P μ)
    {π : Measure 𝒳} [IsProbabilityMeasure π] (hπ : P.Invariant π)
    {lam : ℝ} (h0 : 0 ≤ lam) (hlam : ‖markovOp P π hπ - constProj π‖ ≤ lam)
    (hp0 : μ.map (X 0) = π)
    (f : ℕ → 𝒳 → ℝ) (hf : ∀ t, Measurable (f t)) (hb : ∀ t, ∃ C : ℝ, ∀ x, |f t x| ≤ C)
    (θ : ℝ) (n : ℕ) :
    ∫ ω, Real.exp (θ * ∑ t ∈ Finset.range n, f (t + 1) (X (t + 1) ω)) ∂μ ≤
      ∏ t ∈ Finset.range n,
        ‖realMulOp π (fun x ↦ Real.exp (θ * f (t + 1) x / 2))
            (hf := Real.measurable_exp.comp ((measurable_const.mul (hf (t + 1))).div_const 2))
            (hb := bounded_exp_mul_half (hb (t + 1)) θ) *
          leonPerronOp π lam *
          realMulOp π (fun x ↦ Real.exp (θ * f (t + 1) x / 2))
            (hf := Real.measurable_exp.comp ((measurable_const.mul (hf (t + 1))).div_const 2))
            (hb := bounded_exp_mul_half (hb (t + 1)) θ)‖ := by
  rw [feynmanKac_eq hMC hπ hp0 f hf hb θ n]
  cases n with
  | zero =>
    simp [feynmanKacProduct, feynmanKacProductFrom]
  | succ k =>
    have hinner : inner ℂ (constOne π)
        (feynmanKacProduct P π hπ f (hf := hf) (hb := hb) θ (k + 1) (constOne π)) =
        inner ℂ (constOne π)
          (contractedTailOp P π hπ f (hf := hf) (hb := hb) θ lam 1 k (constOne π)) := by
      calc
        inner ℂ (constOne π)
            (feynmanKacProduct P π hπ f (hf := hf) (hb := hb) θ (k + 1) (constOne π)) =
          inner ℂ (leonPerronSqrt π lam (constOne π))
            (feynmanKacProduct P π hπ f (hf := hf) (hb := hb) θ (k + 1) (constOne π)) := by
            rw [leonPerronSqrt_constOne]
        _ = inner ℂ (ContinuousLinearMap.adjoint (leonPerronSqrt π lam) (constOne π))
            (feynmanKacProduct P π hπ f (hf := hf) (hb := hb) θ (k + 1) (constOne π)) := by
            rw [(isSelfAdjoint_leonPerronSqrt π lam).adjoint_eq]
        _ = inner ℂ (constOne π) (leonPerronSqrt π lam
            (feynmanKacProduct P π hπ f (hf := hf) (hb := hb) θ (k + 1) (constOne π))) :=
            ContinuousLinearMap.adjoint_inner_left _ _ _
        _ = inner ℂ (constOne π)
            (contractedTailOp P π hπ f (hf := hf) (hb := hb) θ lam 1 k (constOne π)) := by
            rw [feynmanKacProduct,
              leonPerronSqrt_feynmanKacProductFrom_constOne P π hπ f θ lam h0 hlam]
    rw [hinner]
    set tail := contractedTailOp P π hπ f (hf := hf) (hb := hb) θ lam 1 k
    calc
      (inner ℂ (constOne π) (tail (constOne π))).re ≤
          ‖inner ℂ (constOne π) (tail (constOne π))‖ := Complex.re_le_norm _
      _ ≤ ‖constOne π‖ * ‖tail (constOne π)‖ := norm_inner_le_norm _ _
      _ ≤ ‖constOne π‖ * (‖tail‖ * ‖constOne π‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ = ‖tail‖ := by rw [norm_constOne, one_mul, mul_one]
      _ ≤ ∏ s ∈ Finset.range (k + 1),
          ‖leonPerronSqrt π lam *
            realMulOp π (fun x ↦ Real.exp (θ * f (1 + s) x))
              (hf := measurable_exp_mul (hf (1 + s)) θ)
              (hb := bounded_exp_mul (hb (1 + s)) θ) *
            leonPerronSqrt π lam‖ :=
        norm_contractedTailOp_le P π hπ f θ lam h0 hlam 1 k
      _ = ∏ t ∈ Finset.range (k + 1),
          ‖realMulOp π (fun x ↦ Real.exp (θ * f (t + 1) x / 2))
              (hf := measurable_exp_mul_half (hf (t + 1)) θ)
              (hb := bounded_exp_mul_half (hb (t + 1)) θ) *
            leonPerronOp π lam *
            realMulOp π (fun x ↦ Real.exp (θ * f (t + 1) x / 2))
              (hf := measurable_exp_mul_half (hf (t + 1)) θ)
              (hb := bounded_exp_mul_half (hb (t + 1)) θ)‖ := by
        refine Finset.prod_congr rfl fun t _ ↦ ?_
        have hcomm : 1 + t = t + 1 := Nat.add_comm 1 t
        simp_rw [hcomm]
        exact norm_symmetrized_step_eq π (f (t + 1)) (hf (t + 1)) (hb (t + 1)) θ lam h0

/-- Shifted-observable variant of León–Perron operator domination (`\label{lem:op-bound}`),
indexing observables `f_0, …, f_{n-1}` starting at `0` against states `X_1, …, X_n`:
`𝔼_π[exp(θ ∑_{t=0}^{n-1} f_t(X_{t+1}))]` is at most
`∏_{t=0}^{n-1} ‖M_{e^{θ f_t}}^{1/2} Q_λ M_{e^{θ f_t}}^{1/2}‖`. -/
theorem leon_perron_op_domination_shift {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → 𝒳}
    {P : Kernel 𝒳 𝒳} [IsMarkovKernel P] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hMC : TauCeti.Probability.IsMarkovChain ℱ X P μ)
    {π : Measure 𝒳} [IsProbabilityMeasure π] (hπ : P.Invariant π)
    {lam : ℝ} (h0 : 0 ≤ lam) (hlam : ‖markovOp P π hπ - constProj π‖ ≤ lam)
    (hp0 : μ.map (X 0) = π)
    (f : ℕ → 𝒳 → ℝ) (hf : ∀ t, Measurable (f t)) (hb : ∀ t, ∃ C : ℝ, ∀ x, |f t x| ≤ C)
    (θ : ℝ) (n : ℕ) :
    ∫ ω, Real.exp (θ * ∑ t ∈ Finset.range n, f t (X (t + 1) ω)) ∂μ ≤
      ∏ t ∈ Finset.range n,
        ‖realMulOp π (fun x ↦ Real.exp (θ * f t x / 2))
            (hf := Real.measurable_exp.comp ((measurable_const.mul (hf t)).div_const 2))
            (hb := bounded_exp_mul_half (hb t) θ) *
          leonPerronOp π lam *
          realMulOp π (fun x ↦ Real.exp (θ * f t x / 2))
            (hf := Real.measurable_exp.comp ((measurable_const.mul (hf t)).div_const 2))
            (hb := bounded_exp_mul_half (hb t) θ)‖ := by
  let g : ℕ → 𝒳 → ℝ := fun k x ↦ f (k - 1) x
  have hg : ∀ k, Measurable (g k) := fun k ↦ hf (k - 1)
  have hgb : ∀ k, ∃ C : ℝ, ∀ x, |g k x| ≤ C := fun k ↦ hb (k - 1)
  simpa [g] using leon_perron_op_domination hMC hπ h0 hlam hp0 g hg hgb θ n

end ScalarFeynmanKac

end

end Papers.arxiv_2609_23098
