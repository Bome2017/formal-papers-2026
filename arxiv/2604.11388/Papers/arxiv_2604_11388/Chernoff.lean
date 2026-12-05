module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Szyfelbein, "Min-Sum Set Cover on
   Parallel Machines", arXiv:2604.11388, https://arxiv.org/abs/2604.11388. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.Chernoff
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2604_11388.Defs
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Moments.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Weighted Chernoff Bound and Self-Bounding Concentration

Formalizes the weighted Chernoff bound from Section 2 (`main.tex:169-176`) and Appendix A
(`main.tex:431-494`) of Michał Szyfelbein, *Min-Sum Set Cover on Parallel Machines*
(`arXiv:2604.11388`), together with its finite product `PMF` specialization (built on
`CslibFrontier.Probability.Chernoff`) and the Boucheron–Lugosi–Massart lower-tail concentration
inequality for `(1, 0)`-self-bounding functions on product `PMF`s (used to prove Lemma 5.5
rigorously without assuming independence of element coverage indicators).

## Main results

* `weighted_chernoff_mgf_le`: MGF bound `mgf (∑ w_i X_i) μ t ≤ exp ((exp t - 1) * 𝔼[∑ w_i X_i])`.
* `weighted_chernoff_upper`, `weighted_chernoff_lower`, `weighted_chernoff_bound`:
  Theorem 2.1 / Appendix A (`main.tex:169-176`, `434-441`).
* `weighted_chernoff_upper_of_le`: upper-tail bound with an upper bound `B ≥ 𝔼[X]`.
* `pmf_weighted_chernoff_upper_of_le`: finite product `PMF` weighted upper-tail bound via
  `Cslib.Probability.PMF.pi_sum_ge_one_add_mul_le_exp_log`.
* `IsSelfBounding.pi_le_one_sub_mul`: lower-tail exponential concentration
  `Pr[f ≤ (1 - ε) * μ] ≤ exp (-ε^2 * μ₀ / 2)` for `(1, 0)`-self-bounding functions `f`.
-/

public section

namespace Papers.arxiv_2604_11388

open Finset MeasureTheory ProbabilityTheory
open scoped Topology

/-! ## Section 2 & Appendix A: Weighted Chernoff Bound (General Probability Space) -/

section WeightedChernoff

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {ι : Type*} [Fintype ι]

/-- Convexity chord estimate for `y ↦ exp (t * y)` on `[0, 1]`:
`exp (t * y) ≤ 1 + (exp t - 1) * y` for every `y ∈ [0, 1]` and `t : ℝ`. -/
private theorem exp_mul_le_chord {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    Real.exp (t * y) ≤ 1 + (Real.exp t - 1) * y := by
  have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ t)
    (sub_nonneg.mpr hy.2) hy.1 (sub_add_cancel 1 y)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one, mul_comm y t] at h
  linarith

/-- Pointwise integrability of a bounded measurable function on a probability space. -/
private theorem integrable_of_mem_Icc {f : Ω → ℝ} (hmeas : Measurable f)
    (hbdd : ∀ ω, f ω ∈ Set.Icc (0 : ℝ) 1) : Integrable f μ :=
  Integrable.of_bound hmeas.aestronglyMeasurable 1 <| Filter.Eventually.of_forall fun ω ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hbdd ω).1]
    exact (hbdd ω).2

/-- Pointwise integrability of `exp (t * f)` for a `[0, 1]`-valued measurable function. -/
private theorem integrable_exp_mul_of_mem_Icc {f : Ω → ℝ} (hmeas : Measurable f)
    (hbdd : ∀ ω, f ω ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    Integrable (fun ω ↦ Real.exp (t * f ω)) μ := by
  refine Integrable.of_bound (hmeas.const_mul t |>.exp.aestronglyMeasurable)
    (max 1 (Real.exp t)) (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hle := exp_mul_le_chord (hbdd ω) t
  rcases le_or_gt (Real.exp t) 1 with ht | ht
  · have : (Real.exp t - 1) * f ω ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (hbdd ω).1
    exact le_trans (by linarith) (le_max_left 1 (Real.exp t))
  · have : (Real.exp t - 1) * f ω ≤ Real.exp t - 1 :=
      mul_le_of_le_one_right (by linarith) (hbdd ω).2
    exact le_trans (by linarith) (le_max_right 1 (Real.exp t))

/-- Appendix A MGF bound (`main.tex:450-466`): for independent `[0, 1]`-valued random variables
`X_i` and weights `w_i ∈ [0, 1]`,
`mgf (∑ w_i * X_i) μ t ≤ exp ((exp t - 1) * ∫ (∑ w_i * X_i) ∂μ)` for all `t : ℝ`. -/
theorem weighted_chernoff_mgf_le {X : ι → Ω → ℝ} {w : ι → ℝ}
    (hmeas : ∀ i, Measurable (X i))
    (hindep : iIndepFun X μ)
    (hX : ∀ i ω, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (hw : ∀ i, w i ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    mgf (fun ω ↦ ∑ i, w i * X i ω) μ t ≤
      Real.exp ((Real.exp t - 1) * ∫ ω, (∑ i, w i * X i ω) ∂μ) := by
  let Y : ι → Ω → ℝ := fun i ω ↦ w i * X i ω
  have hYmeas : ∀ i, Measurable (Y i) := fun i ↦ (hmeas i).const_mul (w i)
  have hYmem : ∀ i ω, Y i ω ∈ Set.Icc (0 : ℝ) 1 := fun i ω ↦
    ⟨mul_nonneg (hw i).1 (hX i ω).1, by nlinarith [(hw i).1, (hw i).2, (hX i ω).1, (hX i ω).2]⟩
  have hYint : ∀ i, Integrable (Y i) μ := fun i ↦ integrable_of_mem_Icc (hYmeas i) (hYmem i)
  have hYindep : iIndepFun Y μ :=
    hindep.comp (fun i x ↦ w i * x) (fun i ↦ measurable_const.mul measurable_id)
  have hsum : (fun ω ↦ ∑ i, w i * X i ω) = ∑ i, Y i := by
    funext ω
    simp [Y]
  have hsingle : ∀ i, mgf (Y i) μ t ≤ Real.exp ((Real.exp t - 1) * ∫ ω, Y i ω ∂μ) := by
    intro i
    have h1 : mgf (Y i) μ t ≤ ∫ ω, (1 + (Real.exp t - 1) * Y i ω) ∂μ := by
      unfold mgf
      refine integral_mono (integrable_exp_mul_of_mem_Icc (hYmeas i) (hYmem i) t)
        ((integrable_const (1 : ℝ)).add ((hYint i).const_mul _)) fun ω ↦ ?_
      exact exp_mul_le_chord (hYmem i ω) t
    have h2 : ∫ ω, (1 + (Real.exp t - 1) * Y i ω) ∂μ = 1 + (Real.exp t - 1) * ∫ ω, Y i ω ∂μ := by
      rw [integral_add (integrable_const _) ((hYint i).const_mul _), integral_const,
        probReal_univ, one_smul, integral_const_mul]
    rw [h2] at h1
    exact h1.trans (by linarith [Real.add_one_le_exp ((Real.exp t - 1) * ∫ ω, Y i ω ∂μ)])
  rw [hsum, hYindep.mgf_sum hYmeas]
  have hint_sum : ∫ ω, (∑ i, Y i) ω ∂μ = ∑ i, ∫ ω, Y i ω ∂μ := by
    have : (fun ω ↦ (∑ i, Y i) ω) = fun ω ↦ ∑ i, Y i ω := by
      funext ω
      simp
    rw [this, integral_finsetSum _ fun i _ ↦ hYint i]
  rw [hint_sum, Finset.mul_sum, Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ mgf_nonneg) (fun i _ ↦ hsingle i)

/-- Integrability of `exp (t * ∑ w_i X_i)` for `[0, 1]`-valued `X_i` and `w_i`. -/
private theorem integrable_exp_weighted_sum {X : ι → Ω → ℝ} {w : ι → ℝ}
    (hmeas : ∀ i, Measurable (X i))
    (hX : ∀ i ω, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (hw : ∀ i, w i ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    Integrable (fun ω ↦ Real.exp (t * ∑ i, w i * X i ω)) μ := by
  have hSmeas : Measurable (fun ω ↦ ∑ i, w i * X i ω) :=
    Finset.measurable_sum _ fun i _ ↦ (hmeas i).const_mul (w i)
  refine Integrable.of_bound (hSmeas.const_mul t |>.exp.aestronglyMeasurable)
    (Real.exp (|t| * Fintype.card ι)) (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine Real.exp_le_exp.mpr ?_
  have hSn : 0 ≤ ∑ i, w i * X i ω :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i).1 (hX i ω).1
  have hSu : ∑ i, w i * X i ω ≤ Fintype.card ι := by
    calc ∑ i, w i * X i ω
        ≤ ∑ _i : ι, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ by nlinarith [(hw i).1, (hw i).2, (hX i ω).1, (hX i ω).2]
      _ = Fintype.card ι := by simp
  calc t * ∑ i, w i * X i ω
      ≤ |t| * ∑ i, w i * X i ω := mul_le_mul_of_nonneg_right (le_abs_self t) hSn
    _ ≤ |t| * Fintype.card ι := mul_le_mul_of_nonneg_left hSu (abs_nonneg t)

/-- Weighted Chernoff upper tail with an upper bound `B` on the expectation `𝔼[∑ w_i X_i] ≤ B`:
`Pr[∑ w_i X_i ≥ (1 + δ₁) * B] ≤ (exp δ₁ / (1 + δ₁)^(1 + δ₁))^B` for every `δ₁ > 0`. -/
theorem weighted_chernoff_upper_of_le {X : ι → Ω → ℝ} {w : ι → ℝ} {B δ₁ : ℝ}
    (hmeas : ∀ i, Measurable (X i))
    (hindep : iIndepFun X μ)
    (hX : ∀ i ω, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (hw : ∀ i, w i ∈ Set.Icc (0 : ℝ) 1)
    (hB : ∫ ω, (∑ i, w i * X i ω) ∂μ ≤ B)
    (hδ₁ : 0 < δ₁) :
    μ.real {ω | (1 + δ₁) * B ≤ ∑ i, w i * X i ω} ≤ (chernoffF δ₁) ^ B := by
  have h1 : 0 < 1 + δ₁ := by linarith
  have hlog_nonneg : 0 ≤ Real.log (1 + δ₁) := Real.log_nonneg (by linarith)
  have hmarkov := measure_ge_le_exp_mul_mgf (μ := μ) (X := fun ω ↦ ∑ i, w i * X i ω)
    ((1 + δ₁) * B) hlog_nonneg (integrable_exp_weighted_sum hmeas hX hw _)
  have hmgf := weighted_chernoff_mgf_le hmeas hindep hX hw (Real.log (1 + δ₁))
  have hcomb : μ.real {ω | (1 + δ₁) * B ≤ ∑ i, w i * X i ω} ≤
      Real.exp (-Real.log (1 + δ₁) * ((1 + δ₁) * B) +
        (Real.exp (Real.log (1 + δ₁)) - 1) * ∫ ω, (∑ i, w i * X i ω) ∂μ) := by
    rw [Real.exp_add]
    exact hmarkov.trans (mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le)
  rw [Real.exp_log h1, add_sub_cancel_left] at hcomb
  rw [chernoffF_eq_exp hδ₁, ← Real.exp_mul]
  refine hcomb.trans (Real.exp_le_exp.mpr ?_)
  nlinarith

/-- Upper tail of the weighted Chernoff bound (`main.tex:172`, `437`). -/
theorem weighted_chernoff_upper {X : ι → Ω → ℝ} {w : ι → ℝ} {δ₁ : ℝ}
    (hmeas : ∀ i, Measurable (X i))
    (hindep : iIndepFun X μ)
    (hX : ∀ i ω, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (hw : ∀ i, w i ∈ Set.Icc (0 : ℝ) 1)
    (hδ₁ : 0 < δ₁) :
    μ.real {ω | (1 + δ₁) * (∫ ω', (∑ i, w i * X i ω') ∂μ) ≤ ∑ i, w i * X i ω} ≤
      (Real.exp δ₁ / (1 + δ₁) ^ (1 + δ₁)) ^ (∫ ω', (∑ i, w i * X i ω') ∂μ) := by
  rw [← chernoffF_eq_div]
  exact weighted_chernoff_upper_of_le hmeas hindep hX hw le_rfl hδ₁

/-- Lower tail of the weighted Chernoff bound (`main.tex:174`, `439`). -/
theorem weighted_chernoff_lower {X : ι → Ω → ℝ} {w : ι → ℝ} {δ₂ : ℝ}
    (hmeas : ∀ i, Measurable (X i))
    (hindep : iIndepFun X μ)
    (hX : ∀ i ω, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (hw : ∀ i, w i ∈ Set.Icc (0 : ℝ) 1)
    (hδ₂ : δ₂ ∈ Set.Ioo (0 : ℝ) 1) :
    μ.real {ω | ∑ i, w i * X i ω ≤ (1 - δ₂) * (∫ ω', (∑ i, w i * X i ω') ∂μ)} ≤
      (Real.exp (-δ₂) / (1 - δ₂) ^ (1 - δ₂)) ^ (∫ ω', (∑ i, w i * X i ω') ∂μ) := by
  set m := ∫ ω', (∑ i, w i * X i ω') ∂μ
  have h1 : 0 < 1 - δ₂ := by linarith [hδ₂.2]
  have hlog_nonpos : Real.log (1 - δ₂) ≤ 0 := Real.log_nonpos h1.le (by linarith [hδ₂.1])
  have hmarkov := measure_le_le_exp_mul_mgf (μ := μ) (X := fun ω ↦ ∑ i, w i * X i ω)
    ((1 - δ₂) * m) hlog_nonpos (integrable_exp_weighted_sum hmeas hX hw _)
  have hmgf := weighted_chernoff_mgf_le hmeas hindep hX hw (Real.log (1 - δ₂))
  have hcomb : μ.real {ω | ∑ i, w i * X i ω ≤ (1 - δ₂) * m} ≤
      Real.exp (-Real.log (1 - δ₂) * ((1 - δ₂) * m) +
        (Real.exp (Real.log (1 - δ₂)) - 1) * m) := by
    rw [Real.exp_add]
    exact hmarkov.trans (mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le)
  rw [Real.exp_log h1] at hcomb
  have hrhs : (Real.exp (-δ₂) / (1 - δ₂) ^ (1 - δ₂)) ^ m =
      Real.exp ((-δ₂ - (1 - δ₂) * Real.log (1 - δ₂)) * m) := by
    rw [Real.rpow_def_of_pos h1, ← Real.exp_sub, ← Real.exp_mul,
      mul_comm (Real.log (1 - δ₂)) (1 - δ₂)]
  rw [hrhs]
  refine hcomb.trans (Real.exp_le_exp.mpr ?_)
  ring_nf
  exact le_rfl

/-- **Theorem 2.1 / Appendix A (`main.tex:169-176`, `434-441`): Weighted Chernoff bound.**
For independent `[0, 1]`-valued random variables `X_i` and weights `w_i ∈ [0, 1]`, letting
`X = ∑ w_i X_i` and `m = 𝔼[X]`, both the multiplicative upper tail (for `δ₁ > 0`) and lower tail
(for `δ₂ ∈ (0, 1)`) hold. -/
theorem weighted_chernoff_bound {X : ι → Ω → ℝ} {w : ι → ℝ} {δ₁ δ₂ : ℝ}
    (hmeas : ∀ i, Measurable (X i))
    (hindep : iIndepFun X μ)
    (hX : ∀ i ω, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (hw : ∀ i, w i ∈ Set.Icc (0 : ℝ) 1)
    (hδ₁ : 0 < δ₁) (hδ₂ : δ₂ ∈ Set.Ioo (0 : ℝ) 1) :
    μ.real {ω | (1 + δ₁) * (∫ ω', (∑ i, w i * X i ω') ∂μ) ≤ ∑ i, w i * X i ω} ≤
        (Real.exp δ₁ / (1 + δ₁) ^ (1 + δ₁)) ^ (∫ ω', (∑ i, w i * X i ω') ∂μ) ∧
      μ.real {ω | ∑ i, w i * X i ω ≤ (1 - δ₂) * (∫ ω', (∑ i, w i * X i ω') ∂μ)} ≤
        (Real.exp (-δ₂) / (1 - δ₂) ^ (1 - δ₂)) ^ (∫ ω', (∑ i, w i * X i ω') ∂μ) :=
  ⟨weighted_chernoff_upper hmeas hindep hX hw hδ₁,
    weighted_chernoff_lower hmeas hindep hX hw hδ₂⟩

end WeightedChernoff

/-! ## Finite Product `PMF` Weighted Chernoff Bound (via `CslibFrontier`) -/

section PMFWeightedChernoff

variable {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, Fintype (α i)]

/-- Finite product `PMF` specialization of the upper-tail weighted Chernoff bound with an upper
bound `B` on the expectation, via `Cslib.Probability.PMF.pi_sum_ge_one_add_mul_le_exp_log`. -/
theorem pmf_weighted_chernoff_upper_of_le (p : ∀ i, PMF (α i)) (score : ∀ i, α i → ℝ)
    (w : ι → ℝ)
    (hscore : ∀ i a, a ∈ (p i).support → score i a ∈ Set.Icc (0 : ℝ) 1)
    (hw : ∀ i, w i ∈ Set.Icc (0 : ℝ) 1) {B δ : ℝ}
    (hB : ∑ i, ∑ a, (p i a).toReal * (w i * score i a) ≤ B) (hδ : 0 < δ) :
    ((Cslib.Probability.PMF.pi p).toOuterMeasure
      {outcome | (1 + δ) * B ≤ ∑ i, w i * score i (outcome i)}).toReal ≤ (chernoffF δ) ^ B := by
  have hmem : ∀ i a, a ∈ (p i).support → w i * score i a ∈ Set.Icc (0 : ℝ) 1 := fun i a ha ↦
    ⟨mul_nonneg (hw i).1 (hscore i a ha).1,
      by nlinarith [(hw i).1, (hw i).2, (hscore i a ha).1, (hscore i a ha).2]⟩
  have h := Cslib.Probability.PMF.pi_sum_ge_one_add_mul_le_exp_log p
    (fun i a ↦ w i * score i a) hmem hB hδ.le
  refine h.trans_eq ?_
  rw [chernoffF_eq_exp hδ, ← Real.exp_mul, mul_comm B]

end PMFWeightedChernoff

/-! ## Boucheron–Lugosi–Massart Concentration for Self-Bounding Functions -/

section SelfBounding

/-- Entropy functional `Ent_q(U) = ∑_a q(a) U(a) log U(a) - (∑_a q(a) U(a)) log (∑_a q(a) U(a))`
for a finite `PMF` `q` and positive function `U`. -/
noncomputable def pmfEnt {β : Type*} [Fintype β] (q : PMF β) (U : β → ℝ) : ℝ :=
  (∑ b, (q b).toReal * (U b * Real.log (U b))) -
    (∑ b, (q b).toReal * U b) * Real.log (∑ b, (q b).toReal * U b)

/-- A nonnegative function `f` on a finite product space is `(1, 0)`-self-bounding if there exist
coordinate-independent lower approximations `g i` (not depending on coordinate `i`) such that
`0 ≤ f x - g i x ≤ 1` and `∑ i, (f x - g i x) ≤ f x` for all `x`. -/
def IsSelfBounding {ι : Type*} [Fintype ι] {α : ι → Type*} (f : (∀ i, α i) → ℝ) : Prop :=
  (∀ x, 0 ≤ f x) ∧
    ∃ g : ∀ _ : ι, (∀ j, α j) → ℝ,
      (∀ i x y, (∀ j, j ≠ i → x j = y j) → g i x = g i y) ∧
      (∀ i x, 0 ≤ f x - g i x ∧ f x - g i x ≤ 1) ∧
      (∀ x, ∑ i, (f x - g i x) ≤ f x)

theorem isSelfBounding_iff {ι : Type*} [Fintype ι] {α : ι → Type*} {f : (∀ i, α i) → ℝ} :
    IsSelfBounding f ↔
      (∀ x, 0 ≤ f x) ∧
        ∃ g : ∀ _ : ι, (∀ j, α j) → ℝ,
          (∀ i x y, (∀ j, j ≠ i → x j = y j) → g i x = g i y) ∧
          (∀ i x, 0 ≤ f x - g i x ∧ f x - g i x ≤ 1) ∧
          (∀ x, ∑ i, (f x - g i x) ≤ f x) := by rfl

/-- Log-sum inequality for positive finite sums:
`(∑ u_i) * log ((∑ u_i) / (∑ v_i)) ≤ ∑ u_i * log (u_i / v_i)`. -/
private theorem log_sum_inequality {γ : Type*} (s : Finset γ) {u v : γ → ℝ}
    (hu : ∀ i ∈ s, 0 ≤ u i) (hv : ∀ i ∈ s, 0 < v i)
    (hsumv : 0 < ∑ i ∈ s, v i) :
    (∑ i ∈ s, u i) * Real.log ((∑ i ∈ s, u i) / (∑ i ∈ s, v i)) ≤
      ∑ i ∈ s, u i * Real.log (u i / v i) := by
  set U := ∑ i ∈ s, u i
  set V := ∑ i ∈ s, v i
  have hU_nonneg : 0 ≤ U := Finset.sum_nonneg hu
  rcases eq_or_lt_of_le hU_nonneg with hU0 | hUpos
  · have hui0 : ∀ i ∈ s, u i = 0 := fun i hi ↦
      (Finset.sum_eq_zero_iff_of_nonneg hu).mp hU0.symm i hi
    rw [← hU0, zero_mul, Finset.sum_eq_zero fun i hi ↦ by simp [hui0 i hi]]
  · have hterm : ∀ i ∈ s, u i * Real.log (U / V) - u i * Real.log (u i / v i) ≤
        (U / V) * v i - u i := by
      intro i hi
      rcases eq_or_lt_of_le (hu i hi) with hu0 | hupos
      · rw [← hu0]; simp only [zero_mul, sub_self, sub_zero]
        exact mul_nonneg (div_nonneg hUpos.le hsumv.le) (hv i hi).le
      · have hpos_ratio : 0 < (U * v i) / (V * u i) :=
          div_pos (mul_pos hUpos (hv i hi)) (mul_pos hsumv hupos)
        have hlog := Real.log_le_sub_one_of_pos hpos_ratio
        have hlog_eq : Real.log ((U * v i) / (V * u i)) =
            Real.log (U / V) - Real.log (u i / v i) := by
          rw [Real.log_div (mul_pos hUpos (hv i hi)).ne' (mul_pos hsumv hupos).ne',
            Real.log_mul hUpos.ne' (hv i hi).ne', Real.log_mul hsumv.ne' hupos.ne',
            Real.log_div hUpos.ne' hsumv.ne', Real.log_div hupos.ne' (hv i hi).ne']
          ring
        rw [hlog_eq] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog hupos.le
        have hrhs : u i * (U * v i / (V * u i) - 1) = U / V * v i - u i := by
          field_simp [hupos.ne', hsumv.ne']
        linarith
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at hsum
    have hUV : U / V * V = U := div_mul_cancel₀ U hsumv.ne'
    linarith

/-- Positive expectation of a strictly positive function under a finite `PMF`. -/
private theorem pmf_expect_pos {β : Type*} [Fintype β] (q : PMF β) {U : β → ℝ}
    (hU : ∀ b, 0 < U b) : 0 < ∑ b, (q b).toReal * U b := by
  obtain ⟨b₀, hb₀⟩ := q.support_nonempty
  have hqpos : 0 < (q b₀).toReal :=
    ENNReal.toReal_pos hb₀ (q.apply_ne_top b₀)
  refine Finset.sum_pos' (fun b _ ↦ mul_nonneg ENNReal.toReal_nonneg (hU b).le)
    ⟨b₀, Finset.mem_univ b₀, mul_pos hqpos (hU b₀)⟩

/-- One-variable variational upper bound on `pmfEnt`:
for any positive `U` and constant `u > 0`,
`pmfEnt q U ≤ ∑ b, q(b) * (U b * (log (U b) - log u) - U b + u)`. -/
private theorem pmfEnt_le_variational {β : Type*} [Fintype β] (q : PMF β) {U : β → ℝ}
    (hU : ∀ b, 0 < U b) {u : ℝ} (hu : 0 < u) :
    pmfEnt q U ≤ ∑ b, (q b).toReal * (U b * (Real.log (U b) - Real.log u) - U b + u) := by
  set M := ∑ b, (q b).toReal * U b
  have hM : 0 < M := pmf_expect_pos q hU
  have hsum : ∑ b, (q b).toReal * (U b * (Real.log (U b) - Real.log u) - U b + u) =
      (∑ b, (q b).toReal * (U b * Real.log (U b))) - M * Real.log u - M + u := by
    have hq1 : ∑ b, (q b).toReal = 1 := Cslib.Probability.PMF.sum_toReal q
    calc ∑ b, (q b).toReal * (U b * (Real.log (U b) - Real.log u) - U b + u)
        = (∑ b, (q b).toReal * (U b * Real.log (U b))) -
            (∑ b, (q b).toReal * U b) * Real.log u -
            (∑ b, (q b).toReal * U b) + (∑ b, (q b).toReal) * u := by
          simp only [mul_sub, mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib,
            Finset.sum_mul, mul_assoc]
      _ = _ := by rw [hq1, one_mul]
  rw [pmfEnt, hsum]
  -- Reduce to `M * log (u / M) ≤ u - M`, i.e., `log (u / M) ≤ u / M - 1`.
  have hlog : Real.log (u / M) ≤ u / M - 1 := Real.log_le_sub_one_of_pos (div_pos hu hM)
  rw [Real.log_div hu.ne' hM.ne'] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog hM.le
  have hsimp : M * (u / M - 1) = u - M := by field_simp [hM.ne']
  linarith

/-- Two-factor tensorization of `pmfEnt` for a product of two finite `PMF`s `p` and `q`. -/
private theorem pmfEnt_prod_le {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF α) (q : PMF β) {U : α × β → ℝ} (hU : ∀ x, 0 < U x) :
    pmfEnt (p.bind fun a ↦ q.map fun b ↦ (a, b)) U ≤
      (∑ a, (p a).toReal * pmfEnt q (fun b ↦ U (a, b))) +
        (∑ b, (q b).toReal * pmfEnt p (fun a ↦ U (a, b))) := by
  classical
  set pq := p.bind fun a ↦ q.map fun b ↦ (a, b)
  have hpq : ∀ a b, (pq (a, b)).toReal = (p a).toReal * (q b).toReal := by
    intro a b
    have hval : pq (a, b) = p a * q b := by
      simp only [pq, PMF.bind_apply, PMF.map_apply]
      rw [tsum_eq_single a]
      · congr 1
        rw [tsum_eq_single b]
        · simp
        · intro b' hb'
          simp [hb'.symm]
      · intro a' ha'
        refine mul_eq_zero_of_right _ (tsum_eq_zero_iff.mpr fun b' ↦ ?_)
        have hne : (a, b) ≠ (a', b') := fun h ↦ ha' (congrArg Prod.fst h).symm
        exact ite_eq_right hne
    rw [hval, ENNReal.toReal_mul]
  let M : α → ℝ := fun a ↦ ∑ b, (q b).toReal * U (a, b)
  let N : β → ℝ := fun b ↦ ∑ a, (p a).toReal * U (a, b)
  set T := ∑ x : α × β, (pq x).toReal * U x
  have hT_M : T = ∑ a, (p a).toReal * M a := by
    simp only [T, Fintype.sum_prod_type, hpq, M, Finset.mul_sum, mul_assoc]
  have hT_N : T = ∑ b, (q b).toReal * N b := by
    simp only [T, Fintype.sum_prod_type, hpq, N, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
  have hMpos : ∀ a, 0 < M a := fun a ↦ pmf_expect_pos q fun b ↦ hU (a, b)
  have hNpos : ∀ b, 0 < N b := fun b ↦ pmf_expect_pos p fun a ↦ hU (a, b)
  have hTpos : 0 < T := by rw [hT_M]; exact pmf_expect_pos p hMpos
  -- Rewrite LHS - first RHS term as `pmfEnt p M`.
  have hdiff : pmfEnt pq U - ∑ a, (p a).toReal * pmfEnt q (fun b ↦ U (a, b)) = pmfEnt p M := by
    unfold pmfEnt
    have h1 : ∑ x : α × β, (pq x).toReal * (U x * Real.log (U x)) =
        ∑ a, (p a).toReal * ∑ b, (q b).toReal * (U (a, b) * Real.log (U (a, b))) := by
      simp only [Fintype.sum_prod_type, hpq, Finset.mul_sum, mul_assoc]
    simp only [mul_sub, Finset.sum_sub_distrib, ← h1, ← hT_M, M]
    ring
  -- Show `pmfEnt p M ≤ ∑ b, q(b) * pmfEnt p (U(·, b))` via the log-sum inequality per `a`.
  suffices hstep : pmfEnt p M ≤ ∑ b, (q b).toReal * pmfEnt p (fun a ↦ U (a, b)) by linarith
  have hqsupp : ∀ b ∈ Finset.univ.filter (fun b ↦ 0 < (q b).toReal), 0 < (q b).toReal * N b :=
    fun b hb ↦ mul_pos (Finset.mem_filter.mp hb).2 (hNpos b)
  have hsum_qN : ∑ b ∈ Finset.univ.filter (fun b ↦ 0 < (q b).toReal), (q b).toReal * N b = T := by
    rw [hT_N, Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hq : 0 < (q b).toReal
    · simp [hq]
    · have hq0 : (q b).toReal = 0 := le_antisymm (not_lt.mp hq) ENNReal.toReal_nonneg
      simp [hq0]
  have hper_a : ∀ a, M a * Real.log (M a / T) ≤
      ∑ b, (q b).toReal * (U (a, b) * Real.log (U (a, b) / N b)) := by
    intro a
    set s := Finset.univ.filter fun b : β ↦ 0 < (q b).toReal
    have hsum_qU : ∑ b ∈ s, (q b).toReal * U (a, b) = M a := by
      simp only [s, M, Finset.sum_filter]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      by_cases hq : 0 < (q b).toReal
      · simp [hq]
      · have hq0 : (q b).toReal = 0 := le_antisymm (not_lt.mp hq) ENNReal.toReal_nonneg
        simp [hq0]
    have hls := log_sum_inequality s
      (u := fun b ↦ (q b).toReal * U (a, b))
      (v := fun b ↦ (q b).toReal * N b)
      (fun b hb ↦ mul_nonneg (Finset.mem_filter.mp hb).2.le (hU (a, b)).le)
      hqsupp (hsum_qN ▸ hTpos)
    rw [hsum_qU, hsum_qN] at hls
    refine hls.trans_eq ?_
    have hrhs_s : ∑ b ∈ s, (q b).toReal * U (a, b) *
        Real.log ((q b).toReal * U (a, b) / ((q b).toReal * N b)) =
        ∑ b ∈ s, (q b).toReal * (U (a, b) * Real.log (U (a, b) / N b)) := by
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      have hqne : (q b).toReal ≠ 0 := (Finset.mem_filter.mp hb).2.ne'
      rw [mul_div_mul_left _ _ hqne, mul_assoc]
    rw [hrhs_s]
    simp only [s, Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hq : 0 < (q b).toReal
    · simp [hq]
    · have hq0 : (q b).toReal = 0 := le_antisymm (not_lt.mp hq) ENNReal.toReal_nonneg
      simp [hq0]
  have hL : pmfEnt p M = ∑ a, (p a).toReal * (M a * Real.log (M a / T)) := by
    unfold pmfEnt
    rw [← hT_M]
    calc (∑ a, (p a).toReal * (M a * Real.log (M a))) - T * Real.log T
        = (∑ a, (p a).toReal * (M a * Real.log (M a))) -
            ∑ a, (p a).toReal * (M a * Real.log T) := by
          congr 1
          rw [hT_M, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ ↦ by ring
      _ = ∑ a, (p a).toReal * (M a * (Real.log (M a) - Real.log T)) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun a _ ↦ by ring
      _ = ∑ a, (p a).toReal * (M a * Real.log (M a / T)) := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Real.log_div (hMpos a).ne' hTpos.ne']
  have hR : ∑ b, (q b).toReal * pmfEnt p (fun a ↦ U (a, b)) =
      ∑ a, (p a).toReal * ∑ b, (q b).toReal * (U (a, b) * Real.log (U (a, b) / N b)) := by
    have hinner : ∀ b, pmfEnt p (fun a ↦ U (a, b)) =
        ∑ a, (p a).toReal * (U (a, b) * Real.log (U (a, b) / N b)) := by
      intro b
      unfold pmfEnt
      change (∑ a, (p a).toReal * (U (a, b) * Real.log (U (a, b)))) - N b * Real.log (N b) = _
      calc (∑ a, (p a).toReal * (U (a, b) * Real.log (U (a, b)))) - N b * Real.log (N b)
          = (∑ a, (p a).toReal * (U (a, b) * Real.log (U (a, b)))) -
              ∑ a, (p a).toReal * (U (a, b) * Real.log (N b)) := by
            congr 1
            simp only [N, Finset.sum_mul, mul_assoc]
        _ = ∑ a, (p a).toReal * (U (a, b) * (Real.log (U (a, b)) - Real.log (N b))) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun a _ ↦ by ring
        _ = ∑ a, (p a).toReal * (U (a, b) * Real.log (U (a, b) / N b)) := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Real.log_div (hU (a, b)).ne' (hNpos b).ne']
    simp only [hinner, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hL, hR]
  exact Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hper_a a) ENNReal.toReal_nonneg

/-- Entropy is invariant under reindexing by an equivalence of finite types. -/
private theorem pmfEnt_map_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (q : PMF α) (U : β → ℝ) :
    pmfEnt (q.map e) U = pmfEnt q (U ∘ e) := by
  have hsum : ∀ f : β → ℝ, ∑ b, ((q.map e) b).toReal * f b = ∑ a, (q a).toReal * f (e a) := by
    intro f
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hmap : (q.map e) (e a) = q a := by
      rw [PMF.map_apply, tsum_eq_single a]
      · simp
      · intro a' ha'
        simp [e.injective.ne ha'.symm]
    rw [hmap]
  unfold pmfEnt
  rw [hsum (fun b ↦ U b * Real.log (U b)), hsum U]
  rfl

/-- Tensorization of entropy over `Fin n` product `PMF`s. -/
private theorem pmfEnt_pi_fin_le :
    ∀ {n : ℕ} {α : Fin n → Type*} [∀ i, Fintype (α i)]
      (p : ∀ i, PMF (α i)) {U : (∀ i, α i) → ℝ}, (∀ x, 0 < U x) →
      pmfEnt (Cslib.Probability.PMF.pi p) U ≤
        ∑ i : Fin n, ∑ x, (Cslib.Probability.PMF.pi p x).toReal *
          pmfEnt (p i) (fun a ↦ U (Function.update x i a))
  | 0, α, _, p, U, _ => by
    have h0 : pmfEnt (Cslib.Probability.PMF.pi p) U = 0 := by
      unfold pmfEnt
      have hsum : ∀ f : (∀ i : Fin 0, α i) → ℝ,
          ∑ x, (Cslib.Probability.PMF.pi p x).toReal * f x = f (fun i ↦ i.elim0) := by
        intro f
        rw [Finset.sum_eq_single (fun i ↦ i.elim0)]
        · rw [Cslib.Probability.PMF.pi_apply]
          simp
        · intro x _ hx
          exact absurd (funext fun i ↦ i.elim0) hx
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum (fun x ↦ U x * Real.log (U x)), hsum U, sub_self]
    simp [h0]
  | n + 1, α, _, p, U, hU => by
    let ptail : ∀ i : Fin n, PMF (α i.succ) := fun i ↦ p i.succ
    let e : α 0 × (∀ i : Fin n, α i.succ) ≃ (∀ i : Fin (n + 1), α i) :=
      { toFun := fun z ↦ Fin.cons z.1 z.2
        invFun := fun x ↦ (x 0, fun i ↦ x i.succ)
        left_inv := fun ⟨a, rest⟩ ↦ by
          ext
          · simp
          · simp
        right_inv := fun x ↦ by
          funext i
          refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp }
    have hpi_eq : Cslib.Probability.PMF.pi p =
        ((p 0).bind fun a ↦ (Cslib.Probability.PMF.pi ptail).map fun rest ↦ (a, rest)).map e := by
      rw [Cslib.Probability.PMF.pi_fin_succ_dep]
      simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, ptail, e, Equiv.coe_fn_mk]
    have hsplit := pmfEnt_prod_le (p 0) (Cslib.Probability.PMF.pi ptail) (U := U ∘ e)
      fun z ↦ hU (e z)
    have hlhs : pmfEnt (Cslib.Probability.PMF.pi p) U =
        pmfEnt ((p 0).bind fun a ↦ (Cslib.Probability.PMF.pi ptail).map fun rest ↦ (a, rest))
          (U ∘ e) := by
      rw [hpi_eq, pmfEnt_map_equiv e]
    rw [hlhs]
    refine hsplit.trans ?_
    conv_rhs => rw [Fin.sum_univ_succ, add_comm]
    have hpi_val : ∀ a₀ rest, (Cslib.Probability.PMF.pi p (e (a₀, rest))).toReal =
        (p 0 a₀).toReal * (Cslib.Probability.PMF.pi ptail rest).toReal := by
      intro a₀ rest
      rw [Cslib.Probability.PMF.pi_apply, Cslib.Probability.PMF.pi_apply, Fin.prod_univ_succ,
        ENNReal.toReal_mul]
      simp only [e, ptail, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ]
    refine add_le_add ?_ ?_
    · -- Tail coordinates `i.succ`
      have hih : ∀ a₀, pmfEnt (Cslib.Probability.PMF.pi ptail) (fun rest ↦ U (e (a₀, rest))) ≤
          ∑ j : Fin n, ∑ rest, (Cslib.Probability.PMF.pi ptail rest).toReal *
            pmfEnt (p j.succ) (fun a ↦ U (e (a₀, Function.update rest j a))) := fun a₀ ↦
        pmfEnt_pi_fin_le ptail (fun rest ↦ hU (e (a₀, rest)))
      calc ∑ a₀, (p 0 a₀).toReal *
              pmfEnt (Cslib.Probability.PMF.pi ptail) (fun rest ↦ U (e (a₀, rest)))
          ≤ ∑ a₀, (p 0 a₀).toReal *
              ∑ j : Fin n, ∑ rest, (Cslib.Probability.PMF.pi ptail rest).toReal *
                pmfEnt (p j.succ) (fun a ↦ U (e (a₀, Function.update rest j a))) :=
            Finset.sum_le_sum fun a₀ _ ↦
              mul_le_mul_of_nonneg_left (hih a₀) ENNReal.toReal_nonneg
        _ = ∑ j : Fin n, ∑ a₀, ∑ rest,
              (Cslib.Probability.PMF.pi p (e (a₀, rest))).toReal *
                pmfEnt (p j.succ) (fun a ↦ U (Function.update (e (a₀, rest)) j.succ a)) := by
            simp only [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun a₀ _ ↦
              Finset.sum_congr rfl fun rest _ ↦ ?_
            rw [hpi_val a₀ rest, mul_assoc]
            congr 1
            have hfn : (fun a ↦ U (e (a₀, Function.update rest j a))) =
                fun a ↦ U (Function.update (e (a₀, rest)) j.succ a) := by
              funext a
              congr 1
              funext i
              refine Fin.cases ?_ (fun k ↦ ?_) i
              · simp [e, Function.update_of_ne (Fin.succ_ne_zero j).symm]
              · by_cases hkj : k = j
                · subst hkj; simp [e]
                · simp [e, hkj]
            rw [hfn]
        _ = ∑ j : Fin n, ∑ x, (Cslib.Probability.PMF.pi p x).toReal *
              pmfEnt (p j.succ) (fun a ↦ U (Function.update x j.succ a)) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    · -- Coordinate `0`
      have h0 : ∑ rest, (Cslib.Probability.PMF.pi ptail rest).toReal *
          pmfEnt (p 0) (fun a ↦ U (e (a, rest))) =
          ∑ x, (Cslib.Probability.PMF.pi p x).toReal *
            pmfEnt (p 0) (fun a ↦ U (Function.update x 0 a)) := by
        rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun rest _ ↦ ?_
        have hupd : ∀ a₀ a, Function.update (e (a₀, rest)) 0 a = e (a, rest) := by
          intro a₀ a
          funext i
          refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [e]
        calc (Cslib.Probability.PMF.pi ptail rest).toReal *
              pmfEnt (p 0) (fun a ↦ U (e (a, rest)))
            = (∑ a₀, (p 0 a₀).toReal) * ((Cslib.Probability.PMF.pi ptail rest).toReal *
                pmfEnt (p 0) (fun a ↦ U (e (a, rest)))) := by
              rw [Cslib.Probability.PMF.sum_toReal, one_mul]
          _ = ∑ a₀, (Cslib.Probability.PMF.pi p (e (a₀, rest))).toReal *
                pmfEnt (p 0) (fun a ↦ U (Function.update (e (a₀, rest)) 0 a)) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun a₀ _ ↦ ?_
              rw [hpi_val a₀ rest, mul_assoc]
              congr 1
              have hfn : (fun a ↦ U (e (a, rest))) =
                  fun a ↦ U (Function.update (e (a₀, rest)) 0 a) := by
                funext a; rw [hupd a₀ a]
              rw [hfn]
      exact h0.le

/-- **Tensorization of entropy** on any finite product `PMF`:
`Ent_{pi p}(U) ≤ ∑ i, 𝔼_{x ~ pi p}[Ent_{p i}(U(update x i ·))]`. -/
theorem pmfEnt_pi_le {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] (p : ∀ i, PMF (α i)) {U : (∀ i, α i) → ℝ} (hU : ∀ x, 0 < U x) :
    pmfEnt (Cslib.Probability.PMF.pi p) U ≤
      ∑ i, ∑ x, (Cslib.Probability.PMF.pi p x).toReal *
        pmfEnt (p i) (fun a ↦ U (Function.update x i a)) := by
  let eι : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let p' : ∀ k : Fin (Fintype.card ι), PMF (α (eι k)) := fun k ↦ p (eι k)
  let ePi : (∀ k : Fin (Fintype.card ι), α (eι k)) ≃ (∀ i, α i) :=
    Equiv.piCongrLeft α eι
  have hePi_apply : ∀ y k, ePi y (eι k) = y k := fun y k ↦
    Equiv.piCongrLeft_apply_apply (P := α) (e := eι) y k
  have hpi_eq : Cslib.Probability.PMF.pi p = (Cslib.Probability.PMF.pi p').map ePi := by
    ext x
    rw [PMF.map_apply, tsum_eq_single (ePi.symm x)]
    · simp only [↓reduceIte, Equiv.apply_symm_apply]
      rw [Cslib.Probability.PMF.pi_apply, Cslib.Probability.PMF.pi_apply, ← Equiv.prod_comp eι]
      rfl
    · intro y hy
      have : x ≠ ePi y := fun h ↦ hy (by rw [h, Equiv.symm_apply_apply])
      simp [this]
  have hlhs : pmfEnt (Cslib.Probability.PMF.pi p) U =
      pmfEnt (Cslib.Probability.PMF.pi p') (U ∘ ePi) := by
    rw [hpi_eq, pmfEnt_map_equiv ePi]
  rw [hlhs]
  have hfin := pmfEnt_pi_fin_le p' (U := U ∘ ePi) fun y ↦ hU (ePi y)
  refine hfin.trans_eq ?_
  rw [← Equiv.sum_comp eι]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Equiv.sum_comp ePi]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hp_eq : (Cslib.Probability.PMF.pi p (ePi y)).toReal =
      (Cslib.Probability.PMF.pi p' y).toReal := by
    rw [hpi_eq]
    congr 1
    rw [PMF.map_apply, tsum_eq_single y]
    · simp
    · intro y' hy'
      simp [ePi.injective.ne hy'.symm]
  rw [hp_eq]
  congr 1
  have hfn : (fun a ↦ U (ePi (Function.update y k a))) =
      fun a ↦ U (Function.update (ePi y) (eι k) a) := by
    funext a
    congr 1
    funext i
    obtain ⟨j, rfl⟩ := eι.surjective i
    rw [hePi_apply]
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [eι.injective.ne hjk, hjk, hePi_apply]
  exact congrArg (pmfEnt (p (eι k))) hfn

/-- Convexity inequality for `φ(u) = exp u - u - 1` on `[0, t]`:
for `t ≥ 0` and `y ∈ [0, 1]`, `exp (t * y) - t * y - 1 ≤ y * (exp t - t - 1)`. -/
private theorem phi_mul_le {t y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    Real.exp (t * y) - t * y - 1 ≤ y * (Real.exp t - t - 1) := by
  have h := exp_mul_le_chord hy t
  linarith

/-- Self-bounding entropy inequality for `U(x) = exp (-t * f x)` (`t ≥ 0`):
`Ent(exp (-t f)) ≤ (exp t - t - 1) * 𝔼[f * exp (-t f)]`. -/
private theorem IsSelfBounding.ent_exp_neg_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] (p : ∀ i, PMF (α i)) {f : (∀ i, α i) → ℝ}
    (hf : IsSelfBounding f) (t : ℝ) :
    pmfEnt (Cslib.Probability.PMF.pi p) (fun x ↦ Real.exp (-t * f x)) ≤
      (Real.exp t - t - 1) *
        ∑ x, (Cslib.Probability.PMF.pi p x).toReal * (f x * Real.exp (-t * f x)) := by
  obtain ⟨hf0, g, hg_indep, hg_diff, hg_sum⟩ := hf
  have h1 := pmfEnt_pi_le p (U := fun x ↦ Real.exp (-t * f x)) fun _ ↦ Real.exp_pos _
  -- Bound each coordinate entropy using `pmfEnt_le_variational` with `u = exp (-t * g i x)`.
  have hcoord : ∀ i x,
      pmfEnt (p i) (fun a ↦ Real.exp (-t * f (Function.update x i a))) ≤
        (Real.exp t - t - 1) * ∑ a, (p i a).toReal *
          ((f (Function.update x i a) - g i (Function.update x i a)) *
            Real.exp (-t * f (Function.update x i a))) := by
    intro i x
    have hv := pmfEnt_le_variational (p i)
      (U := fun a ↦ Real.exp (-t * f (Function.update x i a)))
      (fun _ ↦ Real.exp_pos _) (u := Real.exp (-t * g i x)) (Real.exp_pos _)
    refine hv.trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    have hga : g i (Function.update x i a) = g i x :=
      hg_indep i _ _ fun j hj ↦ Function.update_of_ne hj a x
    rw [hga, Real.log_exp, Real.log_exp]
    set y := f (Function.update x i a) - g i x
    have hy : y ∈ Set.Icc (0 : ℝ) 1 := by
      simpa [y, hga] using hg_diff i (Function.update x i a)
    have hphi := phi_mul_le (t := t) hy
    have hfactor : Real.exp (-t * f (Function.update x i a)) *
        (-t * f (Function.update x i a) - -t * g i x) -
        Real.exp (-t * f (Function.update x i a)) + Real.exp (-t * g i x) =
        Real.exp (-t * f (Function.update x i a)) * (Real.exp (t * y) - t * y - 1) := by
      have hexp : Real.exp (-t * g i x) =
          Real.exp (-t * f (Function.update x i a)) * Real.exp (t * y) := by
        rw [← Real.exp_add]
        congr 1
        simp only [y]
        ring
      rw [hexp]
      simp only [y]
      ring
    rw [hfactor]
    have hmul := mul_le_mul_of_nonneg_left hphi (Real.exp_pos (-t * f (Function.update x i a))).le
    have hstep : Real.exp (-t * f (Function.update x i a)) * (Real.exp (t * y) - t * y - 1) ≤
        (Real.exp t - t - 1) * (y * Real.exp (-t * f (Function.update x i a))) := by
      linarith
    have hstep2 := mul_le_mul_of_nonneg_left hstep (ENNReal.toReal_nonneg (a := p i a))
    linarith
  -- Average each coordinate bound over `pi p` using `pi_bind_update`.
  have havg : ∀ i (F : (∀ j, α j) → ℝ),
      ∑ x, (Cslib.Probability.PMF.pi p x).toReal *
        (∑ a, (p i a).toReal * F (Function.update x i a)) =
      ∑ x, (Cslib.Probability.PMF.pi p x).toReal * F x := by
    intro i F
    have hupd := Cslib.Probability.PMF.pi_bind_update p i
    -- Prove directly by swapping sums and factoring `p i (x i)`.
    have hpi_upd : ∀ x a, (Cslib.Probability.PMF.pi p (Function.update x i a)).toReal *
        (p i (x i)).toReal = (Cslib.Probability.PMF.pi p x).toReal * (p i a).toReal := by
      intro x a
      rw [Cslib.Probability.PMF.pi_apply, Cslib.Probability.PMF.pi_apply,
        ← ENNReal.toReal_mul, ← ENNReal.toReal_mul]
      congr 1
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      simp only [Function.update_self]
      have hprod : ∏ j ∈ Finset.univ.erase i, p j (Function.update x i a j) =
          ∏ j ∈ Finset.univ.erase i, p j (x j) :=
        Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [hprod]
      ring
    -- Use `e : (∀ j, α j) ≃ (∀ j, α j)`? Even simpler: sum over `(x, a)` via bijection
    -- `(x, a) ↦ (Function.update x i a, x i)` which is an involution!
    let swap : (∀ j, α j) × α i → (∀ j, α j) × α i := fun p ↦ (Function.update p.1 i p.2, p.1 i)
    have hswap_inv : Function.Involutive swap := by
      intro ⟨x, a⟩
      simp only [swap, Function.update_self, Function.update_idem, Function.update_eq_self]
    have heq : ∑ x, ∑ a, (Cslib.Probability.PMF.pi p x).toReal * (p i a).toReal *
        F (Function.update x i a) =
        ∑ x, ∑ a, (Cslib.Probability.PMF.pi p x).toReal * (p i a).toReal * F x := by
      rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
      refine Fintype.sum_equiv (Equiv.ofBijective swap hswap_inv.bijective) _ _ fun ⟨x, a⟩ ↦ ?_
      simp only [Equiv.ofBijective_apply, swap]
      rw [hpi_upd x a]
    calc ∑ x, (Cslib.Probability.PMF.pi p x).toReal *
            ∑ a, (p i a).toReal * F (Function.update x i a)
        = ∑ x, ∑ a, (Cslib.Probability.PMF.pi p x).toReal * (p i a).toReal *
            F (Function.update x i a) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ by ring
      _ = ∑ x, ∑ a, (Cslib.Probability.PMF.pi p x).toReal * (p i a).toReal * F x := heq
      _ = ∑ x, (Cslib.Probability.PMF.pi p x).toReal * (∑ a, (p i a).toReal) * F x := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ = ∑ x, (Cslib.Probability.PMF.pi p x).toReal * F x := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Cslib.Probability.PMF.sum_toReal, mul_one]
  have hphi_nonneg : 0 ≤ Real.exp t - t - 1 := by linarith [Real.add_one_le_exp t]
  calc pmfEnt (Cslib.Probability.PMF.pi p) (fun x ↦ Real.exp (-t * f x))
      ≤ ∑ i, ∑ x, (Cslib.Probability.PMF.pi p x).toReal *
          ((Real.exp t - t - 1) * ∑ a, (p i a).toReal *
            ((f (Function.update x i a) - g i (Function.update x i a)) *
              Real.exp (-t * f (Function.update x i a)))) :=
        h1.trans (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun x _ ↦
          mul_le_mul_of_nonneg_left (hcoord i x) ENNReal.toReal_nonneg)
    _ = (Real.exp t - t - 1) * ∑ i, ∑ x, (Cslib.Probability.PMF.pi p x).toReal *
          ∑ a, (p i a).toReal *
            ((f (Function.update x i a) - g i (Function.update x i a)) *
              Real.exp (-t * f (Function.update x i a))) := by
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun x _ ↦
          Finset.sum_congr rfl fun a _ ↦ by ring
    _ = (Real.exp t - t - 1) * ∑ i, ∑ x, (Cslib.Probability.PMF.pi p x).toReal *
          ((f x - g i x) * Real.exp (-t * f x)) := by
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦
          havg i (fun x ↦ (f x - g i x) * Real.exp (-t * f x))
    _ = (Real.exp t - t - 1) * ∑ x, (Cslib.Probability.PMF.pi p x).toReal *
          ((∑ i, (f x - g i x)) * Real.exp (-t * f x)) := by
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.sum_mul, Finset.mul_sum]
    _ ≤ (Real.exp t - t - 1) * ∑ x, (Cslib.Probability.PMF.pi p x).toReal *
          (f x * Real.exp (-t * f x)) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ ?_) hphi_nonneg
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hg_sum x) (Real.exp_pos _).le) ENNReal.toReal_nonneg

/-- **Boucheron–Lugosi–Massart MGF bound for `(1, 0)`-self-bounding functions**:
for any `(1, 0)`-self-bounding `f` on a finite product `PMF` with mean `μ`, and every `t ≥ 0`,
`𝔼[exp (-t * f)] ≤ exp (μ * (exp (-t) - 1))`. -/
theorem IsSelfBounding.sum_pi_mul_exp_neg_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] (p : ∀ i, PMF (α i)) {f : (∀ i, α i) → ℝ}
    (hf : IsSelfBounding f) {t : ℝ} (ht : 0 ≤ t) :
    ∑ x, (Cslib.Probability.PMF.pi p x).toReal * Real.exp (-t * f x) ≤
      Real.exp ((∑ x, (Cslib.Probability.PMF.pi p x).toReal * f x) * (Real.exp (-t) - 1)) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp only [neg_zero, zero_mul, Real.exp_zero, mul_one, sub_self, mul_zero]
    rw [Cslib.Probability.PMF.sum_toReal]
  let q := Cslib.Probability.PMF.pi p
  let M : ℝ → ℝ := fun s ↦ ∑ x, (q x).toReal * Real.exp (-s * f x)
  let ψ : ℝ → ℝ := fun s ↦ Real.log (M s)
  let μ := ∑ x, (q x).toReal * f x
  have hMpos : ∀ s, 0 < M s := fun s ↦ pmf_expect_pos q fun x ↦ Real.exp_pos (-s * f x)
  have hM0 : M 0 = 1 := by simp [M, Cslib.Probability.PMF.sum_toReal]
  have hψ0 : ψ 0 = 0 := by simp [ψ, hM0]
  have hMderiv : ∀ s, HasDerivAt M (-(∑ x, (q x).toReal * (f x * Real.exp (-s * f x)))) s := by
    intro s
    have hterm : ∀ x, HasDerivAt (fun u ↦ (q x).toReal * Real.exp (-u * f x))
        ((q x).toReal * (Real.exp (-s * f x) * (-f x))) s := fun x ↦ by
      have hlin : HasDerivAt (fun u ↦ -u * f x) (-f x) s := by
        simpa using (hasDerivAt_id s).neg.mul_const (f x)
      exact (hlin.exp).const_mul (q x).toReal
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun x _ ↦ hterm x
    refine hsum.congr_deriv ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ by ring
  have hψderiv : ∀ s, HasDerivAt ψ
      (-(∑ x, (q x).toReal * (f x * Real.exp (-s * f x))) / M s) s := fun s ↦
    (hMderiv s).log (hMpos s).ne'
  -- Integrating factor `h(s) = ψ(s) / (1 - exp (-s))` for `s > 0`, extended by `-μ` at `s = 0`.
  let h : ℝ → ℝ := fun s ↦ if s = 0 then -μ else ψ s / (1 - Real.exp (-s))
  -- Show `deriv h s ≤ 0` for all `s > 0` from the entropy inequality.
  have hh_deriv_nonpos : ∀ s > 0, HasDerivAt h
      (((-(∑ x, (q x).toReal * (f x * Real.exp (-s * f x))) / M s) * (1 - Real.exp (-s)) -
          ψ s * Real.exp (-s)) / (1 - Real.exp (-s)) ^ 2) s := by
    intro s hs
    have hden_pos : 0 < 1 - Real.exp (-s) := by
      have : Real.exp (-s) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      linarith
    have hden_deriv : HasDerivAt (fun u ↦ 1 - Real.exp (-u)) (Real.exp (-s)) s := by
      have h1 : HasDerivAt (fun u ↦ Real.exp (-u)) (-Real.exp (-s)) s := by
        simpa using (hasDerivAt_id s).neg.exp
      simpa using (hasDerivAt_const s (1 : ℝ)).fun_sub h1
    have hq_deriv := (hψderiv s).fun_div hden_deriv hden_pos.ne'
    refine hq_deriv.congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds hs] with u hu
    simp [h, hu.ne']
  have hh_deriv_le : ∀ s > 0,
      ((-(∑ x, (q x).toReal * (f x * Real.exp (-s * f x))) / M s) * (1 - Real.exp (-s)) -
        ψ s * Real.exp (-s)) / (1 - Real.exp (-s)) ^ 2 ≤ 0 := by
    intro s hs
    refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
    have hent := hf.ent_exp_neg_le p s
    unfold pmfEnt at hent
    have hent_eq : (∑ x, (q x).toReal * (Real.exp (-s * f x) * Real.log (Real.exp (-s * f x)))) -
        (∑ x, (q x).toReal * Real.exp (-s * f x)) *
          Real.log (∑ x, (q x).toReal * Real.exp (-s * f x)) =
        -s * (∑ x, (q x).toReal * (f x * Real.exp (-s * f x))) - M s * ψ s := by
      simp only [Real.log_exp, M, ψ]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ by ring
    change (∑ x, (q x).toReal * (Real.exp (-s * f x) * Real.log (Real.exp (-s * f x)))) -
        (∑ x, (q x).toReal * Real.exp (-s * f x)) *
          Real.log (∑ x, (q x).toReal * Real.exp (-s * f x)) ≤
      (Real.exp s - s - 1) * ∑ x, (q x).toReal * (f x * Real.exp (-s * f x)) at hent
    rw [hent_eq] at hent
    set S := ∑ x, (q x).toReal * (f x * Real.exp (-s * f x))
    have hkey : -((Real.exp s - 1) * S) - M s * ψ s ≤ 0 := by linarith
    have hmul := mul_nonpos_of_nonpos_of_nonneg hkey
      (div_nonneg (Real.exp_pos (-s)).le (hMpos s).le)
    have hid : (-((Real.exp s - 1) * S) - M s * ψ s) * (Real.exp (-s) / M s) =
        (-S / M s) * (1 - Real.exp (-s)) - ψ s * Real.exp (-s) := by
      have hexp : Real.exp s * Real.exp (-s) = 1 := by rw [← Real.exp_add]; simp
      field_simp [(hMpos s).ne']
      calc (-((Real.exp s - 1) * S) - M s * ψ s) * Real.exp (-s)
          = -(Real.exp s * Real.exp (-s) - Real.exp (-s)) * S - M s * ψ s * Real.exp (-s) := by
            ring
        _ = -(1 - Real.exp (-s)) * S - M s * ψ s * Real.exp (-s) := by rw [hexp]
        _ = -(S * (1 - Real.exp (-s))) - M s * ψ s * Real.exp (-s) := by ring
    linarith
  -- Continuity of `h` at `0` (right-continuous: `h(s) → -μ` as `s → 0⁺`).
  have hh_cont_zero : ContinuousWithinAt h (Set.Ici 0) 0 := by
    rw [ContinuousWithinAt]
    have hlim : Filter.Tendsto (fun s ↦ ψ s / (1 - Real.exp (-s))) (𝓝[>] 0) (𝓝 (-μ)) := by
      have hψ0_deriv : HasDerivAt ψ (-μ) 0 := by
        simpa [μ, hM0] using hψderiv 0
      have hd0_deriv : HasDerivAt (fun u ↦ 1 - Real.exp (-u)) 1 0 := by
        have h1 : HasDerivAt (fun u ↦ Real.exp (-u)) (-1) 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).neg.exp
        simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub h1
      have hsub : Set.Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun x (hx : 0 < x) ↦ hx.ne'
      have hq1 : Filter.Tendsto (slope ψ 0) (𝓝[>] 0) (𝓝 (-μ)) :=
        (hasDerivAt_iff_tendsto_slope.mp hψ0_deriv).mono_left (nhdsWithin_mono 0 hsub)
      have hq2 : Filter.Tendsto (slope (fun u ↦ 1 - Real.exp (-u)) 0) (𝓝[>] 0) (𝓝 1) :=
        (hasDerivAt_iff_tendsto_slope.mp hd0_deriv).mono_left (nhdsWithin_mono 0 hsub)
      have hdiv := hq1.div hq2 one_ne_zero
      rw [div_one] at hdiv
      refine hdiv.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      dsimp only [Pi.div_apply]
      simp only [slope_def_field, hψ0, neg_zero, Real.exp_zero, sub_self, sub_zero]
      field_simp [hs.ne']
    have hh0 : h 0 = -μ := by simp [h]
    rw [hh0]
    rw [Metric.tendsto_nhdsWithin_nhds] at hlim ⊢
    intro ε hε
    obtain ⟨δ, hδ, hball⟩ := hlim ε hε
    refine ⟨δ, hδ, fun s hs hdist ↦ ?_⟩
    rcases eq_or_lt_of_le (Set.mem_Ici.mp hs) with rfl | hs_pos
    · simpa [h] using hε
    · simpa [h, hs_pos.ne'] using hball hs_pos hdist
  -- Apply `antitoneOn_of_deriv_nonpos` on `[0, t]`.
  have hh_anti : AntitoneOn h (Set.Icc 0 t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t) ?_ ?_ ?_
    · intro s hs
      rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
      · exact hh_cont_zero.mono (fun x hx ↦ hx.1)
      · exact (hh_deriv_nonpos s hs_pos).continuousAt.continuousWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      exact (hh_deriv_nonpos s hs.1).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      rw [(hh_deriv_nonpos s hs.1).deriv]
      exact hh_deriv_le s hs.1
  have hle : h t ≤ h 0 := hh_anti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  simp only [h, ht_pos.ne', ↓reduceIte] at hle
  have hden_pos : 0 < 1 - Real.exp (-t) := by
    have : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  have hψle : ψ t ≤ μ * (Real.exp (-t) - 1) := by
    have hmul := (div_le_iff₀ hden_pos).mp hle
    linarith
  calc M t = Real.exp (ψ t) := (Real.exp_log (hMpos t)).symm
    _ ≤ Real.exp (μ * (Real.exp (-t) - 1)) := Real.exp_le_exp.mpr hψle

/-- **Lower-tail concentration for `(1, 0)`-self-bounding functions** (Boucheron–Lugosi–Massart):
if `f` is `(1, 0)`-self-bounding with mean `μ ≥ μ₀`, then for every `ε ≥ 0`,
`Pr[f ≤ (1 - ε) * μ] ≤ exp (-ε^2 * μ₀ / 2)`. -/
theorem IsSelfBounding.pi_le_one_sub_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] (p : ∀ i, PMF (α i)) {f : (∀ i, α i) → ℝ}
    (hf : IsSelfBounding f) {μ₀ ε : ℝ}
    (hμ₀ : μ₀ ≤ ∑ x, (Cslib.Probability.PMF.pi p x).toReal * f x) (hε : 0 ≤ ε) :
    ((Cslib.Probability.PMF.pi p).toOuterMeasure
      {x | f x ≤ (1 - ε) * ∑ y, (Cslib.Probability.PMF.pi p y).toReal * f y}).toReal ≤
      Real.exp (-(ε ^ 2 * μ₀ / 2)) := by
  let q := Cslib.Probability.PMF.pi p
  set μ := ∑ y, (q y).toReal * f y
  have hμ_nonneg : 0 ≤ μ :=
    Finset.sum_nonneg fun y _ ↦ mul_nonneg ENNReal.toReal_nonneg (hf.1 y)
  -- Markov's inequality on `exp (-ε * f x)` directly via finite sum
  have hmarkov : (q.toOuterMeasure {x | f x ≤ (1 - ε) * μ}).toReal *
      Real.exp (-ε * ((1 - ε) * μ)) ≤ ∑ x, (q x).toReal * Real.exp (-ε * f x) := by
    have hprob : (q.toOuterMeasure {x | f x ≤ (1 - ε) * μ}).toReal =
        ∑ x ∈ Finset.univ.filter (fun x ↦ f x ≤ (1 - ε) * μ), (q x).toReal := by
      classical
      rw [PMF.toOuterMeasure_apply, tsum_fintype, ENNReal.toReal_sum (fun x _ ↦ by
        by_cases hx : x ∈ {x | f x ≤ (1 - ε) * μ}
        · simpa [Set.indicator_of_mem hx] using q.apply_ne_top x
        · simp [Set.indicator_of_notMem hx])]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx : f x ≤ (1 - ε) * μ
      · simp [hx]
      · simp [hx]
    rw [hprob, Finset.sum_mul]
    calc ∑ x ∈ Finset.univ.filter (fun x ↦ f x ≤ (1 - ε) * μ),
            (q x).toReal * Real.exp (-ε * ((1 - ε) * μ))
        ≤ ∑ x ∈ Finset.univ.filter (fun x ↦ f x ≤ (1 - ε) * μ),
            (q x).toReal * Real.exp (-ε * f x) := by
          refine Finset.sum_le_sum fun x hx ↦ ?_
          have hfx : f x ≤ (1 - ε) * μ := (Finset.mem_filter.mp hx).2
          exact mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (by nlinarith)) ENNReal.toReal_nonneg
      _ ≤ ∑ x, (q x).toReal * Real.exp (-ε * f x) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun x _ _ ↦
            mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le
  have hmgf := hf.sum_pi_mul_exp_neg_le p hε
  have h1 : (q.toOuterMeasure {x | f x ≤ (1 - ε) * μ}).toReal ≤
      Real.exp (ε * ((1 - ε) * μ) + μ * (Real.exp (-ε) - 1)) := by
    have hcomb := hmarkov.trans hmgf
    have hpos : 0 < Real.exp (-ε * ((1 - ε) * μ)) := Real.exp_pos _
    have hdiv := (le_div_iff₀ hpos).mpr hcomb
    refine hdiv.trans_eq ?_
    rw [← Real.exp_sub]
    congr 1
    ring
  refine h1.trans (Real.exp_le_exp.mpr ?_)
  have hexp : Real.exp (-ε) ≤ 1 - ε + ε ^ 2 / 2 := Real.exp_neg_le_one_sub_add_sq_div_two hε
  calc ε * ((1 - ε) * μ) + μ * (Real.exp (-ε) - 1)
      ≤ ε * ((1 - ε) * μ) + μ * ((1 - ε + ε ^ 2 / 2) - 1) := by
        gcongr
    _ = -(ε ^ 2 * μ / 2) := by ring
    _ ≤ -(ε ^ 2 * μ₀ / 2) := by
        rw [neg_le_neg_iff]
        gcongr

end SelfBounding

end Papers.arxiv_2604_11388
