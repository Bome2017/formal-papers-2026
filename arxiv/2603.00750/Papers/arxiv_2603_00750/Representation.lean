module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander R. Pruss, "A simple integral
   representation of single-event scoring rules", arXiv:2603.00750 (v1),
   https://arxiv.org/abs/2603.00750. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2603_00750.Defs
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.Monotone

/-!
# Integral Representations of Proper Single-Event Scoring Rules

This module establishes the foundational integral representation machinery for proper single-event
scoring rules from Alexander R. Pruss, "A simple integral representation of single-event scoring
rules" (`arXiv:2603.00750v1`), under standard Lean axioms.

## Main declarations

- `IsIntegrableRule`: Lebesgue integrability of the real projection of
  $g : [0, 1] \to [-\infty, \infty]$ over $(0, 1)$, together with reflection invariance
  (`isIntegrableRule_dualRule_iff`).
- `kernelIntegrand`, `orientedKernelIntegral`, `dualKernelIntegrand`, `dualKernelIntegral`:
  extended-real oriented Lebesgue integrals $\int_{1/2}^x \frac{T(u)}{(1 - u)^2}\,du$ and
  $\int_x^{1/2} \frac{F(u)}{u^2}\,du$ satisfying the exact reflection identity
  `dualKernelIntegral_eq_orientedKernelIntegral_dualRule`.
- `reprSecond`: the second-component integral representation
  $F(x) = C - \frac{x T(x)}{1 - x} + \int_{1/2}^x \frac{T(u)}{(1 - u)^2}\,du$ on $[0, 1)$
  with endpoint value $-c + \lim_{y \to 1^-} F(y)$ at $x = 1$ when $T$ is continuous at $1$
  and $-\infty$ otherwise.
- `antitoneOn_reprSecond_Iio_one`, `tendsto_reprSecond_nhdsWithin_one`: antitonicity of
  `reprSecond T C c` on $[0, 1)$ and existence of its left-hand limit at $1$ in $[-\infty, \infty)$.
- `isProperScoringRule_reprSecond`: forward sufficiency theorem showing `(T, reprSecond T C c)`
  is proper whenever $T$ is monotone, finite on $(0, 1)$, and integrable on $(0, 1)$ and $c \ge 0$.
- `IsProperScoringRule.isIntegrableRule_first`, `IsProperScoringRule.isIntegrableRule_second`:
  necessary integrability of both components of every proper single-event scoring rule.
- `continuousAt_reprSecond_zero`: automatic continuity of `reprSecond T C c` at $0$.

## Source correspondence

- Integral representation definition, left-hand limit at $1$, and forward propriety
  (`\label{thm:repr}`, `representation.tex`, lines 166–173 and 265–353):
  `IsIntegrableRule`, `kernelIntegrand`, `orientedKernelIntegral`, `reprSecond`,
  `antitoneOn_reprSecond_Iio_one`, `tendsto_reprSecond_nhdsWithin_one`,
  `isProperScoringRule_reprSecond`, `isProperScoringRule_reprSecond_real`,
  `isProperScoringRule_reprSecond_of_first_zero_ne_bot`.
- Reflection symmetry for kernel integrals (`representation.tex`, lines 179–180):
  `dualKernelIntegrand`, `dualKernelIntegral`, `isIntegrableRule_dualRule_iff`,
  `dualKernelIntegral_eq_orientedKernelIntegral_dualRule`.
- Necessary integrability over $(0, 1)$ and automatic continuity at $0$ (supporting
  `\label{thm:repr}`, `representation.tex`, lines 166–177):
  `IsProperScoringRule.isIntegrableRule_first`, `IsProperScoringRule.isIntegrableRule_second`,
  `continuousAt_reprSecond_zero`.

## Formalization Notes

- In `representation.tex` (line 143, `arXiv:2603.00750v1`), the opening sentence writes the
  codomain of $(T, F)$ as $[-\infty, 0)$, whereas `\label{thm:repr}` (lines 166–177) and the
  rest of the paper use $[-\infty, \infty)$. Following the body of the paper, `reprSecond` and
  `IsProperScoringRule` work in $[-\infty, \infty)$ (`≠ ⊤`).
- In `\label{thm:repr}` (`representation.tex`, lines 166–173, `arXiv:2603.00750v1`), the forward
  statement omits the Lebesgue integrability assumption $\int_0^1 |T(u)|\,du < \infty$
  (`IsIntegrableRule T`), which is necessary for propriety
  (`IsProperScoringRule.isIntegrableRule_first`) and for the kernel integral at $0$ to be finite
  (`orientedKernelIntegral_zero_eq_top_of_not_isIntegrableRule`). In addition, `reprSecond`
  permits $c = +\infty$ (`0 ≤ c : EReal`) to cover proper rules with $T$ continuous at $1$,
  $\lim_{x \to 1^-} F(x) > -\infty$, and $F(1) = -\infty$.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2603_00750

/-! ### Private unit-interval and reflection helpers -/

private def midpointUnit : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩

private lemma midpointUnit_coe : (midpointUnit : ℝ) = 1 / 2 := rfl

private lemma midpointUnit_pos : (0 : unitInterval) < midpointUnit := by
  change (0 : ℝ) < 1 / 2; norm_num

private lemma midpointUnit_lt_one : midpointUnit < (1 : unitInterval) := by
  change (1 / 2 : ℝ) < 1; norm_num

private lemma symm_midpointUnit : unitInterval.symm midpointUnit = midpointUnit := by
  ext; change 1 - (1 / 2 : ℝ) = 1 / 2; ring

private lemma preimage_sub_left_Ioo (a b : ℝ) :
    (fun u : ℝ ↦ 1 - u) ⁻¹' Ioo a b = Ioo (1 - b) (1 - a) := by
  ext u; simp only [mem_preimage, mem_Ioo]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

private lemma setLIntegral_comp_one_sub (f : ℝ → ENNReal) (a b : ℝ) :
    ∫⁻ u in Ioc a b, f (1 - u) = ∫⁻ v in Ioc (1 - b) (1 - a), f v := by
  have hmp : MeasurePreserving (fun u : ℝ ↦ 1 - u) volume volume :=
    volume.measurePreserving_sub_left 1
  have hemb : MeasurableEmbedding (fun u : ℝ ↦ 1 - u) := measurableEmbedding_subLeft 1
  have hpre : (fun u : ℝ ↦ 1 - u) ⁻¹' Ico (1 - b) (1 - a) = Ioc a b := by
    ext u; simp only [mem_preimage, mem_Ico, mem_Ioc]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [← hpre, hmp.setLIntegral_comp_preimage_emb hemb f (Ico (1 - b) (1 - a)),
    restrict_Ico_eq_restrict_Ioc]

/-! ### Integrability predicate and extended-real oriented kernel integrals -/

/-- Lebesgue integrability of the real projection of a single-event scoring rule component
$g : [0, 1] \to [-\infty, \infty]$ over the open unit interval $(0, 1)$. -/
def IsIntegrableRule (g : unitInterval → EReal) : Prop :=
  IntegrableOn (fun u : ℝ ↦ (g (projIcc 0 1 zero_le_one u)).toReal) (Ioo 0 1) volume

theorem isIntegrableRule_def (g : unitInterval → EReal) :
    IsIntegrableRule g =
      IntegrableOn (fun u : ℝ ↦ (g (projIcc 0 1 zero_le_one u)).toReal) (Ioo 0 1) volume := by
  rfl

@[simp, grind =]
theorem isIntegrableRule_iff {g : unitInterval → EReal} :
    IsIntegrableRule g ↔
      IntegrableOn (fun u : ℝ ↦ (g (projIcc 0 1 zero_le_one u)).toReal) (Ioo 0 1) volume := by
  rfl

/-- Reflection $g^*(x) = g(1 - x)$ preserves Lebesgue integrability over $(0, 1)$. -/
theorem isIntegrableRule_dualRule_iff {g : unitInterval → EReal} :
    IsIntegrableRule (dualRule g) ↔ IsIntegrableRule g := by
  simp only [isIntegrableRule_iff]
  have hmp : MeasurePreserving (fun u : ℝ ↦ 1 - u) volume volume :=
    volume.measurePreserving_sub_left 1
  have hemb : MeasurableEmbedding (fun u : ℝ ↦ 1 - u) := measurableEmbedding_subLeft 1
  have hfun : (fun u : ℝ ↦ (dualRule g (projIcc 0 1 zero_le_one u)).toReal) =
      (fun v : ℝ ↦ (g (projIcc 0 1 zero_le_one v)).toReal) ∘ (fun u : ℝ ↦ 1 - u) := by
    ext u; simp [dualRule_apply]
  have hset : Ioo (0 : ℝ) 1 = (fun u : ℝ ↦ 1 - u) ⁻¹' Ioo 0 1 := by
    rw [preimage_sub_left_Ioo]; norm_num
  rw [hfun]
  conv_lhs => rw [hset]
  exact hmp.integrableOn_comp_preimage hemb

/-- Any monotone non-decreasing function $T : [0, 1] \to [-\infty, \infty)$ with $T(0) \neq -\infty$
is bounded on $[0, 1]$ and hence satisfies `IsIntegrableRule T`. -/
theorem isIntegrableRule_of_monotone_of_zero_ne_bot {T : unitInterval → EReal}
    (hmono : Monotone T) (htop : ∀ x, T x ≠ ⊤) (h0 : T 0 ≠ ⊥) :
    IsIntegrableRule T := by
  rw [isIntegrableRule_iff]
  have hmono_real : Monotone (fun u : ℝ ↦ (T (projIcc 0 1 zero_le_one u)).toReal) := by
    intro u v huv
    have hp : projIcc 0 1 zero_le_one u ≤ projIcc 0 1 zero_le_one v :=
      monotone_projIcc zero_le_one huv
    have hbot : T (projIcc 0 1 zero_le_one u) ≠ ⊥ :=
      ne_bot_of_le_ne_bot h0 (hmono (projIcc 0 1 zero_le_one u).2.1)
    exact EReal.toReal_le_toReal (hmono hp) hbot (htop _)
  exact (hmono_real.intervalIntegrable (a := 0) (b := 1)).1.mono_set Ioo_subset_Ioc_self

/-- Kernel integrand $T(u) / (1 - u)^2$ appearing in the integral representation of the second
component $F$ in terms of $T$. -/
def kernelIntegrand (T : unitInterval → EReal) (u : ℝ) : ℝ :=
  (T (projIcc 0 1 zero_le_one u)).toReal / (1 - u) ^ 2

theorem kernelIntegrand_def (T : unitInterval → EReal) :
    kernelIntegrand T = fun u : ℝ ↦ (T (projIcc 0 1 zero_le_one u)).toReal / (1 - u) ^ 2 := by
  rfl

@[simp, grind =]
theorem kernelIntegrand_apply (T : unitInterval → EReal) (u : ℝ) :
    kernelIntegrand T u = (T (projIcc 0 1 zero_le_one u)).toReal / (1 - u) ^ 2 := by
  rfl

/-- Extended-real oriented Lebesgue integral $\int_{1/2}^x \frac{T(u)}{(1 - u)^2}\,du$ defined via
the difference of positive-part and negative-part `lintegral`s so that non-integrable divergences
evaluate faithfully in `EReal` rather than defaulting to `0`. -/
def orientedKernelIntegral (T : unitInterval → EReal) (x : unitInterval) : EReal :=
  if (1 / 2 : ℝ) ≤ (x : ℝ) then
    (∫⁻ u in Ioc (1 / 2 : ℝ) (x : ℝ), ENNReal.ofReal (kernelIntegrand T u)).toEReal -
      (∫⁻ u in Ioc (1 / 2 : ℝ) (x : ℝ), ENNReal.ofReal (-kernelIntegrand T u)).toEReal
  else
    (∫⁻ u in Ioc (x : ℝ) (1 / 2 : ℝ), ENNReal.ofReal (-kernelIntegrand T u)).toEReal -
      (∫⁻ u in Ioc (x : ℝ) (1 / 2 : ℝ), ENNReal.ofReal (kernelIntegrand T u)).toEReal

theorem orientedKernelIntegral_def (T : unitInterval → EReal) (x : unitInterval) :
    orientedKernelIntegral T x =
      if (1 / 2 : ℝ) ≤ (x : ℝ) then
        (∫⁻ u in Ioc (1 / 2 : ℝ) (x : ℝ), ENNReal.ofReal (kernelIntegrand T u)).toEReal -
          (∫⁻ u in Ioc (1 / 2 : ℝ) (x : ℝ), ENNReal.ofReal (-kernelIntegrand T u)).toEReal
      else
        (∫⁻ u in Ioc (x : ℝ) (1 / 2 : ℝ), ENNReal.ofReal (-kernelIntegrand T u)).toEReal -
          (∫⁻ u in Ioc (x : ℝ) (1 / 2 : ℝ), ENNReal.ofReal (kernelIntegrand T u)).toEReal := by
  rfl

private lemma toEReal_lintegral_pos_sub_neg {f : ℝ → ℝ} {s : Set ℝ} (hf : IntegrableOn f s volume) :
    (∫⁻ u in s, ENNReal.ofReal (f u)).toEReal - (∫⁻ u in s, ENNReal.ofReal (-f u)).toEReal =
      (((∫ u in s, f u) : ℝ) : EReal) := by
  have hp_lt : (∫⁻ u in s, ENNReal.ofReal (f u)) < ⊤ :=
    (lintegral_ofReal_le_lintegral_eNorm f).trans_lt hf.2
  have hn_lt : (∫⁻ u in s, ENNReal.ofReal (-f u)) < ⊤ :=
    (lintegral_ofReal_le_lintegral_eNorm (-f)).trans_lt hf.neg.2
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf, EReal.coe_sub,
    EReal.coe_ennreal_toReal hp_lt.ne, EReal.coe_ennreal_toReal hn_lt.ne]

/-- Whenever `kernelIntegrand T` is interval-integrable from `1 / 2` to `x`, the extended-real
`orientedKernelIntegral T x` agrees with the coerced Bochner interval integral
`∫ u in (1 / 2)..x, kernelIntegrand T u`. -/
theorem orientedKernelIntegral_eq_intervalIntegral {T : unitInterval → EReal} {x : unitInterval}
    (hint : IntervalIntegrable (kernelIntegrand T) volume (1 / 2) (x : ℝ)) :
    orientedKernelIntegral T x =
      (((∫ u in (1 / 2 : ℝ)..(x : ℝ), kernelIntegrand T u) : ℝ) : EReal) := by
  rw [orientedKernelIntegral_def]
  split_ifs with hx
  · rw [toEReal_lintegral_pos_sub_neg hint.1, intervalIntegral.integral_of_le hx]
  · push Not at hx
    have hneg : (∫⁻ u in Ioc (x : ℝ) (1 / 2 : ℝ), ENNReal.ofReal (-kernelIntegrand T u)).toEReal -
        (∫⁻ u in Ioc (x : ℝ) (1 / 2 : ℝ), ENNReal.ofReal (kernelIntegrand T u)).toEReal =
        (((∫ u in Ioc (x : ℝ) (1 / 2 : ℝ), -kernelIntegrand T u) : ℝ) : EReal) := by
      simpa only [Pi.neg_apply, neg_neg] using toEReal_lintegral_pos_sub_neg hint.2.neg
    rw [hneg, integral_neg, intervalIntegral.integral_of_ge hx.le, EReal.coe_neg]

private lemma monotoneOn_toReal_projIcc_Ioo {T : unitInterval → EReal}
    (hmono : Monotone T) (htop : ∀ z, T z ≠ ⊤)
    (hbot : ∀ z : unitInterval, 0 < z → z < 1 → T z ≠ ⊥) :
    MonotoneOn (fun u : ℝ ↦ (T (projIcc 0 1 zero_le_one u)).toReal) (Ioo 0 1) := by
  intro u hu v hv huv
  have hu_mem : u ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hu
  have hp : projIcc 0 1 zero_le_one u ≤ projIcc 0 1 zero_le_one v :=
    monotone_projIcc zero_le_one huv
  have hu_pos : (0 : unitInterval) < projIcc 0 1 zero_le_one u := by
    rw [projIcc_of_mem zero_le_one hu_mem]; exact Subtype.coe_lt_coe.mp hu.1
  have hu_lt1 : projIcc 0 1 zero_le_one u < (1 : unitInterval) := by
    rw [projIcc_of_mem zero_le_one hu_mem]; exact Subtype.coe_lt_coe.mp hu.2
  exact EReal.toReal_le_toReal (hmono hp) (hbot _ hu_pos hu_lt1) (htop _)

private lemma toReal_projIcc_le_of_le {T : unitInterval → EReal}
    (hmono : Monotone T) (htop : ∀ z, T z ≠ ⊤)
    (hbot : ∀ z : unitInterval, 0 < z → z < 1 → T z ≠ ⊥)
    {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) {q : unitInterval} (huq : u ≤ (q : ℝ)) :
    (T (projIcc 0 1 zero_le_one u)).toReal ≤ (T q).toReal := by
  have hu_mem : u ∈ Icc (0 : ℝ) 1 := ⟨hu0.le, hu1.le⟩
  have hle : projIcc 0 1 zero_le_one u ≤ q := by
    rw [projIcc_of_mem zero_le_one hu_mem]; exact Subtype.coe_le_coe.mp huq
  have hu_pos : (0 : unitInterval) < projIcc 0 1 zero_le_one u := by
    rw [projIcc_of_mem zero_le_one hu_mem]; exact Subtype.coe_lt_coe.mp hu0
  have hu_lt1 : projIcc 0 1 zero_le_one u < (1 : unitInterval) := by
    rw [projIcc_of_mem zero_le_one hu_mem]; exact Subtype.coe_lt_coe.mp hu1
  exact EReal.toReal_le_toReal (hmono hle) (hbot _ hu_pos hu_lt1) (htop q)

/-- Unconditional interior interval-integrability of `kernelIntegrand T` on `[1 / 2, x]` (or
`[x, 1 / 2]`) for every `x ∈ (0, 1)`, requiring only monotonicity and interior finiteness of
$T$. -/
theorem intervalIntegrable_kernelIntegrand_of_pos_of_lt_one {T : unitInterval → EReal}
    (hmono : Monotone T) (htop : ∀ z, T z ≠ ⊤)
    (hbot : ∀ z : unitInterval, 0 < z → z < 1 → T z ≠ ⊥)
    {x : unitInterval} (hx0 : 0 < x) (hx1 : x < 1) :
    IntervalIntegrable (kernelIntegrand T) volume (1 / 2) (x : ℝ) := by
  have hx0' : (0 : ℝ) < (x : ℝ) := unitInterval.coe_pos.mpr hx0
  have hx1' : (x : ℝ) < 1 := unitInterval.coe_lt_one.mpr hx1
  have hsub : uIcc (1 / 2 : ℝ) (x : ℝ) ⊆ Ioo 0 1 := by
    intro u hu
    rw [mem_uIcc] at hu
    rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  have hT_int : IntervalIntegrable (fun u : ℝ ↦ (T (projIcc 0 1 zero_le_one u)).toReal)
      volume (1 / 2) (x : ℝ) :=
    ((monotoneOn_toReal_projIcc_Ioo hmono htop hbot).mono hsub).intervalIntegrable
  have hcont : ContinuousOn (fun u : ℝ ↦ ((1 - u) ^ 2)⁻¹) (uIcc (1 / 2 : ℝ) (x : ℝ)) := by
    refine ContinuousOn.inv₀ ((continuousOn_const.sub continuousOn_id).pow 2) ?_
    intro u hu
    have hu1 : u < 1 := (hsub hu).2
    exact pow_ne_zero 2 (sub_ne_zero.mpr hu1.ne')
  simpa only [kernelIntegrand_def, div_eq_mul_inv] using hT_int.mul_continuousOn hcont

/-- At the left endpoint $x = 0$, `kernelIntegrand T` is interval-integrable on `0 .. 1/2` if and
only if $T$ is Lebesgue-integrable over $(0, 1)$. -/
theorem intervalIntegrable_kernelIntegrand_zero_iff {T : unitInterval → EReal}
    (hmono : Monotone T) (htop : ∀ z, T z ≠ ⊤)
    (hbot : ∀ z : unitInterval, 0 < z → z < 1 → T z ≠ ⊥) :
    IntervalIntegrable (kernelIntegrand T) volume (1 / 2) 0 ↔ IsIntegrableRule T := by
  let f : ℝ → ℝ := fun u ↦ (T (projIcc 0 1 zero_le_one u)).toReal
  have h12 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  rw [IntervalIntegrable.symm_iff, intervalIntegrable_iff_integrableOn_Ioc_of_le h12,
    integrableOn_Ioc_iff_integrableOn_Ioo, isIntegrableRule_iff]
  have hcont_inv : ContinuousOn (fun u : ℝ ↦ ((1 - u) ^ 2)⁻¹) (Icc (0 : ℝ) (1 / 2)) := by
    refine ContinuousOn.inv₀ ((continuousOn_const.sub continuousOn_id).pow 2) ?_
    intro u hu
    exact pow_ne_zero 2 (by linarith [hu.2])
  have hcont_sq : ContinuousOn (fun u : ℝ ↦ (1 - u) ^ 2) (Icc (0 : ℝ) (1 / 2)) :=
    (continuousOn_const.sub continuousOn_id).pow 2
  constructor
  · intro hk
    have hk_oc : IntegrableOn (kernelIntegrand T) (Ioc (0 : ℝ) (1 / 2)) volume :=
      (integrableOn_Ioc_iff_integrableOn_Ioo).mpr hk
    have hf_left_oc : IntegrableOn f (Ioc (0 : ℝ) (1 / 2)) volume := by
      have hmul := (IntervalIntegrable.mul_continuousOn
        (intervalIntegrable_iff_integrableOn_Ioc_of_le h12 |>.mpr hk_oc)
        (uIcc_of_le h12 ▸ hcont_sq))
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h12] at hmul
      refine hmul.congr_fun (fun u hu ↦ ?_) measurableSet_Ioc
      simp only [kernelIntegrand_apply, f]
      have hne : (1 - u) ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith [hu.2])
      exact div_mul_cancel₀ _ hne
    have hf_left : IntegrableOn f (Ioo (0 : ℝ) (1 / 2)) volume :=
      hf_left_oc.mono_set Ioo_subset_Ioc_self
    have hf_right : IntegrableOn f (Icc (1 / 2 : ℝ) 1) volume := by
      have hm_on : MonotoneOn f (Icc (1 / 2 : ℝ) 1) := by
        intro u hu v hv huv
        have hp : projIcc 0 1 zero_le_one u ≤ projIcc 0 1 zero_le_one v :=
          monotone_projIcc zero_le_one huv
        have hmid_le : midpointUnit ≤ projIcc 0 1 zero_le_one u := by
          rw [projIcc_of_mem zero_le_one ⟨by linarith [hu.1], hu.2⟩]
          exact Subtype.coe_le_coe.mp hu.1
        have hu_bot : T (projIcc 0 1 zero_le_one u) ≠ ⊥ :=
          ne_bot_of_le_ne_bot (hbot midpointUnit midpointUnit_pos midpointUnit_lt_one)
            (hmono hmid_le)
        exact EReal.toReal_le_toReal (hmono hp) hu_bot (htop _)
      exact hm_on.integrableOn_isCompact isCompact_Icc
    have hunion : Ioo (0 : ℝ) 1 ⊆ Ioo (0 : ℝ) (1 / 2) ∪ Icc (1 / 2 : ℝ) 1 := by
      intro u hu
      rcases lt_or_ge u (1 / 2) with hlt | hge
      · exact Or.inl ⟨hu.1, hlt⟩
      · exact Or.inr ⟨hge, hu.2.le⟩
    exact (hf_left.union hf_right).mono_set hunion
  · intro hf
    have hf_oc : IntegrableOn f (Ioc (0 : ℝ) (1 / 2)) volume :=
      (integrableOn_Ioc_iff_integrableOn_Ioo).mpr
        (hf.mono_set (Ioo_subset_Ioo_right (by norm_num)))
    have hmul := IntervalIntegrable.mul_continuousOn
      (intervalIntegrable_iff_integrableOn_Ioc_of_le h12 |>.mpr hf_oc)
      (uIcc_of_le h12 ▸ hcont_inv)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h12] at hmul
    exact (hmul.mono_set Ioo_subset_Ioc_self).congr_fun
      (fun u _ ↦ by simp [kernelIntegrand_apply, f, div_eq_mul_inv]) measurableSet_Ioo

/-- When $T$ is monotone, finite on $(0, 1)$, and fails `IsIntegrableRule T`, the oriented kernel
integral at $x = 0$ diverges to $+\infty$ (`⊤` in `EReal`). -/
theorem orientedKernelIntegral_zero_eq_top_of_not_isIntegrableRule {T : unitInterval → EReal}
    (hmono : Monotone T) (htop : ∀ z, T z ≠ ⊤)
    (hbot : ∀ z : unitInterval, 0 < z → z < 1 → T z ≠ ⊥) (hnot : ¬ IsIntegrableRule T) :
    orientedKernelIntegral T 0 = ⊤ := by
  have hnot_int : ¬ IntervalIntegrable (kernelIntegrand T) volume (1 / 2) 0 :=
    mt (intervalIntegrable_kernelIntegrand_zero_iff hmono htop hbot).mp hnot
  have h0_lt : ((0 : unitInterval) : ℝ) < 1 / 2 := by change (0 : ℝ) < 1 / 2; norm_num
  rw [orientedKernelIntegral_def, ite_eq_right (not_le.mpr h0_lt), Icc.coe_zero]
  let M : ℝ := max 0 (T midpointUnit).toReal
  have hpos_le : ∀ u ∈ Ioo (0 : ℝ) (1 / 2), kernelIntegrand T u ≤ 4 * M := by
    intro u hu
    have hu_mem : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1.le, by linarith [hu.2]⟩
    have hle_mid : projIcc 0 1 zero_le_one u ≤ midpointUnit := by
      rw [projIcc_of_mem zero_le_one hu_mem]; exact Subtype.coe_le_coe.mp hu.2.le
    have hu_pos : (0 : unitInterval) < projIcc 0 1 zero_le_one u := by
      rw [projIcc_of_mem zero_le_one hu_mem]; exact Subtype.coe_lt_coe.mp hu.1
    have hu_lt1 : projIcc 0 1 zero_le_one u < (1 : unitInterval) := by
      rw [projIcc_of_mem zero_le_one hu_mem]
      exact Subtype.coe_lt_coe.mp (show u < (1 : ℝ) by linarith [hu.2])
    have hT_le : (T (projIcc 0 1 zero_le_one u)).toReal ≤ M :=
      (EReal.toReal_le_toReal (hmono hle_mid) (hbot _ hu_pos hu_lt1) (htop _)).trans
        (le_max_right _ _)
    have hM0 : 0 ≤ M := le_max_left 0 _
    have hden_ge : (1 / 4 : ℝ) ≤ (1 - u) ^ 2 := by nlinarith [hu.1, hu.2]
    calc
      kernelIntegrand T u = (T (projIcc 0 1 zero_le_one u)).toReal / (1 - u) ^ 2 := rfl
      _ ≤ M / (1 - u) ^ 2 := div_le_div_of_nonneg_right hT_le (by positivity)
      _ ≤ M / (1 / 4 : ℝ) := div_le_div_of_nonneg_left hM0 (by norm_num) hden_ge
      _ = 4 * M := by ring
  have hpos_fin :
      (∫⁻ u in Ioc (0 : ℝ) (1 / 2 : ℝ), ENNReal.ofReal (kernelIntegrand T u)) < ⊤ := by
    rw [← restrict_Ioo_eq_restrict_Ioc]
    have hbound : ∀ u ∈ Ioo (0 : ℝ) (1 / 2),
        ENNReal.ofReal (kernelIntegrand T u) ≤ ENNReal.ofReal (4 * M) :=
      fun u hu ↦ ENNReal.ofReal_le_ofReal (hpos_le u hu)
    calc
      (∫⁻ u in Ioo (0 : ℝ) (1 / 2), ENNReal.ofReal (kernelIntegrand T u))
        ≤ ∫⁻ _ in Ioo (0 : ℝ) (1 / 2), ENNReal.ofReal (4 * M) :=
          setLIntegral_mono' measurableSet_Ioo hbound
      _ = ENNReal.ofReal (4 * M) * volume (Ioo (0 : ℝ) (1 / 2)) :=
          setLIntegral_const (Ioo (0 : ℝ) (1 / 2)) _
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simp [Real.volume_Ioo])
  have hneg_top :
      (∫⁻ u in Ioc (0 : ℝ) (1 / 2 : ℝ), ENNReal.ofReal (-kernelIntegrand T u)) = ⊤ := by
    by_contra hneg_ne
    apply hnot_int
    rw [IntervalIntegrable.symm_iff,
      intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hmeas : AEStronglyMeasurable (kernelIntegrand T)
        (volume.restrict (Ioc (0 : ℝ) (1 / 2))) := by
      rw [← restrict_Ioo_eq_restrict_Ioc]
      have hm_f : AEMeasurable (fun u : ℝ ↦ (T (projIcc 0 1 zero_le_one u)).toReal)
          (volume.restrict (Ioo (0 : ℝ) (1 / 2))) :=
        aemeasurable_restrict_of_monotoneOn measurableSet_Ioo
          ((monotoneOn_toReal_projIcc_Ioo hmono htop hbot).mono
            (Ioo_subset_Ioo_right (by norm_num : (1 / 2 : ℝ) ≤ 1)))
      have hm_den : Measurable (fun u : ℝ ↦ (1 - u) ^ 2) :=
        (measurable_const.sub measurable_id).pow_const 2
      exact (hm_f.div hm_den.aemeasurable).aestronglyMeasurable
    refine ⟨hmeas, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have hnorm_le : ∀ u : ℝ,
        ENNReal.ofReal ‖kernelIntegrand T u‖ ≤
          ENNReal.ofReal (kernelIntegrand T u) + ENNReal.ofReal (-kernelIntegrand T u) := by
      intro u
      rw [Real.norm_eq_abs]
      rcases le_total 0 (kernelIntegrand T u) with hu | hu
      · rw [abs_of_nonneg hu]; exact le_self_add
      · rw [abs_of_nonpos hu]; exact le_add_self
    calc
      (∫⁻ u in Ioc (0 : ℝ) (1 / 2), ENNReal.ofReal ‖kernelIntegrand T u‖)
        ≤ ∫⁻ u in Ioc (0 : ℝ) (1 / 2),
            (ENNReal.ofReal (kernelIntegrand T u) + ENNReal.ofReal (-kernelIntegrand T u)) :=
          lintegral_mono hnorm_le
      _ = (∫⁻ u in Ioc (0 : ℝ) (1 / 2), ENNReal.ofReal (kernelIntegrand T u)) +
            (∫⁻ u in Ioc (0 : ℝ) (1 / 2), ENNReal.ofReal (-kernelIntegrand T u)) :=
          lintegral_add_left' (ENNReal.measurable_ofReal.comp_aemeasurable hmeas.aemeasurable) _
      _ < ⊤ := ENNReal.add_lt_top.mpr ⟨hpos_fin, lt_top_iff_ne_top.mpr hneg_ne⟩
  rw [hneg_top, EReal.coe_ennreal_top]
  have hpos_ne_top :
      (∫⁻ u in Ioc (0 : ℝ) (1 / 2 : ℝ), ENNReal.ofReal (kernelIntegrand T u)).toEReal ≠ ⊤ :=
    mt EReal.coe_ennreal_eq_top_iff.mp hpos_fin.ne
  exact EReal.top_sub hpos_ne_top

/-- Dual kernel integrand $F(u) / u^2$ appearing in the integral representation of the first
component $T$ in terms of $F$. -/
def dualKernelIntegrand (F : unitInterval → EReal) (u : ℝ) : ℝ :=
  (F (projIcc 0 1 zero_le_one u)).toReal / u ^ 2

theorem dualKernelIntegrand_def (F : unitInterval → EReal) :
    dualKernelIntegrand F = fun u : ℝ ↦ (F (projIcc 0 1 zero_le_one u)).toReal / u ^ 2 := by
  rfl

@[simp, grind =]
theorem dualKernelIntegrand_apply (F : unitInterval → EReal) (u : ℝ) :
    dualKernelIntegrand F u = (F (projIcc 0 1 zero_le_one u)).toReal / u ^ 2 := by
  rfl

private lemma dualKernelIntegrand_one_sub (F : unitInterval → EReal) (u : ℝ) :
    dualKernelIntegrand F (1 - u) = kernelIntegrand (dualRule F) u := by
  simp [dualKernelIntegrand_apply, kernelIntegrand_apply, dualRule_apply]

/-- Extended-real oriented Lebesgue integral $\int_x^{1/2} \frac{F(u)}{u^2}\,du$ defined via
positive and negative `lintegral` parts. -/
def dualKernelIntegral (F : unitInterval → EReal) (x : unitInterval) : EReal :=
  if (x : ℝ) ≤ (1 / 2 : ℝ) then
    (∫⁻ u in Ioc (x : ℝ) (1 / 2 : ℝ), ENNReal.ofReal (dualKernelIntegrand F u)).toEReal -
      (∫⁻ u in Ioc (x : ℝ) (1 / 2 : ℝ), ENNReal.ofReal (-dualKernelIntegrand F u)).toEReal
  else
    (∫⁻ u in Ioc (1 / 2 : ℝ) (x : ℝ), ENNReal.ofReal (-dualKernelIntegrand F u)).toEReal -
      (∫⁻ u in Ioc (1 / 2 : ℝ) (x : ℝ), ENNReal.ofReal (dualKernelIntegrand F u)).toEReal

theorem dualKernelIntegral_def (F : unitInterval → EReal) (x : unitInterval) :
    dualKernelIntegral F x =
      if (x : ℝ) ≤ (1 / 2 : ℝ) then
        (∫⁻ u in Ioc (x : ℝ) (1 / 2 : ℝ), ENNReal.ofReal (dualKernelIntegrand F u)).toEReal -
          (∫⁻ u in Ioc (x : ℝ) (1 / 2 : ℝ), ENNReal.ofReal (-dualKernelIntegrand F u)).toEReal
      else
        (∫⁻ u in Ioc (1 / 2 : ℝ) (x : ℝ), ENNReal.ofReal (-dualKernelIntegrand F u)).toEReal -
          (∫⁻ u in Ioc (1 / 2 : ℝ) (x : ℝ), ENNReal.ofReal (dualKernelIntegrand F u)).toEReal := by
  rfl

/-- Whenever `dualKernelIntegrand F` is interval-integrable from `x` to `1 / 2`, the extended-real
`dualKernelIntegral F x` agrees with the coerced Bochner interval integral
`∫ u in x..(1 / 2), dualKernelIntegrand F u`. -/
theorem dualKernelIntegral_eq_intervalIntegral {F : unitInterval → EReal} {x : unitInterval}
    (hint : IntervalIntegrable (dualKernelIntegrand F) volume (x : ℝ) (1 / 2)) :
    dualKernelIntegral F x =
      (((∫ u in (x : ℝ)..(1 / 2 : ℝ), dualKernelIntegrand F u) : ℝ) : EReal) := by
  rw [dualKernelIntegral_def]
  split_ifs with hx
  · rw [toEReal_lintegral_pos_sub_neg hint.1, intervalIntegral.integral_of_le hx]
  · push Not at hx
    have hneg :
        (∫⁻ u in Ioc (1 / 2 : ℝ) (x : ℝ), ENNReal.ofReal (-dualKernelIntegrand F u)).toEReal -
          (∫⁻ u in Ioc (1 / 2 : ℝ) (x : ℝ), ENNReal.ofReal (dualKernelIntegrand F u)).toEReal =
          (((∫ u in Ioc (1 / 2 : ℝ) (x : ℝ), -dualKernelIntegrand F u) : ℝ) : EReal) := by
      simpa only [Pi.neg_apply, neg_neg] using toEReal_lintegral_pos_sub_neg hint.2.neg
    rw [hneg, integral_neg, intervalIntegral.integral_of_ge hx.le, EReal.coe_neg]

/-- Exact reflection identity relating the dual kernel integral of $F$ at $x$ to the oriented
kernel integral of $F^*$ at $1 - x$, valid unconditionally for all $F$ and $x \in [0, 1]$. -/
theorem dualKernelIntegral_eq_orientedKernelIntegral_dualRule
    (F : unitInterval → EReal) (x : unitInterval) :
    dualKernelIntegral F x = orientedKernelIntegral (dualRule F) (unitInterval.symm x) := by
  rw [dualKernelIntegral_def, orientedKernelIntegral_def]
  have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  by_cases hx : (x : ℝ) ≤ 1 / 2
  · have hsx : (1 / 2 : ℝ) ≤ (unitInterval.symm x : ℝ) :=
      (unitInterval.half_le_symm_iff x).mpr hx
    rw [ite_eq_left hx, ite_eq_left hsx]
    have hp : ∫⁻ v in Ioc (x : ℝ) (1 / 2 : ℝ), ENNReal.ofReal (dualKernelIntegrand F v) =
        ∫⁻ u in Ioc (1 / 2 : ℝ) (unitInterval.symm x : ℝ),
          ENNReal.ofReal (kernelIntegrand (dualRule F) u) := by
      have h := setLIntegral_comp_one_sub (fun v ↦ ENNReal.ofReal (dualKernelIntegrand F v))
        (1 / 2 : ℝ) (unitInterval.symm x : ℝ)
      simp only [dualKernelIntegrand_one_sub, unitInterval.coe_symm_eq, sub_sub_cancel, h12] at h
      exact h.symm
    have hn : ∫⁻ v in Ioc (x : ℝ) (1 / 2 : ℝ), ENNReal.ofReal (-dualKernelIntegrand F v) =
        ∫⁻ u in Ioc (1 / 2 : ℝ) (unitInterval.symm x : ℝ),
          ENNReal.ofReal (-kernelIntegrand (dualRule F) u) := by
      have h := setLIntegral_comp_one_sub (fun v ↦ ENNReal.ofReal (-dualKernelIntegrand F v))
        (1 / 2 : ℝ) (unitInterval.symm x : ℝ)
      simp only [dualKernelIntegrand_one_sub, unitInterval.coe_symm_eq, sub_sub_cancel, h12] at h
      exact h.symm
    rw [hp, hn]
  · have hsx : ¬ (1 / 2 : ℝ) ≤ (unitInterval.symm x : ℝ) := by
      rwa [unitInterval.half_le_symm_iff]
    rw [ite_eq_right hx, ite_eq_right hsx]
    have hn : ∫⁻ v in Ioc (1 / 2 : ℝ) (x : ℝ), ENNReal.ofReal (-dualKernelIntegrand F v) =
        ∫⁻ u in Ioc (unitInterval.symm x : ℝ) (1 / 2 : ℝ),
          ENNReal.ofReal (-kernelIntegrand (dualRule F) u) := by
      have h := setLIntegral_comp_one_sub (fun v ↦ ENNReal.ofReal (-dualKernelIntegrand F v))
        (unitInterval.symm x : ℝ) (1 / 2 : ℝ)
      simp only [dualKernelIntegrand_one_sub, unitInterval.coe_symm_eq, sub_sub_cancel, h12] at h
      exact h.symm
    have hp : ∫⁻ v in Ioc (1 / 2 : ℝ) (x : ℝ), ENNReal.ofReal (dualKernelIntegrand F v) =
        ∫⁻ u in Ioc (unitInterval.symm x : ℝ) (1 / 2 : ℝ),
          ENNReal.ofReal (kernelIntegrand (dualRule F) u) := by
      have h := setLIntegral_comp_one_sub (fun v ↦ ENNReal.ofReal (dualKernelIntegrand F v))
        (unitInterval.symm x : ℝ) (1 / 2 : ℝ)
      simp only [dualKernelIntegrand_one_sub, unitInterval.coe_symm_eq, sub_sub_cancel, h12] at h
      exact h.symm
    rw [hn, hp]

/-! ### Integral representation of the second component $F$ in terms of $T$ -/

/-- Integral representation of the second component $F$ in terms of the first component $T$,
a real shift constant $C \in \mathbb{R}$, and an endpoint drop $c \in [0, \infty]$:
for $x < 1$, $F(x) = C - \frac{x T(x)}{1 - x} + \int_{1/2}^x \frac{T(u)}{(1 - u)^2}\,du$;
at $x = 1$, $F(1) = -c + \lim_{y \to 1^-} F(y)$ when $T$ is continuous at $1$, and $F(1) = -\infty$
otherwise. -/
def reprSecond (T : unitInterval → EReal) (C : ℝ) (c : EReal) (x : unitInterval) : EReal := by
  classical
  exact if x < 1 then
    (C : EReal) - (((x : ℝ) / (1 - (x : ℝ)) : ℝ) : EReal) * T x + orientedKernelIntegral T x
  else if ContinuousAt T 1 then
    -c + limUnder (𝓝[<] (1 : unitInterval)) (fun y : unitInterval ↦
      (C : EReal) - (((y : ℝ) / (1 - (y : ℝ)) : ℝ) : EReal) * T y + orientedKernelIntegral T y)
  else
    ⊥

theorem reprSecond_def (T : unitInterval → EReal) (C : ℝ) (c : EReal) (x : unitInterval) :
    reprSecond T C c x = by
      classical
      exact if x < 1 then
        (C : EReal) - (((x : ℝ) / (1 - (x : ℝ)) : ℝ) : EReal) * T x + orientedKernelIntegral T x
      else if ContinuousAt T 1 then
        -c + limUnder (𝓝[<] (1 : unitInterval)) (fun y : unitInterval ↦
          (C : EReal) - (((y : ℝ) / (1 - (y : ℝ)) : ℝ) : EReal) * T y +
            orientedKernelIntegral T y)
      else
        ⊥ := by
  rfl

/-- Evaluation of `reprSecond T C c x` on the half-open interval $[0, 1)$. -/
theorem reprSecond_of_lt_one {T : unitInterval → EReal} {C : ℝ} {c : EReal} {x : unitInterval}
    (hx : x < 1) :
    reprSecond T C c x =
      (C : EReal) - (((x : ℝ) / (1 - (x : ℝ)) : ℝ) : EReal) * T x +
        orientedKernelIntegral T x := by
  classical
  rw [reprSecond_def, ite_eq_left hx]

/-- Evaluation of `reprSecond T C c 1` when $T$ is continuous at $1$: equals
$-c + \lim_{y \to 1^-} \mathrm{reprSecond}\,T\,C\,c\,(y)$. -/
theorem reprSecond_one_of_continuousAt {T : unitInterval → EReal} (C : ℝ) (c : EReal)
    (hT1 : ContinuousAt T 1) :
    reprSecond T C c 1 = -c + limUnder (𝓝[<] (1 : unitInterval)) (reprSecond T C c) := by
  classical
  have hev : (fun y : unitInterval ↦
      (C : EReal) - (((y : ℝ) / (1 - (y : ℝ)) : ℝ) : EReal) * T y + orientedKernelIntegral T y) =ᶠ[
      𝓝[<] (1 : unitInterval)] reprSecond T C c := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (reprSecond_of_lt_one hy).symm
  rw [reprSecond_def, ite_eq_right (lt_irrefl _), ite_eq_left hT1]
  congr 1
  simp only [limUnder, map_congr hev]

/-- Evaluation of `reprSecond T C c 1` when $T$ is not continuous at $1$: equals $-\infty$ (`⊥`). -/
theorem reprSecond_one_of_not_continuousAt {T : unitInterval → EReal} (C : ℝ) (c : EReal)
    (hT1 : ¬ ContinuousAt T 1) :
    reprSecond T C c 1 = ⊥ := by
  classical
  rw [reprSecond_def, ite_eq_right (lt_irrefl _), ite_eq_right hT1]

/-- Base real-valued representation $F_0(x) = -\frac{x T(x)}{1 - x} +
\int_{1/2}^x \frac{T(u)}{(1 - u)^2}\,du$ on $[0, 1)$, used to relate `reprSecond T C c` to
real-valued calculus on $[0, 1)$. -/
def baseReprReal (T : unitInterval → EReal) (x : unitInterval) : ℝ :=
  -((x : ℝ) * (T x).toReal) / (1 - (x : ℝ)) + ∫ u in (1 / 2 : ℝ)..(x : ℝ), kernelIntegrand T u

theorem baseReprReal_def (T : unitInterval → EReal) (x : unitInterval) :
    baseReprReal T x =
      -((x : ℝ) * (T x).toReal) / (1 - (x : ℝ)) +
        ∫ u in (1 / 2 : ℝ)..(x : ℝ), kernelIntegrand T u := by
  rfl

/-- Real evaluation of `reprSecond T C c` on $[0, 1)$ in terms of `baseReprReal T`. -/
theorem reprSecond_eq_coe_add_baseReprReal {T : unitInterval → EReal}
    (hmono : Monotone T) (htop : ∀ z, T z ≠ ⊤)
    (hbot : ∀ z : unitInterval, 0 < z → z < 1 → T z ≠ ⊥) (hint : IsIntegrableRule T)
    (C : ℝ) (c : EReal) {x : unitInterval} (hx1 : x < 1) :
    reprSecond T C c x = ((C + baseReprReal T x : ℝ) : EReal) := by
  rw [reprSecond_of_lt_one hx1]
  have hk_int : IntervalIntegrable (kernelIntegrand T) volume (1 / 2) (x : ℝ) := by
    by_cases hx0 : x = 0
    · subst hx0
      exact (intervalIntegrable_kernelIntegrand_zero_iff hmono htop hbot).mpr hint
    · exact intervalIntegrable_kernelIntegrand_of_pos_of_lt_one hmono htop hbot
        (unitInterval.pos_iff_ne_zero.mpr hx0) hx1
  rw [orientedKernelIntegral_eq_intervalIntegral hk_int]
  by_cases hx0 : x = 0
  · subst hx0
    simp [baseReprReal, Icc.coe_zero, ← EReal.coe_add]
  · have hx_pos : 0 < x := unitInterval.pos_iff_ne_zero.mpr hx0
    have hTx_coe : T x = ((T x).toReal : EReal) :=
      (EReal.coe_toReal (htop x) (hbot x hx_pos hx1)).symm
    rw [hTx_coe, ← EReal.coe_mul, ← EReal.coe_sub, ← EReal.coe_add]
    congr 1
    simp only [baseReprReal]
    ring

private lemma integral_inv_one_sub_sq {a b : ℝ} (ha : a < 1) (hb : b < 1) :
    ∫ u in a..b, (1 : ℝ) / (1 - u) ^ 2 = (b - a) / ((1 - a) * (1 - b)) := by
  have hsub : ∀ u ∈ uIcc a b, u < 1 := by
    intro u hu
    rw [mem_uIcc] at hu
    rcases hu with ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith
  have hderiv : ∀ u ∈ uIcc a b,
      HasDerivAt (fun t : ℝ ↦ (1 - t)⁻¹) ((1 : ℝ) / (1 - u) ^ 2) u := by
    intro u hu
    have hne : 1 - u ≠ 0 := sub_ne_zero.mpr (hsub u hu).ne'
    have hd : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) u := (hasDerivAt_id u).const_sub (1 : ℝ)
    convert hd.inv hne using 1
    ring
  have hcont : ContinuousOn (fun u : ℝ ↦ (1 : ℝ) / (1 - u) ^ 2) (uIcc a b) := by
    refine continuousOn_const.div ((continuousOn_const.sub continuousOn_id).pow 2) ?_
    intro u hu
    exact pow_ne_zero 2 (sub_ne_zero.mpr (hsub u hu).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  have ha' : 1 - a ≠ 0 := sub_ne_zero.mpr ha.ne'
  have hb' : 1 - b ≠ 0 := sub_ne_zero.mpr hb.ne'
  field_simp
  ring

private lemma intervalIntegrable_shifted_kernel {T : unitInterval → EReal}
    (hmono : Monotone T) (htop : ∀ z, T z ≠ ⊤)
    (hbot : ∀ z : unitInterval, 0 < z → z < 1 → T z ≠ ⊥) (hint : IsIntegrableRule T)
    {p q : unitInterval} (hp1 : p < 1) (hq1 : q < 1) :
    IntervalIntegrable
      (fun u : ℝ ↦ ((T (projIcc 0 1 zero_le_one u)).toReal - (T q).toReal) / (1 - u) ^ 2)
      volume (q : ℝ) (p : ℝ) := by
  have hint_k : ∀ {z : unitInterval}, z < 1 →
      IntervalIntegrable (kernelIntegrand T) volume (1 / 2) (z : ℝ) := by
    intro z hz1
    by_cases hz0 : z = 0
    · subst hz0; exact (intervalIntegrable_kernelIntegrand_zero_iff hmono htop hbot).mpr hint
    · exact intervalIntegrable_kernelIntegrand_of_pos_of_lt_one hmono htop hbot
        (unitInterval.pos_iff_ne_zero.mpr hz0) hz1
  have hk_qp : IntervalIntegrable (kernelIntegrand T) volume (q : ℝ) (p : ℝ) :=
    (hint_k hq1).symm.trans (hint_k hp1)
  have hcont_inv : ContinuousOn (fun u : ℝ ↦ (T q).toReal / (1 - u) ^ 2)
      (uIcc (q : ℝ) (p : ℝ)) := by
    refine continuousOn_const.div ((continuousOn_const.sub continuousOn_id).pow 2) ?_
    intro u hu
    have hp1' : (p : ℝ) < 1 := unitInterval.coe_lt_one.mpr hp1
    have hq1' : (q : ℝ) < 1 := unitInterval.coe_lt_one.mpr hq1
    rw [mem_uIcc] at hu
    have hu1 : u < 1 := by rcases hu with ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith
    exact pow_ne_zero 2 (sub_ne_zero.mpr hu1.ne')
  exact (hk_qp.sub hcont_inv.intervalIntegrable).congr fun u _ ↦ by
    simp only [kernelIntegrand_apply, sub_div]

private lemma baseReprReal_propriety_diff {T : unitInterval → EReal}
    (hmono : Monotone T) (htop : ∀ z, T z ≠ ⊤)
    (hbot : ∀ z : unitInterval, 0 < z → z < 1 → T z ≠ ⊥) (hint : IsIntegrableRule T)
    {p q : unitInterval} (hp1 : p < 1) (hq1 : q < 1) :
    ((p : ℝ) * (T p).toReal + (1 - (p : ℝ)) * baseReprReal T p) -
      ((p : ℝ) * (T q).toReal + (1 - (p : ℝ)) * baseReprReal T q) =
      (1 - (p : ℝ)) * ∫ u in (q : ℝ)..(p : ℝ),
        ((T (projIcc 0 1 zero_le_one u)).toReal - (T q).toReal) / (1 - u) ^ 2 := by
  have hint_k : ∀ {z : unitInterval}, z < 1 →
      IntervalIntegrable (kernelIntegrand T) volume (1 / 2) (z : ℝ) := by
    intro z hz1
    by_cases hz0 : z = 0
    · subst hz0; exact (intervalIntegrable_kernelIntegrand_zero_iff hmono htop hbot).mpr hint
    · exact intervalIntegrable_kernelIntegrand_of_pos_of_lt_one hmono htop hbot
        (unitInterval.pos_iff_ne_zero.mpr hz0) hz1
  have hk_qp : IntervalIntegrable (kernelIntegrand T) volume (q : ℝ) (p : ℝ) :=
    (hint_k hq1).symm.trans (hint_k hp1)
  have hp1' : (p : ℝ) < 1 := unitInterval.coe_lt_one.mpr hp1
  have hq1' : (q : ℝ) < 1 := unitInterval.coe_lt_one.mpr hq1
  have hp_ne : 1 - (p : ℝ) ≠ 0 := sub_ne_zero.mpr hp1'.ne'
  have hq_ne : 1 - (q : ℝ) ≠ 0 := sub_ne_zero.mpr hq1'.ne'
  have hinv_cont : ContinuousOn (fun u : ℝ ↦ (1 : ℝ) / (1 - u) ^ 2) (uIcc (q : ℝ) (p : ℝ)) := by
    refine continuousOn_const.div ((continuousOn_const.sub continuousOn_id).pow 2) ?_
    intro u hu; rw [mem_uIcc] at hu
    have hu1 : u < 1 := by rcases hu with ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith
    exact pow_ne_zero 2 (sub_ne_zero.mpr hu1.ne')
  have hsplit_int :
      ∫ u in (q : ℝ)..(p : ℝ),
        ((T (projIcc 0 1 zero_le_one u)).toReal - (T q).toReal) / (1 - u) ^ 2 =
      (∫ u in (q : ℝ)..(p : ℝ), kernelIntegrand T u) -
        (T q).toReal * (((p : ℝ) - (q : ℝ)) / ((1 - (q : ℝ)) * (1 - (p : ℝ)))) := by
    have heq : (fun u : ℝ ↦
        ((T (projIcc 0 1 zero_le_one u)).toReal - (T q).toReal) / (1 - u) ^ 2) =
        fun u : ℝ ↦ kernelIntegrand T u - (T q).toReal * ((1 : ℝ) / (1 - u) ^ 2) := by
      ext u; simp only [kernelIntegrand_apply]; ring
    rw [heq, intervalIntegral.integral_sub hk_qp
      (hinv_cont.intervalIntegrable.const_mul (T q).toReal),
      intervalIntegral.integral_const_mul, integral_inv_one_sub_sq hq1' hp1']
  have hadj : (∫ u in (1 / 2 : ℝ)..(p : ℝ), kernelIntegrand T u) -
      (∫ u in (1 / 2 : ℝ)..(q : ℝ), kernelIntegrand T u) =
      ∫ u in (q : ℝ)..(p : ℝ), kernelIntegrand T u := by
    linarith [intervalIntegral.integral_add_adjacent_intervals (hint_k hq1) hk_qp]
  rw [hsplit_int]
  simp only [baseReprReal]
  have hlin : (∫ u in (1 / 2 : ℝ)..(p : ℝ), kernelIntegrand T u) =
      (∫ u in (1 / 2 : ℝ)..(q : ℝ), kernelIntegrand T u) +
        ∫ u in (q : ℝ)..(p : ℝ), kernelIntegrand T u := by linarith
  rw [hlin]
  field_simp
  ring

private lemma baseReprReal_propriety_nonneg {T : unitInterval → EReal}
    (hmono : Monotone T) (htop : ∀ z, T z ≠ ⊤)
    (hbot : ∀ z : unitInterval, 0 < z → z < 1 → T z ≠ ⊥) (hint : IsIntegrableRule T)
    {p q : unitInterval} (hp1 : p < 1) (hq1 : q < 1) (hTq_bot : T q ≠ ⊥) :
    0 ≤ ((p : ℝ) * (T p).toReal + (1 - (p : ℝ)) * baseReprReal T p) -
      ((p : ℝ) * (T q).toReal + (1 - (p : ℝ)) * baseReprReal T q) := by
  rw [baseReprReal_propriety_diff hmono htop hbot hint hp1 hq1]
  refine mul_nonneg (unitInterval.one_sub_nonneg p) ?_
  rcases le_total (q : ℝ) (p : ℝ) with hqp | hpq
  · refine intervalIntegral.integral_nonneg hqp fun u hu ↦ ?_
    have hu_mem : u ∈ Icc (0 : ℝ) 1 := ⟨le_trans q.2.1 hu.1, le_trans hu.2 p.2.2⟩
    have hqu : q ≤ projIcc 0 1 zero_le_one u := by
      rw [projIcc_of_mem zero_le_one hu_mem]; exact Subtype.coe_le_coe.mp hu.1
    have hT_le : (T q).toReal ≤ (T (projIcc 0 1 zero_le_one u)).toReal :=
      EReal.toReal_le_toReal (hmono hqu) hTq_bot (htop _)
    exact div_nonneg (sub_nonneg.mpr hT_le) (sq_nonneg _)
  · rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg,
      intervalIntegral.integral_of_le hpq]
    refine setIntegral_nonneg measurableSet_Ioc fun u hu ↦ ?_
    have hu_pos : 0 < u := lt_of_le_of_lt p.2.1 hu.1
    have hu_lt1 : u < 1 := lt_of_le_of_lt hu.2 (unitInterval.coe_lt_one.mpr hq1)
    have hT_le := toReal_projIcc_le_of_le hmono htop hbot hu_pos hu_lt1 hu.2
    have hneg_eq :
        -(((T (projIcc 0 1 zero_le_one u)).toReal - (T q).toReal) / (1 - u) ^ 2) =
          ((T q).toReal - (T (projIcc 0 1 zero_le_one u)).toReal) / (1 - u) ^ 2 := by ring
    rw [hneg_eq]
    exact div_nonneg (sub_nonneg.mpr hT_le) (sq_nonneg _)

private lemma antitoneOn_baseReprReal {T : unitInterval → EReal}
    (hmono : Monotone T) (htop : ∀ z, T z ≠ ⊤)
    (hbot : ∀ z : unitInterval, 0 < z → z < 1 → T z ≠ ⊥) (hint : IsIntegrableRule T) :
    AntitoneOn (baseReprReal T) {x : unitInterval | x < 1} := by
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with rfl | hlt
  · exact le_rfl
  have hy0 : 0 < y := lt_of_le_of_lt x.2.1 hlt
  have hTy_bot : T y ≠ ⊥ := hbot y hy0 hy
  by_cases hx0 : x = 0
  · subst hx0
    have h0 := baseReprReal_propriety_nonneg hmono htop hbot hint zero_lt_one hy hTy_bot
    simp only [Icc.coe_zero, zero_mul, zero_add, sub_zero, one_mul] at h0
    linarith
  · have hx0' : 0 < x := unitInterval.pos_iff_ne_zero.mpr hx0
    have hx_sub : 0 < 1 - (x : ℝ) := sub_pos.mpr (unitInterval.coe_lt_one.mpr hx)
    have hdiff := baseReprReal_propriety_nonneg hmono htop hbot hint hx hy hTy_bot
    have hT_le : (T x).toReal ≤ (T y).toReal :=
      EReal.toReal_le_toReal (hmono hlt.le) (hbot x hx0' hx) (htop y)
    have hmul : 0 ≤ (x : ℝ) * ((T y).toReal - (T x).toReal) :=
      mul_nonneg x.2.1 (sub_nonneg.mpr hT_le)
    have hsub_nonneg : 0 ≤ (1 - (x : ℝ)) * (baseReprReal T x - baseReprReal T y) := by linarith
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hsub_nonneg hx_sub)

/-- Under monotonicity, interior finiteness, and `IsIntegrableRule T`, the integral representation
`reprSecond T C c` is antitone (monotone non-increasing) on $[0, 1)$. -/
theorem antitoneOn_reprSecond_Iio_one {T : unitInterval → EReal}
    (hmono : Monotone T) (htop : ∀ x, T x ≠ ⊤)
    (hbot : ∀ x : unitInterval, 0 < x → x < 1 → T x ≠ ⊥) (hint : IsIntegrableRule T)
    (C : ℝ) (c : EReal) :
    AntitoneOn (reprSecond T C c) {x : unitInterval | x < 1} := by
  intro x hx y hy hxy
  rw [reprSecond_eq_coe_add_baseReprReal hmono htop hbot hint C c hx,
    reprSecond_eq_coe_add_baseReprReal hmono htop hbot hint C c hy, EReal.coe_le_coe_iff]
  linarith [antitoneOn_baseReprReal hmono htop hbot hint hx hy hxy]

/-- Existence of the left-hand limit $\lim_{y \to 1^-} \mathrm{reprSecond}\,T\,C\,c\,(y) \in
[-\infty, \infty)$ under monotonicity, interior finiteness, and `IsIntegrableRule T`. -/
theorem tendsto_reprSecond_nhdsWithin_one {T : unitInterval → EReal}
    (hmono : Monotone T) (htop : ∀ x, T x ≠ ⊤)
    (hbot : ∀ x : unitInterval, 0 < x → x < 1 → T x ≠ ⊥) (hint : IsIntegrableRule T)
    (C : ℝ) (c : EReal) :
    ∃ L : EReal, L ≠ ⊤ ∧ Tendsto (reprSecond T C c) (𝓝[<] (1 : unitInterval)) (𝓝 L) := by
  have hanti : AntitoneOn (reprSecond T C c) (Iio (1 : unitInterval)) :=
    antitoneOn_reprSecond_Iio_one hmono htop hbot hint C c
  have hbdd : BddBelow (reprSecond T C c '' Iio (1 : unitInterval)) := ⟨⊥, fun _ _ ↦ bot_le⟩
  refine ⟨sInf (reprSecond T C c '' Iio (1 : unitInterval)), ?_,
    hanti.tendsto_nhdsLT hbdd⟩
  have hmem : reprSecond T C c midpointUnit ∈ reprSecond T C c '' Iio (1 : unitInterval) :=
    mem_image_of_mem _ midpointUnit_lt_one
  have hmid_ne_top : reprSecond T C c midpointUnit ≠ ⊤ := by
    rw [reprSecond_eq_coe_add_baseReprReal hmono htop hbot hint C c midpointUnit_lt_one]
    exact EReal.coe_ne_top _
  exact ne_top_of_le_ne_top hmid_ne_top (sInf_le hmem)

/-- Forward integral representation theorem: for any monotone non-decreasing
$T : [0, 1] \to [-\infty, \infty)$ that is finite on $(0, 1)$ and integrable over $(0, 1)$, and
any $C \in \mathbb{R}$ and $c \in [0, \infty]$, `(T, reprSecond T C c)` is a proper single-event
scoring rule. -/
theorem isProperScoringRule_reprSecond {T : unitInterval → EReal}
    (hmono : Monotone T) (htop : ∀ x, T x ≠ ⊤)
    (hbot : ∀ x : unitInterval, 0 < x → x < 1 → T x ≠ ⊥) (hint : IsIntegrableRule T)
    (C : ℝ) {c : EReal} (hc : 0 ≤ c) :
    IsProperScoringRule T (reprSecond T C c) := by
  obtain ⟨L, hL_top, hL_tend⟩ := tendsto_reprSecond_nhdsWithin_one hmono htop hbot hint C c
  have hne : NeBot (𝓝[<] (1 : unitInterval)) :=
    nhdsLT_neBot_of_exists_lt ⟨0, zero_lt_one⟩
  have hlim_eq : limUnder (𝓝[<] (1 : unitInterval)) (reprSecond T C c) = L := hL_tend.limUnder_eq
  have hL_le : ∀ {y : unitInterval}, y < 1 → L ≤ reprSecond T C c y := by
    intro y hy
    have hmem : reprSecond T C c y ∈ reprSecond T C c '' Iio (1 : unitInterval) :=
      mem_image_of_mem _ hy
    have hanti : AntitoneOn (reprSecond T C c) (Iio (1 : unitInterval)) :=
      antitoneOn_reprSecond_Iio_one hmono htop hbot hint C c
    have hEq := tendsto_nhds_unique hL_tend (hanti.tendsto_nhdsLT ⟨⊥, fun _ _ ↦ bot_le⟩)
    exact hEq ▸ sInf_le hmem
  have hF_top : ∀ x, reprSecond T C c x ≠ ⊤ := by
    intro x
    by_cases hx1 : x < 1
    · rw [reprSecond_eq_coe_add_baseReprReal hmono htop hbot hint C c hx1]
      exact EReal.coe_ne_top _
    · have hx_eq : x = 1 := le_antisymm x.2.2 (not_lt.mp hx1)
      subst hx_eq
      by_cases hT1 : ContinuousAt T 1
      · rw [reprSecond_one_of_continuousAt C c hT1, hlim_eq]
        have hnc_le : -c ≤ 0 := EReal.neg_le_zero.mpr hc
        exact ne_top_of_le_ne_top hL_top (by simpa using add_le_add_left hnc_le L)
      · rw [reprSecond_one_of_not_continuousAt C c hT1]; exact bot_ne_top
  rw [isProperScoringRule_iff]
  refine ⟨htop, hF_top, fun x hx0 hx1 ↦ ⟨hbot x hx0 hx1, ?_⟩, fun p q ↦ ?_⟩
  · rw [reprSecond_eq_coe_add_baseReprReal hmono htop hbot hint C c hx1]
    exact EReal.coe_ne_bot _
  · by_cases hp1 : p = 1
    · subst hp1
      rw [expectedScore_one_left, expectedScore_one_left]
      exact hmono q.2.2
    have hp_lt1 : p < 1 := unitInterval.lt_one_iff_ne_one.mpr hp1
    have hFp_eq := reprSecond_eq_coe_add_baseReprReal hmono htop hbot hint C c hp_lt1
    have hrhs : expectedScore T (reprSecond T C c) p p =
        ((((p : ℝ) * (T p).toReal + (1 - (p : ℝ)) * (C + baseReprReal T p)) : ℝ) : EReal) := by
      by_cases hp0 : p = 0
      · subst hp0
        rw [expectedScore_zero_left, hFp_eq]
        simp [Icc.coe_zero]
      · have hp_pos : 0 < p := unitInterval.pos_iff_ne_zero.mpr hp0
        exact expectedScore_coe (EReal.coe_toReal (htop p) (hbot p hp_pos hp_lt1)).symm hFp_eq
    by_cases hq1 : q < 1
    · have hFq_eq := reprSecond_eq_coe_add_baseReprReal hmono htop hbot hint C c hq1
      by_cases hTq_bot : T q = ⊥
      · by_cases hp0 : p = 0
        · subst hp0
          rw [expectedScore_zero_left, expectedScore_zero_left, hFq_eq, hFp_eq,
            EReal.coe_le_coe_iff]
          linarith [antitoneOn_baseReprReal hmono htop hbot hint
            (zero_lt_one : (0 : unitInterval) < 1) hq1
            (unitInterval.nonneg' : (0 : unitInterval) ≤ q)]
        · have hp_pos : 0 < (p : ℝ) :=
            unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hp0)
          rw [expectedScore_def, hTq_bot, EReal.coe_mul_bot_of_pos hp_pos, EReal.bot_add]
          exact bot_le
      · have hlhs : expectedScore T (reprSecond T C c) p q =
            ((((p : ℝ) * (T q).toReal + (1 - (p : ℝ)) * (C + baseReprReal T q)) : ℝ) : EReal) :=
          expectedScore_coe (EReal.coe_toReal (htop q) hTq_bot).symm hFq_eq
        rw [hlhs, hrhs, EReal.coe_le_coe_iff]
        linarith [baseReprReal_propriety_nonneg hmono htop hbot hint hp_lt1 hq1 hTq_bot]
    · have hq_eq : q = 1 := le_antisymm q.2.2 (not_lt.mp hq1)
      subst hq_eq
      have hp_sub_pos : 0 < 1 - (p : ℝ) := sub_pos.mpr (unitInterval.coe_lt_one.mpr hp_lt1)
      by_cases hF1_bot : reprSecond T C c 1 = ⊥
      · rw [expectedScore_def, hF1_bot, EReal.coe_mul_bot_of_pos hp_sub_pos, EReal.add_bot]
        exact bot_le
      · have hT1_cont : ContinuousAt T 1 := by
          by_contra hnc; exact hF1_bot (reprSecond_one_of_not_continuousAt C c hnc)
        have hF1_le_L : reprSecond T C c 1 ≤ L := by
          rw [reprSecond_one_of_continuousAt C c hT1_cont, hlim_eq]
          have hnc_le : -c ≤ 0 := EReal.neg_le_zero.mpr hc
          simpa using add_le_add_left hnc_le L
        have hL_bot : L ≠ ⊥ := ne_bot_of_le_ne_bot hF1_bot hF1_le_L
        let leftSeq : ℕ → unitInterval := fun n ↦
          ⟨1 - 1 / ((n : ℝ) + 2), by
            have hle : 1 / ((n : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
            linarith,
           by
            have hge : 0 ≤ 1 / ((n : ℝ) + 2) := by positivity
            linarith⟩
        have hleft_lt1 : ∀ n, leftSeq n < 1 := fun n ↦ by
          change 1 - 1 / ((n : ℝ) + 2) < (1 : ℝ)
          have : 0 < 1 / ((n : ℝ) + 2) := by positivity
          linarith
        have hleft_pos : ∀ n, 0 < leftSeq n := fun n ↦ by
          change (0 : ℝ) < 1 - 1 / ((n : ℝ) + 2)
          have : 1 / ((n : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
          linarith
        have htend_left_nhds : Tendsto leftSeq atTop (𝓝 (1 : unitInterval)) := by
          have hden : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
            tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop
          have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 (0 : ℝ)) :=
            (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hden
          have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 (1 : ℝ)) := by
            simpa using tendsto_const_nhds.sub h0
          exact tendsto_subtype_rng.mpr h1
        have htend_left : Tendsto leftSeq atTop (𝓝[<] (1 : unitInterval)) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend_left_nhds
            (Eventually.of_forall hleft_lt1)
        have hT1_bot : T 1 ≠ ⊥ :=
          ne_bot_of_le_ne_bot (hbot midpointUnit midpointUnit_pos midpointUnit_lt_one)
            (hmono midpointUnit.2.2)
        have hT_seq : Tendsto (fun n ↦ (T (leftSeq n)).toReal) atTop (𝓝 (T 1).toReal) :=
          (EReal.tendsto_toReal (htop 1) hT1_bot).comp (hT1_cont.tendsto.comp htend_left_nhds)
        have hF_seq :
            Tendsto (fun n ↦ (reprSecond T C c (leftSeq n)).toReal) atTop (𝓝 L.toReal) :=
          (EReal.tendsto_toReal hL_top hL_bot).comp (hL_tend.comp htend_left)
        have hscore_seq : Tendsto
            (fun n ↦ (p : ℝ) * (T (leftSeq n)).toReal +
              (1 - (p : ℝ)) * (reprSecond T C c (leftSeq n)).toReal)
            atTop (𝓝 ((p : ℝ) * (T 1).toReal + (1 - (p : ℝ)) * L.toReal)) :=
          (hT_seq.const_mul (p : ℝ)).add (hF_seq.const_mul (1 - (p : ℝ)))
        have hle_each : ∀ n,
            (p : ℝ) * (T (leftSeq n)).toReal +
              (1 - (p : ℝ)) * (reprSecond T C c (leftSeq n)).toReal ≤
            (p : ℝ) * (T p).toReal + (1 - (p : ℝ)) * (C + baseReprReal T p) := fun n ↦ by
          have hFn := reprSecond_eq_coe_add_baseReprReal hmono htop hbot hint C c (hleft_lt1 n)
          have hFn_real :
              (reprSecond T C c (leftSeq n)).toReal = C + baseReprReal T (leftSeq n) := by
            rw [hFn, EReal.toReal_coe]
          rw [hFn_real]
          linarith [baseReprReal_propriety_nonneg hmono htop hbot hint hp_lt1 (hleft_lt1 n)
            (hbot (leftSeq n) (hleft_pos n) (hleft_lt1 n))]
        have hlim_le : (p : ℝ) * (T 1).toReal + (1 - (p : ℝ)) * L.toReal ≤
            (p : ℝ) * (T p).toReal + (1 - (p : ℝ)) * (C + baseReprReal T p) :=
          le_of_tendsto' hscore_seq hle_each
        have hF1_real_le : (reprSecond T C c 1).toReal ≤ L.toReal :=
          EReal.toReal_le_toReal hF1_le_L hF1_bot hL_top
        have hlhs : expectedScore T (reprSecond T C c) p 1 =
            ((((p : ℝ) * (T 1).toReal +
              (1 - (p : ℝ)) * (reprSecond T C c 1).toReal) : ℝ) : EReal) :=
          expectedScore_eq_coe_toReal p (htop 1) hT1_bot (hF_top 1) hF1_bot
        rw [hlhs, hrhs, EReal.coe_le_coe_iff]
        have hmul_le := mul_le_mul_of_nonneg_left hF1_real_le hp_sub_pos.le
        linarith

/-- Specialization of `isProperScoringRule_reprSecond` to a nonnegative real endpoint jump
$c \ge 0$. -/
theorem isProperScoringRule_reprSecond_real {T : unitInterval → EReal}
    (hmono : Monotone T) (htop : ∀ x, T x ≠ ⊤)
    (hbot : ∀ x : unitInterval, 0 < x → x < 1 → T x ≠ ⊥) (hint : IsIntegrableRule T)
    (C : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    IsProperScoringRule T (reprSecond T C (c : EReal)) := by
  exact isProperScoringRule_reprSecond hmono htop hbot hint C (EReal.coe_nonneg.mpr hc)

/-- Bounded-below forward integral representation: if $T : [0, 1] \to [-\infty, \infty)$ is
monotone non-decreasing with $T(0) \neq -\infty$, then `IsIntegrableRule T` holds automatically and
`(T, reprSecond T C c)` is proper for all $C \in \mathbb{R}$ and $c \ge 0$. -/
theorem isProperScoringRule_reprSecond_of_first_zero_ne_bot {T : unitInterval → EReal}
    (hmono : Monotone T) (htop : ∀ x, T x ≠ ⊤) (h0 : T 0 ≠ ⊥)
    (C : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    IsProperScoringRule T (reprSecond T C (c : EReal)) := by
  have hbot : ∀ x : unitInterval, 0 < x → x < 1 → T x ≠ ⊥ := fun x _ _ ↦
    ne_bot_of_le_ne_bot h0 (hmono x.2.1)
  exact isProperScoringRule_reprSecond_real hmono htop hbot
    (isIntegrableRule_of_monotone_of_zero_ne_bot hmono htop h0) C hc

/-! ### Necessary integrability of every proper scoring rule -/

private lemma uniformPartitionPoint_mem {a b : unitInterval} (hab : a ≤ b) {m k : ℕ}
    (hk : k ≤ m) : (a : ℝ) + ((k : ℝ) / (m : ℝ)) * ((b : ℝ) - (a : ℝ)) ∈ unitInterval := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  have hm : 0 < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
  have hba : 0 ≤ (b : ℝ) - (a : ℝ) := sub_nonneg.mpr hab
  have h0 : 0 ≤ (k : ℝ) / (m : ℝ) := div_nonneg (Nat.cast_nonneg k) hm.le
  have h1 := mul_le_mul_of_nonneg_right (div_le_one_of_le₀ (Nat.cast_le.mpr hk) hm.le) hba
  exact ⟨by nlinarith [a.2.1], by linarith [b.2.2]⟩

private lemma toReal_sub_eq_on_subinterval {T K G : unitInterval → EReal}
    (hK : IsProperScoringRule T K) {a : unitInterval} (ha0 : 0 < a) (ham : a < midpointUnit)
    (hG : IsProperScoringRule (fun z ↦ if z < a then T a else T z) G) :
    (K a).toReal - (K midpointUnit).toReal = (G a).toReal - (G midpointUnit).toReal := by
  let Ta : unitInterval → EReal := fun z ↦ if z < a then T a else T z
  let D : unitInterval → ℝ := fun x ↦ (K x).toReal - (G x).toReal
  suffices hD : D a = D midpointUnit by dsimp only [D] at hD; linarith
  have ham_real : (a : ℝ) < (midpointUnit : ℝ) := ham
  have h1m_pos : 0 < 1 - (midpointUnit : ℝ) :=
    sub_pos.mpr (unitInterval.coe_lt_one.mpr midpointUnit_lt_one)
  let M : ℝ := ((midpointUnit : ℝ) - (a : ℝ)) *
    ((T midpointUnit).toReal - (T a).toReal) / (1 - (midpointUnit : ℝ)) ^ 2
  have hbound : ∀ n : ℕ, |D a - D midpointUnit| ≤ M / ((n + 1 : ℕ) : ℝ) := fun n ↦ by
    let m : ℕ := n + 1
    have hm_pos : 0 < (m : ℝ) := by positivity
    let pt : ℕ → unitInterval := fun k ↦
      if hk : k ≤ m then ⟨(a : ℝ) + ((k : ℝ) / (m : ℝ)) * ((midpointUnit : ℝ) - (a : ℝ)),
        uniformPartitionPoint_mem ham.le hk⟩ else midpointUnit
    have hpt_coe : ∀ {k : ℕ}, k ≤ m →
        (pt k : ℝ) = (a : ℝ) + ((k : ℝ) / (m : ℝ)) * ((midpointUnit : ℝ) - (a : ℝ)) := fun hk ↦ by
      simp [pt, hk]
    have hpt_zero : pt 0 = a := by ext; simp [hpt_coe (Nat.zero_le m)]
    have hpt_m : pt m = midpointUnit := by ext; rw [hpt_coe le_rfl, div_self hm_pos.ne']; ring
    have hpt_bounds : ∀ {k : ℕ}, k ≤ m → a ≤ pt k ∧ pt k ≤ midpointUnit := fun {k} hk ↦ by
      have h0 : 0 ≤ (k : ℝ) / (m : ℝ) := div_nonneg (Nat.cast_nonneg k) hm_pos.le
      have h1 := mul_le_mul_of_nonneg_right (div_le_one_of_le₀ (Nat.cast_le.mpr hk) hm_pos.le)
        (sub_pos.mpr ham_real).le
      exact ⟨Subtype.coe_le_coe.mp (by rw [hpt_coe hk]; nlinarith),
        Subtype.coe_le_coe.mp (by rw [hpt_coe hk]; linarith)⟩
    have hstep : ∀ k ∈ Finset.range m,
        |D (pt k) - D (pt (k + 1))| ≤
          (((midpointUnit : ℝ) - (a : ℝ)) / ((m : ℝ) * (1 - (midpointUnit : ℝ)) ^ 2)) *
            ((T (pt (k + 1))).toReal - (T (pt k)).toReal) := fun k hk ↦ by
      have hk_lt : k < m := Finset.mem_range.mp hk
      let u := pt k; let v := pt (k + 1)
      have hau : a ≤ u := (hpt_bounds hk_lt.le).1
      have hv_le : v ≤ midpointUnit := (hpt_bounds hk_lt).2
      have hu_pos : 0 < u := lt_of_lt_of_le ha0 hau
      have hv_lt1 : v < 1 := lt_of_le_of_lt hv_le midpointUnit_lt_one
      have huv_diff : (v : ℝ) - (u : ℝ) = ((midpointUnit : ℝ) - (a : ℝ)) / (m : ℝ) := by
        rw [show (v : ℝ) = (pt (k + 1) : ℝ) from rfl, show (u : ℝ) = (pt k : ℝ) from rfl,
          hpt_coe hk_lt, hpt_coe hk_lt.le]
        push_cast
        field_simp; ring
      have huv : u < v := Subtype.coe_lt_coe.mp
        (by linarith [div_pos (sub_pos.mpr ham_real) hm_pos])
      have hGl := hG.div_one_sub_mul_sub_toReal_le hu_pos huv hv_lt1
      have hGu := hG.sub_toReal_le_div_one_sub_mul_sub_toReal hu_pos huv hv_lt1
      rw [ite_eq_right (not_lt.mpr hau), ite_eq_right (not_lt.mpr (hau.trans huv.le))] at hGl hGu
      have hKl := hK.div_one_sub_mul_sub_toReal_le hu_pos huv hv_lt1
      have hKu := hK.sub_toReal_le_div_one_sub_mul_sub_toReal hu_pos huv hv_lt1
      have habs : |D u - D v| ≤
          ((v : ℝ) / (1 - (v : ℝ)) - (u : ℝ) / (1 - (u : ℝ))) *
            ((T v).toReal - (T u).toReal) := by
        change |((K u).toReal - (G u).toReal) - ((K v).toReal - (G v).toReal)| ≤ _
        rw [abs_le]; constructor <;> linarith
      have hu_lt1 : u < 1 := huv.trans hv_lt1
      have hu_sub : 0 < 1 - (u : ℝ) := sub_pos.mpr (unitInterval.coe_lt_one.mpr hu_lt1)
      have hv_sub : 0 < 1 - (v : ℝ) := sub_pos.mpr (unitInterval.coe_lt_one.mpr hv_lt1)
      have hT_nonneg : 0 ≤ (T v).toReal - (T u).toReal :=
        sub_nonneg.mpr (EReal.toReal_le_toReal (hK.monotone_first huv.le)
          (hK.first_ne_bot hu_pos hu_lt1) (hK.first_ne_top v))
      have hdenom_eq : (v : ℝ) / (1 - (v : ℝ)) - (u : ℝ) / (1 - (u : ℝ)) =
          ((v : ℝ) - (u : ℝ)) / ((1 - (u : ℝ)) * (1 - (v : ℝ))) := by
        have := hu_sub.ne'; have := hv_sub.ne'; field_simp; ring
      have hsq : (1 - (midpointUnit : ℝ)) ^ 2 ≤ (1 - (u : ℝ)) * (1 - (v : ℝ)) := by
        rw [sq]
        exact mul_le_mul (sub_le_sub_left (Subtype.coe_le_coe.mpr (hpt_bounds hk_lt.le).2) 1)
          (sub_le_sub_left (Subtype.coe_le_coe.mpr hv_le) 1) h1m_pos.le hu_sub.le
      have hquot : (v : ℝ) / (1 - (v : ℝ)) - (u : ℝ) / (1 - (u : ℝ)) ≤
          ((midpointUnit : ℝ) - (a : ℝ)) / ((m : ℝ) * (1 - (midpointUnit : ℝ)) ^ 2) := by
        rw [hdenom_eq, huv_diff, div_div]
        exact div_le_div_of_nonneg_left (sub_pos.mpr ham_real).le
          (mul_pos hm_pos (sq_pos_of_pos h1m_pos)) (mul_le_mul_of_nonneg_left hsq hm_pos.le)
      exact habs.trans (mul_le_mul_of_nonneg_right hquot hT_nonneg)
    have htelD : ∑ k ∈ Finset.range m, (D (pt k) - D (pt (k + 1))) = D a - D midpointUnit := by
      rw [Finset.sum_range_sub' (fun k ↦ D (pt k)) m, hpt_zero, hpt_m]
    have htelT : ∑ k ∈ Finset.range m, ((T (pt (k + 1))).toReal - (T (pt k)).toReal) =
        (T midpointUnit).toReal - (T a).toReal := by
      rw [Finset.sum_range_sub (fun k ↦ (T (pt k)).toReal) m, hpt_m, hpt_zero]
    calc
      |D a - D midpointUnit|
        = |∑ k ∈ Finset.range m, (D (pt k) - D (pt (k + 1)))| := by rw [htelD]
      _ ≤ ∑ k ∈ Finset.range m, |D (pt k) - D (pt (k + 1))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range m,
            (((midpointUnit : ℝ) - (a : ℝ)) / ((m : ℝ) * (1 - (midpointUnit : ℝ)) ^ 2)) *
              ((T (pt (k + 1))).toReal - (T (pt k)).toReal) := Finset.sum_le_sum hstep
      _ = (((midpointUnit : ℝ) - (a : ℝ)) / ((m : ℝ) * (1 - (midpointUnit : ℝ)) ^ 2)) *
            ∑ k ∈ Finset.range m, ((T (pt (k + 1))).toReal - (T (pt k)).toReal) := by
          rw [← Finset.mul_sum]
      _ = M / (m : ℝ) := by rw [htelT]; dsimp only [M]; field_simp
  by_contra hne
  have habs_pos : 0 < |D a - D midpointUnit| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨n, hn⟩ := exists_nat_gt (M / |D a - D midpointUnit|)
  have hn1_pos : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
  have hn1_gt : M / |D a - D midpointUnit| < ((n + 1 : ℕ) : ℝ) := by push_cast at hn ⊢; linarith
  have hlt : M / ((n + 1 : ℕ) : ℝ) < |D a - D midpointUnit| := by
    rw [div_lt_iff₀ hn1_pos, mul_comm, ← div_lt_iff₀ habs_pos]; exact hn1_gt
  linarith [hbound n]

/-- Necessary integrability of the first component: for every proper single-event scoring rule
`(T, K)`, $T$ is Lebesgue-integrable over $(0, 1)$. -/
theorem IsProperScoringRule.isIntegrableRule_first {T K : unitInterval → EReal}
    (h : IsProperScoringRule T K) : IsIntegrableRule T := by
  let cT : ℝ := -(T midpointUnit).toReal
  let T₀ : unitInterval → EReal := fun x ↦ T x + (cT : EReal)
  have h0_prop : IsProperScoringRule T₀ K :=
    (isProperScoringRule_add_const_left_iff T K cT).mpr h
  have hT₀_mid : (T₀ midpointUnit).toReal = 0 := by
    have hcoe : T₀ midpointUnit = (((0 : ℝ) : EReal)) := by
      dsimp only [T₀, cT]
      conv_lhs =>
        arg 1
        rw [← EReal.coe_toReal (h.first_ne_top midpointUnit)
          (h.first_ne_bot midpointUnit_pos midpointUnit_lt_one)]
      rw [← EReal.coe_add]; congr 1; ring
    rw [hcoe, EReal.toReal_coe]
  suffices hint₀ : IsIntegrableRule T₀ by
    rw [isIntegrableRule_iff] at hint₀ ⊢
    have hconst : IntegrableOn (fun _ : ℝ ↦ (T midpointUnit).toReal) (Ioo 0 1) volume :=
      integrableOn_const (by simp [Real.volume_Ioo])
    refine (hint₀.add hconst).congr_fun (fun u hu ↦ ?_) measurableSet_Ioo
    have hu_mem : u ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hu
    have hu_pos : (0 : unitInterval) < projIcc 0 1 zero_le_one u := by
      rw [projIcc_of_mem zero_le_one hu_mem]; exact Subtype.coe_lt_coe.mp hu.1
    have hu_lt1 : projIcc 0 1 zero_le_one u < (1 : unitInterval) := by
      rw [projIcc_of_mem zero_le_one hu_mem]; exact Subtype.coe_lt_coe.mp hu.2
    simp only [Pi.add_apply, T₀, cT]
    have hTu : T (projIcc 0 1 zero_le_one u) + ((-(T midpointUnit).toReal : ℝ) : EReal) =
        (((T (projIcc 0 1 zero_le_one u)).toReal - (T midpointUnit).toReal : ℝ) : EReal) := by
      conv_lhs =>
        arg 1
        rw [← EReal.coe_toReal (h.first_ne_top _) (h.first_ne_bot hu_pos hu_lt1)]
      rw [← EReal.coe_add]; congr 1
    rw [hTu, EReal.toReal_coe, sub_add_cancel]
  let f₀ : ℝ → ℝ := fun u ↦ (T₀ (projIcc 0 1 zero_le_one u)).toReal
  let seq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 3)
  have hseq_pos : ∀ n, 0 < seq n := fun n ↦ by dsimp only [seq]; positivity
  have hseq_lt_mid : ∀ n, seq n < 1 / 2 := fun n ↦ by
    dsimp only [seq]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  have htend_seq : Tendsto seq atTop (𝓝 (0 : ℝ)) := by
    have hden : Tendsto (fun n : ℕ ↦ (n : ℝ) + 3) atTop atTop :=
      tendsto_atTop_add_const_right atTop (3 : ℝ) tendsto_natCast_atTop_atTop
    exact (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hden
  have hf₀_int_each : ∀ n, IntegrableOn f₀ (Ioc (seq n) (1 / 2)) volume := fun n ↦ by
    have hsub : uIcc (seq n) (1 / 2) ⊆ Ioo 0 1 := by
      intro u hu; rw [mem_uIcc] at hu
      rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        exact ⟨by linarith [hseq_pos n], by linarith [hseq_lt_mid n]⟩
    exact (((monotoneOn_toReal_projIcc_Ioo h0_prop.monotone_first h0_prop.first_ne_top
      (fun z hz0 hz1 ↦ h0_prop.first_ne_bot hz0 hz1)).mono hsub).intervalIntegrable).1
  have hnorm_bound : ∀ n,
      (∫ u in Ioc (seq n) (1 / 2), ‖f₀ u‖) ≤ (K 0).toReal - (K midpointUnit).toReal := fun n ↦ by
    let a : unitInterval := ⟨seq n, (hseq_pos n).le, (hseq_lt_mid n).le.trans (by norm_num)⟩
    have ha0 : 0 < a := Subtype.coe_lt_coe.mp (hseq_pos n)
    have ham : a < midpointUnit := Subtype.coe_lt_coe.mp (hseq_lt_mid n)
    have ha1 : a < 1 := ham.trans midpointUnit_lt_one
    let Ta : unitInterval → EReal := fun z ↦ if z < a then T₀ a else T₀ z
    have hTa_mono : Monotone Ta := by
      intro x y hxy
      dsimp only [Ta]
      split_ifs with hx hy hy
      · exact le_rfl
      · exact h0_prop.monotone_first (not_lt.mp hy)
      · exact absurd (lt_of_le_of_lt hxy hy) hx
      · exact h0_prop.monotone_first hxy
    have hTa_top : ∀ z, Ta z ≠ ⊤ := fun z ↦ by
      dsimp only [Ta]; split_ifs <;> exact h0_prop.first_ne_top _
    have hTa_0 : Ta 0 ≠ ⊥ := by
      dsimp only [Ta]; rw [ite_eq_left ha0]; exact h0_prop.first_ne_bot ha0 ha1
    have hGa_prop : IsProperScoringRule Ta (reprSecond Ta 0 (0 : ℝ)) :=
      isProperScoringRule_reprSecond_of_first_zero_ne_bot hTa_mono hTa_top hTa_0 0 le_rfl
    have heq_inc := toReal_sub_eq_on_subinterval h0_prop ha0 ham hGa_prop
    have hTa_int : IsIntegrableRule Ta :=
      isIntegrableRule_of_monotone_of_zero_ne_bot hTa_mono hTa_top hTa_0
    have hTa_bot : ∀ z : unitInterval, 0 < z → z < 1 → Ta z ≠ ⊥ :=
      fun z _ _ ↦ ne_bot_of_le_ne_bot hTa_0 (hTa_mono z.2.1)
    have hGa_a : (reprSecond Ta 0 (0 : ℝ) a).toReal = baseReprReal Ta a := by
      rw [reprSecond_eq_coe_add_baseReprReal hTa_mono hTa_top hTa_bot hTa_int 0 (0 : ℝ) ha1,
        zero_add, EReal.toReal_coe]
    have hGa_mid : (reprSecond Ta 0 (0 : ℝ) midpointUnit).toReal = 0 := by
      rw [reprSecond_eq_coe_add_baseReprReal hTa_mono hTa_top hTa_bot hTa_int 0 (0 : ℝ)
        midpointUnit_lt_one, zero_add, EReal.toReal_coe]
      have hTa_mid : (Ta midpointUnit).toReal = 0 := by
        dsimp only [Ta]; rw [ite_eq_right (not_lt.mpr ham.le), hT₀_mid]
      simp [baseReprReal, midpointUnit_coe, hTa_mid]
    have hTa_a_nonpos : (T₀ a).toReal ≤ 0 := by
      rw [← hT₀_mid]
      exact EReal.toReal_le_toReal (h0_prop.monotone_first ham.le)
        (h0_prop.first_ne_bot ha0 ha1) (h0_prop.first_ne_top midpointUnit)
    have hTa_a_eq : Ta a = T₀ a := ite_eq_right (lt_irrefl a)
    have hbase_ge : ∫ u in Ioc (seq n) (1 / 2), (-kernelIntegrand Ta u) ≤ baseReprReal Ta a := by
      dsimp only [baseReprReal]
      rw [hTa_a_eq, intervalIntegral.integral_symm (a : ℝ) (1 / 2 : ℝ),
        intervalIntegral.integral_of_le (hseq_lt_mid n).le, ← integral_neg]
      have hterm_nonneg : 0 ≤ -((a : ℝ) * (T₀ a).toReal) / (1 - (a : ℝ)) := by
        have hnum : 0 ≤ -((a : ℝ) * (T₀ a).toReal) := by
          nlinarith [a.2.1, hTa_a_nonpos]
        exact div_nonneg hnum (unitInterval.one_sub_nonneg a)
      linarith
    have hnorm_le_ker : ∀ u ∈ Ioc (seq n) (1 / 2), ‖f₀ u‖ ≤ -kernelIntegrand Ta u := by
      intro u hu
      have hu_pos : 0 < u := lt_of_lt_of_le (hseq_pos n) hu.1.le
      have hu_lt1 : u < 1 := lt_of_le_of_lt hu.2 (by norm_num)
      have hu_mem : u ∈ Icc (0 : ℝ) 1 := ⟨hu_pos.le, hu_lt1.le⟩
      have hau : a ≤ projIcc 0 1 zero_le_one u := by
        rw [projIcc_of_mem zero_le_one hu_mem]; exact Subtype.coe_le_coe.mp hu.1.le
      have hf₀_nonpos : f₀ u ≤ 0 := by
        have hle := toReal_projIcc_le_of_le h0_prop.monotone_first h0_prop.first_ne_top
          (fun z hz0 hz1 ↦ h0_prop.first_ne_bot hz0 hz1) hu_pos hu_lt1
          (q := midpointUnit) hu.2
        dsimp only [f₀]
        linarith [hT₀_mid]
      have hTa_u : Ta (projIcc 0 1 zero_le_one u) = T₀ (projIcc 0 1 zero_le_one u) :=
        ite_eq_right (not_lt.mpr hau)
      have hnorm_eq : ‖f₀ u‖ = -f₀ u := by
        rw [Real.norm_eq_abs, abs_of_nonpos hf₀_nonpos]
      have hsq_le : (1 - u) ^ 2 ≤ 1 := by nlinarith [hu_pos, hu.2]
      have hsq_pos : 0 < (1 - u) ^ 2 := by positivity
      rw [hnorm_eq, kernelIntegrand_apply, hTa_u]
      change -f₀ u ≤ -(f₀ u / (1 - u) ^ 2)
      rw [← neg_div]
      simpa only [div_one] using div_le_div_of_nonneg_left (by linarith) hsq_pos hsq_le
    have hk_int_oc : IntegrableOn (fun u ↦ -kernelIntegrand Ta u) (Ioc (seq n) (1 / 2)) volume :=
      (intervalIntegrable_kernelIntegrand_of_pos_of_lt_one hTa_mono hTa_top hTa_bot ha0 ha1).2.neg
    have hint_le : ∫ u in Ioc (seq n) (1 / 2), ‖f₀ u‖ ≤
        ∫ u in Ioc (seq n) (1 / 2), (-kernelIntegrand Ta u) :=
      setIntegral_mono_on (hf₀_int_each n).norm hk_int_oc measurableSet_Ioc hnorm_le_ker
    have hK_le : (K a).toReal ≤ (K 0).toReal :=
      EReal.toReal_le_toReal (h0_prop.le_second_zero a) (h0_prop.second_ne_bot ha0 ha1)
        (h0_prop.second_ne_top 0)
    linarith
  have hf₀_left_oc : IntegrableOn f₀ (Ioc (0 : ℝ) (1 / 2)) volume :=
    integrableOn_Ioc_of_intervalIntegral_norm_bounded_left hf₀_int_each htend_seq
      (Eventually.of_forall hnorm_bound)
  have hf₀_left : IntegrableOn f₀ (Ioo (0 : ℝ) (1 / 2)) volume :=
    hf₀_left_oc.mono_set Ioo_subset_Ioc_self
  have hf₀_right : IntegrableOn f₀ (Icc (1 / 2 : ℝ) 1) volume := by
    have hm_on : MonotoneOn f₀ (Icc (1 / 2 : ℝ) 1) := by
      intro u hu v hv huv
      have hp : projIcc 0 1 zero_le_one u ≤ projIcc 0 1 zero_le_one v :=
        monotone_projIcc zero_le_one huv
      have hmid_le : midpointUnit ≤ projIcc 0 1 zero_le_one u := by
        rw [projIcc_of_mem zero_le_one ⟨by linarith [hu.1], hu.2⟩]
        exact Subtype.coe_le_coe.mp hu.1
      have hu_bot : T₀ (projIcc 0 1 zero_le_one u) ≠ ⊥ :=
        ne_bot_of_le_ne_bot
          (h0_prop.first_ne_bot midpointUnit_pos midpointUnit_lt_one)
          (h0_prop.monotone_first hmid_le)
      exact EReal.toReal_le_toReal (h0_prop.monotone_first hp) hu_bot (h0_prop.first_ne_top _)
    exact hm_on.integrableOn_isCompact isCompact_Icc
  have hunion : Ioo (0 : ℝ) 1 ⊆ Ioo (0 : ℝ) (1 / 2) ∪ Icc (1 / 2 : ℝ) 1 := by
    intro u hu
    rcases lt_or_ge u (1 / 2) with hlt | hge
    · exact Or.inl ⟨hu.1, hlt⟩
    · exact Or.inr ⟨hge, hu.2.le⟩
  rw [isIntegrableRule_iff]
  exact (hf₀_left.union hf₀_right).mono_set hunion

/-- Necessary integrability of the second component: for every proper single-event scoring rule
`(T, K)`, $K$ is Lebesgue-integrable over $(0, 1)$. -/
theorem IsProperScoringRule.isIntegrableRule_second {T K : unitInterval → EReal}
    (h : IsProperScoringRule T K) : IsIntegrableRule K := by
  exact isIntegrableRule_dualRule_iff.mp
    (isProperScoringRule_dualRule_iff.mpr h).isIntegrableRule_first

/-! ### Continuity at `0` and converse characterizations for `reprSecond` -/

/-- For any monotone $T : [0, 1] \to [-\infty, \infty)$ that is finite on $(0, 1)$ and integrable
over $(0, 1)$, the representation `reprSecond T C c` is automatically continuous at $0$. -/
theorem continuousAt_reprSecond_zero {T : unitInterval → EReal}
    (hmono : Monotone T) (htop : ∀ x, T x ≠ ⊤)
    (hbot : ∀ x : unitInterval, 0 < x → x < 1 → T x ≠ ⊥) (hint : IsIntegrableRule T)
    (C : ℝ) (c : EReal) :
    ContinuousAt (reprSecond T C c) 0 := by
  have hlt1 : (0 : unitInterval) < 1 := zero_lt_one
  have hk_int : IntervalIntegrable (kernelIntegrand T) volume 0 (1 / 2) :=
    ((intervalIntegrable_kernelIntegrand_zero_iff hmono htop hbot).mpr hint).symm
  have hmem_half : {x : unitInterval | x < midpointUnit} ∈ 𝓝 (0 : unitInterval) :=
    isOpen_Iio.mem_nhds midpointUnit_pos
  have hcoe_tend : Tendsto (fun x : unitInterval ↦ (x : ℝ)) (𝓝 0) (𝓝[Ici (0 : ℝ)] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      continuous_subtype_val.continuousAt.tendsto (Eventually.of_forall fun x ↦ x.2.1)
  have hprim_tend :
      Tendsto (fun x : unitInterval ↦ ∫ u in (1 / 2 : ℝ)..(x : ℝ), kernelIntegrand T u)
        (𝓝 0) (𝓝 (∫ u in (1 / 2 : ℝ)..(0 : ℝ), kernelIntegrand T u)) := by
    have hcontOn : ContinuousOn (fun r : ℝ ↦ ∫ u in (1 / 2 : ℝ)..r, kernelIntegrand T u)
        (uIcc (0 : ℝ) (1 / 2)) :=
      intervalIntegral.continuousOn_primitive_interval' hk_int right_mem_uIcc
    have hnhds : uIcc (0 : ℝ) (1 / 2) ∈ 𝓝[Ici (0 : ℝ)] 0 := by
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]; exact Icc_mem_nhdsGE (by norm_num)
    exact ((hcontOn 0 left_mem_uIcc).mono_of_mem_nhdsWithin hnhds).tendsto.comp hcoe_tend
  let f : ℝ → ℝ := fun u ↦ (T (projIcc 0 1 zero_le_one u)).toReal
  have hf_int_012 : IntegrableOn (fun u ↦ ‖f u‖) (Ioc (0 : ℝ) (1 / 2)) volume := by
    rw [integrableOn_Ioc_iff_integrableOn_Ioo]
    exact (hint.mono_set (Ioo_subset_Ioo_right (by norm_num))).norm
  have hf_abs_tend :
      Tendsto (fun r : ℝ ↦ ∫ u in (0 : ℝ)..r, ‖f u‖) (𝓝[Ici (0 : ℝ)] 0) (𝓝 0) := by
    have hcontOn : ContinuousOn (fun r : ℝ ↦ ∫ u in (0 : ℝ)..r, ‖f u‖)
        (uIcc (0 : ℝ) (1 / 2)) := by
      refine intervalIntegral.continuousOn_primitive_interval' ?_ left_mem_uIcc
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact hf_int_012
    have hnhds : uIcc (0 : ℝ) (1 / 2) ∈ 𝓝[Ici (0 : ℝ)] 0 := by
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]; exact Icc_mem_nhdsGE (by norm_num)
    have hc := ((hcontOn 0 left_mem_uIcc).mono_of_mem_nhdsWithin hnhds).tendsto
    simpa only [intervalIntegral.integral_same] using hc
  have hterm_tend :
      Tendsto (fun x : unitInterval ↦ ((x : ℝ) * (T x).toReal) / (1 - (x : ℝ))) (𝓝 0) (𝓝 0) := by
    have hmul_tend : Tendsto (fun x : unitInterval ↦ (x : ℝ) * (T x).toReal) (𝓝 0) (𝓝 0) := by
      have hbd_tend : Tendsto (fun x : unitInterval ↦
          |(T midpointUnit).toReal| * (x : ℝ) + ∫ u in (0 : ℝ)..(x : ℝ), ‖f u‖)
          (𝓝 0) (𝓝 0) := by
        have hcoe0 : Tendsto (fun x : unitInterval ↦ (x : ℝ)) (𝓝 0) (𝓝 0) := by
          simpa using (continuous_subtype_val.continuousAt (x := (0 : unitInterval))).tendsto
        have h1 : Tendsto (fun x : unitInterval ↦ |(T midpointUnit).toReal| * (x : ℝ))
            (𝓝 0) (𝓝 0) := by
          simpa using hcoe0.const_mul |(T midpointUnit).toReal|
        have h2 : Tendsto (fun x : unitInterval ↦ ∫ u in (0 : ℝ)..(x : ℝ), ‖f u‖) (𝓝 0) (𝓝 0) :=
          hf_abs_tend.comp hcoe_tend
        simpa using h1.add h2
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbd_tend
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      filter_upwards [hmem_half] with x hx
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg x.2.1]
      by_cases hx0 : x = 0
      · subst hx0; simp [Icc.coe_zero]
      have hx_pos : 0 < x := unitInterval.pos_iff_ne_zero.mpr hx0
      have hx_lt1 : x < 1 := hx.trans midpointUnit_lt_one
      have hTx_le : (T x).toReal ≤ (T midpointUnit).toReal :=
        EReal.toReal_le_toReal (hmono hx.le) (hbot x hx_pos hx_lt1) (htop midpointUnit)
      rcases le_total 0 (T x).toReal with hnonneg | hnonpos
      · have habs : |(T x).toReal| ≤ |(T midpointUnit).toReal| := by
          rw [abs_of_nonneg hnonneg]
          exact hTx_le.trans (le_abs_self _)
        have h0_le : 0 ≤ ∫ u in (0 : ℝ)..(x : ℝ), ‖f u‖ :=
          intervalIntegral.integral_nonneg x.2.1 fun _ _ ↦ norm_nonneg _
        have h1 := mul_le_mul_of_nonneg_left habs x.2.1
        linarith
      · have hint_x : IntervalIntegrable (fun u ↦ ‖f u‖) volume 0 (x : ℝ) := by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le x.2.1]
          exact hf_int_012.mono_set (Ioc_subset_Ioc_right hx.le)
        have hconst_int : IntervalIntegrable (fun _ : ℝ ↦ -(T x).toReal) volume 0 (x : ℝ) :=
          intervalIntegrable_const
        have hmono_int : ∫ u in (0 : ℝ)..(x : ℝ), (-(T x).toReal) ≤
            ∫ u in (0 : ℝ)..(x : ℝ), ‖f u‖ := by
          rw [intervalIntegral.integral_of_le x.2.1, intervalIntegral.integral_of_le x.2.1]
          refine setIntegral_mono_on hconst_int.1 hint_x.1 measurableSet_Ioc fun u hu ↦ ?_
          have hu_pos : 0 < u := hu.1
          have hu_lt1 : u < 1 := lt_of_le_of_lt hu.2 (unitInterval.coe_lt_one.mpr hx_lt1)
          have hf_le : f u ≤ (T x).toReal :=
            toReal_projIcc_le_of_le hmono htop hbot hu_pos hu_lt1 hu.2
          rw [Real.norm_eq_abs, abs_of_nonpos (hf_le.trans hnonpos)]
          linarith
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono_int
        have habs : |(T x).toReal| = -(T x).toReal := abs_of_nonpos hnonpos
        have hmul_nonneg : 0 ≤ |(T midpointUnit).toReal| * (x : ℝ) :=
          mul_nonneg (abs_nonneg _) x.2.1
        rw [habs]
        linarith
    have hden_tend : Tendsto (fun x : unitInterval ↦ 1 - (x : ℝ)) (𝓝 0) (𝓝 1) := by
      have hcoe0 : Tendsto (fun x : unitInterval ↦ (x : ℝ)) (𝓝 0) (𝓝 0) := by
        simpa using (continuous_subtype_val.continuousAt (x := (0 : unitInterval))).tendsto
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hcoe0
    simpa [Pi.div_def] using hmul_tend.div hden_tend one_ne_zero
  have hreal_tend : Tendsto (fun x : unitInterval ↦ C + baseReprReal T x) (𝓝 0)
      (𝓝 (C + baseReprReal T 0)) := by
    have hb : Tendsto (baseReprReal T) (𝓝 0) (𝓝 (baseReprReal T 0)) := by
      have heq0 : baseReprReal T 0 = -0 + ∫ u in (1 / 2 : ℝ)..(0 : ℝ), kernelIntegrand T u := by
        simp [baseReprReal, Icc.coe_zero]
      rw [heq0]
      have hneg : Tendsto (fun x : unitInterval ↦ -((x : ℝ) * (T x).toReal / (1 - (x : ℝ))))
          (𝓝 0) (𝓝 (-0)) := hterm_tend.neg
      have hsum : Tendsto (fun x : unitInterval ↦
          -((x : ℝ) * (T x).toReal) / (1 - (x : ℝ)) +
            ∫ u in (1 / 2 : ℝ)..(x : ℝ), kernelIntegrand T u)
          (𝓝 0) (𝓝 (-0 + ∫ u in (1 / 2 : ℝ)..(0 : ℝ), kernelIntegrand T u)) := by
        simpa only [neg_div] using hneg.add hprim_tend
      exact hsum
    exact tendsto_const_nhds.add hb
  have hcoe_repr :
      Tendsto (fun x : unitInterval ↦ ((C + baseReprReal T x : ℝ) : EReal)) (𝓝 0)
        (𝓝 (reprSecond T C c 0)) := by
    rw [reprSecond_eq_coe_add_baseReprReal hmono htop hbot hint C c hlt1]
    exact EReal.tendsto_coe.mpr hreal_tend
  refine Tendsto.congr' ?_ hcoe_repr
  filter_upwards [hmem_half] with x hx
  exact (reprSecond_eq_coe_add_baseReprReal hmono htop hbot hint C c
    (hx.trans midpointUnit_lt_one)).symm

end Papers.arxiv_2603_00750
