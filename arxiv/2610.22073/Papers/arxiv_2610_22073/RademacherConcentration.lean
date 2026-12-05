module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zemer Kosloff, Dalibor Volny, "Strong
   invariance principles in deterministic systems", arXiv:2610.22073v1,
   https://arxiv.org/abs/2610.22073v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rademacher Random Variables, Hoeffding Tail Bound, and Sixth-Moment Inequality

Formalizes the Rademacher concentration and moment estimates used throughout
`arXiv:2610.22073` on canonical `TauCeti.Probability.rademacherMeasure` and `Mathlib`
`ProbabilityTheory.iIndepFun` carriers:

- `IsRademacher`: canonical predicate `AEMeasurable X μ ∧ μ.map X = rademacherMeasure`, with
  moment, `MemLp`, MGF (`cosh`), and characteristic-function (`cos`) lemmas.
- Proposition 2.9 (`hoeffding_rademacher_sum`): Hoeffding's exponential tail bound
  `μ {ω | t < |∑ i ∈ s, a i * X i ω|} ≤`
  `ENNReal.ofReal (2 * Real.exp (-t^2 / (2 * ∑ i ∈ s, a i ^ 2)))`
  for finite linear combinations of independent Rademacher random variables.
- Appendix Proposition B.1 (`sixth_moment_rademacher_sum_le`): Khintchine-type 6th-moment bound
  `∫ ω, |∑ i ∈ s, a i * X i ω| ^ 6 ∂μ ≤ 15 * (∑ i ∈ s, a i ^ 2) ^ 3`.
- Characteristic function (`integral_cexp_sum_rademacher`) and second moment
  (`integral_sq_sum_rademacher`) of finite Rademacher combinations.

## Main declarations

- `Papers.«arxiv-2610.22073».IsRademacher`
- `Papers.«arxiv-2610.22073».hoeffding_rademacher_sum`
- `Papers.«arxiv-2610.22073».sixth_moment_rademacher_sum_le`
- `Papers.«arxiv-2610.22073».integral_cexp_sum_rademacher`
- `Papers.«arxiv-2610.22073».integral_sq_sum_rademacher`

## Source correspondence

`Strong_invariance_principle-2.tex` (`arXiv:2610.22073`):
- Section 2.1 (`\label{prop: Rademacher tail}`): `hoeffding_rademacher_sum`.
- Section 2.1 (`prop: middle`, characteristic function of `Z_j`): `integral_cexp_sum_rademacher`,
  `integral_sq_sum_rademacher`.
- Appendix B (`\label{prop: Sixth tail of Rademacher sum}`): `sixth_moment_rademacher_sum_le`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal BigOperators Complex

namespace Papers.arxiv_2610_22073

/-! ### 1. Rademacher Random Variables -/

section Rademacher

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- A real random variable `X` on `(Ω, μ)` is Rademacher if it is `μ`-a.e. measurable and its
pushforward law equals `TauCeti.Probability.rademacherMeasure` (`1/2 δ_{-1} + 1/2 δ_1`). -/
def IsRademacher (X : Ω → ℝ) (μ : Measure Ω) : Prop :=
  AEMeasurable X μ ∧ μ.map X = TauCeti.Probability.rademacherMeasure

lemma isRademacher_def (X : Ω → ℝ) (μ : Measure Ω) :
    IsRademacher X μ ↔ AEMeasurable X μ ∧ μ.map X = TauCeti.Probability.rademacherMeasure :=
  Iff.rfl

lemma IsRademacher.aemeasurable {X : Ω → ℝ} (hX : IsRademacher X μ) : AEMeasurable X μ := hX.1

lemma IsRademacher.map_eq {X : Ω → ℝ} (hX : IsRademacher X μ) :
    μ.map X = TauCeti.Probability.rademacherMeasure := hX.2

lemma IsRademacher.ae_eq_one_or_neg_one {X : Ω → ℝ} (hX : IsRademacher X μ) :
    ∀ᵐ ω ∂μ, X ω = 1 ∨ X ω = -1 :=
  TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure hX.2

lemma IsRademacher.ae_abs_eq_one {X : Ω → ℝ} (hX : IsRademacher X μ) :
    ∀ᵐ ω ∂μ, |X ω| = 1 := by
  filter_upwards [hX.ae_eq_one_or_neg_one] with ω hω
  rcases hω with h | h <;> simp [h]

lemma IsRademacher.ae_sq_eq_one {X : Ω → ℝ} (hX : IsRademacher X μ) :
    ∀ᵐ ω ∂μ, X ω ^ 2 = 1 := by
  filter_upwards [hX.ae_eq_one_or_neg_one] with ω hω
  rcases hω with h | h <;> simp [h]

lemma IsRademacher.memLp [IsFiniteMeasure μ] {X : Ω → ℝ} (hX : IsRademacher X μ)
    {p : ℝ≥0∞} : MemLp X p μ := by
  refine MemLp.of_bound hX.1.aestronglyMeasurable 1 ?_
  filter_upwards [hX.ae_abs_eq_one] with ω hω
  rw [Real.norm_eq_abs, hω]

lemma IsRademacher.integrable [IsFiniteMeasure μ] {X : Ω → ℝ} (hX : IsRademacher X μ) :
    Integrable X μ :=
  hX.memLp.integrable le_rfl

lemma IsRademacher.integrable_pow [IsFiniteMeasure μ] {X : Ω → ℝ} (hX : IsRademacher X μ)
    (n : ℕ) : Integrable (fun ω ↦ X ω ^ n) μ := by
  refine Integrable.of_bound (hX.1.aestronglyMeasurable.pow n) 1 ?_
  filter_upwards [hX.ae_abs_eq_one] with ω hω
  rw [Real.norm_eq_abs, abs_pow, hω, one_pow]

lemma IsRademacher.integral_pow {X : Ω → ℝ} (hX : IsRademacher X μ) (n : ℕ) :
    ∫ ω, X ω ^ n ∂μ = if Even n then 1 else 0 := by
  have hmap : ∫ x : ℝ, x ^ n ∂(μ.map X) = ∫ ω, X ω ^ n ∂μ :=
    integral_map hX.1 (continuous_pow n).aestronglyMeasurable
  rw [← hmap, hX.2, TauCeti.Probability.integral_pow_rademacherMeasure]

lemma IsRademacher.integral_eq_zero {X : Ω → ℝ} (hX : IsRademacher X μ) :
    ∫ ω, X ω ∂μ = 0 := by
  simpa using hX.integral_pow 1

lemma IsRademacher.integral_sq {X : Ω → ℝ} (hX : IsRademacher X μ) :
    ∫ ω, X ω ^ 2 ∂μ = 1 := by
  simpa using hX.integral_pow 2

lemma IsRademacher.integrable_exp_mul [IsFiniteMeasure μ] {X : Ω → ℝ}
    (hX : IsRademacher X μ) (t : ℝ) : Integrable (fun ω ↦ Real.exp (t * X ω)) μ := by
  refine Integrable.of_bound (Real.continuous_exp.comp_aestronglyMeasurable
    (hX.1.aestronglyMeasurable.const_mul t)) (Real.exp |t|) ?_
  filter_upwards [hX.ae_abs_eq_one] with ω hω
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  calc t * X ω ≤ |t * X ω| := le_abs_self _
    _ = |t| * |X ω| := abs_mul _ _
    _ = |t| := by rw [hω, mul_one]

lemma IsRademacher.integral_exp_mul {X : Ω → ℝ} (hX : IsRademacher X μ) (t : ℝ) :
    ∫ ω, Real.exp (t * X ω) ∂μ = Real.cosh t := by
  have hmap : ∫ x : ℝ, Real.exp (t * x) ∂(μ.map X) = ∫ ω, Real.exp (t * X ω) ∂μ :=
    integral_map hX.1
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
  rw [← hmap, hX.2, TauCeti.Probability.integral_rademacherMeasure]
  rw [Real.cosh_eq]
  simp only [smul_eq_mul, mul_neg, mul_one]
  ring

lemma IsRademacher.integral_cexp_mul {X : Ω → ℝ} (hX : IsRademacher X μ) (t : ℝ) :
    ∫ ω, Complex.exp (Complex.I * (t : ℂ) * (X ω : ℂ)) ∂μ = (Real.cos t : ℂ) := by
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)))
      (μ.map X) :=
    Continuous.aestronglyMeasurable (by fun_prop)
  have hmap : ∫ x : ℝ, Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) ∂(μ.map X) =
      ∫ ω, Complex.exp (Complex.I * (t : ℂ) * (X ω : ℂ)) ∂μ :=
    integral_map hX.1 hmeas
  rw [← hmap, hX.2, TauCeti.Probability.integral_rademacherMeasure]
  simp only [Complex.ofReal_neg, Complex.ofReal_one, mul_neg, mul_one, Complex.real_smul,
    Complex.ofReal_div, Complex.ofReal_ofNat]
  rw [Complex.ofReal_cos, Complex.cos]
  ring_nf

private lemma iIndepFun_integral_finset_prod_comp {ι Ω 𝕜 : Type*} [RCLike 𝕜]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : ι → Ω → ℝ} (hX : iIndepFun X μ)
    (s : Finset ι) {f : ι → ℝ → 𝕜} (mX : ∀ i ∈ s, AEMeasurable (X i) μ)
    (hf : ∀ i ∈ s, AEStronglyMeasurable (f i) (μ.map (X i))) :
    ∫ ω, ∏ i ∈ s, f i (X i ω) ∂μ = ∏ i ∈ s, ∫ ω, f i (X i ω) ∂μ := by
  have hsub : iIndepFun (fun i : s ↦ X i.1) μ := hX.precomp Subtype.val_injective
  have heq_lhs : (fun ω ↦ ∏ i ∈ s, f i (X i ω)) = fun ω ↦ ∏ i : s, f i.1 (X i.1 ω) := by
    ext ω; exact (Finset.prod_coe_sort s (fun i ↦ f i (X i ω))).symm
  have heq_rhs : ∏ i ∈ s, ∫ ω, f i (X i ω) ∂μ = ∏ i : s, ∫ ω, f i.1 (X i.1 ω) ∂μ :=
    (Finset.prod_coe_sort s (fun i ↦ ∫ ω, f i (X i ω) ∂μ)).symm
  rw [heq_lhs, heq_rhs]
  exact hsub.integral_fun_prod_comp (fun i ↦ mX i.1 i.2) (fun i ↦ hf i.1 i.2)

end Rademacher

/-! ### 2. Proposition 2.9: Hoeffding's Inequality for Rademacher Sums -/

section Hoeffding

private lemma sinh_le_mul_cosh_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    Real.sinh x ≤ x * Real.cosh x := by
  have hderiv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivAt (fun s ↦ s * Real.cosh s - Real.sinh s) (t * Real.sinh t) t := by
    intro t _
    have h1 := ((hasDerivAt_id' t).mul (Real.hasDerivAt_cosh t)).sub (Real.hasDerivAt_sinh t)
    convert h1 using 1
    ring
  have hmono : MonotoneOn (fun s ↦ s * Real.cosh s - Real.sinh s) (Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (by fun_prop) (fun t ht ↦ (hderiv t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht ↦ mul_nonneg (mem_Ici.mp (interior_subset ht))
        (Real.sinh_nonneg_iff.mpr (mem_Ici.mp (interior_subset ht))))
  have h0 : (0 : ℝ) * Real.cosh 0 - Real.sinh 0 ≤ x * Real.cosh x - Real.sinh x :=
    hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx
  simp only [zero_mul, Real.sinh_zero, sub_self] at h0
  linarith

/-- Elementary hyperbolic cosine bound `cosh x ≤ exp (x² / 2)`. -/
lemma cosh_le_exp_half_sq (x : ℝ) : Real.cosh x ≤ Real.exp (x ^ 2 / 2) := by
  suffices hnonneg : ∀ y : ℝ, 0 ≤ y → Real.cosh y ≤ Real.exp (y ^ 2 / 2) by
    rcases le_total 0 x with hx | hx
    · exact hnonneg x hx
    · rw [← Real.cosh_neg, ← neg_sq]; exact hnonneg (-x) (neg_nonneg.mpr hx)
  intro y hy
  have hderiv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivAt (fun s ↦ Real.exp (-s ^ 2 / 2) * Real.cosh s)
        (Real.exp (-t ^ 2 / 2) * (Real.sinh t - t * Real.cosh t)) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ ↦ -s ^ 2 / 2) (-t) t := by
      convert ((hasDerivAt_pow 2 t).neg.div_const 2) using 1; ring
    have h2 := h1.exp.mul (Real.hasDerivAt_cosh t)
    convert h2 using 1; ring
  have hanti : AntitoneOn (fun s ↦ Real.exp (-s ^ 2 / 2) * Real.cosh s) (Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (by fun_prop) (fun t ht ↦ (hderiv t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht ↦ mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (sub_nonpos.mpr (sinh_le_mul_cosh_of_nonneg (mem_Ici.mp (interior_subset ht)))))
  have h0 := hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr hy) hy
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
    Real.exp_zero, Real.cosh_zero, mul_one] at h0
  have hpos : 0 < Real.exp (y ^ 2 / 2) := Real.exp_pos _
  have hinv : Real.exp (-y ^ 2 / 2) = (Real.exp (y ^ 2 / 2))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  rw [hinv] at h0
  calc Real.cosh y = Real.exp (y ^ 2 / 2) * ((Real.exp (y ^ 2 / 2))⁻¹ * Real.cosh y) := by
        field_simp [hpos.ne']
    _ ≤ Real.exp (y ^ 2 / 2) * 1 := by gcongr
    _ = Real.exp (y ^ 2 / 2) := mul_one _

/-- **Proposition 2.9** (`\label{prop: Rademacher tail}`, Hoeffding's inequality for Rademacher
sums): for independent Rademacher random variables `(X_i)_{i ∈ s}` on a probability space `(Ω, μ)`
and weights `a : ι → ℝ`, for every `t > 0`,
`μ {ω | t < |∑ i ∈ s, a i * X i ω|} ≤`
`ENNReal.ofReal (2 * Real.exp (-t^2 / (2 * ∑ i ∈ s, a i ^ 2)))`. -/
theorem hoeffding_rademacher_sum {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {s : Finset ι} {X : ι → Ω → ℝ}
    (hindep : iIndepFun X μ) (hrad : ∀ i ∈ s, IsRademacher (X i) μ)
    (a : ι → ℝ) {t : ℝ} (ht : 0 < t) :
    μ {ω | t < |∑ i ∈ s, a i * X i ω|} ≤
      ENNReal.ofReal (2 * Real.exp (-t ^ 2 / (2 * ∑ i ∈ s, a i ^ 2))) := by
  set V : ℝ := ∑ i ∈ s, a i ^ 2
  have hV_nn : 0 ≤ V := Finset.sum_nonneg fun i _ ↦ sq_nonneg (a i)
  by_cases hV0 : V = 0
  · have ha0 : ∀ i ∈ s, a i = 0 := by
      have hsum0 : ∑ i ∈ s, a i ^ 2 = 0 := hV0
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg (a i))] at hsum0
      intro i hi; exact sq_eq_zero_iff.mp (hsum0 i hi)
    have hempty : {ω | t < |∑ i ∈ s, a i * X i ω|} = ∅ := by
      ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      rw [Finset.sum_eq_zero (fun i hi ↦ by simp [ha0 i hi]), abs_zero]
      exact ht.le
    rw [hempty, measure_empty]
    exact bot_le
  have hV_pos : 0 < V := lt_of_le_of_ne hV_nn (Ne.symm hV0)
  have hmgf : ∀ lam : ℝ,
      ∫ ω, Real.exp (lam * ∑ i ∈ s, a i * X i ω) ∂μ ≤ Real.exp (lam ^ 2 * V / 2) := by
    intro lam
    have hprod_eq : (fun ω ↦ Real.exp (lam * ∑ i ∈ s, a i * X i ω)) =
        fun ω ↦ ∏ i ∈ s, Real.exp (lam * a i * X i ω) := by
      ext ω
      rw [Finset.mul_sum, Real.exp_sum]
      refine Finset.prod_congr rfl fun i _ ↦ by ring_nf
    rw [hprod_eq, iIndepFun_integral_finset_prod_comp hindep s
      (f := fun i x ↦ Real.exp (lam * a i * x))
      (fun i hi ↦ (hrad i hi).1)
      (fun i _ ↦
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable)]
    calc ∏ i ∈ s, ∫ ω, Real.exp (lam * a i * X i ω) ∂μ
        = ∏ i ∈ s, Real.cosh (lam * a i) :=
          Finset.prod_congr rfl fun i hi ↦ (hrad i hi).integral_exp_mul (lam * a i)
      _ ≤ ∏ i ∈ s, Real.exp ((lam * a i) ^ 2 / 2) := by
          gcongr with i _
          exact cosh_le_exp_half_sq _
      _ = Real.exp (∑ i ∈ s, (lam * a i) ^ 2 / 2) := (Real.exp_sum _ _).symm
      _ = Real.exp (lam ^ 2 * V / 2) := by
          congr 1
          dsimp [V]
          rw [Finset.mul_sum, Finset.sum_div]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
  set lam : ℝ := t / V
  have hlam_pos : 0 < lam := div_pos ht hV_pos
  have h_one_side : ∀ (c : ℝ), (c = 1 ∨ c = -1) →
      μ {ω | t < c * ∑ i ∈ s, a i * X i ω} ≤
        ENNReal.ofReal (Real.exp (-t ^ 2 / (2 * V))) := by
    intro c hc
    have hc_sq : c ^ 2 = 1 := by rcases hc with rfl | rfl <;> norm_num
    have hint : Integrable (fun ω ↦ Real.exp ((lam * c) * ∑ i ∈ s, a i * X i ω)) μ := by
      have hmeas_sum : AEStronglyMeasurable (fun ω ↦ ∑ i ∈ s, a i * X i ω) μ :=
        Finset.aestronglyMeasurable_fun_sum s fun i hi ↦
          (hrad i hi).1.aestronglyMeasurable.const_mul (a i)
      refine Integrable.of_bound (Real.continuous_exp.comp_aestronglyMeasurable
        (hmeas_sum.const_mul (lam * c)))
        (Real.exp (|lam * c| * ∑ i ∈ s, |a i|)) ?_
      have hae : ∀ᵐ ω ∂μ, ∀ i ∈ s, |X i ω| = 1 :=
        ae_ball_iff (Finset.countable_toSet s) |>.mpr fun i hi ↦ (hrad i hi).ae_abs_eq_one
      filter_upwards [hae] with ω hω
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
      calc (lam * c) * ∑ i ∈ s, a i * X i ω
          ≤ |(lam * c) * ∑ i ∈ s, a i * X i ω| := le_abs_self _
        _ = |lam * c| * |∑ i ∈ s, a i * X i ω| := abs_mul _ _
        _ ≤ |lam * c| * ∑ i ∈ s, |a i * X i ω| := by gcongr; exact Finset.abs_sum_le_sum_abs _ _
        _ = |lam * c| * ∑ i ∈ s, |a i| := by
            congr 1
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            rw [abs_mul, hω i hi, mul_one]
    have hsub : {ω | t < c * ∑ i ∈ s, a i * X i ω} ⊆
        {ω | Real.exp (lam * t) ≤ Real.exp ((lam * c) * ∑ i ∈ s, a i * X i ω)} := by
      intro ω hω
      simp only [mem_ofPred_eq] at hω ⊢
      rw [Real.exp_le_exp]
      nlinarith
    have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all μ fun _ ↦ (Real.exp_pos _).le) hint (Real.exp (lam * t))
    have hpos_exp : 0 < Real.exp (lam * t) := Real.exp_pos _
    have hmeas_le : μ.real {ω | Real.exp (lam * t) ≤ Real.exp ((lam * c) * ∑ i ∈ s, a i * X i ω)} ≤
        (Real.exp (lam * t))⁻¹ * ∫ ω, Real.exp ((lam * c) * ∑ i ∈ s, a i * X i ω) ∂μ := by
      rw [inv_mul_eq_div, le_div_iff₀' hpos_exp]
      exact hmarkov
    calc μ {ω | t < c * ∑ i ∈ s, a i * X i ω}
        ≤ μ {ω | Real.exp (lam * t) ≤ Real.exp ((lam * c) * ∑ i ∈ s, a i * X i ω)} :=
          measure_mono hsub
      _ = ENNReal.ofReal (μ.real {ω | Real.exp (lam * t) ≤
            Real.exp ((lam * c) * ∑ i ∈ s, a i * X i ω)}) :=
          (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm
      _ ≤ ENNReal.ofReal ((Real.exp (lam * t))⁻¹ *
            ∫ ω, Real.exp ((lam * c) * ∑ i ∈ s, a i * X i ω) ∂μ) :=
          ENNReal.ofReal_le_ofReal hmeas_le
      _ ≤ ENNReal.ofReal ((Real.exp (lam * t))⁻¹ * Real.exp ((lam * c) ^ 2 * V / 2)) := by
          gcongr; exact hmgf (lam * c)
      _ = ENNReal.ofReal (Real.exp (-t ^ 2 / (2 * V))) := by
          congr 1
          rw [← Real.exp_neg, ← Real.exp_add]
          congr 1
          dsimp [lam]
          calc -(t / V * t) + (t / V * c) ^ 2 * V / 2
              = -(t ^ 2 / V) + c ^ 2 * (t ^ 2 / (2 * V)) := by field_simp [hV_pos.ne']
            _ = -t ^ 2 / (2 * V) := by rw [hc_sq]; ring
  have hunion : {ω | t < |∑ i ∈ s, a i * X i ω|} ⊆
      {ω | t < (1 : ℝ) * ∑ i ∈ s, a i * X i ω} ∪
        {ω | t < (-1 : ℝ) * ∑ i ∈ s, a i * X i ω} := by
    intro ω hω
    simp only [mem_ofPred_eq, mem_union, one_mul, neg_one_mul] at hω ⊢
    rcases lt_abs.mp hω with h1 | h2
    · exact Or.inl h1
    · exact Or.inr h2
  calc μ {ω | t < |∑ i ∈ s, a i * X i ω|}
      ≤ μ ({ω | t < (1 : ℝ) * ∑ i ∈ s, a i * X i ω} ∪
          {ω | t < (-1 : ℝ) * ∑ i ∈ s, a i * X i ω}) := measure_mono hunion
    _ ≤ μ {ω | t < (1 : ℝ) * ∑ i ∈ s, a i * X i ω} +
          μ {ω | t < (-1 : ℝ) * ∑ i ∈ s, a i * X i ω} := measure_union_le _ _
    _ ≤ ENNReal.ofReal (Real.exp (-t ^ 2 / (2 * V))) +
          ENNReal.ofReal (Real.exp (-t ^ 2 / (2 * V))) :=
          add_le_add (h_one_side 1 (Or.inl rfl)) (h_one_side (-1) (Or.inr rfl))
    _ = ENNReal.ofReal (2 * Real.exp (-t ^ 2 / (2 * V))) := by
          rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]; ring_nf

end Hoeffding

/-! ### 3. Characteristic Function, Second Moment, and Sixth Moment of Rademacher Sums -/

section MomentsAndCharFun

/-- Characteristic function of a finite linear combination of independent Rademacher variables. -/
theorem integral_cexp_sum_rademacher {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {s : Finset ι} {X : ι → Ω → ℝ}
    (hindep : iIndepFun X μ) (hrad : ∀ i ∈ s, IsRademacher (X i) μ)
    (a : ι → ℝ) (t : ℝ) :
    ∫ ω, Complex.exp (Complex.I * (t : ℂ) * ((∑ i ∈ s, a i * X i ω : ℝ) : ℂ)) ∂μ =
      ∏ i ∈ s, (Real.cos (a i * t) : ℂ) := by
  have hprod_eq :
      (fun ω ↦ Complex.exp (Complex.I * (t : ℂ) * ((∑ i ∈ s, a i * X i ω : ℝ) : ℂ))) =
        fun ω ↦ ∏ i ∈ s, Complex.exp (Complex.I * ((a i * t : ℝ) : ℂ) * (X i ω : ℂ)) := by
    ext ω
    push_cast
    rw [Finset.mul_sum, Complex.exp_sum]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    congr 1; ring
  rw [hprod_eq, iIndepFun_integral_finset_prod_comp hindep s
    (f := fun i x ↦ Complex.exp (Complex.I * ((a i * t : ℝ) : ℂ) * (x : ℂ)))
    (fun i hi ↦ (hrad i hi).1)
    (fun i _ ↦ Continuous.aestronglyMeasurable (by fun_prop))]
  exact Finset.prod_congr rfl fun i hi ↦ (hrad i hi).integral_cexp_mul (a i * t)

/-- Exact second moment `∫ (∑_{i ∈ s} a_i X_i)^2 dμ = ∑_{i ∈ s} a_i^2` for independent Rademacher
random variables. -/
theorem integral_sq_sum_rademacher {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {s : Finset ι} {X : ι → Ω → ℝ}
    (hindep : iIndepFun X μ) (hrad : ∀ i ∈ s, IsRademacher (X i) μ)
    (a : ι → ℝ) :
    ∫ ω, (∑ i ∈ s, a i * X i ω) ^ 2 ∂μ = ∑ i ∈ s, a i ^ 2 := by
  classical
  have hsq : ∀ ω : Ω, (∑ i ∈ s, a i * X i ω) ^ 2 =
      ∑ p ∈ s ×ˢ s, (a p.1 * X p.1 ω) * (a p.2 * X p.2 ω) := by
    intro ω; rw [sq, Finset.sum_mul_sum, Finset.sum_product]
  simp_rw [hsq]
  rw [MeasureTheory.integral_finsetSum]
  · rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.sum_eq_single i]
    · have heq : (fun ω ↦ (a i * X i ω) * (a i * X i ω)) =
          fun ω ↦ a i ^ 2 * X i ω ^ 2 := by ext ω; ring
      rw [heq, integral_const_mul, (hrad i hi).integral_sq, mul_one]
    · intro j hj hji
      have hind12 : IndepFun (X i) (X j) μ := hindep.indepFun hji.symm
      have hint1 : Integrable (X i) μ := (hrad i hi).integrable
      have hint2 : Integrable (X j) μ := (hrad j hj).integrable
      have heq : (fun ω ↦ (a i * X i ω) * (a j * X j ω)) =
          fun ω ↦ (a i * a j) * (X i ω * X j ω) := by ext ω; ring
      rw [heq, integral_const_mul, hind12.integral_fun_mul_eq_mul_integral
        hint1.aestronglyMeasurable hint2.aestronglyMeasurable,
        (hrad i hi).integral_eq_zero, zero_mul, mul_zero]
    · intro hnot; exact absurd hi hnot
  · intro p hp
    rw [Finset.mem_product] at hp
    have hmem1 : MemLp (fun ω ↦ a p.1 * X p.1 ω) 2 μ := (hrad p.1 hp.1).memLp.const_mul _
    have hmem2 : MemLp (fun ω ↦ a p.2 * X p.2 ω) 2 μ := (hrad p.2 hp.2).memLp.const_mul _
    exact hmem1.integrable_mul hmem2

/-- **Appendix Proposition B.1** (`\label{prop: Sixth tail of Rademacher sum}`):
For independent Rademacher random variables `(X_i)_{i ∈ s}` on `(Ω, μ)`,
`∫ ω, |∑ i ∈ s, a i * X i ω| ^ 6 ∂μ ≤ 15 * (∑ i ∈ s, a i ^ 2) ^ 3`. -/
theorem sixth_moment_rademacher_sum_le {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {s : Finset ι} {X : ι → Ω → ℝ}
    (hindep : iIndepFun X μ) (hrad : ∀ i ∈ s, IsRademacher (X i) μ)
    (a : ι → ℝ) :
    ∫ ω, |∑ i ∈ s, a i * X i ω| ^ 6 ∂μ ≤ 15 * (∑ i ∈ s, a i ^ 2) ^ 3 := by
  classical
  have habs6 : ∀ x : ℝ, |x| ^ (6 : ℕ) = x ^ 6 := fun x ↦ by
    have : (6 : ℕ) = 2 * 3 := rfl
    rw [this, pow_mul, sq_abs, ← pow_mul]
  simp_rw [habs6]
  suffices hboth :
      (∫ ω, (∑ i ∈ s, a i * X i ω) ^ 4 ∂μ ≤ 3 * (∑ i ∈ s, a i ^ 2) ^ 2) ∧
      (∫ ω, (∑ i ∈ s, a i * X i ω) ^ 6 ∂μ ≤ 15 * (∑ i ∈ s, a i ^ 2) ^ 3) from hboth.2
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have hrad_x : IsRademacher (X x) μ := hrad x (Finset.mem_insert_self x s)
    have hrad_s : ∀ i ∈ s, IsRademacher (X i) μ :=
      fun i hi ↦ hrad i (Finset.mem_insert_of_mem hi)
    obtain ⟨ih4, ih6⟩ := ih hrad_s
    let Y : ι → Ω → ℝ := fun i ω ↦ if i ∈ insert x s then a i * X i ω else 0
    have hindepY : iIndepFun Y μ := by
      refine hindep.comp (fun i z ↦ if i ∈ insert x s then a i * z else 0) (fun i ↦ ?_)
      split_ifs <;> fun_prop
    have hmY : ∀ i, AEMeasurable (Y i) μ := by
      intro i; dsimp [Y]; split_ifs with hi
      · exact (hrad i hi).1.const_mul (a i)
      · exact aemeasurable_const
    have hindep_xs : IndepFun (Y x) (fun ω ↦ ∑ i ∈ s, Y i ω) μ := by
      have h0 : IndepFun (Y x) (∑ j ∈ s, Y j) μ :=
        (hindepY.indepFun_finsetSum_of_notMem₀ hmY hx).symm
      convert h0 using 1
      ext ω; simp
    have hYx_eq : Y x = fun ω ↦ a x * X x ω := by
      ext ω; simp only [Y, Finset.mem_insert_self, ↓reduceIte]
    have hYs_eq : (fun ω ↦ ∑ i ∈ s, Y i ω) = fun ω ↦ ∑ i ∈ s, a i * X i ω := by
      ext ω; refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp only [Y, Finset.mem_insert_of_mem hi, ↓reduceIte]
    rw [hYx_eq, hYs_eq] at hindep_xs
    let S : Ω → ℝ := fun ω ↦ ∑ i ∈ s, a i * X i ω
    have hS_pow_int : ∀ m : ℕ, Integrable (fun ω ↦ S ω ^ m) μ := by
      intro m
      refine Integrable.of_bound ?_ ((∑ i ∈ s, |a i|) ^ m) ?_
      · exact (Finset.aestronglyMeasurable_fun_sum s fun i hi ↦
          (hrad_s i hi).1.aestronglyMeasurable.const_mul (a i)).pow m
      · have hae : ∀ᵐ ω ∂μ, ∀ i ∈ s, |X i ω| = 1 :=
          ae_ball_iff (Finset.countable_toSet s) |>.mpr fun i hi ↦ (hrad_s i hi).ae_abs_eq_one
        filter_upwards [hae] with ω hω
        rw [Real.norm_eq_abs, abs_pow]
        gcongr
        calc |∑ i ∈ s, a i * X i ω| ≤ ∑ i ∈ s, |a i * X i ω| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ i ∈ s, |a i| := Finset.sum_congr rfl fun i hi ↦ by
              rw [abs_mul, hω i hi, mul_one]
    have hX_pow_int : ∀ m : ℕ, Integrable (fun ω ↦ (a x * X x ω) ^ m) μ := fun m ↦ by
      simp_rw [mul_pow]
      exact (hrad_x.integrable_pow m).const_mul (a x ^ m)
    have hcross_int : ∀ (m k : ℕ),
        Integrable (fun ω ↦ (a x * X x ω) ^ m * S ω ^ k) μ := by
      intro m k
      refine ((hS_pow_int k).norm.const_mul (|a x| ^ m)).mono'
        ((hX_pow_int m).aestronglyMeasurable.mul (hS_pow_int k).aestronglyMeasurable) ?_
      filter_upwards [hrad_x.ae_abs_eq_one] with ω hω
      simp only [Real.norm_eq_abs, abs_mul, abs_pow, hω, mul_one]
      exact le_rfl
    have hX_pow_val : ∀ m : ℕ,
        ∫ ω, (a x * X x ω) ^ m ∂μ = if Even m then a x ^ m else 0 := by
      intro m
      simp_rw [mul_pow]
      rw [integral_const_mul, hrad_x.integral_pow m]
      split_ifs <;> ring
    have hcross : ∀ (m k : ℕ),
        ∫ ω, (a x * X x ω) ^ m * S ω ^ k ∂μ =
          (if Even m then a x ^ m else 0) * ∫ ω, S ω ^ k ∂μ := by
      intro m k
      have hind_mk : IndepFun (fun ω ↦ (a x * X x ω) ^ m) (fun ω ↦ S ω ^ k) μ :=
        hindep_xs.comp (continuous_pow m).measurable (continuous_pow k).measurable
      rw [hind_mk.integral_fun_mul_eq_mul_integral
        (hX_pow_int m).aestronglyMeasurable (hS_pow_int k).aestronglyMeasurable,
        hX_pow_val m]
    have hS2 : ∫ ω, S ω ^ 2 ∂μ = ∑ i ∈ s, a i ^ 2 :=
      integral_sq_sum_rademacher hindep hrad_s a
    set V : ℝ := ∑ i ∈ s, a i ^ 2
    have hV_nn : 0 ≤ V := Finset.sum_nonneg fun i _ ↦ sq_nonneg (a i)
    have hsum_ins : ∑ i ∈ insert x s, a i ^ 2 = a x ^ 2 + V := by
      rw [Finset.sum_insert hx]
    have hfn_ins : ∀ ω : Ω, ∑ i ∈ insert x s, a i * X i ω = a x * X x ω + S ω := by
      intro ω; rw [Finset.sum_insert hx]
    simp_rw [hfn_ins]
    rw [hsum_ins]
    have he2 : Even (2 : ℕ) := by decide
    have he3 : ¬ Even (3 : ℕ) := by decide
    have he4 : Even (4 : ℕ) := by decide
    have he5 : ¬ Even (5 : ℕ) := by decide
    have he6 : Even (6 : ℕ) := by decide
    constructor
    · have hexp4 : ∀ ω : Ω, (a x * X x ω + S ω) ^ 4 =
          (a x * X x ω) ^ 4 + 4 * ((a x * X x ω) ^ 3 * S ω) +
          6 * ((a x * X x ω) ^ 2 * S ω ^ 2) + 4 * ((a x * X x ω) * S ω ^ 3) + S ω ^ 4 := by
        intro ω; ring
      simp_rw [hexp4]
      have h31 : ∫ ω, (a x * X x ω) ^ 3 * S ω ∂μ = 0 := by
        have h := hcross 3 1
        simp only [he3, ↓reduceIte, zero_mul, pow_one] at h
        exact h
      have h13 : ∫ ω, (a x * X x ω) * S ω ^ 3 ∂μ = 0 := by
        have h := hcross 1 3
        simp only [pow_one, Nat.not_even_one, ↓reduceIte, zero_mul] at h
        exact h
      have hi4_0 : Integrable (fun ω ↦ (a x * X x ω) ^ 4) μ := hX_pow_int 4
      have hi4_1_base : Integrable (fun ω ↦ (a x * X x ω) ^ 3 * S ω) μ := by
        simpa only [pow_one] using hcross_int 3 1
      have hi4_1 : Integrable (fun ω ↦ 4 * ((a x * X x ω) ^ 3 * S ω)) μ :=
        hi4_1_base.const_mul 4
      have hi4_2 : Integrable (fun ω ↦ 6 * ((a x * X x ω) ^ 2 * S ω ^ 2)) μ :=
        (hcross_int 2 2).const_mul 6
      have hi4_3_base : Integrable (fun ω ↦ (a x * X x ω) * S ω ^ 3) μ := by
        simpa only [pow_one] using hcross_int 1 3
      have hi4_3 : Integrable (fun ω ↦ 4 * ((a x * X x ω) * S ω ^ 3)) μ :=
        hi4_3_base.const_mul 4
      have hi4_4 : Integrable (fun ω ↦ S ω ^ 4) μ := hS_pow_int 4
      have hi4_01 : Integrable (fun ω ↦
          (a x * X x ω) ^ 4 + 4 * ((a x * X x ω) ^ 3 * S ω)) μ := hi4_0.add hi4_1
      have hi4_012 : Integrable (fun ω ↦
          (a x * X x ω) ^ 4 + 4 * ((a x * X x ω) ^ 3 * S ω) +
          6 * ((a x * X x ω) ^ 2 * S ω ^ 2)) μ := hi4_01.add hi4_2
      have hi4_0123 : Integrable (fun ω ↦
          (a x * X x ω) ^ 4 + 4 * ((a x * X x ω) ^ 3 * S ω) +
          6 * ((a x * X x ω) ^ 2 * S ω ^ 2) + 4 * ((a x * X x ω) * S ω ^ 3)) μ :=
        hi4_012.add hi4_3
      rw [integral_add hi4_0123 hi4_4,
        integral_add hi4_012 hi4_3,
        integral_add hi4_01 hi4_2,
        integral_add hi4_0 hi4_1,
        integral_const_mul, integral_const_mul, integral_const_mul,
        hX_pow_val 4, h31, hcross 2 2, h13]
      simp only [he4, he2, ↓reduceIte, hS2, mul_zero, add_zero]
      nlinarith [sq_nonneg (a x ^ 2), ih4]
    · have hexp6 : ∀ ω : Ω, (a x * X x ω + S ω) ^ 6 =
          (a x * X x ω) ^ 6 + 6 * ((a x * X x ω) ^ 5 * S ω) +
          15 * ((a x * X x ω) ^ 4 * S ω ^ 2) + 20 * ((a x * X x ω) ^ 3 * S ω ^ 3) +
          15 * ((a x * X x ω) ^ 2 * S ω ^ 4) + 6 * ((a x * X x ω) * S ω ^ 5) + S ω ^ 6 := by
        intro ω; ring
      simp_rw [hexp6]
      have h51 : ∫ ω, (a x * X x ω) ^ 5 * S ω ∂μ = 0 := by
        have h := hcross 5 1
        simp only [he5, ↓reduceIte, zero_mul, pow_one] at h
        exact h
      have h33 : ∫ ω, (a x * X x ω) ^ 3 * S ω ^ 3 ∂μ = 0 := by
        have h := hcross 3 3
        simp only [he3, ↓reduceIte, zero_mul] at h
        exact h
      have h15 : ∫ ω, (a x * X x ω) * S ω ^ 5 ∂μ = 0 := by
        have h := hcross 1 5
        simp only [pow_one, Nat.not_even_one, ↓reduceIte, zero_mul] at h
        exact h
      have hi6_0 : Integrable (fun ω ↦ (a x * X x ω) ^ 6) μ := hX_pow_int 6
      have hi6_1_base : Integrable (fun ω ↦ (a x * X x ω) ^ 5 * S ω) μ := by
        simpa only [pow_one] using hcross_int 5 1
      have hi6_1 : Integrable (fun ω ↦ 6 * ((a x * X x ω) ^ 5 * S ω)) μ :=
        hi6_1_base.const_mul 6
      have hi6_2 : Integrable (fun ω ↦ 15 * ((a x * X x ω) ^ 4 * S ω ^ 2)) μ :=
        (hcross_int 4 2).const_mul 15
      have hi6_3 : Integrable (fun ω ↦ 20 * ((a x * X x ω) ^ 3 * S ω ^ 3)) μ :=
        (hcross_int 3 3).const_mul 20
      have hi6_4 : Integrable (fun ω ↦ 15 * ((a x * X x ω) ^ 2 * S ω ^ 4)) μ :=
        (hcross_int 2 4).const_mul 15
      have hi6_5_base : Integrable (fun ω ↦ (a x * X x ω) * S ω ^ 5) μ := by
        simpa only [pow_one] using hcross_int 1 5
      have hi6_5 : Integrable (fun ω ↦ 6 * ((a x * X x ω) * S ω ^ 5)) μ :=
        hi6_5_base.const_mul 6
      have hi6_6 : Integrable (fun ω ↦ S ω ^ 6) μ := hS_pow_int 6
      have hi6_01 : Integrable (fun ω ↦
          (a x * X x ω) ^ 6 + 6 * ((a x * X x ω) ^ 5 * S ω)) μ := hi6_0.add hi6_1
      have hi6_012 : Integrable (fun ω ↦
          (a x * X x ω) ^ 6 + 6 * ((a x * X x ω) ^ 5 * S ω) +
          15 * ((a x * X x ω) ^ 4 * S ω ^ 2)) μ := hi6_01.add hi6_2
      have hi6_0123 : Integrable (fun ω ↦
          (a x * X x ω) ^ 6 + 6 * ((a x * X x ω) ^ 5 * S ω) +
          15 * ((a x * X x ω) ^ 4 * S ω ^ 2) + 20 * ((a x * X x ω) ^ 3 * S ω ^ 3)) μ :=
        hi6_012.add hi6_3
      have hi6_01234 : Integrable (fun ω ↦
          (a x * X x ω) ^ 6 + 6 * ((a x * X x ω) ^ 5 * S ω) +
          15 * ((a x * X x ω) ^ 4 * S ω ^ 2) + 20 * ((a x * X x ω) ^ 3 * S ω ^ 3) +
          15 * ((a x * X x ω) ^ 2 * S ω ^ 4)) μ := hi6_0123.add hi6_4
      have hi6_012345 : Integrable (fun ω ↦
          (a x * X x ω) ^ 6 + 6 * ((a x * X x ω) ^ 5 * S ω) +
          15 * ((a x * X x ω) ^ 4 * S ω ^ 2) + 20 * ((a x * X x ω) ^ 3 * S ω ^ 3) +
          15 * ((a x * X x ω) ^ 2 * S ω ^ 4) + 6 * ((a x * X x ω) * S ω ^ 5)) μ :=
        hi6_01234.add hi6_5
      rw [integral_add hi6_012345 hi6_6,
        integral_add hi6_01234 hi6_5,
        integral_add hi6_0123 hi6_4,
        integral_add hi6_012 hi6_3,
        integral_add hi6_01 hi6_2,
        integral_add hi6_0 hi6_1,
        integral_const_mul, integral_const_mul, integral_const_mul,
        integral_const_mul, integral_const_mul,
        hX_pow_val 6, h51, hcross 4 2, h33, hcross 2 4, h15]
      simp only [he6, he4, he2, ↓reduceIte, hS2, mul_zero, add_zero]
      have hu : 0 ≤ a x ^ 2 := sq_nonneg (a x)
      have hterm4 : 15 * (a x ^ 2 * ∫ ω, S ω ^ 4 ∂μ) ≤ 15 * (a x ^ 2 * (3 * V ^ 2)) := by
        gcongr
      have hexp_rhs : 15 * (a x ^ 2 + V) ^ 3 =
          15 * (a x ^ 2) ^ 3 + 45 * (a x ^ 2) ^ 2 * V + 45 * (a x ^ 2) * V ^ 2 + 15 * V ^ 3 := by
        ring
      rw [hexp_rhs]
      nlinarith [pow_nonneg hu 3, pow_nonneg hV_nn 3]

end MomentsAndCharFun

end Papers.arxiv_2610_22073
