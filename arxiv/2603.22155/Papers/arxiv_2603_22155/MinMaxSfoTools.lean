module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhankun Luo, M. Berk Sahin, Antesh
   Upadhyay, Behzad Sharif, Abolfazl Hashemi, "RAMPAGE: RAndomized Mid-Point for debiAsed
   Gradient Extrapolation", arXiv:2603.22155 (v2), https://arxiv.org/abs/2603.22155. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Papers.arxiv_2603_22155.Defs

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Positivity

/-!
# Stochastic Game Probability and Bochner-Integrability Infrastructure

Shared measure-theoretic, `L²`-integrability, Fubini/product-measure, and stochastic first-order
oracle (SFO) variance-decomposition lemmas supporting `MinMaxStochastic.lean` for
`arXiv:2603.22155v2`.

## Main declarations

- `saddle_gap_ergodicAvg_mid_le`, `telescope_expectation_rate`: ergodic saddle-gap averaging
  and telescoping descent into `O(1 / k) + err / (2 η)`.
- `sfo_indep_step`, `sfo_integrable_of_map_prod`, `sfo_integral_of_map_prod`: product-measure
  Markov conditioning for independent uniform and SFO noise draws.
- `integrable_add_l2`, `integrable_sub_l2`, `integrable_sub_const_l2`, `integrable_lipschitz_l2`,
  `integrable_inner_l2`: `L²` integrability infrastructure.
- `sfo_prod_stats`, `sfo_prod_inner_sub_zero`, `sfo_mid_l2_integrable`, `sfo_prod_step_le`,
  `sfo_prod2_step_le`: SFO variance identities and conditional peel-off bounds (`+ η² σ²` and
  `+ η² σ² / 2`).
- `integrable_saddle_gap_ergodicAvg`: integrability of the ergodic saddle gap for `L²` iterates.

## Source correspondence

Read against `arXiv.tex` (`arXiv:2603.22155v2`):
- Supports Section 3.3.2 (`sec:games`, lines 401–421), Appendix E.3.2 (lines 724–731),
  Appendix F.7 (`sec:sfo_ergodic_rampage_plus`, lines 1093–1155), and Appendix G.7
  (`sec:sfo_ergodic_rampage`, lines 1493–1553).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace RealInnerProductSpace ENNReal

namespace Papers.arxiv_2603_22155

section SharedStochSaddleHelpers

private lemma continuous_saddle_gap {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    {f : E₁ → E₂ → ℝ} {gx : E₁ → E₂ → E₁} {gy : E₁ → E₂ → E₂}
    (hdx : ∀ x y, HasFDerivAt (fun x' ↦ f x' y) (innerSL ℝ (gx x y)) x)
    (hdy : ∀ x y, HasFDerivAt (fun y' ↦ f x y') (innerSL ℝ (gy x y)) y)
    (w : WithLp 2 (E₁ × E₂)) :
    Continuous (fun q : WithLp 2 (E₁ × E₂) ↦ f q.fst w.snd - f w.fst q.snd) := by
  have hc1 : Continuous (fun x : E₁ ↦ f x w.snd) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hdx x w.snd).continuousAt
  have hc2 : Continuous (fun y : E₂ ↦ f w.fst y) :=
    continuous_iff_continuousAt.mpr fun y ↦ (hdy w.fst y).continuousAt
  have hof := WithLp.prod_continuous_ofLp 2 E₁ E₂
  exact (hc1.comp (continuous_fst.comp hof)).sub (hc2.comp (continuous_snd.comp hof))

private lemma abs_saddle_gap_le {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    {f : E₁ → E₂ → ℝ} {gx : E₁ → E₂ → E₁} {gy : E₁ → E₂ → E₂} {L : ℝ}
    (hconv : ∀ y, ConvexOn ℝ Set.univ (fun x ↦ f x y))
    (hconc : ∀ x, ConcaveOn ℝ Set.univ (fun y ↦ f x y))
    (hdx : ∀ x y, HasFDerivAt (fun x' ↦ f x' y) (innerSL ℝ (gx x y)) x)
    (hdy : ∀ x y, HasFDerivAt (fun y' ↦ f x y') (innerSL ℝ (gy x y)) y)
    (hF : IsLipschitzOp L (Optimization.saddleGradOp gx gy)) (q w : WithLp 2 (E₁ × E₂)) :
    |f q.fst w.snd - f w.fst q.snd| ≤
      (L + 1) * ‖q - w‖ ^ 2 + ‖Optimization.saddleGradOp gx gy w‖ ^ 2 := by
  let F := Optimization.saddleGradOp gx gy
  have sg : ∀ a b : WithLp 2 (E₁ × E₂), f a.fst b.snd - f b.fst a.snd ≤ ⟪a - b, F a⟫_ℝ :=
    fun a b ↦ Optimization.saddle_gap_le_inner_saddleGradOp ⟨mem_univ _, mem_univ _⟩
      ⟨mem_univ _, mem_univ _⟩ (hconv a.snd) (hconc a.fst) (hdx a.fst a.snd) (hdy a.fst a.snd)
  have hlip : ‖F q‖ ≤ L * ‖q - w‖ + ‖F w‖ := by
    have h1 := norm_add_le (F q - F w) (F w)
    rw [sub_add_cancel] at h1; linarith [hF.norm_sub_le q w]
  have hcs1 : ⟪q - w, F q⟫_ℝ ≤ ‖q - w‖ * (L * ‖q - w‖ + ‖F w‖) :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hlip (norm_nonneg _))
  have hcs2 : ⟪w - q, F w⟫_ℝ ≤ ‖q - w‖ * ‖F w‖ := by
    simpa only [norm_sub_rev] using real_inner_le_norm (w - q) (F w)
  have ham : ‖q - w‖ * ‖F w‖ ≤ ‖q - w‖ ^ 2 + ‖F w‖ ^ 2 := by
    nlinarith [sq_nonneg (‖q - w‖ - ‖F w‖), norm_nonneg (q - w), norm_nonneg (F w)]
  exact abs_le.mpr ⟨by nlinarith [sg w q, sq_nonneg ‖q - w‖, hF.pos],
    by nlinarith [sg q w, sq_nonneg ‖q - w‖, hF.pos]⟩

/-- Averaged midpoint saddle-gap upper bound for `Optimization.ergodicAvg`. -/
lemma saddle_gap_ergodicAvg_mid_le {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    {f : E₁ → E₂ → ℝ} {gx : E₁ → E₂ → E₁} {gy : E₁ → E₂ → E₂}
    (hconv : ∀ y, ConvexOn ℝ Set.univ (fun x ↦ f x y))
    (hconc : ∀ x, ConcaveOn ℝ Set.univ (fun y ↦ f x y))
    (hdx : ∀ x y, HasFDerivAt (fun x' ↦ f x' y) (innerSL ℝ (gx x y)) x)
    (hdy : ∀ x y, HasFDerivAt (fun y' ↦ f x y') (innerSL ℝ (gy x y)) y)
    (y yTilde : ℕ → WithLp 2 (E₁ × E₂)) (w : WithLp 2 (E₁ × E₂)) (k : ℕ) :
    let θHat := Optimization.ergodicAvg (fun t ↦ (1 / 2 : ℝ) • (y t + yTilde t)) (k + 1)
    f θHat.fst w.snd - f w.fst θHat.snd ≤
      (2 * ((k : ℝ) + 1))⁻¹ * ∑ t ∈ Finset.range (k + 1),
        (⟪y t - w, Optimization.saddleGradOp gx gy (y t)⟫_ℝ +
          ⟪yTilde t - w, Optimization.saddleGradOp gx gy (yTilde t)⟫_ℝ) := by
  intro θHat
  have hw_sum : ∑ _t ∈ Finset.range (k + 1), ((k + 1 : ℕ) : ℝ)⁻¹ = 1 := by
    simp [Nat.cast_add_one_ne_zero]
  have hjen1 : f θHat.fst w.snd ≤ ∑ t ∈ Finset.range (k + 1),
      ((k + 1 : ℕ) : ℝ)⁻¹ * f ((1 / 2 : ℝ) • (y t + yTilde t)).fst w.snd := by
    rw [Optimization.ergodicAvg_prod_fst, Optimization.ergodicAvg_def, Finset.smul_sum]
    exact (hconv w.snd).map_sum_le (fun _ _ ↦ by positivity) hw_sum fun _ _ ↦ mem_univ _
  have hjen2 : ∑ t ∈ Finset.range (k + 1),
      ((k + 1 : ℕ) : ℝ)⁻¹ * f w.fst ((1 / 2 : ℝ) • (y t + yTilde t)).snd ≤ f w.fst θHat.snd := by
    rw [Optimization.ergodicAvg_prod_snd, Optimization.ergodicAvg_def, Finset.smul_sum]
    exact (hconc w.fst).le_map_sum (fun _ _ ↦ by positivity) hw_sum fun _ _ ↦ mem_univ _
  have hmid : ∀ t : ℕ, f ((1 / 2 : ℝ) • (y t + yTilde t)).fst w.snd -
      f w.fst ((1 / 2 : ℝ) • (y t + yTilde t)).snd ≤ (1 / 2 : ℝ) *
      (⟪y t - w, Optimization.saddleGradOp gx gy (y t)⟫_ℝ +
        ⟪yTilde t - w, Optimization.saddleGradOp gx gy (yTilde t)⟫_ℝ) := fun t ↦ by
    have sg : ∀ z : WithLp 2 (E₁ × E₂), f z.fst w.snd - f w.fst z.snd ≤
        ⟪z - w, Optimization.saddleGradOp gx gy z⟫_ℝ := fun z ↦
      Optimization.saddle_gap_le_inner_saddleGradOp (X := Set.univ) (Y := Set.univ)
        ⟨mem_univ _, mem_univ _⟩ ⟨mem_univ _, mem_univ _⟩ (hconv z.snd) (hconc z.fst)
        (hdx z.fst z.snd) (hdy z.fst z.snd) (w := w)
    have hc1 := (hconv w.snd).2 (mem_univ (y t).fst) (mem_univ (yTilde t).fst)
      (by norm_num) (by norm_num) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    have hc2 := (hconc w.fst).2 (mem_univ (y t).snd) (mem_univ (yTilde t).snd)
      (by norm_num) (by norm_num) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    have hg1 := sg (y t); have hg2 := sg (yTilde t)
    simp only [WithLp.smul_fst, WithLp.add_fst, WithLp.smul_snd, WithLp.add_snd, smul_add,
      smul_eq_mul] at *; linarith
  have hsum : ∑ t ∈ Finset.range (k + 1), ((k + 1 : ℕ) : ℝ)⁻¹ *
      (f ((1 / 2 : ℝ) • (y t + yTilde t)).fst w.snd -
        f w.fst ((1 / 2 : ℝ) • (y t + yTilde t)).snd) ≤ (2 * ((k : ℝ) + 1))⁻¹ *
      ∑ t ∈ Finset.range (k + 1), (⟪y t - w, Optimization.saddleGradOp gx gy (y t)⟫_ℝ +
        ⟪yTilde t - w, Optimization.saddleGradOp gx gy (yTilde t)⟫_ℝ) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun t _ ↦ (mul_le_mul_of_nonneg_left
      (hmid t) (by positivity : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ)⁻¹)).trans_eq ?_
    push_cast; rw [← mul_assoc, one_div, ← mul_inv, mul_comm ((k : ℝ) + 1) 2]
  simp only [mul_sub, Finset.sum_sub_distrib] at hsum; linarith

private lemma intervalIntegral_poly4_zero_one (a₀ a₁ a₂ a₃ a₄ : ℝ) :
    ∫ s in (0 : ℝ)..1, (a₀ + a₁ * s + a₂ * s ^ 2 + a₃ * s ^ 3 + a₄ * s ^ 4) =
      a₀ + a₁ / 2 + a₂ / 3 + a₃ / 4 + a₄ / 5 := by
  let G : ℝ → ℝ := fun s ↦
    a₀ * s + a₁ / 2 * s ^ 2 + a₂ / 3 * s ^ 3 + a₃ / 4 * s ^ 4 + a₄ / 5 * s ^ 5
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt G (a₀ + a₁ * s + a₂ * s ^ 2 + a₃ * s ^ 3 + a₄ * s ^ 4) s := fun s _ ↦ by
    convert ((((hasDerivAt_id s).const_mul a₀).add ((hasDerivAt_pow 2 s).const_mul (a₁ / 2))).add
      ((hasDerivAt_pow 3 s).const_mul (a₂ / 3))).add (((hasDerivAt_pow 4 s).const_mul
      (a₃ / 4)).add ((hasDerivAt_pow 5 s).const_mul (a₄ / 5))) using 1
    · ext y; simp only [Pi.add_apply, id_eq, G]; ring
    · ring
  have hcont : Continuous fun s : ℝ ↦
      a₀ + a₁ * s + a₂ * s ^ 2 + a₃ * s ^ 3 + a₄ * s ^ 4 :=
    (((continuous_const.add (continuous_const.mul continuous_id)).add
      (continuous_const.mul (continuous_pow 2))).add
      (continuous_const.mul (continuous_pow 3))).add (continuous_const.mul (continuous_pow 4))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
  simp only [G]; ring

/-- Closed-form integration of degree-`≤ 4` polynomials under `Unif([0, 1])`. -/
lemma integral_uniform_poly4 (a₀ a₁ a₂ a₃ a₄ : ℝ) :
    ∫ s, (a₀ + a₁ * s + a₂ * s ^ 2 + a₃ * s ^ 3 + a₄ * s ^ 4)
        ∂TauCeti.Probability.uniformMeasure 0 1 =
      a₀ + a₁ / 2 + a₂ / 3 + a₃ / 4 + a₄ / 5 := by
  rw [TauCeti.Probability.integral_uniformMeasure zero_le_one]
  simp [intervalIntegral_poly4_zero_one]

/-- Telescoping expected-norm descent into an `O(1/k) + err / (2 η)` ergodic rate. -/
lemma telescope_expectation_rate {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [NormedAddCommGroup E]
    {θ : ℕ → Ω → E} {θ₀ w : E} (hθ0 : ∀ ω, θ 0 ω = θ₀)
    {g : ℕ → ℝ} {η err : ℝ} (hη : 0 < η) (k : ℕ)
    (hstep : ∀ t,
      2 * η * g t ≤ ∫ ω, ‖θ t ω - w‖ ^ 2 ∂P - ∫ ω, ‖θ (t + 1) ω - w‖ ^ 2 ∂P + err) :
    ((k + 1 : ℕ) : ℝ)⁻¹ * ∑ t ∈ Finset.range (k + 1), g t ≤
      ‖θ₀ - w‖ ^ 2 / (2 * η * ((k : ℝ) + 1)) + err / (2 * η) := by
  have hsum : 2 * η * ∑ t ∈ Finset.range (k + 1), g t ≤ ‖θ₀ - w‖ ^ 2 + ((k + 1 : ℕ) : ℝ) * err := by
    have h1 := Finset.sum_le_sum fun t (_ : t ∈ Finset.range (k + 1)) ↦ hstep t
    have htel := Finset.sum_range_sub' (fun t ↦ ∫ ω, ‖θ t ω - w‖ ^ 2 ∂P) (k + 1)
    have h0 : ∫ ω, ‖θ 0 ω - w‖ ^ 2 ∂P = ‖θ₀ - w‖ ^ 2 := by simp [hθ0, integral_const]
    have hnn : 0 ≤ ∫ ω, ‖θ (k + 1) ω - w‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    rw [Finset.mul_sum]; simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul] at h1; linarith
  have hdiv : ∑ t ∈ Finset.range (k + 1), g t ≤ (‖θ₀ - w‖ ^ 2 + ((k : ℝ) + 1) * err) / (2 * η) :=
    (le_div_iff₀ (mul_pos two_pos hη)).mpr (by push_cast at hsum; linarith)
  refine (mul_le_mul_of_nonneg_left hdiv (by positivity : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ)⁻¹)).trans_eq
    (by push_cast; field_simp)

end SharedStochSaddleHelpers

section SfoProbInfrastructure

private def sfoFn {E α : Type*} (θ₀ : E) (step : α → E → E) : ∀ t : ℕ, (Fin t → α) → E
  | 0, _ => θ₀
  | t + 1, c => step (c ⟨t, Nat.lt_succ_self t⟩)
      (sfoFn θ₀ step t fun i ↦ c ⟨i.1, Nat.lt_succ_of_lt i.2⟩)

private lemma measurable_sfoFn {E α : Type*} [MeasurableSpace E] [MeasurableSpace α]
    (θ₀ : E) {step : α → E → E} (hstep : Measurable (Function.uncurry step)) (t : ℕ) :
    Measurable (sfoFn θ₀ step t) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    have h1 : Measurable (fun c : Fin (t + 1) → α ↦ c ⟨t, Nat.lt_succ_self t⟩) :=
      measurable_pi_apply _
    have h2 : Measurable (fun c : Fin (t + 1) → α ↦
        sfoFn θ₀ step t fun i ↦ c ⟨i.1, Nat.lt_succ_of_lt i.2⟩) :=
      ih.comp (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _)
    exact hstep.comp (h1.prodMk h2)

/-- Measurable representation and Markov product-measure law `(P.map (θr t)).prod ν` for i.i.d.
stochastic updates. -/
lemma sfo_indep_step {Ω α E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure α}
    {round : ℕ → Ω → α} (hindep : iIndepFun round P) (hlaw : ∀ i, HasLaw (round i) ν P)
    (θ₀ : E) {step : α → E → E} (hstep : Measurable (Function.uncurry step))
    (θ : ℕ → Ω → E) (hθ0 : ∀ ω, θ 0 ω = θ₀) (hθs : ∀ t ω, θ (t + 1) ω = step (round t ω) (θ t ω)) :
    ∃ (r : ℕ → Ω → α) (θr : ℕ → Ω → E),
      (∀ i, Measurable (r i)) ∧ (∀ i, round i =ᵐ[P] r i) ∧ (∀ i, HasLaw (r i) ν P) ∧
      (∀ t, Measurable (θr t)) ∧ (∀ t, θ t =ᵐ[P] θr t) ∧
      (∀ ω, θr 0 ω = θ₀) ∧ (∀ t ω, θr (t + 1) ω = step (r t ω) (θr t ω)) ∧
      (∀ t, P.map (fun ω ↦ (θr t ω, r t ω)) = (P.map (θr t)).prod ν) := by
  let r : ℕ → Ω → α := fun i ↦ (hlaw i).aemeasurable.mk (round i)
  have hr_meas : ∀ i, Measurable (r i) := fun i ↦ (hlaw i).aemeasurable.measurable_mk
  have hr_ae : ∀ i, round i =ᵐ[P] r i := fun i ↦ (hlaw i).aemeasurable.ae_eq_mk
  have hr_law : ∀ i, HasLaw (r i) ν P := fun i ↦ (hlaw i).congr (hr_ae i).symm
  let θr : ℕ → Ω → E := fun t ω ↦ sfoFn θ₀ step t (fun i : Fin t ↦ r i.1 ω)
  have hθr_meas : ∀ t, Measurable (θr t) := fun t ↦
    (measurable_sfoFn θ₀ hstep t).comp (measurable_pi_iff.mpr fun i ↦ hr_meas i.1)
  have hθ_ae : ∀ t, θ t =ᵐ[P] θr t := fun t ↦ by
    induction t with
    | zero => exact ae_of_all P hθ0
    | succ t ih => filter_upwards [hr_ae t, ih] with ω h1 h2; rw [hθs t ω, h1, h2]; rfl
  refine ⟨r, θr, hr_meas, hr_ae, hr_law, hθr_meas, hθ_ae, fun _ ↦ rfl, fun _ _ ↦ rfl, fun t ↦ ?_⟩
  have hfin := ((iIndepFun_congr hr_ae).mp hindep).indepFun_finset (Finset.range t) {t}
    (by simp) hr_meas
  let φ : (↥(Finset.range t) → α) → E :=
    fun f ↦ sfoFn θ₀ step t (fun i ↦ f ⟨i.1, Finset.mem_range.mpr i.2⟩)
  have hφ : Measurable φ :=
    (measurable_sfoFn θ₀ hstep t).comp (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)
  let ψ : (↥({t} : Finset ℕ) → α) → α := fun f ↦ f ⟨t, Finset.mem_singleton_self t⟩
  have hψ : Measurable ψ := measurable_pi_apply _
  have hind : θr t ⟂ᵢ[P] r t := hfin.comp hφ hψ
  rw [hind.map_prod_eq_prod_map_map (hθr_meas t).aemeasurable (hr_meas t).aemeasurable,
    (hr_law t).map_eq]

private lemma integrable_smul_const_l2 {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : α → E}
    (hf2 : Integrable (fun a ↦ ‖f a‖ ^ 2) μ) (c : ℝ) :
    Integrable (fun a ↦ ‖c • f a‖ ^ 2) μ := by
  simpa only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] using hf2.const_mul (c ^ 2)

/-- Squared-norm integrability of a sum of two `L²`-integrable functions. -/
lemma integrable_add_l2 {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {f g : α → E} (hf : Measurable f) (hg : Measurable g)
    (hf2 : Integrable (fun a ↦ ‖f a‖ ^ 2) μ) (hg2 : Integrable (fun a ↦ ‖g a‖ ^ 2) μ) :
    Integrable (fun a ↦ ‖f a + g a‖ ^ 2) μ := by
  refine ((hf2.const_mul 2).add (hg2.const_mul 2)).mono'
    ((hf.add hg).norm.pow_const 2).stronglyMeasurable.aestronglyMeasurable (ae_of_all μ fun a ↦ ?_)
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (f a) (g a)) 2
  rw [Real.norm_of_nonneg (sq_nonneg _)]; dsimp only [Pi.add_apply]
  nlinarith [sq_nonneg (‖f a‖ - ‖g a‖), h1]

private lemma integrable_sub_l2 {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {f g : α → E} (hf : Measurable f) (hg : Measurable g)
    (hf2 : Integrable (fun a ↦ ‖f a‖ ^ 2) μ) (hg2 : Integrable (fun a ↦ ‖g a‖ ^ 2) μ) :
    Integrable (fun a ↦ ‖f a - g a‖ ^ 2) μ := by
  have hg2' : Integrable (fun a ↦ ‖(-g) a‖ ^ 2) μ := by
    simpa only [Pi.neg_apply, norm_neg] using hg2
  simpa only [sub_eq_add_neg, Pi.neg_apply] using integrable_add_l2 hf hg.neg hf2 hg2'

/-- Squared-norm integrability of `f - w` on a probability space when `‖f‖²` is integrable. -/
lemma integrable_sub_const_l2 {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {f : α → E} (hf : Measurable f)
    (hf2 : Integrable (fun a ↦ ‖f a‖ ^ 2) μ) (w : E) :
    Integrable (fun a ↦ ‖f a - w‖ ^ 2) μ :=
  integrable_sub_l2 hf measurable_const hf2 (integrable_const _)

/-- Squared-norm integrability of `F ∘ f` on a probability space for Lipschitz `F`. -/
lemma integrable_lipschitz_l2 {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] {F : E → E} {L : ℝ} (hF : IsLipschitzOp L F) {f : α → E}
    (hf : Measurable f) (hf2 : Integrable (fun a ↦ ‖f a‖ ^ 2) μ) :
    Integrable (fun a ↦ ‖F (f a)‖ ^ 2) μ := by
  refine ((hf2.const_mul (2 * L ^ 2)).add (integrable_const (2 * ‖F 0‖ ^ 2))).mono'
    ((hF.continuous.measurable.comp hf).norm.pow_const 2).stronglyMeasurable.aestronglyMeasurable
    (ae_of_all μ fun a ↦ ?_)
  have h1 : ‖F (f a)‖ ≤ L * ‖f a‖ + ‖F 0‖ := by
    have ha := norm_add_le (F (f a) - F 0) (F 0)
    rw [sub_add_cancel] at ha; have hb := hF.norm_sub_le (f a) 0; rw [sub_zero] at hb; linarith
  rw [Real.norm_of_nonneg (sq_nonneg _)]; dsimp only [Pi.add_apply]
  nlinarith [sq_nonneg (L * ‖f a‖ - ‖F 0‖), pow_le_pow_left₀ (norm_nonneg _) h1 2]

/-- Integrability of the inner product `⟪f, g⟫` of two `L²`-integrable maps. -/
lemma integrable_inner_l2 {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {f g : α → E} (hf : Measurable f) (hg : Measurable g)
    (hf2 : Integrable (fun a ↦ ‖f a‖ ^ 2) μ) (hg2 : Integrable (fun a ↦ ‖g a‖ ^ 2) μ) :
    Integrable (fun a ↦ ⟪f a, g a⟫_ℝ) μ := by
  refine (hf2.add hg2).mono'
    (continuous_inner.measurable.comp (hf.prodMk hg)).stronglyMeasurable.aestronglyMeasurable
    (ae_of_all μ fun a ↦ ?_)
  rw [Real.norm_eq_abs]; dsimp only [Pi.add_apply]
  nlinarith [sq_nonneg (‖f a‖ - ‖g a‖), abs_real_inner_le_norm (f a) (g a)]

/-- Lift of an integrable map to the first factor of a product with a probability measure. -/
lemma integrable_fst_prod {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure ν] [NormedAddCommGroup γ]
    {g : α → γ} (hg : Integrable g μ) :
    Integrable (fun p : α × β ↦ g p.1) (μ.prod ν) :=
  measurePreserving_fst.integrable_comp_of_integrable hg

/-- Integral of a first-factor function over a product with a probability measure. -/
private lemma integral_fst_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {g : α → ℝ} (hg : Integrable g μ) :
    ∫ p : α × β, g p.1 ∂(μ.prod ν) = ∫ a, g a ∂μ := by
  rw [integral_prod _ (integrable_fst_prod hg)]; simp [integral_const]

/-- Pushforward transfer of integrability along a measurable map. -/
lemma integrable_comp_iff_map {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} {X : Ω → α} (hX : Measurable X) {g : α → ℝ} (hg_m : Measurable g) :
    Integrable g (P.map X) ↔ Integrable (fun ω ↦ g (X ω)) P :=
  integrable_map_measure hg_m.stronglyMeasurable.aestronglyMeasurable hX.aemeasurable

/-- Pushforward transfer of a Bochner integral along a measurable map. -/
lemma integral_comp_eq_map {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} {X : Ω → α} (hX : Measurable X) {g : α → ℝ} (hg_m : Measurable g) :
    ∫ ω, g (X ω) ∂P = ∫ a, g a ∂(P.map X) :=
  (integral_map hX.aemeasurable hg_m.stronglyMeasurable.aestronglyMeasurable).symm

/-- Integrability transfer when `(θ ω, r ω)` has product distribution `μ.prod ν`. -/
lemma sfo_integrable_of_map_prod {Ω E α : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [MeasurableSpace α] {P : Measure Ω} {θ : Ω → E} {r : Ω → α} {μ : Measure E} {ν : Measure α}
    (hθ : Measurable θ) (hr : Measurable r) (hmap : P.map (fun ω ↦ (θ ω, r ω)) = μ.prod ν)
    {g : E × α → ℝ} (hg_m : Measurable g) (hg_int : Integrable g (μ.prod ν)) :
    Integrable (fun ω ↦ g (θ ω, r ω)) P :=
  (integrable_comp_iff_map (hθ.prodMk hr) hg_m).mp (hmap ▸ hg_int)

/-- Integral transfer when `(θ ω, r ω)` has product distribution `μ.prod ν`. -/
lemma sfo_integral_of_map_prod {Ω E α : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [MeasurableSpace α] {P : Measure Ω} {θ : Ω → E} {r : Ω → α} {μ : Measure E} {ν : Measure α}
    (hθ : Measurable θ) (hr : Measurable r) (hmap : P.map (fun ω ↦ (θ ω, r ω)) = μ.prod ν)
    {g : E × α → ℝ} (hg_m : Measurable g) :
    ∫ ω, g (θ ω, r ω) ∂P = ∫ p, g p ∂(μ.prod ν) := by
  rw [integral_comp_eq_map (hθ.prodMk hr) hg_m, hmap]

private lemma integral_prod_assoc_snd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {g : α × β → ℝ} (hg : Integrable g (μ.prod ν)) :
    ∫ p : α × β × β, g (p.1, p.2.2) ∂(μ.prod (ν.prod ν)) = ∫ q : α × β, g q ∂(μ.prod ν) := by
  let e : α × β × β ≃ᵐ α × β × β :=
    (MeasurableEquiv.refl α).prodCongr MeasurableEquiv.prodComm
  have hmp : MeasurePreserving e (μ.prod (ν.prod ν)) (μ.prod (ν.prod ν)) :=
    (MeasurePreserving.id μ).prod (Measure.measurePreserving_swap (μ := ν) (ν := ν))
  have hsw : ∫ p : α × β × β, g (p.1, p.2.2) ∂(μ.prod (ν.prod ν)) =
      ∫ p : α × β × β, g (p.1, p.2.1) ∂(μ.prod (ν.prod ν)) :=
    hmp.integral_comp' (fun p : α × β × β ↦ g (p.1, p.2.1))
  have hcomp : ∫ p : α × β × β, g (p.1, p.2.1) ∂(μ.prod (ν.prod ν)) =
      ∫ q : (α × β) × β, g q.1 ∂((μ.prod ν).prod ν) :=
    (measurePreserving_prodAssoc μ ν ν).symm.integral_comp' (fun q : (α × β) × β ↦ g q.1)
  exact hsw.trans (hcomp.trans (integral_fst_prod hg))

private lemma sfo_fiber_integrable {E Ξ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [MeasurableSpace Ξ] {D : Measure Ξ} [IsProbabilityMeasure D]
    {Fhat : E → Ξ → E} {F : E → E} {σ : ℝ}
    (hSFO : IsStochasticFirstOrderOracle Fhat F D σ) (θ : E) :
    Integrable (fun ξ ↦ Fhat θ ξ) D ∧ Integrable (fun ξ ↦ ‖Fhat θ ξ‖ ^ 2) D ∧
      ∫ ξ, ‖Fhat θ ξ‖ ^ 2 ∂D = ‖F θ‖ ^ 2 + ∫ ξ, ‖Fhat θ ξ - F θ‖ ^ 2 ∂D := by
  have hdev := hSFO.2.2.1 θ
  have hsm : StronglyMeasurable (fun ξ ↦ Fhat θ ξ) :=
    hSFO.2.1.comp_measurable (measurable_const.prodMk measurable_id)
  have htri : ∀ ξ, ‖Fhat θ ξ‖ ≤ ‖Fhat θ ξ - F θ‖ + ‖F θ‖ := fun ξ ↦ by
    simpa [sub_add_cancel] using norm_add_le (Fhat θ ξ - F θ) (F θ)
  have h1 : Integrable (fun ξ ↦ Fhat θ ξ) D :=
    ((integrable_const (1 + ‖F θ‖)).add hdev).mono' hsm.aestronglyMeasurable
      (ae_of_all D fun ξ ↦ by
        dsimp only [Pi.add_apply]; nlinarith [htri ξ, sq_nonneg (‖Fhat θ ξ - F θ‖ - 1 / 2)])
  have h2 : Integrable (fun ξ ↦ ‖Fhat θ ξ‖ ^ 2) D :=
    ((hdev.const_mul 2).add (integrable_const (2 * ‖F θ‖ ^ 2))).mono'
      (hsm.norm.measurable.pow_const 2).stronglyMeasurable.aestronglyMeasurable
      (ae_of_all D fun ξ ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; dsimp only [Pi.add_apply]
        nlinarith [sq_nonneg (‖Fhat θ ξ - F θ‖ - ‖F θ‖),
          pow_le_pow_left₀ (norm_nonneg _) (htri ξ) 2])
  have hsub_int : Integrable (fun ξ ↦ Fhat θ ξ - F θ) D := h1.sub (integrable_const (F θ))
  have hcross_int : Integrable (fun ξ ↦ 2 * ⟪F θ, Fhat θ ξ - F θ⟫_ℝ) D := by
    simpa [innerSL_apply_apply] using ((innerSL ℝ (F θ)).integrable_comp hsub_int).const_mul 2
  have hcross_zero : ∫ ξ, 2 * ⟪F θ, Fhat θ ξ - F θ⟫_ℝ ∂D = 0 := by
    have hcomm := (innerSL ℝ (F θ)).integral_comp_comm hsub_int
    simp only [innerSL_apply_apply] at hcomm
    rw [integral_const_mul, hcomm, integral_sub h1 (integrable_const _), hSFO.2.2.2.1 θ]; simp
  refine ⟨h1, h2, ?_⟩
  have hsq_id : ∀ ξ, ‖Fhat θ ξ‖ ^ 2 =
      ‖F θ‖ ^ 2 + 2 * ⟪F θ, Fhat θ ξ - F θ⟫_ℝ + ‖Fhat θ ξ - F θ‖ ^ 2 := fun ξ ↦ by
    have hn := norm_add_sq_real (F θ) (Fhat θ ξ - F θ)
    rwa [show F θ + (Fhat θ ξ - F θ) = Fhat θ ξ by abel] at hn
  have hadd : Integrable (fun ξ ↦ ‖F θ‖ ^ 2 + 2 * ⟪F θ, Fhat θ ξ - F θ⟫_ℝ) D :=
    (integrable_const _).add hcross_int
  simp_rw [hsq_id]
  rw [integral_add hadd hdev, integral_add (integrable_const _) hcross_int, integral_const]
  simp [hcross_zero]

/-- Product-measure second-moment and variance decomposition for an SFO over `μ.prod D`. -/
lemma sfo_prod_stats {α E Ξ : Type*}
    [MeasurableSpace α] [MeasurableSpace Ξ] {μ : Measure α} [IsProbabilityMeasure μ]
    {D : Measure Ξ} [IsProbabilityMeasure D]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {Fhat : E → Ξ → E} {F : E → E} {L σ : ℝ}
    (hF : IsLipschitzOp L F) (hSFO : IsStochasticFirstOrderOracle Fhat F D σ)
    {Y : α → E} (hYm : Measurable Y) (hY2 : Integrable (fun a ↦ ‖Y a‖ ^ 2) μ) :
    Integrable (fun a ↦ ‖F (Y a)‖ ^ 2) μ ∧
      Integrable (fun p : α × Ξ ↦ ‖Fhat (Y p.1) p.2 - F (Y p.1)‖ ^ 2) (μ.prod D) ∧
      ∫ p : α × Ξ, ‖Fhat (Y p.1) p.2 - F (Y p.1)‖ ^ 2 ∂(μ.prod D) ≤ σ ^ 2 ∧
      Integrable (fun p : α × Ξ ↦ ‖Fhat (Y p.1) p.2‖ ^ 2) (μ.prod D) ∧
      ∫ p : α × Ξ, ‖Fhat (Y p.1) p.2‖ ^ 2 ∂(μ.prod D) =
        (∫ a, ‖F (Y a)‖ ^ 2 ∂μ) +
          ∫ p : α × Ξ, ‖Fhat (Y p.1) p.2 - F (Y p.1)‖ ^ 2 ∂(μ.prod D) := by
  have hFYm := hF.continuous.measurable.comp hYm
  have hFY2 := integrable_lipschitz_l2 hF hYm hY2
  have hFhat_m : Measurable (fun p : α × Ξ ↦ Fhat (Y p.1) p.2) :=
    hSFO.2.1.measurable.comp ((hYm.comp measurable_fst).prodMk measurable_snd)
  have hdiff_asm : AEStronglyMeasurable
      (fun p : α × Ξ ↦ ‖Fhat (Y p.1) p.2 - F (Y p.1)‖ ^ 2) (μ.prod D) :=
    ((hFhat_m.sub (hFYm.comp measurable_fst)).norm.pow_const
      2).stronglyMeasurable.aestronglyMeasurable
  have hdiff_prod : Integrable (fun p : α × Ξ ↦ ‖Fhat (Y p.1) p.2 - F (Y p.1)‖ ^ 2) (μ.prod D) := by
    refine (integrable_prod_iff hdiff_asm).mpr ⟨ae_of_all μ fun a ↦ hSFO.2.2.1 (Y a), ?_⟩
    refine (integrable_const (σ ^ 2)).mono' hdiff_asm.norm.integral_prod_right'
      (ae_of_all μ fun a ↦ ?_)
    have hnn : 0 ≤ ∫ ξ, ‖Fhat (Y a) ξ - F (Y a)‖ ^ 2 ∂D := integral_nonneg fun _ ↦ sq_nonneg _
    simpa [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg hnn] using hSFO.2.2.2.2 (Y a)
  have hinner_int : Integrable (fun a ↦ ∫ ξ, ‖Fhat (Y a) ξ - F (Y a)‖ ^ 2 ∂D) μ := by
    simpa [Real.norm_of_nonneg (sq_nonneg _)] using
      ((integrable_prod_iff hdiff_asm).mp hdiff_prod).2
  have hdiff_le : ∫ p : α × Ξ, ‖Fhat (Y p.1) p.2 - F (Y p.1)‖ ^ 2 ∂(μ.prod D) ≤ σ ^ 2 := by
    rw [integral_prod _ hdiff_prod]
    simpa [integral_const] using
      integral_mono hinner_int (integrable_const (σ ^ 2)) fun a ↦ hSFO.2.2.2.2 (Y a)
  have hFhat2_prod : Integrable (fun p : α × Ξ ↦ ‖Fhat (Y p.1) p.2‖ ^ 2) (μ.prod D) :=
    (integrable_add_l2 (hFhat_m.sub (hFYm.comp measurable_fst)) (hFYm.comp measurable_fst)
      hdiff_prod (integrable_fst_prod hFY2)).congr
      (ae_of_all _ fun p ↦ by dsimp only [Pi.sub_apply, Function.comp_apply]; rw [sub_add_cancel])
  have hid : ∫ p : α × Ξ, ‖Fhat (Y p.1) p.2‖ ^ 2 ∂(μ.prod D) =
      (∫ a, ‖F (Y a)‖ ^ 2 ∂μ) + ∫ p : α × Ξ, ‖Fhat (Y p.1) p.2 - F (Y p.1)‖ ^ 2 ∂(μ.prod D) := by
    rw [integral_prod _ hFhat2_prod, integral_prod _ hdiff_prod]
    simp_rw [(sfo_fiber_integrable hSFO (Y _)).2.2]; exact integral_add hFY2 hinner_int
  exact ⟨hFY2, hdiff_prod, hdiff_le, hFhat2_prod, hid⟩

/-- Zero mean of the inner product between `G a` and oracle noise `Fhat (Y a) ξ - F (Y a)`. -/
lemma sfo_prod_inner_sub_zero {α E Ξ : Type*}
    [MeasurableSpace α] [MeasurableSpace Ξ] {μ : Measure α} [IsProbabilityMeasure μ]
    {D : Measure Ξ} [IsProbabilityMeasure D]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {Fhat : E → Ξ → E} {F : E → E} {L σ : ℝ}
    (hF : IsLipschitzOp L F) (hSFO : IsStochasticFirstOrderOracle Fhat F D σ)
    {Y G : α → E} (hYm : Measurable Y) (hGm : Measurable G)
    (hY2 : Integrable (fun a ↦ ‖Y a‖ ^ 2) μ) (hG2 : Integrable (fun a ↦ ‖G a‖ ^ 2) μ) :
    Integrable (fun p : α × Ξ ↦ ⟪G p.1, Fhat (Y p.1) p.2 - F (Y p.1)⟫_ℝ) (μ.prod D) ∧
      ∫ p : α × Ξ, ⟪G p.1, Fhat (Y p.1) p.2 - F (Y p.1)⟫_ℝ ∂(μ.prod D) = 0 := by
  have h1_i : Integrable (fun p : α × Ξ ↦ ⟪G p.1, Fhat (Y p.1) p.2⟫_ℝ) (μ.prod D) :=
    integrable_inner_l2 (hGm.comp measurable_fst)
      (hSFO.2.1.measurable.comp ((hYm.comp measurable_fst).prodMk measurable_snd))
      (integrable_fst_prod hG2) (sfo_prod_stats hF hSFO hYm hY2).2.2.2.1
  have h1_eq : ∫ p : α × Ξ, ⟪G p.1, Fhat (Y p.1) p.2⟫_ℝ ∂(μ.prod D) = ∫ a, ⟪G a, F (Y a)⟫_ℝ ∂μ := by
    rw [integral_prod _ h1_i]; refine integral_congr_ae (ae_of_all μ fun a ↦ ?_)
    simpa [innerSL_apply_apply, hSFO.2.2.2.1 (Y a)] using
      (innerSL ℝ (G a)).integral_comp_comm (sfo_fiber_integrable hSFO (Y a)).1
  have h2a : Integrable (fun a ↦ ⟪G a, F (Y a)⟫_ℝ) μ :=
    integrable_inner_l2 hGm (hF.continuous.measurable.comp hYm) hG2
      (integrable_lipschitz_l2 hF hYm hY2)
  have h2 : Integrable (fun p : α × Ξ ↦ ⟪G p.1, F (Y p.1)⟫_ℝ) (μ.prod D) := integrable_fst_prod h2a
  have hsub : (fun p : α × Ξ ↦ ⟪G p.1, Fhat (Y p.1) p.2 - F (Y p.1)⟫_ℝ) = fun p ↦
      ⟪G p.1, Fhat (Y p.1) p.2⟫_ℝ - ⟪G p.1, F (Y p.1)⟫_ℝ := by ext p; simp [inner_sub_right]
  rw [hsub]; refine ⟨h1_i.sub h2, ?_⟩
  rw [integral_sub h1_i h2, h1_eq, integral_fst_prod h2a, sub_self]

private lemma integrable_continuous_uniform {φ : ℝ → ℝ} (hφ : Continuous φ) :
    Integrable φ (TauCeti.Probability.uniformMeasure 0 1) :=
  TauCeti.Probability.integrable_uniformMeasure
    (hφ.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)

private def ePerm (E Ξ : Type*) [MeasurableSpace E] [MeasurableSpace Ξ] :
    (E × ℝ × Ξ) ≃ᵐ (ℝ × E × Ξ) :=
  MeasurableEquiv.prodAssoc.symm.trans
    ((MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl Ξ)).trans MeasurableEquiv.prodAssoc)

private lemma ePerm_mp {E Ξ : Type*} [MeasurableSpace E] [MeasurableSpace Ξ]
    (μ : Measure E) (U : Measure ℝ) (D : Measure Ξ) [SFinite μ] [SFinite U] [SFinite D] :
    MeasurePreserving (ePerm E Ξ) (μ.prod (U.prod D)) (U.prod (μ.prod D)) :=
  (measurePreserving_prodAssoc U μ D).comp
    ((Measure.measurePreserving_swap.prod (MeasurePreserving.id D)).comp
      (measurePreserving_prodAssoc μ U D).symm)

/-- Measurable equivalence `(E × ℝ × Ξ) × Γ ≃ᵐ E × ℝ × Ξ × Γ`. -/
def eSfoProd (E Ξ Γ : Type*) [MeasurableSpace E] [MeasurableSpace Ξ]
    [MeasurableSpace Γ] : ((E × ℝ × Ξ) × Γ) ≃ᵐ (E × ℝ × Ξ × Γ) :=
  MeasurableEquiv.prodAssoc.trans ((MeasurableEquiv.refl E).prodCongr MeasurableEquiv.prodAssoc)

/-- Explicit coordinate formula for `(eSfoProd E Ξ Γ).symm`. -/
lemma eSfoProd_symm_apply {E Ξ Γ : Type*} [MeasurableSpace E] [MeasurableSpace Ξ]
    [MeasurableSpace Γ] (p : E × ℝ × Ξ × Γ) :
    (eSfoProd E Ξ Γ).symm p = ((p.1, p.2.1, p.2.2.1), p.2.2.2) := by
  rfl

/-- Product measure preservation for `eSfoProd`. -/
lemma eSfoProd_mp {E Ξ Γ : Type*} [MeasurableSpace E] [MeasurableSpace Ξ]
    [MeasurableSpace Γ] (μ : Measure E) (U : Measure ℝ) (D : Measure Ξ) (ν : Measure Γ)
    [SFinite μ] [SFinite U] [SFinite D] [SFinite ν] :
    MeasurePreserving (eSfoProd E Ξ Γ) ((μ.prod (U.prod D)).prod ν)
      (μ.prod (U.prod (D.prod ν))) :=
  ((MeasurePreserving.id μ).prod (measurePreserving_prodAssoc U D ν)).comp
    (measurePreserving_prodAssoc μ (U.prod D) ν)

/-- Almost-everywhere `[0, 1]` membership of the `Unif([0, 1])` coordinate in
`μ.prod (U.prod D)`. -/
lemma ae_prod_uniform_mem_Icc {E Ξ : Type*} [MeasurableSpace E] [MeasurableSpace Ξ]
    (μ : Measure E) (D : Measure Ξ) [IsProbabilityMeasure μ] [IsProbabilityMeasure D] :
    ∀ᵐ q : E × ℝ × Ξ ∂(μ.prod ((TauCeti.Probability.uniformMeasure 0 1).prod D)),
      q.2.1 ∈ Set.Icc (0 : ℝ) 1 := by
  have h1 : ∀ᵐ r : ℝ × E × Ξ ∂((TauCeti.Probability.uniformMeasure 0 1).prod (μ.prod D)),
      r.1 ∈ Set.Icc (0 : ℝ) 1 :=
    measurePreserving_fst.quasiMeasurePreserving.ae
      (TauCeti.Probability.ae_mem_Ioc_uniformMeasure.mono fun _ hu ↦ Set.Ioc_subset_Icc_self hu)
  exact ((ePerm_mp μ (TauCeti.Probability.uniformMeasure 0 1) D).quasiMeasurePreserving.ae
    h1).mono fun _ hq ↦ hq

/-- Factorized integrability and integral of `c(u) * g(θ, ξ)` over `μ.prod (U.prod D)`. -/
lemma sfo_prod_uniform_term {E Ξ : Type*} [MeasurableSpace E] [MeasurableSpace Ξ]
    {μ : Measure E} {D : Measure Ξ} [IsProbabilityMeasure μ] [IsProbabilityMeasure D]
    {c : ℝ → ℝ} (hc : Continuous c) {g : E × Ξ → ℝ} (hg : Integrable g (μ.prod D)) :
    let U := TauCeti.Probability.uniformMeasure 0 1
    Integrable (fun q : E × ℝ × Ξ ↦ c q.2.1 * g (q.1, q.2.2)) (μ.prod (U.prod D)) ∧
      ∫ q : E × ℝ × Ξ, c q.2.1 * g (q.1, q.2.2) ∂(μ.prod (U.prod D)) =
        (∫ s, c s ∂U) * ∫ p : E × Ξ, g p ∂(μ.prod D) := by
  intro U
  have hint : Integrable (fun r : ℝ × E × Ξ ↦ c r.1 * g r.2) (U.prod (μ.prod D)) :=
    (integrable_continuous_uniform hc).mul_prod hg
  refine ⟨((ePerm_mp μ U D).integrable_comp_emb (ePerm E Ξ).measurableEmbedding).mpr hint, ?_⟩
  exact ((ePerm_mp μ U D).integral_comp' (fun r : ℝ × E × Ξ ↦ c r.1 * g r.2)).trans
    (integral_prod_mul c g)

/-- `L²` integrability of a uniformly bounded SFO exploration midpoint over `μ.prod (U.prod D)`. -/
lemma sfo_mid_l2_integrable {E Ξ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [MeasurableSpace Ξ] {μ : Measure E} [IsProbabilityMeasure μ]
    {D : Measure Ξ} [IsProbabilityMeasure D]
    {Fhat : E → Ξ → E} {F : E → E} {L σ : ℝ}
    (hF : IsLipschitzOp L F) (hSFO : IsStochasticFirstOrderOracle Fhat F D σ)
    (hμ : Integrable (fun θ : E ↦ ‖θ‖ ^ 2) μ) (η : ℝ)
    {c : ℝ → ℝ} (hc_m : Measurable c) (hc_bd : ∀ u ∈ Set.Icc (0 : ℝ) 1, (c u) ^ 2 ≤ 1) :
    let U := TauCeti.Probability.uniformMeasure 0 1
    Integrable (fun p : E × ℝ × Ξ ↦ ‖p.1 - (2 * η * c p.2.1) • Fhat p.1 p.2.2‖ ^ 2)
      (μ.prod (U.prod D)) := by
  intro U
  have hθ_int := integrable_fst_prod (ν := U.prod D) hμ
  have hFh_int : Integrable (fun p : E × ℝ × Ξ ↦ ‖Fhat p.1 p.2.2‖ ^ 2) (μ.prod (U.prod D)) :=
    ((ePerm_mp μ U D).integrable_comp_emb (ePerm E Ξ).measurableEmbedding).mpr
      (measurePreserving_snd.integrable_comp_of_integrable
        (sfo_prod_stats hF hSFO measurable_id hμ).2.2.2.1)
  have hm : Measurable (fun p : E × ℝ × Ξ ↦
      ‖p.1 - (2 * η * c p.2.1) • Fhat p.1 p.2.2‖ ^ 2) :=
    (measurable_fst.sub (((hc_m.comp measurable_snd.fst).const_mul (2 * η)).smul
      (hSFO.2.1.measurable.comp (measurable_fst.prodMk measurable_snd.snd)))).norm.pow_const 2
  refine ((hθ_int.const_mul 2).add (hFh_int.const_mul (8 * η ^ 2))).mono'
    hm.stronglyMeasurable.aestronglyMeasurable ((ae_prod_uniform_mem_Icc μ D).mono fun p hp ↦ ?_)
  have htri : ‖p.1 - (2 * η * c p.2.1) • Fhat p.1 p.2.2‖ ≤
      ‖p.1‖ + |2 * η * c p.2.1| * ‖Fhat p.1 p.2.2‖ := by
    simpa [norm_smul, Real.norm_eq_abs] using norm_sub_le p.1 ((2 * η * c p.2.1) • Fhat p.1 p.2.2)
  have hc2 : (2 * η * c p.2.1) ^ 2 * ‖Fhat p.1 p.2.2‖ ^ 2 ≤ 4 * η ^ 2 * ‖Fhat p.1 p.2.2‖ ^ 2 := by
    rw [show (2 * η * c p.2.1) ^ 2 = 4 * η ^ 2 * (c p.2.1) ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (hc_bd p.2.1 hp) (by positivity)).trans_eq (mul_one _))
      (sq_nonneg _)
  rw [Real.norm_of_nonneg (sq_nonneg _)]; dsimp only [Pi.add_apply]
  nlinarith only [sq_nonneg (‖p.1‖ - |2 * η * c p.2.1| * ‖Fhat p.1 p.2.2‖),
    pow_le_pow_left₀ (norm_nonneg _) htri 2, hc2,
    show (|2 * η * c p.2.1| * ‖Fhat p.1 p.2.2‖) ^ 2 =
      (2 * η * c p.2.1) ^ 2 * ‖Fhat p.1 p.2.2‖ ^ 2 by rw [mul_pow, sq_abs]]

/-- Specialization of `sfo_mid_l2_integrable` to `c(u) = u`. -/
lemma sfo_mid_l2_id {E Ξ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [MeasurableSpace Ξ] {μ : Measure E} [IsProbabilityMeasure μ]
    {D : Measure Ξ} [IsProbabilityMeasure D]
    {Fhat : E → Ξ → E} {F : E → E} {L σ : ℝ}
    (hF : IsLipschitzOp L F) (hSFO : IsStochasticFirstOrderOracle Fhat F D σ)
    (hμ : Integrable (fun θ : E ↦ ‖θ‖ ^ 2) μ) (η : ℝ) :
    let U := TauCeti.Probability.uniformMeasure 0 1
    Integrable (fun p : E × ℝ × Ξ ↦ ‖p.1 - (2 * η * p.2.1) • Fhat p.1 p.2.2‖ ^ 2)
      (μ.prod (U.prod D)) :=
  sfo_mid_l2_integrable hF hSFO hμ η measurable_id (c := fun s : ℝ ↦ s)
    fun _ hs ↦ by nlinarith only [hs.1, hs.2]

/-- Specialization of `sfo_mid_l2_integrable` to `c(u) = 1 - u`. -/
lemma sfo_mid_l2_one_sub {E Ξ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [MeasurableSpace Ξ] {μ : Measure E} [IsProbabilityMeasure μ]
    {D : Measure Ξ} [IsProbabilityMeasure D]
    {Fhat : E → Ξ → E} {F : E → E} {L σ : ℝ}
    (hF : IsLipschitzOp L F) (hSFO : IsStochasticFirstOrderOracle Fhat F D σ)
    (hμ : Integrable (fun θ : E ↦ ‖θ‖ ^ 2) μ) (η : ℝ) :
    let U := TauCeti.Probability.uniformMeasure 0 1
    Integrable (fun p : E × ℝ × Ξ ↦ ‖p.1 - (2 * η * (1 - p.2.1)) • Fhat p.1 p.2.2‖ ^ 2)
      (μ.prod (U.prod D)) :=
  sfo_mid_l2_integrable hF hSFO hμ η (measurable_const.sub measurable_id)
    (c := fun s : ℝ ↦ 1 - s) fun _ hs ↦ by nlinarith only [hs.1, hs.2]

private lemma sfo_orthogonal_sq_add {α E Ξ : Type*}
    [MeasurableSpace α] [MeasurableSpace Ξ] {μ : Measure α} [IsProbabilityMeasure μ]
    {D : Measure Ξ} [IsProbabilityMeasure D]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {Fhat : E → Ξ → E} {F : E → E} {L σ : ℝ}
    (hF : IsLipschitzOp L F) (hSFO : IsStochasticFirstOrderOracle Fhat F D σ)
    {G Y : α → E} (hGm : Measurable G) (hYm : Measurable Y)
    (hG2 : Integrable (fun a ↦ ‖G a‖ ^ 2) μ) (hY2 : Integrable (fun a ↦ ‖Y a‖ ^ 2) μ) (c : ℝ) :
    Integrable (fun p : α × Ξ ↦ ‖G p.1 + c • (Fhat (Y p.1) p.2 - F (Y p.1))‖ ^ 2) (μ.prod D) ∧
      ∫ p : α × Ξ, ‖G p.1 + c • (Fhat (Y p.1) p.2 - F (Y p.1))‖ ^ 2 ∂(μ.prod D) =
        ∫ a, ‖G a‖ ^ 2 ∂μ +
          c ^ 2 * ∫ p : α × Ξ, ‖Fhat (Y p.1) p.2 - F (Y p.1)‖ ^ 2 ∂(μ.prod D) := by
  have hMm : Measurable (fun p : α × Ξ ↦ Fhat (Y p.1) p.2 - F (Y p.1)) :=
    (hSFO.2.1.measurable.comp ((hYm.comp measurable_fst).prodMk measurable_snd)).sub
      (hF.continuous.measurable.comp (hYm.comp measurable_fst))
  have hM2 := (sfo_prod_stats hF hSFO hYm hY2).2.1
  have hG_p : Integrable (fun p : α × Ξ ↦ ‖G p.1‖ ^ 2) (μ.prod D) := integrable_fst_prod hG2
  have hGM := sfo_prod_inner_sub_zero hF hSFO hYm hGm hY2 hG2
  have hGMc : Integrable (fun p : α × Ξ ↦ 2 * c * ⟪G p.1, Fhat (Y p.1) p.2 - F (Y p.1)⟫_ℝ)
      (μ.prod D) := hGM.1.const_mul (2 * c)
  have hMc : Integrable (fun p : α × Ξ ↦ c ^ 2 * ‖Fhat (Y p.1) p.2 - F (Y p.1)‖ ^ 2)
      (μ.prod D) := hM2.const_mul (c ^ 2)
  have h01 : Integrable (fun p : α × Ξ ↦
      ‖G p.1‖ ^ 2 + 2 * c * ⟪G p.1, Fhat (Y p.1) p.2 - F (Y p.1)⟫_ℝ) (μ.prod D) := hG_p.add hGMc
  have hcong : ∀ p : α × Ξ, ‖G p.1 + c • (Fhat (Y p.1) p.2 - F (Y p.1))‖ ^ 2 =
      ‖G p.1‖ ^ 2 + 2 * c * ⟪G p.1, Fhat (Y p.1) p.2 - F (Y p.1)⟫_ℝ +
        c ^ 2 * ‖Fhat (Y p.1) p.2 - F (Y p.1)‖ ^ 2 := fun p ↦ by
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  refine ⟨integrable_add_l2 (hGm.comp measurable_fst) (hMm.const_smul c) hG_p
    (integrable_smul_const_l2 hM2 c), ?_⟩
  simp_rw [hcong]
  rw [integral_add h01 hMc, integral_add hG_p hGMc, integral_const_mul, integral_const_mul,
    integral_fst_prod hG2, hGM.2]; ring

/-- Conditional one-sample SFO variance peel-off bound (`+ η² σ²`) over `μ.prod D`. -/
lemma sfo_prod_step_le {α E Ξ : Type*}
    [MeasurableSpace α] [MeasurableSpace Ξ] {μ : Measure α} [IsProbabilityMeasure μ]
    {D : Measure Ξ} [IsProbabilityMeasure D]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {Fhat : E → Ξ → E} {F : E → E} {L σ : ℝ}
    (hF : IsLipschitzOp L F) (hSFO : IsStochasticFirstOrderOracle Fhat F D σ)
    {Θ Y : α → E} (hΘm : Measurable Θ) (hYm : Measurable Y)
    (hΘ2 : Integrable (fun a ↦ ‖Θ a‖ ^ 2) μ) (hY2 : Integrable (fun a ↦ ‖Y a‖ ^ 2) μ)
    (η : ℝ) (w : E) :
    Integrable (fun p : α × Ξ ↦ ‖Θ p.1 - η • Fhat (Y p.1) p.2‖ ^ 2) (μ.prod D) ∧
      Integrable (fun p : α × Ξ ↦ ‖Θ p.1 - η • Fhat (Y p.1) p.2 - w‖ ^ 2) (μ.prod D) ∧
      Integrable (fun a ↦ ‖Θ a - w‖ ^ 2 - 2 * η * ⟪F (Y a), Θ a - w⟫_ℝ +
        η ^ 2 * ‖F (Y a)‖ ^ 2) μ ∧
      ∫ p : α × Ξ, ‖Θ p.1 - η • Fhat (Y p.1) p.2 - w‖ ^ 2 ∂(μ.prod D) ≤
        ∫ a, (‖Θ a - w‖ ^ 2 - 2 * η * ⟪F (Y a), Θ a - w⟫_ℝ + η ^ 2 * ‖F (Y a)‖ ^ 2) ∂μ +
          η ^ 2 * σ ^ 2 := by
  have hs := sfo_prod_stats hF hSFO hYm hY2
  have hFhat_m : Measurable (fun p : α × Ξ ↦ Fhat (Y p.1) p.2) :=
    hSFO.2.1.measurable.comp ((hYm.comp measurable_fst).prodMk measurable_snd)
  have hΘw_m : Measurable (fun a ↦ Θ a - w) := hΘm.sub measurable_const
  have hΘw2 := integrable_sub_const_l2 hΘm hΘ2 w; have hFYm := hF.continuous.measurable.comp hYm
  have hrhs_int : Integrable (fun a ↦ ‖Θ a - w‖ ^ 2 - 2 * η * ⟪F (Y a), Θ a - w⟫_ℝ +
      η ^ 2 * ‖F (Y a)‖ ^ 2) μ :=
    (hΘw2.sub ((integrable_inner_l2 hFYm hΘw_m hs.1 hΘw2).const_mul (2 * η))).add
      (hs.1.const_mul (η ^ 2))
  let B : α → E := fun a ↦ Θ a - w - η • F (Y a)
  have hBm : Measurable B := hΘw_m.sub (hFYm.const_smul η)
  have hB_id : ∀ a, ‖B a‖ ^ 2 =
      ‖Θ a - w‖ ^ 2 - 2 * η * ⟪F (Y a), Θ a - w⟫_ℝ + η ^ 2 * ‖F (Y a)‖ ^ 2 := fun a ↦ by
    dsimp only [B]; rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs, real_inner_comm (Θ a - w) (F (Y a))]; ring
  have hstep := sfo_orthogonal_sq_add hF hSFO hBm hYm
    (hrhs_int.congr (ae_of_all μ fun a ↦ (hB_id a).symm)) hY2 (-η)
  have heq : ∀ p : α × Ξ, B p.1 + (-η) • (Fhat (Y p.1) p.2 - F (Y p.1)) =
      Θ p.1 - η • Fhat (Y p.1) p.2 - w := fun p ↦ by simp only [B]; module
  refine ⟨integrable_sub_l2 (hΘm.comp measurable_fst) (hFhat_m.const_smul η)
      (integrable_fst_prod hΘ2) (integrable_smul_const_l2 hs.2.2.2.1 η),
    hstep.1.congr (ae_of_all _ fun p ↦ by dsimp only; rw [heq p]), hrhs_int, ?_⟩
  have hint_eq : ∫ p : α × Ξ, ‖Θ p.1 - η • Fhat (Y p.1) p.2 - w‖ ^ 2 ∂(μ.prod D) =
      ∫ p : α × Ξ, ‖B p.1 + (-η) • (Fhat (Y p.1) p.2 - F (Y p.1))‖ ^ 2 ∂(μ.prod D) :=
    integral_congr_ae (ae_of_all _ fun p ↦ by dsimp only; rw [heq p])
  rw [hint_eq, hstep.2, integral_congr_ae (ae_of_all μ hB_id)]
  nlinarith only [sq_nonneg η, hs.2.2.1]

/-- Conditional two-sample averaged SFO variance peel-off bound (`+ η² σ² / 2`) over `μ.prod D²`.
-/
lemma sfo_prod2_step_le {α E Ξ : Type*}
    [MeasurableSpace α] [MeasurableSpace Ξ] {μ : Measure α} [IsProbabilityMeasure μ]
    {D : Measure Ξ} [IsProbabilityMeasure D]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {Fhat : E → Ξ → E} {F : E → E} {L σ : ℝ}
    (hF : IsLipschitzOp L F) (hSFO : IsStochasticFirstOrderOracle Fhat F D σ)
    {Θ Y YT : α → E} (hΘm : Measurable Θ) (hYm : Measurable Y) (hYTm : Measurable YT)
    (hΘ2 : Integrable (fun a ↦ ‖Θ a‖ ^ 2) μ)
    (hY2 : Integrable (fun a ↦ ‖Y a‖ ^ 2) μ) (hYT2 : Integrable (fun a ↦ ‖YT a‖ ^ 2) μ)
    (η : ℝ) (w : E) :
    let Fbar : α → E := fun a ↦ (1 / 2 : ℝ) • (F (Y a) + F (YT a))
    let next : α × Ξ × Ξ → E := fun p ↦
      Θ p.1 - (η / 2) • (Fhat (Y p.1) p.2.1 + Fhat (YT p.1) p.2.2)
    Integrable (fun p : α × Ξ × Ξ ↦ ‖next p‖ ^ 2) (μ.prod (D.prod D)) ∧
      Integrable (fun p : α × Ξ × Ξ ↦ ‖next p - w‖ ^ 2) (μ.prod (D.prod D)) ∧
      Integrable (fun a ↦ ‖Θ a - w‖ ^ 2 - 2 * η * ⟪Fbar a, Θ a - w⟫_ℝ +
        η ^ 2 * ‖Fbar a‖ ^ 2) μ ∧
      ∫ p : α × Ξ × Ξ, ‖next p - w‖ ^ 2 ∂(μ.prod (D.prod D)) ≤
        ∫ a, (‖Θ a - w‖ ^ 2 - 2 * η * ⟪Fbar a, Θ a - w⟫_ℝ + η ^ 2 * ‖Fbar a‖ ^ 2) ∂μ +
          η ^ 2 * σ ^ 2 / 2 := by
  intro Fbar next
  have hs1 := sfo_prod_stats hF hSFO hYm hY2; have hs2 := sfo_prod_stats hF hSFO hYTm hYT2
  have he12 := (measurePreserving_prodAssoc μ D D).symm
  have hFYm := hF.continuous.measurable.comp hYm; have hFYTm := hF.continuous.measurable.comp hYTm
  have hFbar_m : Measurable Fbar := (hFYm.add hFYTm).const_smul (1 / 2 : ℝ)
  have hFbar2 : Integrable (fun a ↦ ‖Fbar a‖ ^ 2) μ :=
    integrable_smul_const_l2 (integrable_add_l2 hFYm hFYTm hs1.1 hs2.1) (1 / 2 : ℝ)
  have hΘw_m : Measurable (fun a ↦ Θ a - w) := hΘm.sub measurable_const
  have hΘw2 := integrable_sub_const_l2 hΘm hΘ2 w
  have hrhs_int : Integrable (fun a ↦ ‖Θ a - w‖ ^ 2 - 2 * η * ⟪Fbar a, Θ a - w⟫_ℝ +
      η ^ 2 * ‖Fbar a‖ ^ 2) μ :=
    (hΘw2.sub ((integrable_inner_l2 hFbar_m hΘw_m hFbar2 hΘw2).const_mul (2 * η))).add
      (hFbar2.const_mul (η ^ 2))
  let B : α → E := fun a ↦ Θ a - w - η • Fbar a
  have hBm : Measurable B := hΘw_m.sub (hFbar_m.const_smul η)
  have hB_id : ∀ a, ‖B a‖ ^ 2 = ‖Θ a - w‖ ^ 2 - 2 * η * ⟪Fbar a, Θ a - w⟫_ℝ +
      η ^ 2 * ‖Fbar a‖ ^ 2 := fun a ↦ by
    dsimp only [B]; rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs, real_inner_comm (Θ a - w) (Fbar a)]; ring
  let B₁ : α × Ξ → E := fun q ↦ B q.1 + (-η / 2) • (Fhat (Y q.1) q.2 - F (Y q.1))
  have hB1_m : Measurable B₁ := (hBm.comp measurable_fst).add
    (((hSFO.2.1.measurable.comp ((hYm.comp measurable_fst).prodMk measurable_snd)).sub
      (hFYm.comp measurable_fst)).const_smul (-η / 2))
  have hs_1 := sfo_orthogonal_sq_add hF hSFO hBm hYm
    (hrhs_int.congr (ae_of_all μ fun a ↦ (hB_id a).symm)) hY2 (-η / 2)
  have hs_2 := sfo_orthogonal_sq_add hF hSFO hB1_m (hYTm.comp measurable_fst) hs_1.1
    (integrable_fst_prod hYT2) (-η / 2)
  have heq : ∀ p : α × Ξ × Ξ,
      B₁ (p.1, p.2.1) + (-η / 2) • (Fhat (YT p.1) p.2.2 - F (YT p.1)) = next p - w := fun p ↦ by
    simp only [B₁, B, Fbar, next]; module
  have hnext_w : Integrable (fun p : α × Ξ × Ξ ↦ ‖next p - w‖ ^ 2) (μ.prod (D.prod D)) :=
    ((he12.integrable_comp_emb MeasurableEquiv.prodAssoc.symm.measurableEmbedding).mpr
      hs_2.1).congr (ae_of_all _ fun p ↦ by
        change ‖B₁ (p.1, p.2.1) + (-η / 2) • (Fhat (YT p.1) p.2.2 - F (YT p.1))‖ ^ 2 =
          ‖next p - w‖ ^ 2; rw [heq p])
  have hnext_m : Measurable next := (hΘm.comp measurable_fst).sub
    (((hSFO.2.1.measurable.comp ((hYm.comp measurable_fst).prodMk measurable_snd.fst)).add
      (hSFO.2.1.measurable.comp
        ((hYTm.comp measurable_fst).prodMk measurable_snd.snd))).const_smul (η / 2))
  have hnext_l2 : Integrable (fun p : α × Ξ × Ξ ↦ ‖next p‖ ^ 2) (μ.prod (D.prod D)) :=
    (integrable_add_l2 (f := fun p ↦ next p - w) (g := fun _ ↦ w)
      (hnext_m.sub measurable_const) measurable_const hnext_w (integrable_const _)).congr
      (ae_of_all _ fun p ↦ by dsimp only; rw [sub_add_cancel])
  have hcomp_int : ∫ p : α × Ξ × Ξ, ‖next p - w‖ ^ 2 ∂(μ.prod (D.prod D)) =
      ∫ r : (α × Ξ) × Ξ,
        ‖B₁ r.1 + (-η / 2) • (Fhat ((YT ∘ Prod.fst) r.1) r.2 - F ((YT ∘ Prod.fst) r.1))‖ ^ 2
        ∂((μ.prod D).prod D) := by
    rw [← he12.integral_comp']; exact integral_congr_ae (ae_of_all _ fun p ↦ by
      change ‖next p - w‖ ^ 2 =
        ‖B₁ (p.1, p.2.1) + (-η / 2) • (Fhat (YT p.1) p.2.2 - F (YT p.1))‖ ^ 2; rw [heq p])
  have hM2_le : ∫ r : (α × Ξ) × Ξ,
      ‖Fhat ((YT ∘ Prod.fst) r.1) r.2 - F ((YT ∘ Prod.fst) r.1)‖ ^ 2 ∂((μ.prod D).prod D) ≤
      σ ^ 2 :=
    ((he12.integral_comp' (fun r : (α × Ξ) × Ξ ↦
      ‖Fhat ((YT ∘ Prod.fst) r.1) r.2 - F ((YT ∘ Prod.fst) r.1)‖ ^ 2)).symm.trans
      (integral_prod_assoc_snd μ D hs2.2.1)).trans_le hs2.2.2.1
  refine ⟨hnext_l2, hnext_w, hrhs_int, ?_⟩
  rw [hcomp_int, hs_2.2, hs_1.2, integral_congr_ae (ae_of_all μ hB_id)]
  nlinarith only [sq_nonneg η, hs1.2.2.1, hM2_le]

/-- Integrability of the saddle-point gap evaluated at the ergodic average of `L²` iterates. -/
lemma integrable_saddle_gap_ergodicAvg {E₁ E₂ Ω : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [MeasurableSpace E₁] [BorelSpace E₁] [SecondCountableTopology E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    [MeasurableSpace E₂] [BorelSpace E₂] [SecondCountableTopology E₂]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : E₁ → E₂ → ℝ} {gx : E₁ → E₂ → E₁} {gy : E₁ → E₂ → E₂} {L : ℝ}
    (hconv : ∀ y, ConvexOn ℝ Set.univ (fun x ↦ f x y))
    (hconc : ∀ x, ConcaveOn ℝ Set.univ (fun y ↦ f x y))
    (hdx : ∀ x y, HasFDerivAt (fun x' ↦ f x' y) (innerSL ℝ (gx x y)) x)
    (hdy : ∀ x y, HasFDerivAt (fun y' ↦ f x y') (innerSL ℝ (gy x y)) y)
    (hF : IsLipschitzOp L (Optimization.saddleGradOp gx gy))
    {z zr : ℕ → Ω → WithLp 2 (E₁ × E₂)}
    (hz_m : ∀ t, Measurable (zr t)) (hz_ae : ∀ t, z t =ᵐ[P] zr t)
    (hz2 : ∀ t, Integrable (fun ω ↦ ‖z t ω‖ ^ 2) P) (w : WithLp 2 (E₁ × E₂)) (k : ℕ) :
    let avg := fun ω ↦ Optimization.ergodicAvg (fun t ↦ z t ω) (k + 1)
    Integrable (fun ω ↦ f (avg ω).fst w.snd - f w.fst (avg ω).snd) P := by
  intro avg
  let avg_r := fun ω ↦ Optimization.ergodicAvg (fun t ↦ zr t ω) (k + 1)
  have havg_m : Measurable avg_r := by
    simp only [avg_r, Optimization.ergodicAvg_def]
    exact (Finset.measurable_sum _ fun t _ ↦ hz_m t).const_smul ((k + 1 : ℕ) : ℝ)⁻¹
  have hgap_asm : AEStronglyMeasurable (fun ω ↦ f (avg ω).fst w.snd - f w.fst (avg ω).snd) P := by
    refine ((continuous_saddle_gap hdx hdy w).measurable.comp
      havg_m).stronglyMeasurable.aestronglyMeasurable.congr ?_
    filter_upwards [ae_all_iff.mpr fun t : Fin (k + 1) ↦ hz_ae t.1] with ω hω
    have heq : avg_r ω = avg ω := by
      simp only [avg_r, avg, Optimization.ergodicAvg_def]; congr 1
      exact Finset.sum_congr rfl fun t ht ↦ (hω ⟨t, Finset.mem_range.mp ht⟩).symm
    dsimp only [Function.comp_def]; rw [heq]
  have hdom : Integrable (fun ω ↦ (L + 1) * (((k + 1 : ℕ) : ℝ)⁻¹ *
      ∑ t ∈ Finset.range (k + 1), (2 * ‖z t ω‖ ^ 2 + 2 * ‖w‖ ^ 2)) +
      ‖Optimization.saddleGradOp gx gy w‖ ^ 2) P :=
    (((integrable_finsetSum (Finset.range (k + 1)) fun t _ ↦
      ((hz2 t).const_mul 2).add (integrable_const (2 * ‖w‖ ^ 2))).const_mul
      ((k + 1 : ℕ) : ℝ)⁻¹).const_mul (L + 1)).add (integrable_const _)
  refine hdom.mono' hgap_asm (ae_of_all P fun ω ↦ ?_)
  have hjen : ‖avg ω - w‖ ^ 2 ≤
      ((k + 1 : ℕ) : ℝ)⁻¹ * ∑ t ∈ Finset.range (k + 1), ‖z t ω - w‖ ^ 2 := by
    have hsub : avg ω - w = ((k + 1 : ℕ) : ℝ)⁻¹ • ∑ t ∈ Finset.range (k + 1), (z t ω - w) := by
      have hw : w = ((k + 1 : ℕ) : ℝ)⁻¹ • ∑ _t ∈ Finset.range (k + 1), w := by
        simp only [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ (k + 1) w,
          smul_smul, inv_mul_cancel₀ (by positivity : ((k + 1 : ℕ) : ℝ) ≠ 0), one_smul]
      conv_lhs => rw [hw]
      simp only [avg, Optimization.ergodicAvg_def, ← smul_sub, ← Finset.sum_sub_distrib]
    rw [hsub]; simpa using norm_finset_avg_sq_le (Finset.range (k + 1)) fun t ↦ z t ω - w
  have htri : ∑ t ∈ Finset.range (k + 1), ‖z t ω - w‖ ^ 2 ≤
      ∑ t ∈ Finset.range (k + 1), (2 * ‖z t ω‖ ^ 2 + 2 * ‖w‖ ^ 2) := Finset.sum_le_sum fun t _ ↦ by
    nlinarith only [sq_nonneg (‖z t ω‖ - ‖w‖),
      pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (z t ω) w) 2]
  rw [Real.norm_eq_abs]
  nlinarith [abs_saddle_gap_le hconv hconc hdx hdy hF (avg ω) w,
    show 0 ≤ L + 1 by linarith [hF.pos],
    mul_le_mul_of_nonneg_left htri (by positivity : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ)⁻¹)]

/-- Lift integrability and integral of `g : E × ℝ × Ξ → ℝ` to `μ.prod (U.prod (D.prod ν))`. -/
lemma sfo_lift_fst {E Ξ Γ : Type*} [MeasurableSpace E] [MeasurableSpace Ξ]
    [MeasurableSpace Γ] {μ : Measure E} {D : Measure Ξ} {ν : Measure Γ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure D] [IsProbabilityMeasure ν]
    {g : E × ℝ × Ξ → ℝ}
    (hg : Integrable g (μ.prod ((TauCeti.Probability.uniformMeasure 0 1).prod D))) :
    Integrable (fun p : E × ℝ × Ξ × Γ ↦ g (p.1, p.2.1, p.2.2.1))
        (μ.prod ((TauCeti.Probability.uniformMeasure 0 1).prod (D.prod ν))) ∧
      ∫ p : E × ℝ × Ξ × Γ, g (p.1, p.2.1, p.2.2.1)
          ∂(μ.prod ((TauCeti.Probability.uniformMeasure 0 1).prod (D.prod ν))) =
        ∫ q : E × ℝ × Ξ, g q ∂(μ.prod ((TauCeti.Probability.uniformMeasure 0 1).prod D)) := by
  let U := TauCeti.Probability.uniformMeasure 0 1
  have he := (eSfoProd_mp μ U D ν).symm
  exact ⟨(he.integrable_comp_emb (eSfoProd E Ξ Γ).symm.measurableEmbedding).mpr
      (integrable_fst_prod hg),
    (he.integral_comp' (fun r : (E × ℝ × Ξ) × Γ ↦ g r.1)).trans (integral_fst_prod hg)⟩

/-- Distance-to-`w` identity on the product marginal `(P.map (θr t)).prod (U.prod D)`. -/
lemma sfo_integral_theta_sub_eq {Ω E Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {D : Measure Ξ} [IsProbabilityMeasure D]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {θ θr : Ω → E} (hθr_m : Measurable θr) (hθ_ae : θ =ᵐ[P] θr)
    (hθr_l2 : Integrable (fun ω ↦ ‖θr ω‖ ^ 2) P) (w : E) :
    let U := TauCeti.Probability.uniformMeasure 0 1
    ∫ ω, ‖θ ω - w‖ ^ 2 ∂P = ∫ q : E × ℝ × Ξ, ‖q.1 - w‖ ^ 2 ∂((P.map θr).prod (U.prod D)) := by
  intro U
  have hμ : IsProbabilityMeasure (P.map θr) :=
    (Measure.isProbabilityMeasure_map_iff hθr_m.aemeasurable).mpr inferInstance
  have hμ_int : Integrable (fun q : E ↦ ‖q‖ ^ 2) (P.map θr) :=
    (integrable_comp_iff_map hθr_m (measurable_norm.pow_const 2)).mpr hθr_l2
  have h1 : ∫ ω, ‖θ ω - w‖ ^ 2 ∂P = ∫ ω, ‖θr ω - w‖ ^ 2 ∂P :=
    integral_congr_ae (hθ_ae.mono fun _ h ↦ by dsimp only; rw [h])
  have h2 := integral_comp_eq_map (P := P) hθr_m
    (g := fun q : E ↦ ‖q - w‖ ^ 2) ((measurable_id.sub measurable_const).norm.pow_const 2)
  have h3 := integral_fst_prod (ν := U.prod D) (integrable_sub_const_l2 measurable_id hμ_int w)
  exact h1.trans (h2.trans h3.symm)

end SfoProbInfrastructure

end Papers.arxiv_2603_22155
