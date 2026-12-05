module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rohan Hore, Rina Foygel Barber,
   "Distribution-free certificate of similarity between distributions with blurred total
   variation distance", arXiv:2602.05862 (v3), https://arxiv.org/abs/2602.05862. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.Moments.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Auxiliary Bennett and Bernstein Inequalities

Self-contained Mathlib-only definitions and exponential tail / MGF estimates (`bennettPhi`,
`bennettRate`, single-variable Bennett MGF bound, and Bennett-to-Bernstein rate comparison) used
privately by `Papers.«arxiv-2602.05862».AdaptiveConcentration`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2602_05862

/-- Second-order exponential Taylor remainder `bennettPhi u = exp u - 1 - u` on `ℝ`. -/
def bennettPhi (u : ℝ) : ℝ :=
  Real.exp u - 1 - u

/-- Definitional unfolding of `bennettPhi`. -/
theorem bennettPhi_def (u : ℝ) : bennettPhi u = Real.exp u - 1 - u := by
  rfl

/-- `bennettPhi u` is nonnegative for every `u : ℝ`. -/
theorem bennettPhi_nonneg (u : ℝ) : 0 ≤ bennettPhi u := by
  rw [bennettPhi_def]
  linarith [Real.add_one_le_exp u]

/-- Bennett–Poisson rate function `bennettRate u = (1 + u) * log (1 + u) - u`. -/
def bennettRate (u : ℝ) : ℝ :=
  (1 + u) * Real.log (1 + u) - u

/-- Definitional unfolding of `bennettRate`. -/
theorem bennettRate_def (u : ℝ) : bennettRate u = (1 + u) * Real.log (1 + u) - u := by
  rfl

/-- Legendre–Fenchel attainment for `bennettPhi` at the optimal tilt `log (1 + u)` (`u > -1`). -/
theorem mul_sub_bennettPhi_log_one_add {u : ℝ} (hu : -1 < u) :
    Real.log (1 + u) * u - bennettPhi (Real.log (1 + u)) = bennettRate u := by
  rw [bennettPhi_def, bennettRate_def, Real.exp_log (by linarith)]
  ring

private lemma bernstein_rate_le_bennettRate {u : ℝ} (hu : 0 ≤ u) :
    u ^ 2 / (2 * (1 + u / 3)) ≤ bennettRate u := by
  let g : ℝ → ℝ := fun x ↦ bennettRate x - x ^ 2 / (2 * (1 + x / 3))
  let g' : ℝ → ℝ := fun x ↦ Real.log (1 + x) - x * (1 + x / 6) / (1 + x / 3) ^ 2
  have hg_deriv : ∀ x : ℝ, 0 ≤ x → HasDerivAt g (g' x) x := fun x hx ↦ by
    have h1x : (1 + x : ℝ) ≠ 0 := by linarith
    have hden : 2 * (1 + x / 3) ≠ 0 := by positivity
    have hrate : HasDerivAt bennettRate (Real.log (1 + x)) x := by
      have h1 : HasDerivAt (fun y : ℝ ↦ 1 + y) 1 x := (hasDerivAt_id x).const_add 1
      have hsub : HasDerivAt (fun y : ℝ ↦ (1 + y) * Real.log (1 + y) - y)
          (1 * Real.log (1 + x) + (1 + x) * (1 / (1 + x)) - 1) x :=
        (h1.mul (h1.log h1x)).sub (hasDerivAt_id x)
      have hval : 1 * Real.log (1 + x) + (1 + x) * (1 / (1 + x)) - 1 = Real.log (1 + x) := by
        field_simp [h1x]
        ring
      have hfn : bennettRate = fun y : ℝ ↦ (1 + y) * Real.log (1 + y) - y :=
        funext bennettRate_def
      rw [hfn, ← hval]
      exact hsub
    have hrat : HasDerivAt (fun y : ℝ ↦ y ^ 2 / (2 * (1 + y / 3)))
        (x * (1 + x / 6) / (1 + x / 3) ^ 2) x := by
      have hnum : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by
        have hm := (hasDerivAt_id x).mul (hasDerivAt_id x)
        have hval : 1 * id x + id x * 1 = 2 * x := by simp only [id_eq]; ring
        rw [hval] at hm
        exact hm.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun y ↦ by dsimp only [Pi.mul_apply, id_eq]; ring)
      have hden' : HasDerivAt (fun y : ℝ ↦ 2 * (1 + y / 3)) (2 * (1 / 3)) x := by
        have hlin : HasDerivAt (fun y : ℝ ↦ 1 + y / 3) (1 / 3) x :=
          ((hasDerivAt_id x).div_const 3).const_add 1
        exact hlin.const_mul 2
      have hdiv := hnum.div hden' hden
      have hval : (2 * x * (2 * (1 + x / 3)) - x ^ 2 * (2 * (1 / 3))) /
          (2 * (1 + x / 3)) ^ 2 = x * (1 + x / 6) / (1 + x / 3) ^ 2 := by
        have hx3 : 1 + x / 3 ≠ 0 := by positivity
        field_simp [hden, hx3]
        ring
      rw [hval] at hdiv
      exact hdiv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
    exact hrate.sub hrat
  have hg'_deriv : ∀ x : ℝ, 0 < x →
      HasDerivAt g' (x ^ 2 * (9 + x) / (27 * (1 + x) * (1 + x / 3) ^ 3)) x := fun x hx ↦ by
    have h1x : 0 < 1 + x := by linarith
    have hx3 : 0 < 1 + x / 3 := by positivity
    have hlog : HasDerivAt (fun y : ℝ ↦ Real.log (1 + y)) (1 / (1 + x)) x :=
      ((hasDerivAt_id x).const_add 1).log h1x.ne'
    have hnum : HasDerivAt (fun y : ℝ ↦ y * (1 + y / 6)) (1 * (1 + x / 6) + x * (1 / 6)) x :=
      (hasDerivAt_id x).mul (((hasDerivAt_id x).div_const 6).const_add 1)
    have hden : HasDerivAt (fun y : ℝ ↦ (1 + y / 3) ^ 2) (2 * (1 + x / 3) * (1 / 3)) x := by
      have hlin : HasDerivAt (fun y : ℝ ↦ 1 + y / 3) (1 / 3) x :=
        ((hasDerivAt_id x).div_const 3).const_add 1
      have hval : (1 / 3) * (1 + x / 3) + (1 + x / 3) * (1 / 3) =
          2 * (1 + x / 3) * (1 / 3) := by ring
      have hm := hlin.mul hlin
      rw [hval] at hm
      exact hm.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ by dsimp only [Pi.mul_apply]; ring)
    have hrat := hnum.div hden (pow_ne_zero 2 hx3.ne')
    have hsub := hlog.sub hrat
    have hval : 1 / (1 + x) - ((1 * (1 + x / 6) + x * (1 / 6)) * (1 + x / 3) ^ 2 -
          x * (1 + x / 6) * (2 * (1 + x / 3) * (1 / 3))) / ((1 + x / 3) ^ 2) ^ 2 =
        x ^ 2 * (9 + x) / (27 * (1 + x) * (1 + x / 3) ^ 3) := by
      field_simp [h1x.ne', hx3.ne']
      ring
    rw [hval] at hsub
    exact hsub.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hg'_cont : ContinuousOn g' (Ici 0) :=
    (ContinuousOn.log (by fun_prop) fun x (hx : 0 ≤ x) ↦ by linarith).sub
      ((ContinuousOn.mul continuousOn_id (by fun_prop)).div
        (by fun_prop) fun x (hx : 0 ≤ x) ↦ pow_ne_zero 2 (by linarith))
  have hg'_mono : MonotoneOn g' (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hg'_cont (fun x hx ↦
      (hg'_deriv x (by simpa [interior_Ici] using hx)).differentiableAt.differentiableWithinAt)
      fun x hx ↦ ?_
    have hx_pos : 0 < x := by simpa [interior_Ici] using hx
    rw [(hg'_deriv x hx_pos).deriv]
    positivity
  have hg_cont : ContinuousOn g (Ici 0) :=
    fun x (hx : 0 ≤ x) ↦ (hg_deriv x hx).continuousAt.continuousWithinAt
  have hg_mono : MonotoneOn g (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hg_cont
      (fun x hx ↦ (hg_deriv x (by
        have : 0 < x := by simpa [interior_Ici] using hx
        exact this.le)).differentiableAt.differentiableWithinAt)
      fun x hx ↦ ?_
    have hx_pos : 0 < x := by simpa [interior_Ici] using hx
    rw [(hg_deriv x hx_pos.le).deriv]
    have h0 : g' 0 = 0 := by dsimp only [g']; norm_num
    rw [← h0]
    exact hg'_mono (le_rfl : (0 : ℝ) ∈ Ici 0) hx_pos.le hx_pos.le
  have h0 : g 0 = 0 := by dsimp only [g]; rw [bennettRate_def]; norm_num
  have hle := hg_mono (le_rfl : (0 : ℝ) ∈ Ici 0) hu hu
  rw [h0] at hle
  dsimp only [g] at hle
  linarith

/-- Bennett's tail exponent dominates Bernstein's tail exponent for `0 < b`, `0 < v`, and
`0 ≤ ε`. -/
theorem exp_neg_bennettRate_le_exp_neg_bernstein {b v ε : ℝ} (hb : 0 < b) (hv : 0 < v)
    (hε : 0 ≤ ε) :
    Real.exp (-(v / b ^ 2) * bennettRate (b * ε / v)) ≤
      Real.exp (-ε ^ 2 / (2 * (v + b * ε / 3))) := by
  have hrate := mul_le_mul_of_nonneg_left
    (bernstein_rate_le_bennettRate (by positivity : 0 ≤ b * ε / v))
    (by positivity : 0 ≤ v / b ^ 2)
  have halg : (v / b ^ 2) * ((b * ε / v) ^ 2 / (2 * (1 + b * ε / v / 3))) =
      ε ^ 2 / (2 * (v + b * ε / 3)) := by
    have hden1 : 2 * (1 + b * ε / v / 3) ≠ 0 := by positivity
    have hden2 : 2 * (v + b * ε / 3) ≠ 0 := by positivity
    field_simp [hb.ne', hv.ne', hden1, hden2]
  rw [halg] at hrate
  exact Real.exp_le_exp.mpr (by rw [neg_div, neg_mul]; linarith)

private lemma bennettPhi_eq_sq_mul_intervalIntegral (u : ℝ) :
    bennettPhi u = u ^ 2 * ∫ s in (0 : ℝ)..1, (1 - s) * Real.exp (s * u) := by
  let F : ℝ → ℝ := fun s ↦ ((1 - s) * u + 1) * Real.exp (s * u)
  let f' : ℝ → ℝ := fun s ↦ u ^ 2 * ((1 - s) * Real.exp (s * u))
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (f' s) s := fun s _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ (1 - t) * u + 1) (-u) s := by
      simpa using (((hasDerivAt_id s).const_sub 1).mul_const u).add_const 1
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (t * u)) (u * Real.exp (s * u)) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).mul_const u).exp
    convert h1.mul h2 using 1
    dsimp only [f']
    ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by dsimp only [f']; fun_prop) 0 1)
  dsimp only [f', F] at hftc
  rw [intervalIntegral.integral_const_mul] at hftc
  rw [bennettPhi_def, hftc]
  simp only [sub_self, zero_mul, zero_add, Real.exp_zero, mul_one, sub_zero, one_mul]
  ring

private lemma exp_mul_le_one_add_mul_add_bennettPhi {b t x : ℝ} (hb : 0 < b) (ht : 0 ≤ t)
    (hx : x ≤ b) :
    Real.exp (t * x) ≤ 1 + t * x + (bennettPhi (t * b) / b ^ 2) * x ^ 2 := by
  have hmono : ∫ s in (0 : ℝ)..1, (1 - s) * Real.exp (s * (t * x)) ≤
      ∫ s in (0 : ℝ)..1, (1 - s) * Real.exp (s * (t * b)) := by
    refine intervalIntegral.integral_mono_on zero_le_one
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1) fun s hs ↦ ?_
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx ht) hs.1))
      (sub_nonneg.mpr hs.2)
  have hphi : bennettPhi (t * x) ≤ (bennettPhi (t * b) / b ^ 2) * x ^ 2 := by
    rw [bennettPhi_eq_sq_mul_intervalIntegral (t * x),
      bennettPhi_eq_sq_mul_intervalIntegral (t * b)]
    calc (t * x) ^ 2 * ∫ s in (0 : ℝ)..1, (1 - s) * Real.exp (s * (t * x))
        ≤ (t * x) ^ 2 * ∫ s in (0 : ℝ)..1, (1 - s) * Real.exp (s * (t * b)) :=
          mul_le_mul_of_nonneg_left hmono (sq_nonneg _)
      _ = (((t * b) ^ 2 * ∫ s in (0 : ℝ)..1, (1 - s) * Real.exp (s * (t * b))) / b ^ 2) *
            x ^ 2 := by
          set I : ℝ := ∫ s in (0 : ℝ)..1, (1 - s) * Real.exp (s * (t * b))
          field_simp [hb.ne']
  rw [bennettPhi_def] at hphi
  linarith

/-- **Single-variable exponential Bennett MGF bound**: if `X ∈ L²(μ)` on a probability space has
expectation `0` and satisfies `X ≤ b` almost everywhere (`0 < b`), then for all `t ≥ 0`,
`mgf X μ t ≤ exp ((bennettPhi (t * b) / b ^ 2) * ∫ ω, X ω ^ 2 ∂μ)`. -/
theorem mgf_le_exp_bennettPhi_of_ae_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ) (hmean : ∫ ω, X ω ∂μ = 0) {b t : ℝ}
    (hb : ∀ᵐ ω ∂μ, X ω ≤ b) (hb_pos : 0 < b) (ht : 0 ≤ t) :
    mgf X μ t ≤ Real.exp ((bennettPhi (t * b) / b ^ 2) * ∫ ω, X ω ^ 2 ∂μ) := by
  have hXi : Integrable X μ := hX.integrable one_le_two
  have hX2 : Integrable (fun ω ↦ X ω ^ 2) μ := hX.integrable_sq
  set k : ℝ := bennettPhi (t * b) / b ^ 2
  have hpt : ∀ᵐ ω ∂μ, Real.exp (t * X ω) ≤ 1 + t * X ω + k * X ω ^ 2 := by
    filter_upwards [hb] with ω hω
    exact exp_mul_le_one_add_mul_add_bennettPhi hb_pos ht hω
  have hint1 : Integrable (fun ω ↦ 1 + t * X ω) μ := (integrable_const 1).add (hXi.const_mul t)
  have hint : Integrable (fun ω ↦ 1 + t * X ω + k * X ω ^ 2) μ := hint1.add (hX2.const_mul k)
  have hlin : mgf X μ t ≤ 1 + k * ∫ ω, X ω ^ 2 ∂μ := by
    calc mgf X μ t ≤ ∫ ω, (1 + t * X ω + k * X ω ^ 2) ∂μ :=
          integral_mono_ae (integrable_exp_mul_of_le t b ht hX.aemeasurable hb) hint hpt
      _ = 1 + k * ∫ ω, X ω ^ 2 ∂μ := by
          rw [integral_add hint1 (hX2.const_mul k),
            integral_add (integrable_const 1) (hXi.const_mul t), integral_const_mul,
            integral_const_mul, hmean]
          simp
  exact hlin.trans (by linarith [Real.add_one_le_exp (k * ∫ ω, X ω ^ 2 ∂μ)])

end Papers.arxiv_2602_05862
