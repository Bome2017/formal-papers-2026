module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Tesio, "How much do increasing
   events occur disjointly?", arXiv:2610.32658, https://arxiv.org/abs/2610.32658. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_32658.FourierIdentities

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.Moments.SubGaussian

/-!
# First-Level Diagonal Fourier Estimate and Inversion

This module proves the first-level diagonal Fourier inequality (`first_level_diagChar_bound`)
for arbitrary events on the product cube `(ι → Bool) × (ι → Bool)` under $\nu_p = \mu_p \otimes
\mu_p$, together with the analytic inversion lemma (`first_level_inversion`) converting the
resulting bound into an explicit lower bound on the event probability. All results are proved
under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2610.32658».first_level_diagChar_bound`: bound on the $\ell^2$ norm of
  the diagonal Fourier coefficients $\int_E \chi_i\,d\nu_p$ in terms of $\nu_p(E)$.
- `Papers.«arxiv-2610.32658».first_level_inversion`: inversion of
  $z \le 3 M d \sqrt{\log(2/d)}$ on $0 < d \le R^2 \le 1$ into
  $z / (12 M \sqrt{\log(6 M R / z)}) \le d$.

## Source correspondence

- `abkt.tex` (`arXiv:2610.32658`):
  - `abkt.tex:1711-1909` (`prop:first-level`): `first_level_diagChar_bound`.
  - `abkt.tex:1914-2048` (`lem:first-level-inversion`): `first_level_inversion`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_32658

open MeasureTheory ProbabilityTheory
open scoped unitInterval NNReal Topology

section PrivateHelpers

private lemma measurableSet_prod_boolFun {ι : Type*} [Finite ι]
    (E : Set ((ι → Bool) × (ι → Bool))) : MeasurableSet E :=
  Set.Countable.measurableSet (Set.to_countable E)

private noncomputable def rademacherBool (p : ℝ) (b : Bool) : ℝ :=
  ((if b then (1 : ℝ) else 0) - p) / Real.sqrt (p * (1 - p))

private lemma measurable_diagChar {ι : Type*} (p : ℝ) (i : ι) :
    Measurable (diagChar p i) := by
  have heq : diagChar p i =
      fun z : (ι → Bool) × (ι → Bool) ↦
        rademacherBool p (z.1 i) * rademacherBool p (z.2 i) := by
    ext z
    simp only [diagChar_def, rademacherBias_def, rademacherBool]
  rw [heq]
  have h1 : Measurable fun z : (ι → Bool) × (ι → Bool) ↦ rademacherBool p (z.1 i) :=
    (measurable_of_countable (rademacherBool p)).comp
      ((measurable_pi_apply i).comp measurable_fst)
  have h2 : Measurable fun z : (ι → Bool) × (ι → Bool) ↦ rademacherBool p (z.2 i) :=
    (measurable_of_countable (rademacherBool p)).comp
      ((measurable_pi_apply i).comp measurable_snd)
  exact h1.mul h2

private lemma integrable_sum {Ω α : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset α) {g : α → Ω → ℝ} (hg : ∀ a ∈ s, Integrable (g a) μ) :
    Integrable (fun x ↦ ∑ a ∈ s, g a x) μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb))

private lemma integral_sum {Ω α : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset α) {g : α → Ω → ℝ} (hg : ∀ a ∈ s, Integrable (g a) μ) :
    ∫ x, ∑ a ∈ s, g a x ∂μ = ∑ a ∈ s, ∫ x, g a x ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hg a (Finset.mem_insert_self a s))
      (integrable_sum s fun b hb ↦ hg b (Finset.mem_insert_of_mem hb)),
      ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb)]

private lemma setIntegral_finset_prod_boolFun {ι : Type*} [Finite ι] (p : unitInterval)
    (s : Finset ((ι → Bool) × (ι → Bool))) (f : ((ι → Bool) × (ι → Bool)) → ℝ) :
    let ν := (bernoulliHomMeasure ι p).prod (bernoulliHomMeasure ι p)
    ∫ z in (s : Set ((ι → Bool) × (ι → Bool))), f z ∂ν = ∑ z ∈ s, ν.real {z} * f z := by
  classical
  intro ν
  have hind : (s : Set ((ι → Bool) × (ι → Bool))).indicator f =
      fun x ↦ ∑ z ∈ s, ({z} : Set ((ι → Bool) × (ι → Bool))).indicator
        (fun _ ↦ f z) x := by
    ext x
    by_cases hx : x ∈ s
    · rw [Set.indicator_of_mem hx, Finset.sum_eq_single_of_mem x hx]
      · simp
      · intro z _ hzx
        exact Set.indicator_of_notMem (by simp [hzx.symm]) _
    · rw [Set.indicator_of_notMem hx, Finset.sum_eq_zero]
      intro z hz
      exact Set.indicator_of_notMem (by intro hxz; exact hx (hxz ▸ hz)) _
  have h1 : ∫ z in (s : Set ((ι → Bool) × (ι → Bool))), f z ∂ν =
      ∫ x, (s : Set ((ι → Bool) × (ι → Bool))).indicator f x ∂ν := by
    rw [integral_indicator (measurableSet_prod_boolFun _)]
  calc
    ∫ z in (s : Set ((ι → Bool) × (ι → Bool))), f z ∂ν
        = ∫ x, (s : Set ((ι → Bool) × (ι → Bool))).indicator f x ∂ν := h1
    _ = ∫ x, ∑ z ∈ s, ({z} : Set ((ι → Bool) × (ι → Bool))).indicator
          (fun _ ↦ f z) x ∂ν := by rw [hind]
    _ = ∑ z ∈ s, ∫ x, ({z} : Set ((ι → Bool) × (ι → Bool))).indicator
          (fun _ ↦ f z) x ∂ν :=
      integral_sum s (fun _ _ ↦ Integrable.of_finite)
    _ = ∑ z ∈ s, ν.real {z} * f z := by
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [integral_indicator (measurableSet_prod_boolFun _), setIntegral_const, smul_eq_mul]

private lemma exp_one_lt_four : Real.exp 1 < 4 := by
  have h13 : (2 / 3 : ℝ) ≤ Real.exp (-1 / 3 : ℝ) := by
    have h := Real.add_one_le_exp (-1 / 3 : ℝ)
    linarith
  have hpos : (0 : ℝ) < Real.exp (-1 / 3 : ℝ) := Real.exp_pos _
  have hinv : Real.exp (1 / 3 : ℝ) ≤ 3 / 2 := by
    rw [show (1 / 3 : ℝ) = -(-1 / 3 : ℝ) by norm_num, Real.exp_neg,
      inv_le_comm₀ hpos (by norm_num)]
    linarith
  have hpow : Real.exp (1 / 3 : ℝ) ^ 3 ≤ (3 / 2 : ℝ) ^ 3 :=
    pow_le_pow_left₀ (Real.exp_pos _).le hinv 3
  rw [← Real.exp_nat_mul] at hpow
  norm_num at hpow
  linarith

private lemma half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have hexp : Real.exp (1 / 2 : ℝ) < 2 := by
    have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 < 2 ^ 2 := by
      rw [← Real.exp_nat_mul]
      norm_num
      exact exp_one_lt_four
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  calc
    (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2 : ℝ)) := (Real.log_exp _).symm
    _ < Real.log 2 := Real.log_lt_log (Real.exp_pos _) hexp

private lemma strictMonoOn_t_sq_mul_log_two_div :
    StrictMonoOn (fun t : ℝ ↦ t ^ 2 * Real.log (2 / t)) (Set.Ioc 0 1) := by
  let g : ℝ → ℝ := fun t ↦ t ^ 2 * Real.log (2 / t)
  have hconv : Convex ℝ (Set.Ioc (0 : ℝ) 1) := convex_Ioc 0 1
  have hcont : ContinuousOn g (Set.Ioc (0 : ℝ) 1) := by
    refine (continuous_pow 2).continuousOn.mul ?_
    refine Real.continuousOn_log.comp (continuousOn_const.div continuousOn_id ?_) ?_
    · intro x hx; exact hx.1.ne'
    · intro x hx; exact (div_pos two_pos hx.1).ne'
  have hderiv : ∀ x ∈ interior (Set.Ioc (0 : ℝ) 1), 0 < deriv g x := by
    intro x hx
    rw [interior_Ioc] at hx
    have hx0 : 0 < x := hx.1
    have hx1 : x < 1 := hx.2
    have hlog_eq : ∀ᶠ y in 𝓝 x, g y = y ^ 2 * (Real.log 2 - Real.log y) := by
      filter_upwards [eventually_gt_nhds hx0] with y hy
      simp only [g, Real.log_div (by norm_num : (2 : ℝ) ≠ 0) hy.ne']
    have hda : HasDerivAt (fun y : ℝ ↦ y ^ 2 * (Real.log 2 - Real.log y))
        (2 * x * (Real.log 2 - Real.log x) + x ^ 2 * (0 - x⁻¹)) x := by
      have h1 : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by
        simpa using hasDerivAt_pow 2 x
      have h2 : HasDerivAt (fun y : ℝ ↦ Real.log 2 - Real.log y) (0 - x⁻¹) x :=
        (hasDerivAt_const x (Real.log 2)).sub (Real.hasDerivAt_log hx0.ne')
      exact h1.mul h2
    have hdg : HasDerivAt g (2 * x * (Real.log 2 - Real.log x) + x ^ 2 * (0 - x⁻¹)) x :=
      hda.congr_of_eventuallyEq hlog_eq
    rw [hdg.deriv]
    have hval : 2 * x * (Real.log 2 - Real.log x) + x ^ 2 * (0 - x⁻¹) =
        x * (2 * Real.log (2 / x) - 1) := by
      rw [Real.log_div (by norm_num : (2 : ℝ) ≠ 0) hx0.ne']
      field_simp [hx0.ne']
      ring
    rw [hval]
    have h2x : 2 < 2 / x := by
      rw [lt_div_iff₀ hx0]
      linarith
    have hlog_pos : 0 < 2 * Real.log (2 / x) - 1 := by
      have := Real.log_lt_log two_pos h2x
      linarith [half_lt_log_two]
    exact mul_pos hx0 hlog_pos
  exact strictMonoOn_of_deriv_pos hconv hcont hderiv

end PrivateHelpers

/-! ### First-level diagonal Fourier estimate and inversion -/

section FirstLevelDiagonal

/-- First-level diagonal Fourier inequality for an arbitrary event $E$ on the product cube:
$\bigl(\sum_i (\int_E \chi_i\,d\nu_p)^2\bigr)^{1/2} \le 3 M_p \nu_p(E)
\sqrt{\log(2 / \nu_p(E))}$, where $M_p = \max(p/(1-p), (1-p)/p)$. -/
theorem first_level_diagChar_bound {ι : Type*} [Fintype ι] (p : unitInterval)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (E : Set ((ι → Bool) × (ι → Bool))) :
    let ν := (bernoulliHomMeasure ι p).prod (bernoulliHomMeasure ι p)
    let M := max ((p : ℝ) / (1 - (p : ℝ))) ((1 - (p : ℝ)) / (p : ℝ))
    Real.sqrt (∑ i : ι, (∫ z in E, diagChar (p : ℝ) i z ∂ν) ^ 2) ≤
      3 * M * ν.real E * Real.sqrt (Real.log (2 / ν.real E)) := by
  classical
  intro ν M
  have hM1 : 1 ≤ M := one_le_max_odds hp0 hp1
  have hM0 : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  rcases measureReal_nonneg (μ := ν) (s := E) |>.eq_or_lt with hE0 | hEpos
  · have hνE : ν E = 0 := by
      simpa [Measure.real, ENNReal.toReal_eq_zero_iff, measure_ne_top ν E] using hE0.symm
    have hzero : ∀ i : ι, ∫ z in E, diagChar (p : ℝ) i z ∂ν = 0 := fun i ↦ by
      rw [setIntegral_measure_zero (μ := ν) (s := E) (f := diagChar (p : ℝ) i) hνE]
    simp [← hE0, hzero]
  let c : ι → ℝ := fun i ↦ ∫ z in E, diagChar (p : ℝ) i z ∂ν
  let S : ℝ := ∑ i : ι, c i ^ 2
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rcases hS0.eq_or_lt with hS_zero | hS_pos
  · have hS_goal : ∑ i : ι, (∫ z in E, diagChar (p : ℝ) i z ∂ν) ^ 2 = S := rfl
    rw [hS_goal, ← hS_zero, Real.sqrt_zero]
    positivity
  let s : ℝ := Real.sqrt S
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hS_pos
  let α : ι → ℝ := fun i ↦ c i / s
  let G : ((ι → Bool) × (ι → Bool)) → ℝ := fun z ↦ ∑ i : ι, α i * diagChar (p : ℝ) i z
  have hα_sq : ∑ i : ι, α i ^ 2 = 1 := by
    have hsum : ∑ i : ι, α i ^ 2 = S / s ^ 2 := by
      simp only [α, div_pow, ← Finset.sum_div, S]
    rw [hsum, Real.sq_sqrt hS0, div_self hS_pos.ne']
  have hEG : ∫ z in E, G z ∂ν = s := by
    have hint : ∫ z in E, G z ∂ν = ∑ i : ι, ∫ z in E, α i * diagChar (p : ℝ) i z ∂ν :=
      integral_sum Finset.univ fun _ _ ↦ Integrable.of_finite.integrableOn
    rw [hint]
    have hterm : ∑ i : ι, ∫ z in E, α i * diagChar (p : ℝ) i z ∂ν = ∑ i : ι, α i * c i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_const_mul]
    rw [hterm]
    have hsum : ∑ i : ι, α i * c i = S / s := by
      simp only [α, div_mul_eq_mul_div, ← Finset.sum_div, sq, S]
    rw [hsum, div_eq_iff hs_pos.ne', ← sq, Real.sq_sqrt hS0]
  have hs_le_abs : s ≤ ∫ z in E, |G z| ∂ν := by
    rw [← hEG]
    exact setIntegral_mono_on Integrable.of_finite.integrableOn
      Integrable.of_finite.integrableOn (measurableSet_prod_boolFun E) fun z _ ↦ le_abs_self _
  let M_nn : ℝ≥0 := Real.toNNReal M
  have hM_nn : (M_nn : ℝ) = M := Real.coe_toNNReal M hM0.le
  have hsubG_i : ∀ i : ι, HasSubgaussianMGF (diagChar (p : ℝ) i) (M_nn ^ 2) ν := by
    intro i
    have h0 := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (μ := ν)
      (X := diagChar (p : ℝ) i) (a := -M) (b := M)
      (measurable_diagChar (p : ℝ) i).aemeasurable
      (Filter.Eventually.of_forall fun z ↦ abs_le.mp (abs_diagChar_le hp0 hp1 i z))
      (integral_diagChar_eq_zero p hp0 hp1 i)
    have hparam : (‖M - -M‖₊ / 2) ^ 2 = M_nn ^ 2 := by
      apply NNReal.coe_injective
      push_cast
      rw [hM_nn, Real.norm_of_nonneg (by linarith)]
      ring
    rwa [hparam] at h0
  have hsubG_mul : ∀ i : ι,
      HasSubgaussianMGF (fun z ↦ α i * diagChar (p : ℝ) i z)
        (Real.toNNReal (α i ^ 2) * M_nn ^ 2) ν := by
    intro i
    convert (hsubG_i i).const_mul (α i) using 2
    congr 1
    apply NNReal.coe_injective
    exact Real.coe_toNNReal _ (sq_nonneg (α i))
  have hindep : iIndepFun (fun i z ↦ α i * diagChar (p : ℝ) i z) ν :=
    (iIndepFun_diagChar p).comp (fun i x ↦ α i * x) fun i ↦ measurable_const_mul (α i)
  have hsubG : HasSubgaussianMGF G (M_nn ^ 2) ν := by
    have hsum := HasSubgaussianMGF.sum_of_iIndepFun hindep (s := Finset.univ)
      fun i _ ↦ hsubG_mul i
    convert hsum using 2
    apply NNReal.coe_injective
    simp only [NNReal.coe_pow, NNReal.coe_sum, NNReal.coe_mul]
    simp_rw [Real.coe_toNNReal _ (sq_nonneg _), hM_nn, ← Finset.sum_mul, hα_sq, one_mul]
  have hE_le_one : ν.real E ≤ 1 := measureReal_le_one
  have h2_le : 2 ≤ 2 / ν.real E := by
    rw [le_div_iff₀ hEpos]
    linarith
  have hlog_pos : 0 < Real.log (2 / ν.real E) :=
    lt_of_lt_of_le (Real.log_pos (by norm_num : (1 : ℝ) < 2)) (Real.log_le_log two_pos h2_le)
  let t : ℝ := Real.sqrt (2 * Real.log (2 / ν.real E)) / M
  have ht_pos : 0 < t := div_pos (Real.sqrt_pos.mpr (mul_pos two_pos hlog_pos)) hM0
  have hE_coe : (E.toFinset : Set ((ι → Bool) × (ι → Bool))) = E := by ext z; simp
  have hsum_w : ∑ z ∈ E.toFinset, ν.real {z} / ν.real E = 1 := by
    have hE_sum := setIntegral_finset_prod_boolFun p E.toFinset (fun _ ↦ (1 : ℝ))
    rw [hE_coe] at hE_sum
    simp only [setIntegral_const, smul_eq_mul, mul_one] at hE_sum
    change ν.real E = ∑ z ∈ E.toFinset, ν.real {z} at hE_sum
    rw [← Finset.sum_div, ← hE_sum, div_self hEpos.ne']
  have hjensen := convexOn_exp.map_sum_le
    (t := E.toFinset) (w := fun z ↦ ν.real {z} / ν.real E) (p := fun z ↦ t * |G z|)
    (fun z _ ↦ div_nonneg measureReal_nonneg hEpos.le) hsum_w (fun _ _ ↦ Set.mem_univ _)
  have hLHS_exp :
      Real.exp ((t / ν.real E) * ∫ z in E, |G z| ∂ν) ≤
        ∑ z ∈ E.toFinset, (ν.real {z} / ν.real E) * Real.exp (t * |G z|) := by
    have hsum_arg :
        ∑ z ∈ E.toFinset, (ν.real {z} / ν.real E) • (t * |G z|) =
          (t / ν.real E) * ∫ z in E, |G z| ∂ν := by
      have hInt := setIntegral_finset_prod_boolFun p E.toFinset (fun z ↦ |G z|)
      rw [hE_coe] at hInt
      change ∫ z in E, |G z| ∂ν = ∑ z ∈ E.toFinset, ν.real {z} * |G z| at hInt
      rw [hInt, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [smul_eq_mul]
      ring
    rw [hsum_arg] at hjensen
    simpa only [smul_eq_mul] using hjensen
  have hRHS_exp :
      ∑ z ∈ E.toFinset, (ν.real {z} / ν.real E) * Real.exp (t * |G z|) ≤
        (1 / ν.real E) * (mgf G ν t + mgf (-G) ν t) := by
    have hpt : ∀ z ∈ E.toFinset,
        (ν.real {z} / ν.real E) * Real.exp (t * |G z|) ≤
          (1 / ν.real E) * (ν.real {z} * (Real.exp (t * G z) + Real.exp (t * (-G z)))) := by
      intro z _
      have hexp_abs : Real.exp (t * |G z|) ≤ Real.exp (t * G z) + Real.exp (t * (-G z)) := by
        rcases abs_choice (G z) with h | h <;> rw [h]
        · exact le_add_of_nonneg_right (Real.exp_nonneg _)
        · rw [mul_neg, ← mul_neg]; exact le_add_of_nonneg_left (Real.exp_nonneg _)
      have hw : 0 ≤ ν.real {z} / ν.real E := div_nonneg measureReal_nonneg hEpos.le
      calc
        (ν.real {z} / ν.real E) * Real.exp (t * |G z|)
            ≤ (ν.real {z} / ν.real E) * (Real.exp (t * G z) + Real.exp (t * (-G z))) :=
          mul_le_mul_of_nonneg_left hexp_abs hw
        _ = (1 / ν.real E) * (ν.real {z} * (Real.exp (t * G z) + Real.exp (t * (-G z)))) := by
          ring
    have hsum1 :
        ∑ z ∈ E.toFinset, (ν.real {z} / ν.real E) * Real.exp (t * |G z|) ≤
          (1 / ν.real E) * ∑ z ∈ E.toFinset,
            ν.real {z} * (Real.exp (t * G z) + Real.exp (t * (-G z))) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hpt
    have hsum2 :
        ∑ z ∈ E.toFinset, ν.real {z} * (Real.exp (t * G z) + Real.exp (t * (-G z))) ≤
          ∑ z : (ι → Bool) × (ι → Bool),
            ν.real {z} * (Real.exp (t * G z) + Real.exp (t * (-G z))) := by
      refine Finset.sum_le_univ_sum_of_nonneg fun z ↦ ?_
      exact mul_nonneg measureReal_nonneg (add_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
    have hmgf_sum :
        ∑ z : (ι → Bool) × (ι → Bool),
            ν.real {z} * (Real.exp (t * G z) + Real.exp (t * (-G z))) =
          mgf G ν t + mgf (-G) ν t := by
      have h1 := setIntegral_finset_prod_boolFun p Finset.univ (fun z ↦ Real.exp (t * G z))
      have h2 := setIntegral_finset_prod_boolFun p Finset.univ (fun z ↦ Real.exp (t * (-G z)))
      simp only [Finset.coe_univ, setIntegral_univ] at h1 h2
      have hm1 : mgf G ν t = ∑ z : (ι → Bool) × (ι → Bool), ν.real {z} * Real.exp (t * G z) := by
        simpa [mgf] using h1
      have hm2 : mgf (-G) ν t =
          ∑ z : (ι → Bool) × (ι → Bool), ν.real {z} * Real.exp (t * (-G z)) := by
        simpa [mgf, Pi.neg_apply] using h2
      rw [hm1, hm2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      ring
    calc
      ∑ z ∈ E.toFinset, (ν.real {z} / ν.real E) * Real.exp (t * |G z|)
          ≤ (1 / ν.real E) * ∑ z ∈ E.toFinset,
              ν.real {z} * (Real.exp (t * G z) + Real.exp (t * (-G z))) := hsum1
      _ ≤ (1 / ν.real E) * ∑ z : (ι → Bool) × (ι → Bool),
            ν.real {z} * (Real.exp (t * G z) + Real.exp (t * (-G z))) :=
          mul_le_mul_of_nonneg_left hsum2 (one_div_nonneg.mpr hEpos.le)
      _ = (1 / ν.real E) * (mgf G ν t + mgf (-G) ν t) := by rw [hmgf_sum]
  have hmgf_bound :
      (1 / ν.real E) * (mgf G ν t + mgf (-G) ν t) ≤ Real.exp (2 * Real.log (2 / ν.real E)) := by
    have hmG := hsubG.mgf_le t
    have hmNeg := hsubG.neg.mgf_le t
    have hM2t2 : ↑(M_nn ^ 2) * t ^ 2 / 2 = Real.log (2 / ν.real E) := by
      push_cast
      rw [hM_nn]
      dsimp [t]
      rw [div_pow, Real.sq_sqrt (mul_pos two_pos hlog_pos).le]
      field_simp [hM0.ne']
    rw [hM2t2, Real.exp_log (div_pos two_pos hEpos)] at hmG hmNeg
    calc
      (1 / ν.real E) * (mgf G ν t + mgf (-G) ν t)
          ≤ (1 / ν.real E) * (2 / ν.real E + 2 / ν.real E) :=
        mul_le_mul_of_nonneg_left (add_le_add hmG hmNeg) (one_div_nonneg.mpr hEpos.le)
      _ = (2 / ν.real E) ^ 2 := by ring
      _ = Real.exp (2 * Real.log (2 / ν.real E)) := by
        rw [show (2 : ℝ) * Real.log (2 / ν.real E) =
            (2 : ℕ) * Real.log (2 / ν.real E) by norm_num,
          Real.exp_nat_mul, Real.exp_log (div_pos two_pos hEpos)]
  have hexp_le :
      Real.exp ((t / ν.real E) * ∫ z in E, |G z| ∂ν) ≤ Real.exp (2 * Real.log (2 / ν.real E)) :=
    hLHS_exp.trans (hRHS_exp.trans hmgf_bound)
  have hlin_le : (t / ν.real E) * ∫ z in E, |G z| ∂ν ≤ 2 * Real.log (2 / ν.real E) :=
    Real.exp_le_exp.mp hexp_le
  have habs_le :
      ∫ z in E, |G z| ∂ν ≤
        Real.sqrt 2 * M * ν.real E * Real.sqrt (Real.log (2 / ν.real E)) := by
    have hmul : ∫ z in E, |G z| ∂ν ≤ (2 * Real.log (2 / ν.real E)) * (ν.real E / t) := by
      have htE : 0 < t / ν.real E := div_pos ht_pos hEpos
      rw [show (2 * Real.log (2 / ν.real E)) * (ν.real E / t) =
          (2 * Real.log (2 / ν.real E)) / (t / ν.real E) by
          field_simp [ht_pos.ne', hEpos.ne'], le_div_iff₀' htE]
      exact hlin_le
    have hrhs_eq :
        (2 * Real.log (2 / ν.real E)) * (ν.real E / t) =
          Real.sqrt 2 * M * ν.real E * Real.sqrt (Real.log (2 / ν.real E)) := by
      have hsq : 2 * Real.log (2 / ν.real E) =
          Real.sqrt (2 * Real.log (2 / ν.real E)) ^ 2 :=
        (Real.sq_sqrt (mul_pos two_pos hlog_pos).le).symm
      have hsqrt_mul : Real.sqrt (2 * Real.log (2 / ν.real E)) =
          Real.sqrt 2 * Real.sqrt (Real.log (2 / ν.real E)) :=
        Real.sqrt_mul two_pos.le _
      have hne : Real.sqrt (2 * Real.log (2 / ν.real E)) ≠ 0 :=
        (Real.sqrt_pos.mpr (mul_pos two_pos hlog_pos)).ne'
      dsimp [t]
      nth_rw 1 [hsq]
      field_simp [hne, hM0.ne']
      rw [← hsqrt_mul]
    exact hmul.trans_eq hrhs_eq
  have hsqrt2_le_3 : Real.sqrt 2 ≤ 3 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  calc
    s ≤ ∫ z in E, |G z| ∂ν := hs_le_abs
    _ ≤ Real.sqrt 2 * M * ν.real E * Real.sqrt (Real.log (2 / ν.real E)) := habs_le
    _ ≤ 3 * M * ν.real E * Real.sqrt (Real.log (2 / ν.real E)) := by
      gcongr

/-- Inversion lemma converting the first-level diagonal bound
$z \le 3 M d \sqrt{\log(2/d)}$ into an explicit lower bound on $d$ in terms of $z$, $M$,
and $R$. -/
theorem first_level_inversion {M z R d : ℝ} (hM : 1 ≤ M) (hz : 0 < z) (hzR : z ≤ R)
    (hR : R ≤ 1) (hd : 0 < d) (hdR : d ≤ R ^ 2)
    (hbound : z ≤ 3 * M * d * Real.sqrt (Real.log (2 / d))) :
    z / (12 * M * Real.sqrt (Real.log (6 * M * R / z))) ≤ d := by
  have hM0 : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hRpos : 0 < R := lt_of_lt_of_le hz hzR
  have hd1 : d ≤ 1 := hdR.trans (by nlinarith)
  have h6Mz : 6 ≤ 6 * M / z := by
    rw [le_div_iff₀ hz]
    nlinarith [hzR.trans hR]
  let L : ℝ := Real.log (6 * M / z)
  have hL1 : 1 < L := by
    have hexp6 : Real.exp 1 < 6 := lt_trans exp_one_lt_four (by norm_num)
    have h1 : 1 < Real.log 6 := by
      calc
        (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ < Real.log 6 := Real.log_lt_log (Real.exp_pos 1) hexp6
    exact lt_of_lt_of_le h1 (Real.log_le_log (by norm_num) h6Mz)
  have hL0 : 0 < L := lt_trans zero_lt_one hL1
  have hsqrtL0 : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL0
  have hsqrtL1 : 1 < Real.sqrt L := by simpa using Real.sqrt_lt_sqrt zero_le_one hL1
  let tStar : ℝ := z / (6 * M * Real.sqrt L)
  have htStar0 : 0 < tStar := div_pos hz (mul_pos (mul_pos (by norm_num) hM0) hsqrtL0)
  have htStar1 : tStar ≤ 1 := by
    rw [div_le_one (mul_pos (mul_pos (by norm_num) hM0) hsqrtL0)]
    nlinarith [hzR.trans hR]
  have hlog_sq_le : Real.log (2 * Real.sqrt L) ≤ L := by
    rw [Real.log_le_iff_le_exp (mul_pos two_pos hsqrtL0)]
    have hexp_sq : (2 * Real.sqrt L) ^ 2 ≤ (Real.exp L) ^ 2 := by
      have h1L : 4 * L ≤ (1 + L) ^ 2 := by nlinarith [sq_nonneg (1 - L)]
      have hadd := Real.add_one_le_exp L
      have hsq1 : (1 + L) ^ 2 ≤ (Real.exp L) ^ 2 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 2
      calc
        (2 * Real.sqrt L) ^ 2 = 4 * Real.sqrt L ^ 2 := by ring
        _ = 4 * L := by rw [Real.sq_sqrt hL0.le]
        _ ≤ (1 + L) ^ 2 := h1L
        _ ≤ (Real.exp L) ^ 2 := hsq1
    nlinarith [Real.exp_pos L, mul_pos two_pos hsqrtL0]
  have h2tStar_log : Real.log (2 / tStar) ≤ 4 * L := by
    have h2tStar : 2 / tStar = (6 * M / z) * (2 * Real.sqrt L) := by
      dsimp [tStar]
      field_simp [hz.ne', hM0.ne', hsqrtL0.ne']
    rw [h2tStar, Real.log_mul (div_pos (mul_pos (by norm_num) hM0) hz).ne'
      (mul_pos two_pos hsqrtL0).ne']
    change L + Real.log (2 * Real.sqrt L) ≤ 4 * L
    linarith
  have h2tStar_log_nonneg : 0 ≤ Real.log (2 / tStar) :=
    Real.log_nonneg ((le_div_iff₀ htStar0).mpr (by linarith))
  have hf_tStar : tStar * Real.sqrt (Real.log (2 / tStar)) ≤ z / (3 * M) := by
    have hsqrt_le : Real.sqrt (Real.log (2 / tStar)) ≤ 2 * Real.sqrt L := by
      have h4L : Real.sqrt (4 * L) = 2 * Real.sqrt L := by
        rw [show (4 : ℝ) * L = 2 ^ 2 * L by norm_num,
          Real.sqrt_mul (sq_nonneg 2), Real.sqrt_sq (by norm_num)]
      exact (Real.sqrt_le_sqrt h2tStar_log).trans_eq h4L
    calc
      tStar * Real.sqrt (Real.log (2 / tStar))
          ≤ tStar * (2 * Real.sqrt L) := mul_le_mul_of_nonneg_left hsqrt_le htStar0.le
      _ = z / (3 * M) := by
        dsimp [tStar]
        field_simp [hM0.ne', hsqrtL0.ne']
        ring
  have hf_le : tStar * Real.sqrt (Real.log (2 / tStar)) ≤ d * Real.sqrt (Real.log (2 / d)) := by
    refine hf_tStar.trans ?_
    rw [div_le_iff₀ (mul_pos (by norm_num) hM0)]
    linarith
  have hg_le : tStar ^ 2 * Real.log (2 / tStar) ≤ d ^ 2 * Real.log (2 / d) := by
    have hd_log_nonneg : 0 ≤ Real.log (2 / d) :=
      Real.log_nonneg ((le_div_iff₀ hd).mpr (by linarith))
    have hsq := pow_le_pow_left₀
      (mul_nonneg htStar0.le (Real.sqrt_nonneg _)) hf_le 2
    rwa [mul_pow, mul_pow, Real.sq_sqrt h2tStar_log_nonneg, Real.sq_sqrt hd_log_nonneg] at hsq
  have htStar_le_d : tStar ≤ d := by
    by_contra! hdt
    have hlt := strictMonoOn_t_sq_mul_log_two_div ⟨hd, hd1⟩ ⟨htStar0, htStar1⟩ hdt
    linarith
  have htStar_le_R2 : tStar ≤ R ^ 2 := htStar_le_d.trans hdR
  have hlogR : -(3 / 2 : ℝ) * L ≤ 2 * Real.log R := by
    have hlog_ineq : Real.log tStar ≤ Real.log (R ^ 2) :=
      Real.log_le_log htStar0 htStar_le_R2
    have hlog_tStar : Real.log tStar = -L - (1 / 2 : ℝ) * Real.log L := by
      have hdiv : tStar = (z / (6 * M)) / Real.sqrt L := by
        dsimp [tStar]
        ring
      have h6M0 : 0 < 6 * M := mul_pos (by norm_num) hM0
      have hz6M : 0 < z / (6 * M) := div_pos hz h6M0
      have hnegL : Real.log (z / (6 * M)) = -L := by
        dsimp [L]
        rw [Real.log_div hz.ne' h6M0.ne', Real.log_div h6M0.ne' hz.ne']
        ring
      rw [hdiv, Real.log_div hz6M.ne' hsqrtL0.ne', Real.log_sqrt hL0.le, hnegL]
      ring
    have hlog_R2 : Real.log (R ^ 2) = 2 * Real.log R := by
      rw [Real.log_pow]
      ring
    have hlogL_le : Real.log L ≤ L := by
      linarith [Real.log_le_sub_one_of_pos hL0]
    rw [hlog_tStar, hlog_R2] at hlog_ineq
    linarith
  have hlog_final : (1 / 4 : ℝ) * L ≤ Real.log (6 * M * R / z) := by
    have hprod : 6 * M * R / z = (6 * M / z) * R := by ring
    rw [hprod, Real.log_mul (div_pos (mul_pos (by norm_num) hM0) hz).ne' hRpos.ne']
    change (1 / 4 : ℝ) * L ≤ L + Real.log R
    linarith
  have hsqrt_final : (1 / 2 : ℝ) * Real.sqrt L ≤ Real.sqrt (Real.log (6 * M * R / z)) := by
    have h14L : Real.sqrt ((1 / 4 : ℝ) * L) = (1 / 2 : ℝ) * Real.sqrt L := by
      rw [show (1 / 4 : ℝ) * L = (1 / 2 : ℝ) ^ 2 * L by norm_num,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]
    exact h14L.symm.trans_le (Real.sqrt_le_sqrt hlog_final)
  have hden_le : 6 * M * Real.sqrt L ≤ 12 * M * Real.sqrt (Real.log (6 * M * R / z)) := by
    nlinarith [hM0]
  have hfrac_le : z / (12 * M * Real.sqrt (Real.log (6 * M * R / z))) ≤ tStar := by
    dsimp [tStar]
    exact div_le_div_of_nonneg_left hz.le
      (mul_pos (mul_pos (by norm_num) hM0) hsqrtL0) hden_le
  exact hfrac_le.trans htStar_le_d

end FirstLevelDiagonal

end Papers.arxiv_2610_32658
