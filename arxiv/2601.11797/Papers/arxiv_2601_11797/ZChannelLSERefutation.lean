module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tenghao Li, Neha Sangwan, Xiaxin Li, Arya
   Mazumdar, "The Noisy Quantitative Group Testing Problem", arXiv:2601.11797 (v2),
   https://arxiv.org/abs/2601.11797. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_11797.Defs

import Papers.arxiv_2601_11797.LSEAchievability
import Papers.arxiv_2601_11797.ZChannelLSEMeasure
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance

/-!
# Boundary Counterexample for Sublinear Z-Channel LSE Achievability (`arXiv:2601.11797v2`)

Formalizes a boundary counterexample under standard Lean axioms showing that Theorem 3 item 1
(`thm:ZchannelQGT`, `main.tex:383-395`, where `v2` adds `k = n^θ` in §1.1 at `main.tex:54` while
retaining `k = o(n)` wording at `main.tex:50`) and Table 1 Row 10 (`main.tex:174, 924-926`) do
not hold across general growing sublinear sparsities `k(n) = o(n)` without a polynomial sparsity
restriction such as `k(n) ≤ n^θ` (`θ ∈ (0, 1)`).

Specifically, at `p = 1 / 2` (`zChannelCp (1 / 2) = 1 / 2`) and `k(n) = ⌊n / log n⌋` (so
`k(n) → ∞`, `k(n) / n → 0`, and `n^θ < k(n)` eventually for every `θ ∈ (0, 1)`), for every
`C > 0` and `m(n) = ⌈C k(n) log(n / k(n)) / log(1 + 2 C_p)⌉`, every measurable LSE decoder incurs
worst-case and support-wise recovery error probability at least `1 / 2` eventually.

## Main declarations

* `Papers.arxiv_2601_11797.refute_zchannel_lse_sublinear`: counterexample refuting Z-channel LSE
  achievability at `m(n) = ⌈C k(n) log(n / k(n)) / log(1 + 2 C_p)⌉` for `k(n) = ⌊n / log n⌋`
  and `p = 1 / 2`, for every `C > 0`.
* `Papers.arxiv_2601_11797.refute_zchannel_lse_sublinear_witness`: joint non-vacuity witness
  instantiating `refute_zchannel_lse_sublinear` at `C = 1` (Table 1 Row 10) with `lseMinimizer`.
-/

public section

namespace Papers.arxiv_2601_11797

open MeasureTheory ProbabilityTheory Real Filter ZChannelLSE
open scoped ENNReal Matrix NNReal Topology ZChannelLSE

section TiltedRademacher

private lemma sinh_div_cosh_le {y : ℝ} (hy : 0 ≤ y) :
    (Real.exp y - Real.exp (-y)) / (Real.exp y + Real.exp (-y)) ≤ y := by
  have hden : 0 < Real.exp y + Real.exp (-y) := by positivity
  rw [div_le_iff₀ hden]
  let f : ℝ → ℝ := fun x ↦ x * (Real.exp x + Real.exp (-x)) - (Real.exp x - Real.exp (-x))
  have hderiv : ∀ x, HasDerivAt f (x * (Real.exp x - Real.exp (-x))) x := fun x ↦ by
    have h1 := (hasDerivAt_id x).mul ((Real.hasDerivAt_exp x).add
      ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)))
    have h2 := (Real.hasDerivAt_exp x).sub
      ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x))
    convert h1.sub h2 using 1
    · ext z; simp [f]
    · simp only [Pi.add_apply, Function.comp_apply, id_eq]; ring
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hderiv x).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
    rw [(hderiv x).deriv]
    have hx0 : 0 ≤ x := interior_subset hx
    exact mul_nonneg hx0 (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith)))
  have h0 : f 0 ≤ f y := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hy) hy
  dsimp [f] at h0
  simp only [zero_mul, Real.exp_zero, neg_zero, sub_self] at h0
  linarith

private lemma sinh_div_cosh_ge {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    y / 5 ≤ (Real.exp y - Real.exp (-y)) / (Real.exp y + Real.exp (-y)) := by
  have hden : 0 < Real.exp y + Real.exp (-y) := by positivity
  have hexp_pos : 0 < Real.exp y := Real.exp_pos y
  have hmul : (Real.exp y - Real.exp (-y)) / (Real.exp y + Real.exp (-y)) =
      (Real.exp (2 * y) - 1) / (Real.exp (2 * y) + 1) := by
    have he2 : Real.exp (2 * y) = Real.exp y * Real.exp y := by
      rw [← Real.exp_add]; congr 1; ring
    have he0 : Real.exp (-y) * Real.exp y = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [he2]
    field_simp [hden.ne', (by positivity : Real.exp y * Real.exp y + 1 ≠ 0)]
    nlinarith [he0]
  rw [hmul, div_le_div_iff₀ (by norm_num) (by positivity)]
  have hnum : 2 * y ≤ Real.exp (2 * y) - 1 := by linarith [Real.add_one_le_exp (2 * y)]
  have hexp2 : Real.exp (2 * y) ≤ 9 := by
    have h1 : Real.exp (2 * y) ≤ Real.exp 2 := Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have h3 : 0 < Real.exp 1 := Real.exp_pos 1
    nlinarith [Real.exp_one_lt_d9]
  nlinarith

private lemma exp_add_exp_neg_ge_two (x : ℝ) : 2 ≤ Real.exp x + Real.exp (-x) := by
  have hsq : 0 ≤ (Real.exp (x / 2) - Real.exp (-(x / 2))) ^ 2 := sq_nonneg _
  have he1 : Real.exp (x / 2) * Real.exp (x / 2) = Real.exp x := by
    rw [← Real.exp_add]; congr 1; ring
  have he2 : Real.exp (-(x / 2)) * Real.exp (-(x / 2)) = Real.exp (-x) := by
    rw [← Real.exp_add]; congr 1; ring
  have he0 : Real.exp (x / 2) * Real.exp (-(x / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  nlinarith

private lemma muCol_eq_map_boolHalf (m : ℕ) :
    (Measure.pi fun _ : Fin m ↦ (uniformOn Set.univ : Measure Bool)).map
        (fun σ (t : Fin m) ↦ if σ t then (1 : ℝ) else 0) = muCol m := by
  classical
  let bH : Measure Bool := uniformOn Set.univ
  have h1 : bH.map (fun b : Bool ↦ if b then (1 : ℝ) else 0) = bernHalf := by
    ext s hs
    rw [Measure.map_apply (measurable_of_finite _) hs]
    have hset : (fun b : Bool ↦ if b then (1 : ℝ) else 0) ⁻¹' s =
        (if (1 : ℝ) ∈ s then ({true} : Set Bool) else ∅) ∪
          (if (0 : ℝ) ∈ s then ({false} : Set Bool) else ∅) := by
      ext b; cases b <;> simp
    have hdisj : Disjoint (if (1 : ℝ) ∈ s then ({true} : Set Bool) else ∅)
        (if (0 : ℝ) ∈ s then ({false} : Set Bool) else ∅) := by
      by_cases h1s : (1 : ℝ) ∈ s <;> by_cases h0s : (0 : ℝ) ∈ s <;> simp [h1s, h0s]
    have ht : bH {true} = 2⁻¹ := by
      dsimp [bH]; rw [uniformOn_univ, Measure.count_singleton]; norm_num
    have hf : bH {false} = 2⁻¹ := by
      dsimp [bH]; rw [uniformOn_univ, Measure.count_singleton]; norm_num
    rw [hset, measure_union hdisj (MeasurableSet.of_discrete)]
    have hnn1 : ((unitInterval.toNNReal halfUnitInterval : ℝ≥0) : ℝ≥0∞) = 2⁻¹ := by
      have h1 : (unitInterval.toNNReal halfUnitInterval : ℝ) = 1 / 2 := by
        change (halfUnitInterval : ℝ) = 1 / 2
        exact coe_halfUnitInterval
      have h2 : unitInterval.toNNReal halfUnitInterval = (2 : ℝ≥0)⁻¹ := by
        ext; rw [h1]; norm_num
      rw [h2, ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0)]
      norm_cast
    have hnn2 :
        ((unitInterval.toNNReal (unitInterval.symm halfUnitInterval) : ℝ≥0) : ℝ≥0∞) = 2⁻¹ := by
      rw [unitInterval_symm_half, hnn1]
    rw [bernHalf_def, bernoulliMeasure_apply halfUnitInterval hs]
    by_cases h1s : (1 : ℝ) ∈ s <;> by_cases h0s : (0 : ℝ) ∈ s <;>
      simp [h1s, h0s, ht, hf, hnn1, hnn2, ENNReal.inv_two_add_inv_two]
  rw [muCol_def]
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply (measurable_of_finite _) (MeasurableSet.univ_pi hs)]
  have hpre : (fun σ : Fin m → Bool ↦ fun t ↦ if σ t then (1 : ℝ) else 0) ⁻¹' Set.univ.pi s =
      Set.univ.pi fun t ↦ (fun b : Bool ↦ if b then (1 : ℝ) else 0) ⁻¹' s t := by
    ext σ; simp
  rw [hpre, Measure.pi_pi]
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  rw [← h1, Measure.map_apply (measurable_of_finite _) (hs t)]

private lemma rademacher_tail_lower_bound {m k : ℕ} (hm1 : 1 ≤ m) (hk_big : 3276800 ≤ k)
    (hmk : 16 * k ≤ m) {r : Fin m → ℝ}
    (hr2_lb : (m : ℝ) * k / 16 ≤ ∑ t : Fin m, r t ^ 2)
    (hr2_ub : ∑ t : Fin m, r t ^ 2 ≤ 3 * (m : ℝ) * k / 16)
    (hr4_ub : ∑ t : Fin m, r t ^ 4 ≤ (m : ℝ) * k ^ 2) :
    (1 / 2 : ℝ) * Real.exp (-19520 * (m : ℝ) / k) ≤
      (muCol m).real {col : Fin m → ℝ | (m : ℝ) ≤ ∑ t : Fin m, r t * (2 * col t - 1)} := by
  classical
  let P_bool : Measure (Fin m → Bool) :=
    Measure.pi fun _ : Fin m ↦ (uniformOn Set.univ : Measure Bool)
  let lam : ℝ := 320 / (k : ℝ)
  have hk_pos : (0 : ℝ) < k := by positivity
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hlam_pos : 0 < lam := by dsimp [lam]; positivity
  let w : Fin m → ℝ := fun t ↦
    Real.exp (lam * r t) / (Real.exp (lam * r t) + Real.exp (-(lam * r t)))
  have hw0 : ∀ t, 0 ≤ w t := fun t ↦ by dsimp [w]; positivity
  have hw1 : ∀ t, w t ≤ 1 := fun t ↦ by
    dsimp [w]
    exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_right (Real.exp_pos _).le)
  have h1w : ∀ t, 1 - w t =
      Real.exp (-(lam * r t)) / (Real.exp (lam * r t) + Real.exp (-(lam * r t))) := fun t ↦ by
    dsimp [w]
    have hden : Real.exp (lam * r t) + Real.exp (-(lam * r t)) ≠ 0 := by positivity
    field_simp [hden]; ring
  let q_t : Fin m → Measure Bool := fun t ↦
    (ENNReal.ofReal (w t)) • Measure.dirac true + (ENNReal.ofReal (1 - w t)) • Measure.dirac false
  have hprob_qt : ∀ t, IsProbabilityMeasure (q_t t) := fun t ↦ ⟨by
    dsimp [q_t]
    rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Measure.dirac_apply' _ MeasurableSet.univ]
    simp only [Set.mem_univ, Set.indicator_of_mem, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_add (hw0 t) (sub_nonneg.mpr (hw1 t)), add_sub_cancel, ENNReal.ofReal_one]⟩
  let Q : Measure (Fin m → Bool) := Measure.pi q_t
  let X : Fin m → (Fin m → Bool) → ℝ := fun t σ ↦ r t * (if σ t then 1 else -1)
  let S : (Fin m → Bool) → ℝ := fun σ ↦ ∑ t : Fin m, X t σ
  have hS_eq : S = ∑ t : Fin m, X t := by ext σ; simp [S]
  have hX_Lp : ∀ t, MemLp (X t) 2 Q := fun t ↦
    MemLp.of_bound (measurable_of_finite _).aestronglyMeasurable |r t| <| ae_of_all _ fun σ ↦ by
      dsimp [X]; cases σ t <;> simp
  have hS_Lp : MemLp S 2 Q :=
    MemLp.of_bound (measurable_of_finite _).aestronglyMeasurable (∑ t : Fin m, |r t|) <|
      ae_of_all _ fun σ ↦ by
        rw [Real.norm_eq_abs]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ ↦ ?_)
        dsimp [X]; cases σ t <;> simp
  have hQ_int_coord : ∀ (t : Fin m) (f : Bool → ℝ),
      ∫ b : Bool, f b ∂q_t t = w t * f true + (1 - w t) * f false := fun t f ↦ by
    dsimp [q_t]
    have : IsFiniteMeasure ((ENNReal.ofReal (w t)) • Measure.dirac true) :=
      ⟨by rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simp)⟩
    have : IsFiniteMeasure ((ENNReal.ofReal (1 - w t)) • Measure.dirac false) :=
      ⟨by rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simp)⟩
    rw [integral_add_measure (Integrable.of_finite) (Integrable.of_finite),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
      smul_eq_mul, smul_eq_mul, ENNReal.toReal_ofReal (hw0 t),
      ENNReal.toReal_ofReal (sub_nonneg.mpr (hw1 t))]
  have hX_mean : ∀ t, ∫ σ, X t σ ∂Q =
      r t * ((Real.exp (lam * r t) - Real.exp (-(lam * r t))) /
        (Real.exp (lam * r t) + Real.exp (-(lam * r t)))) := fun t ↦ by
    have hmp := measurePreserving_eval q_t t
    have hQ_def : Q = Measure.pi q_t := rfl
    have hX_comp : (fun σ : Fin m → Bool ↦ X t σ) =
        fun σ ↦ (fun b : Bool ↦ r t * (if b then 1 else -1)) (σ t) := rfl
    have hint_eq := (integral_map (μ := Measure.pi q_t)
      (measurable_pi_apply t).aemeasurable
      (measurable_of_finite (fun b : Bool ↦ r t * (if b then 1 else -1))).aestronglyMeasurable).symm
    rw [hX_comp, hQ_def, hint_eq,
      show Measure.map (fun σ : Fin m → Bool ↦ σ t) (Measure.pi q_t) = q_t t from hmp.map_eq,
      hQ_int_coord t]
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [h1w t]; dsimp [w]
    have hden : Real.exp (lam * r t) + Real.exp (-(lam * r t)) ≠ 0 := by positivity
    field_simp [hden]; ring
  have hX_sq : ∀ t, ∫ σ, X t σ ^ 2 ∂Q = r t ^ 2 := fun t ↦ by
    have hfun : (fun σ : Fin m → Bool ↦ X t σ ^ 2) = fun _ ↦ r t ^ 2 := by
      ext σ; dsimp [X]; cases σ t <;> simp
    rw [hfun, integral_const, probReal_univ, one_smul]
  have hS_mean_ub : ∫ σ, S σ ∂Q ≤ 60 * (m : ℝ) := by
    rw [hS_eq]; simp_rw [Finset.sum_apply]
    rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
    have hterm : ∀ t, ∫ σ, X t σ ∂Q ≤ lam * r t ^ 2 := fun t ↦ by
      rw [hX_mean t]
      rcases le_total 0 (r t) with hr | hr
      · calc r t * ((Real.exp (lam * r t) - Real.exp (-(lam * r t))) /
                (Real.exp (lam * r t) + Real.exp (-(lam * r t))))
            ≤ r t * (lam * r t) := mul_le_mul_of_nonneg_left
                (sinh_div_cosh_le (mul_nonneg hlam_pos.le hr)) hr
          _ = lam * r t ^ 2 := by ring
      · have hnr : 0 ≤ -r t := neg_nonneg.mpr hr
        have hsym : (Real.exp (lam * r t) - Real.exp (-(lam * r t))) /
              (Real.exp (lam * r t) + Real.exp (-(lam * r t))) =
            -((Real.exp (lam * (-r t)) - Real.exp (-(lam * (-r t)))) /
              (Real.exp (lam * (-r t)) + Real.exp (-(lam * (-r t))))) := by
          rw [mul_neg, neg_neg]
          have hden : Real.exp (lam * r t) + Real.exp (-(lam * r t)) ≠ 0 := by positivity
          have hden2 : Real.exp (-(lam * r t)) + Real.exp (lam * r t) ≠ 0 := by positivity
          field_simp [hden, hden2]; ring
        rw [hsym]
        calc r t * -((Real.exp (lam * (-r t)) - Real.exp (-(lam * (-r t)))) /
                (Real.exp (lam * (-r t)) + Real.exp (-(lam * (-r t)))))
            = (-r t) * ((Real.exp (lam * (-r t)) - Real.exp (-(lam * (-r t)))) /
                (Real.exp (lam * (-r t)) + Real.exp (-(lam * (-r t))))) := by ring
          _ ≤ (-r t) * (lam * (-r t)) := mul_le_mul_of_nonneg_left
                (sinh_div_cosh_le (mul_nonneg hlam_pos.le hnr)) hnr
          _ = lam * r t ^ 2 := by ring
    calc ∑ t : Fin m, ∫ σ, X t σ ∂Q
        ≤ ∑ t : Fin m, lam * r t ^ 2 := Finset.sum_le_sum fun t _ ↦ hterm t
      _ = lam * ∑ t : Fin m, r t ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ lam * (3 * (m : ℝ) * k / 16) := mul_le_mul_of_nonneg_left hr2_ub hlam_pos.le
      _ = 60 * (m : ℝ) := by dsimp [lam]; field_simp [hk_pos.ne']; ring
  have hS_mean_lb : 2 * (m : ℝ) ≤ ∫ σ, S σ ∂Q := by
    rw [hS_eq]; simp_rw [Finset.sum_apply]
    rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
    let T : Finset (Fin m) := Finset.univ.filter fun t ↦ |r t| ≤ Real.sqrt (32 * k)
    have htail : ∑ t ∈ Finset.univ \ T, r t ^ 2 ≤ (m : ℝ) * k / 32 := by
      have h1 : ∑ t ∈ Finset.univ \ T, r t ^ 2 ≤
          ∑ t ∈ Finset.univ \ T, r t ^ 4 / (32 * (k : ℝ)) := by
        refine Finset.sum_le_sum fun t ht ↦ ?_
        have hnot : ¬ |r t| ≤ Real.sqrt (32 * k) := fun h ↦
          (Finset.mem_sdiff.mp ht).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ t, h⟩)
        have hlt : Real.sqrt (32 * k) < |r t| := not_le.mp hnot
        have hsq : 32 * (k : ℝ) < r t ^ 2 := by
          have := pow_lt_pow_left₀ hlt (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
          rwa [Real.sq_sqrt (by positivity), sq_abs] at this
        rw [le_div_iff₀ (by positivity : 0 < 32 * (k : ℝ))]
        nlinarith [sq_nonneg (r t)]
      calc ∑ t ∈ Finset.univ \ T, r t ^ 2
          ≤ ∑ t ∈ Finset.univ \ T, r t ^ 4 / (32 * (k : ℝ)) := h1
        _ ≤ ∑ _t : Fin m, r _t ^ 4 / (32 * (k : ℝ)) := Finset.sum_le_sum_of_subset_of_nonneg
            Finset.sdiff_subset (fun _ _ _ ↦ by positivity)
        _ = (∑ t : Fin m, r t ^ 4) / (32 * (k : ℝ)) := (Finset.sum_div _ _ _).symm
        _ ≤ ((m : ℝ) * k ^ 2) / (32 * (k : ℝ)) := div_le_div_of_nonneg_right hr4_ub (by positivity)
        _ = (m : ℝ) * k / 32 := by field_simp [hk_pos.ne']
    have hT_sq : (m : ℝ) * k / 32 ≤ ∑ t ∈ T, r t ^ 2 := by
      have hsplit : ∑ t ∈ Finset.univ \ T, r t ^ 2 + ∑ t ∈ T, r t ^ 2 = ∑ t : Fin m, r t ^ 2 :=
        Finset.sum_sdiff (Finset.filter_subset _ _)
      linarith
    have hterm_nn : ∀ t, 0 ≤ ∫ σ, X t σ ∂Q := fun t ↦ by
      rw [hX_mean t]
      rcases le_total 0 (r t) with hr | hr
      · exact mul_nonneg hr (div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by
          linarith [mul_nonneg hlam_pos.le hr]))) (by positivity))
      · have hnr : 0 ≤ -r t := neg_nonneg.mpr hr
        have hle : Real.exp (lam * r t) ≤ Real.exp (-(lam * r t)) :=
          Real.exp_le_exp.mpr (by linarith [mul_nonneg hlam_pos.le hnr])
        exact mul_nonneg_of_nonpos_of_nonpos hr (div_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.mpr hle) (by positivity))
    have hterm_T : ∀ t ∈ T, (lam / 5) * r t ^ 2 ≤ ∫ σ, X t σ ∂Q := fun t ht ↦ by
      have hbd : |r t| ≤ Real.sqrt (32 * k) := (Finset.mem_filter.mp ht).2
      have hlam_r : lam * |r t| ≤ 1 := by
        have h1 : lam * |r t| ≤ lam * Real.sqrt (32 * k) :=
          mul_le_mul_of_nonneg_left hbd hlam_pos.le
        have h2 : lam * Real.sqrt (32 * k) ≤ 1 := by
          dsimp [lam]; rw [div_mul_eq_mul_div, div_le_one hk_pos]
          have hsq : ((320 : ℝ) * Real.sqrt (32 * k)) ^ 2 ≤ (k : ℝ) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by positivity)]
            have hkR : (3276800 : ℝ) ≤ k := by exact_mod_cast hk_big
            nlinarith
          exact le_of_pow_le_pow_left₀ (by norm_num) hk_pos.le hsq
        exact h1.trans h2
      rw [hX_mean t]
      rcases le_total 0 (r t) with hr | hr
      · rw [abs_of_nonneg hr] at hlam_r
        calc (lam / 5) * r t ^ 2 = r t * ((lam * r t) / 5) := by ring
          _ ≤ r t * ((Real.exp (lam * r t) - Real.exp (-(lam * r t))) /
                (Real.exp (lam * r t) + Real.exp (-(lam * r t)))) :=
              mul_le_mul_of_nonneg_left (sinh_div_cosh_ge (mul_nonneg hlam_pos.le hr) hlam_r) hr
      · have hnr : 0 ≤ -r t := neg_nonneg.mpr hr
        rw [abs_of_nonpos hr] at hlam_r
        have hsym : (Real.exp (lam * r t) - Real.exp (-(lam * r t))) /
              (Real.exp (lam * r t) + Real.exp (-(lam * r t))) =
            -((Real.exp (lam * (-r t)) - Real.exp (-(lam * (-r t)))) /
              (Real.exp (lam * (-r t)) + Real.exp (-(lam * (-r t))))) := by
          rw [mul_neg, neg_neg]
          have hden : Real.exp (lam * r t) + Real.exp (-(lam * r t)) ≠ 0 := by positivity
          have hden2 : Real.exp (-(lam * r t)) + Real.exp (lam * r t) ≠ 0 := by positivity
          field_simp [hden, hden2]; ring
        rw [hsym]
        calc (lam / 5) * r t ^ 2 = (-r t) * ((lam * (-r t)) / 5) := by ring
          _ ≤ (-r t) * ((Real.exp (lam * (-r t)) - Real.exp (-(lam * (-r t)))) /
                (Real.exp (lam * (-r t)) + Real.exp (-(lam * (-r t))))) :=
              mul_le_mul_of_nonneg_left
                (sinh_div_cosh_ge (mul_nonneg hlam_pos.le hnr) hlam_r) hnr
          _ = r t * -((Real.exp (lam * (-r t)) - Real.exp (-(lam * (-r t)))) /
                (Real.exp (lam * (-r t)) + Real.exp (-(lam * (-r t))))) := by ring
    calc 2 * (m : ℝ)
        = (lam / 5) * ((m : ℝ) * k / 32) := by dsimp [lam]; field_simp [hk_pos.ne']; ring
      _ ≤ (lam / 5) * ∑ t ∈ T, r t ^ 2 := mul_le_mul_of_nonneg_left hT_sq (by positivity)
      _ = ∑ t ∈ T, (lam / 5) * r t ^ 2 := Finset.mul_sum _ _ _
      _ ≤ ∑ t ∈ T, ∫ σ, X t σ ∂Q := Finset.sum_le_sum hterm_T
      _ ≤ ∑ t : Fin m, ∫ σ, X t σ ∂Q :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun t _ _ ↦ hterm_nn t)
  have hS_var : Var[S; Q] ≤ 3 * (m : ℝ) * k / 16 := by
    have hX_ind : iIndepFun X Q := by
      simpa [X, Function.comp_def] using
        (iIndepFun_pi (μ := q_t) fun _ ↦ aemeasurable_id).comp
          (fun t b ↦ r t * (if b then 1 else -1)) (fun _ ↦ measurable_of_finite _)
    rw [hS_eq, IndepFun.variance_sum (fun t _ ↦ hX_Lp t) (fun _ _ _ _ hne ↦ hX_ind.indepFun hne)]
    calc ∑ t : Fin m, Var[X t; Q]
        ≤ ∑ t : Fin m, ∫ σ, X t σ ^ 2 ∂Q := Finset.sum_le_sum fun t _ ↦ by
            rw [variance_eq_sub (hX_Lp t)]; simp only [Pi.pow_apply]
            linarith [sq_nonneg (∫ σ, X t σ ∂Q)]
      _ = ∑ t : Fin m, r t ^ 2 := Finset.sum_congr rfl fun t _ ↦ hX_sq t
      _ ≤ 3 * (m : ℝ) * k / 16 := hr2_ub
  have hmk_le : 16 * (k : ℝ) ≤ m := by exact_mod_cast hmk
  have hQ_low : Q.real {σ | S σ < m} ≤ 1 / 4 := by
    have hsub : {σ | S σ < m} ⊆ {σ | (m : ℝ) ≤ |S σ - ∫ x, S x ∂Q|} := fun σ hσ ↦ by
      simp only [Set.mem_ofPred_eq] at hσ ⊢
      exact le_trans (by linarith) (neg_le_abs _)
    have hch := ProbabilityTheory.meas_ge_le_variance_div_sq (μ := Q) hS_Lp hm_pos
    have hch' : Q.real {σ | (m : ℝ) ≤ |S σ - ∫ x, S x ∂Q|} ≤ Var[S; Q] / (m : ℝ) ^ 2 := by
      rw [measureReal_def]
      exact ENNReal.toReal_le_of_le_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _)) hch
    refine (measureReal_mono hsub (measure_ne_top _ _)).trans (hch'.trans ?_)
    rw [div_le_iff₀ (sq_pos_of_pos hm_pos)]
    nlinarith [hS_var]
  have hQ_high : Q.real {σ | 61 * (m : ℝ) < S σ} ≤ 1 / 4 := by
    have hsub : {σ | 61 * (m : ℝ) < S σ} ⊆ {σ | (m : ℝ) ≤ |S σ - ∫ x, S x ∂Q|} := fun σ hσ ↦ by
      simp only [Set.mem_ofPred_eq] at hσ ⊢
      exact le_trans (by linarith) (le_abs_self _)
    have hch := ProbabilityTheory.meas_ge_le_variance_div_sq (μ := Q) hS_Lp hm_pos
    have hch' : Q.real {σ | (m : ℝ) ≤ |S σ - ∫ x, S x ∂Q|} ≤ Var[S; Q] / (m : ℝ) ^ 2 := by
      rw [measureReal_def]
      exact ENNReal.toReal_le_of_le_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _)) hch
    refine (measureReal_mono hsub (measure_ne_top _ _)).trans (hch'.trans ?_)
    rw [div_le_iff₀ (sq_pos_of_pos hm_pos)]
    nlinarith [hS_var]
  let E : Set (Fin m → Bool) := {σ | (m : ℝ) ≤ S σ ∧ S σ ≤ 61 * (m : ℝ)}
  have hQ_mid : (1 / 2 : ℝ) ≤ Q.real E := by
    have hcompl : Eᶜ ⊆ {σ | S σ < m} ∪ {σ | 61 * (m : ℝ) < S σ} := fun σ hσ ↦ by
      simp only [E, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and, not_le] at hσ
      by_cases h1 : (m : ℝ) ≤ S σ
      · exact Or.inr (hσ h1)
      · exact Or.inl (not_le.mp h1)
    have hle : Q.real Eᶜ ≤ 1 / 2 := by
      calc Q.real Eᶜ ≤ Q.real ({σ | S σ < m} ∪ {σ | 61 * (m : ℝ) < S σ}) :=
              measureReal_mono hcompl (measure_ne_top _ _)
        _ ≤ Q.real {σ | S σ < m} + Q.real {σ | 61 * (m : ℝ) < S σ} :=
              measureReal_union_le _ _
        _ ≤ 1 / 4 + 1 / 4 := add_le_add hQ_low hQ_high
        _ = 1 / 2 := by norm_num
    rw [probReal_compl_eq_one_sub (MeasurableSet.of_discrete)] at hle; linarith
  have hQ_pt : ∀ σ : Fin m → Bool,
      Q.real {σ} ≤ Real.exp (lam * S σ) * P_bool.real {σ} := fun σ ↦ by
    have hsingQ : Q {σ} = ∏ t : Fin m, q_t t {σ t} := by
      rw [show ({σ} : Set (Fin m → Bool)) = Set.univ.pi fun t ↦ {σ t} by ext; simp [funext_iff]]
      exact Measure.pi_pi q_t _
    have hsingP : P_bool {σ} = ∏ _t : Fin m, (uniformOn Set.univ : Measure Bool) {σ _t} := by
      rw [show ({σ} : Set (Fin m → Bool)) = Set.univ.pi fun t ↦ {σ t} by ext; simp [funext_iff]]
      exact Measure.pi_pi _ _
    have hqt_le : ∀ t : Fin m, (q_t t {σ t}).toReal ≤
        Real.exp (lam * X t σ) * (2⁻¹ : ℝ) := fun t ↦ by
      dsimp [q_t]
      rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
        Measure.dirac_apply' _ (measurableSet_singleton _),
        Measure.dirac_apply' _ (measurableSet_singleton _)]
      have hle_exp : ∀ x : ℝ, (Real.exp x / (Real.exp x + Real.exp (-x))) ≤
          Real.exp x * (2⁻¹ : ℝ) := fun x ↦ by
        rw [div_eq_mul_inv, mul_le_mul_iff_right₀ (Real.exp_pos x)]
        exact inv_anti₀ (by norm_num) (exp_add_exp_neg_ge_two x)
      cases hst : σ t
      · have htrue : ({false} : Set Bool).indicator (1 : Bool → ℝ≥0∞) true = 0 := by simp
        have hfalse : ({false} : Set Bool).indicator (1 : Bool → ℝ≥0∞) false = 1 := by simp
        rw [htrue, hfalse, mul_zero, zero_add, mul_one,
          ENNReal.toReal_ofReal (sub_nonneg.mpr (hw1 t)), h1w t]
        have h := hle_exp (-(lam * r t))
        rw [neg_neg, add_comm (Real.exp (-(lam * r t))) _] at h
        simpa [X, hst] using h
      · have htrue : ({true} : Set Bool).indicator (1 : Bool → ℝ≥0∞) true = 1 := by simp
        have hfalse : ({true} : Set Bool).indicator (1 : Bool → ℝ≥0∞) false = 0 := by simp
        rw [htrue, hfalse, mul_one, mul_zero, add_zero, ENNReal.toReal_ofReal (hw0 t)]
        simpa [w, X, hst] using hle_exp (lam * r t)
    have hP_eval : P_bool.real {σ} = ∏ _t : Fin m, (2⁻¹ : ℝ) := by
      rw [measureReal_def, hsingP, ENNReal.toReal_prod]
      refine Finset.prod_congr rfl fun t _ ↦ ?_
      rw [uniformOn_univ]
      cases σ t <;> simp
    rw [measureReal_def, hsingQ, ENNReal.toReal_prod, hP_eval,
      show S σ = ∑ t : Fin m, X t σ from rfl, Finset.mul_sum, Real.exp_sum,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ ENNReal.toReal_nonneg) (fun t _ ↦ hqt_le t)
  have hP_bool_lb : (1 / 2 : ℝ) * Real.exp (-19520 * (m : ℝ) / k) ≤
      P_bool.real {σ | (m : ℝ) ≤ S σ} := by
    let Ef : Finset (Fin m → Bool) := Finset.univ.filter fun σ ↦ σ ∈ E
    have hEf : (Ef : Set (Fin m → Bool)) = ⋃ σ ∈ Ef, ({σ} : Set (Fin m → Bool)) := by
      ext; simp
    have hsum_meas : ∀ (M : Measure (Fin m → Bool)) [IsFiniteMeasure M],
        M.real (Ef : Set (Fin m → Bool)) = ∑ σ ∈ Ef, M.real {σ} := fun M _ ↦ by
      rw [measureReal_def, hEf,
        measure_biUnion_finset (fun _ _ _ _ h ↦ Set.disjoint_singleton.mpr h)
          (fun _ _ ↦ measurableSet_singleton _),
        ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top M _)]
      rfl
    have hQE : Q.real E = ∑ σ ∈ Ef, Q.real {σ} := by
      rw [show E = (Ef : Set (Fin m → Bool)) by ext; simp [Ef]]; exact hsum_meas Q
    have hPE : P_bool.real E = ∑ σ ∈ Ef, P_bool.real {σ} := by
      rw [show E = (Ef : Set (Fin m → Bool)) by ext; simp [Ef]]; exact hsum_meas P_bool
    have hQ_le : Q.real E ≤ Real.exp (19520 * (m : ℝ) / k) * P_bool.real E := by
      rw [hQE, hPE, Finset.mul_sum]
      refine Finset.sum_le_sum fun σ hσ ↦ ?_
      have hσE : (m : ℝ) ≤ S σ ∧ S σ ≤ 61 * (m : ℝ) := (Finset.mem_filter.mp hσ).2
      have hexp : Real.exp (lam * S σ) ≤ Real.exp (19520 * (m : ℝ) / k) := by
        refine Real.exp_le_exp.mpr ?_
        have h1 : lam * S σ ≤ lam * (61 * (m : ℝ)) :=
          mul_le_mul_of_nonneg_left hσE.2 hlam_pos.le
        exact h1.trans_eq (by dsimp [lam]; ring)
      exact (hQ_pt σ).trans (mul_le_mul_of_nonneg_right hexp measureReal_nonneg)
    have hE_sub : P_bool.real E ≤ P_bool.real {σ | (m : ℝ) ≤ S σ} :=
      measureReal_mono (fun _ hσ ↦ hσ.1) (measure_ne_top _ _)
    calc (1 / 2 : ℝ) * Real.exp (-19520 * (m : ℝ) / k)
        = (1 / 2 : ℝ) * (Real.exp (19520 * (m : ℝ) / k))⁻¹ := by
            rw [← Real.exp_neg]; congr 2; ring
      _ ≤ Q.real E * (Real.exp (19520 * (m : ℝ) / k))⁻¹ :=
            mul_le_mul_of_nonneg_right hQ_mid (by positivity)
      _ ≤ P_bool.real E := (mul_inv_le_iff₀ (Real.exp_pos _)).mpr (by linarith [hQ_le])
      _ ≤ P_bool.real {σ | (m : ℝ) ≤ S σ} := hE_sub
  have hP_eq : P_bool.real {σ | (m : ℝ) ≤ S σ} =
      (muCol m).real {col : Fin m → ℝ | (m : ℝ) ≤ ∑ t : Fin m, r t * (2 * col t - 1)} := by
    have hm_col : MeasurableSet
        {col : Fin m → ℝ | (m : ℝ) ≤ ∑ t : Fin m, r t * (2 * col t - 1)} :=
      measurableSet_le measurable_const (Finset.measurable_sum Finset.univ fun t _ ↦
        measurable_const.mul ((measurable_const.mul (measurable_pi_apply t)).sub
          measurable_const))
    rw [← muCol_eq_map_boolHalf m, measureReal_def, measureReal_def,
      Measure.map_apply (measurable_of_finite _) hm_col]
    congr 2; ext σ
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, S, X]
    have hsum : (∑ t : Fin m, r t * (if σ t then (1 : ℝ) else -1)) =
        ∑ t : Fin m, r t * (2 * (if σ t then (1 : ℝ) else 0) - 1) :=
      Finset.sum_congr rfl fun t _ ↦ by cases σ t <;> norm_num
    rw [hsum]
  exact hP_eq ▸ hP_bool_lb

end TiltedRademacher

section LSEFailureProof

private lemma lseObjective_lt_of_rademacher {m n : ℕ} {D : Finset (Fin n)} {i₀ j : Fin n}
    (hm1 : 1 ≤ m) (hi₀ : i₀ ∈ D) (hj : j ∉ D)
    (ω : (Fin m → D → ℝ) × Matrix (Fin m) (Fin n) ℝ)
    (aDc : {j : Fin n // j ∉ D} → Fin m → ℝ)
    (hA_D : ∀ t d, ω.1 t d = 0 ∨ ω.1 t d = 1)
    (hcol : ∀ t, aDc ⟨j, hj⟩ t = 0 ∨ aDc ⟨j, hj⟩ t = 1)
    (hW : |∑ t : Fin m, (1 - 2 * ω.1 t ⟨i₀, hi₀⟩) * rVec D ω t| ≤ (m : ℝ) / 4)
    (hS : (m : ℝ) ≤ ∑ t : Fin m, rVec D ω t * (2 * aDc ⟨j, hj⟩ t - 1)) :
    let A := combineMat D ω.1 aDc
    let D' := insert j (D.erase i₀)
    lseObjective (1 - (halfUnitInterval : ℝ)) A (zChannelObs A ω.2 D) D' <
      lseObjective (1 - (halfUnitInterval : ℝ)) A (zChannelObs A ω.2 D) D := by
  intro A D'
  have hc : 1 - (halfUnitInterval : ℝ) = 1 / 2 := by rw [coe_halfUnitInterval]; norm_num
  rw [hc]
  let y : Fin m → ℝ := zChannelObs A ω.2 D
  have hdiff : lseObjective (1 / 2) A y D - lseObjective (1 / 2) A y D' =
      (∑ t : Fin m, (A *ᵥ supportVec D' - A *ᵥ supportVec D) t *
        (y t - (1 / 2) * (A *ᵥ supportVec D) t)) -
      (1 / 4 : ℝ) * ∑ t : Fin m, ((A *ᵥ supportVec D' - A *ᵥ supportVec D) t) ^ 2 := by
    simp only [lseObjective_def, ← Finset.sum_sub_distrib, Finset.mul_sum, Pi.sub_apply]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    ring
  have hsub_entry : ∀ t : Fin m,
      (A *ᵥ supportVec D' - A *ᵥ supportVec D) t = aDc ⟨j, hj⟩ t - ω.1 t ⟨i₀, hi₀⟩ := fun t ↦ by
    rw [Pi.sub_apply, mulVec_supportVec_sub_apply]
    have hD'_sub : D' \ D = {j} := by
      ext x
      simp only [D', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | ⟨_, hxD⟩, hnx⟩
        · rfl
        · exact False.elim (hnx hxD)
      · rintro rfl; exact ⟨Or.inl rfl, hj⟩
    have hD_sub : D \ D' = {i₀} := by
      ext x
      simp only [D', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
      constructor
      · rintro ⟨hxD, hnot⟩
        by_contra hxi
        exact hnot (Or.inr ⟨hxi, hxD⟩)
      · rintro rfl
        refine ⟨hi₀, ?_⟩
        rintro (rfl | ⟨hne, _⟩)
        · exact hj hi₀
        · exact hne rfl
    rw [hD'_sub, hD_sub, Finset.sum_singleton, Finset.sum_singleton]
    simp only [A, combineMat_apply, hj, ↓reduceDIte, hi₀]
  have hy_res : ∀ t : Fin m, y t - (1 / 2) * (A *ᵥ supportVec D) t = rVec D ω t := fun t ↦ by
    simp only [y, zChannelObs_apply, mulVec_supportVec_apply, rVec_def]
    rw [← Finset.sum_coe_sort D fun s ↦ A t s * ω.2 t s,
      ← Finset.sum_coe_sort D fun s ↦ A t s, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    have hAt : A t d.1 = ω.1 t d := by simp [A, combineMat_apply, d.2]
    rw [hAt]; ring
  have hsq_m : ∑ t : Fin m, ((A *ᵥ supportVec D' - A *ᵥ supportVec D) t) ^ 2 ≤ (m : ℝ) := by
    have hterm : ∀ t : Fin m, ((A *ᵥ supportVec D' - A *ᵥ supportVec D) t) ^ 2 ≤ 1 := fun t ↦ by
      rw [hsub_entry t]
      rcases hA_D t ⟨i₀, hi₀⟩ with h | h <;> rcases hcol t with k0 | k0 <;> simp [h, k0]
    exact (Finset.sum_le_sum fun t _ ↦ hterm t).trans_eq (by simp)
  have hsum_lin : ∑ t : Fin m, (A *ᵥ supportVec D' - A *ᵥ supportVec D) t *
        (y t - (1 / 2) * (A *ᵥ supportVec D) t) =
      (1 / 2) * (∑ t : Fin m, (1 - 2 * ω.1 t ⟨i₀, hi₀⟩) * rVec D ω t) +
        (1 / 2) * (∑ t : Fin m, rVec D ω t * (2 * aDc ⟨j, hj⟩ t - 1)) := by
    simp_rw [hsub_entry, hy_res]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_; ring
  have hW_lb : -(m : ℝ) / 4 ≤ ∑ t : Fin m, (1 - 2 * ω.1 t ⟨i₀, hi₀⟩) * rVec D ω t := by
    linarith [(abs_le.mp hW).1]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  linarith

private lemma zchannel_lse_error_ge_half_of_bounds {m n k : ℕ} (hm160 : 160 ≤ m)
    (hk_big : 3276800 ≤ k) (hmk : 16 * k ≤ m)
    (htail : Real.log 4 ≤
      (1 / 2 : ℝ) * Real.exp (-19520 * (m : ℝ) / k) * ((n - k : ℕ) : ℝ))
    {D : Finset (Fin n)} (hD : D ∈ sparseSubsets n k)
    {dec : Matrix (Fin m) (Fin n) ℝ → (Fin m → ℝ) → Finset (Fin n)}
    (hdec_meas : Measurable
      (fun q : Matrix (Fin m) (Fin n) ℝ × (Fin m → ℝ) ↦ dec q.1 q.2))
    (hdec_lse : ∀ A, IsLSEMinimizer m n k (1 - (halfUnitInterval : ℝ)) A (dec A)) :
    (1 / 2 : ℝ) ≤
      ((bernoulliMatrixMeasure m n).prod (zChannelNoiseMeasure m n halfUnitInterval)).real
        {q | dec q.1 (zChannelObs q.1 q.2 D) ≠ D} := by
  have hD_card : D.card = k := mem_sparseSubsets_iff.mp hD
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < D.card)
  let P_joint := (bernoulliMatrixMeasure m n).prod (zChannelNoiseMeasure m n halfUnitInterval)
  let Err : Set (Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ) :=
    {q | dec q.1 (zChannelObs q.1 q.2 D) ≠ D}
  have hErr_meas : MeasurableSet Err :=
    (hdec_meas.comp (measurable_fst.prodMk (measurable_zChannelObs D)))
      (measurableSet_singleton D).compl
  let F : ((Fin m → D → ℝ) × Matrix (Fin m) (Fin n) ℝ) × ({j : Fin n // j ∉ D} → Fin m → ℝ) →
      Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ :=
    fun q ↦ (combineMat D q.1.1 q.2, q.1.2)
  have mF : Measurable F :=
    ((measurable_combineMat D).comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
      (measurable_snd.comp measurable_fst)
  have hmap_real : P_joint.real Err = ((muEnv m n D).prod (muCols m D)).real (F ⁻¹' Err) := by
    rw [show P_joint = ((muEnv m n D).prod (muCols m D)).map F from
      (map_prod_combineMat m n D).symm, measureReal_def, Measure.map_apply mF hErr_meas]; rfl
  let S₁ : Set (((Fin m → D → ℝ) × Matrix (Fin m) (Fin n) ℝ) ×
      ({j : Fin n // j ∉ D} → Fin m → ℝ)) :=
    {q | q.1 ∈ goodEnv (m := m) k D i₀ ∧
      ∃ j : {j : Fin n // j ∉ D}, (m : ℝ) ≤ ∑ t : Fin m, rVec D q.1 t * (2 * q.2 j t - 1)}
  have hS₁_meas : MeasurableSet S₁ := by
    rw [show S₁ = (Prod.fst ⁻¹' goodEnv (m := m) k D i₀) ∩
        ⋃ j : {j : Fin n // j ∉ D},
          {q : ((Fin m → D → ℝ) × Matrix (Fin m) (Fin n) ℝ) ×
              ({j : Fin n // j ∉ D} → Fin m → ℝ) |
            (m : ℝ) ≤ ∑ t : Fin m, rVec D q.1 t * (2 * q.2 j t - 1)} by
      ext q; simp [S₁]]
    refine ((measurableSet_goodEnv D i₀).preimage measurable_fst).inter ?_
    refine MeasurableSet.iUnion fun j ↦ measurableSet_le measurable_const ?_
    exact Finset.measurable_sum Finset.univ fun t _ ↦
      Measurable.mul ((measurable_rVec D t).comp measurable_fst) (by fun_prop)
  have hae_D : ∀ᵐ ω ∂muEnv m n D, ∀ (t : Fin m) (d : D), ω.1 t d = 0 ∨ ω.1 t d = 1 := by
    rw [muEnv_def]
    exact (measurePreserving_fst
      (ν := zChannelNoiseMeasure m n halfUnitInterval)).quasiMeasurePreserving.ae
      (ae_muMatD_zero_one D)
  have h_ae_sub : ∀ᵐ q ∂((muEnv m n D).prod (muCols m D)), q ∈ S₁ → q ∈ F ⁻¹' Err := by
    filter_upwards [(measurePreserving_fst (ν := muCols m D)).quasiMeasurePreserving.ae hae_D,
      (measurePreserving_snd (μ := muEnv m n D)).quasiMeasurePreserving.ae
        (ae_muCols_zero_one D)] with q hA_D hA_Dc hqS₁
    rcases hqS₁ with ⟨hq_env, j, hj_sum⟩
    have hW_sqrt : |∑ t : Fin m, (1 - 2 * q.1.1 t ⟨i₀, hi₀⟩) * rVec D q.1 t| ≤
        Real.sqrt ((m : ℝ) * k) :=
      ((mem_goodEnv_iff hi₀).mp hq_env).2.2.2
    have hsqrt_le : Real.sqrt ((m : ℝ) * k) ≤ (m : ℝ) / 4 := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      rw [div_pow, le_div_iff₀ (by norm_num)]; norm_num
      exact_mod_cast (by nlinarith : m * k * 16 ≤ m ^ 2)
    have hlt := lseObjective_lt_of_rademacher (by omega : 1 ≤ m) hi₀ j.2 q.1 q.2
      hA_D (fun t ↦ hA_Dc j t) (hW_sqrt.trans hsqrt_le) hj_sum
    let D' := insert j.1 (D.erase i₀)
    have hD'_mem : D' ∈ sparseSubsets n k := by
      rw [mem_sparseSubsets_iff, Finset.card_insert_of_notMem (fun h ↦
        j.2 (Finset.mem_erase.mp h).2), Finset.card_erase_of_mem hi₀]
      omega
    intro hEq
    have hle := ((isLSEMinimizer_iff _ _ _ _ _ _).mp (hdec_lse (combineMat D q.1.1 q.2))).2
      (zChannelObs (combineMat D q.1.1 q.2) q.1.2 D) |>.2 D' hD'_mem
    change dec (combineMat D q.1.1 q.2) (zChannelObs (combineMat D q.1.1 q.2) q.1.2 D) = D at hEq
    rw [hEq] at hle
    linarith
  have hS₁_le : ((muEnv m n D).prod (muCols m D)).real S₁ ≤ P_joint.real Err := by
    rw [hmap_real, measureReal_def, measureReal_def]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae h_ae_sub)
  have hprod_int : ((muEnv m n D).prod (muCols m D)).real S₁ =
      ∫ ω, (muCols m D).real (Prod.mk ω ⁻¹' S₁) ∂muEnv m n D := by
    have hm : Measurable (fun ω ↦ (muCols m D).real (Prod.mk ω ⁻¹' S₁)) :=
      (measurable_measure_prodMk_left hS₁_meas).ennreal_toReal
    have hint : Integrable (fun ω ↦ (muCols m D).real (Prod.mk ω ⁻¹' S₁)) (muEnv m n D) :=
      Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun _ ↦ by
        rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
    have hof : ENNReal.ofReal (∫ ω, (muCols m D).real (Prod.mk ω ⁻¹' S₁) ∂muEnv m n D) =
        ((muEnv m n D).prod (muCols m D)) S₁ := by
      rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ measureReal_nonneg),
        Measure.prod_apply hS₁_meas]
      exact lintegral_congr fun ω ↦ by
        rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [measureReal_def, ← hof, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ measureReal_nonneg)]
  have hcol_lb : ∀ ω ∈ goodEnv (m := m) k D i₀,
      (3 / 4 : ℝ) ≤ (muCols m D).real (Prod.mk ω ⁻¹' S₁) := fun ω hω ↦ by
    let Tω : Set (Fin m → ℝ) := {col | (m : ℝ) ≤ ∑ t : Fin m, rVec D ω t * (2 * col t - 1)}
    have hTω_meas : MeasurableSet Tω := measurableSet_le measurable_const
      (Finset.measurable_sum Finset.univ fun t _ ↦ measurable_const.mul
        ((measurable_const.mul (measurable_pi_apply t)).sub measurable_const))
    have hcomp_eq : (Prod.mk ω ⁻¹' S₁)ᶜ = Set.univ.pi fun _ : {j : Fin n // j ∉ D} ↦ Tωᶜ := by
      ext aDc
      simp only [Set.mem_compl_iff, Set.mem_preimage, S₁, Set.mem_ofPred_eq, hω, true_and,
        not_exists, not_le, Set.mem_pi, Set.mem_univ, true_implies, Tω]
    have hcard_c : Fintype.card {j : Fin n // j ∉ D} = n - k := by
      rw [Fintype.card_subtype, Finset.filter_not]
      simp [Finset.card_sdiff, hD_card]
    have hpi : (muCols m D).real (Prod.mk ω ⁻¹' S₁)ᶜ = (1 - (muCol m).real Tω) ^ (n - k) := by
      rw [hcomp_eq, measureReal_def, muCols_def, Measure.pi_pi, Finset.prod_const,
        Finset.card_univ, hcard_c, ENNReal.toReal_pow, ← measureReal_def,
        probReal_compl_eq_one_sub hTω_meas]
    have hω' := (mem_goodEnv_iff hi₀).mp hω
    have htail_ω := rademacher_tail_lower_bound (by omega : 1 ≤ m) hk_big hmk
      hω'.1 hω'.2.1 hω'.2.2.1
    set q_lb : ℝ := (1 / 2 : ℝ) * Real.exp (-19520 * (m : ℝ) / k)
    have h1_le : 1 - (muCol m).real Tω ≤ Real.exp (-q_lb) :=
      (sub_le_sub_left htail_ω 1).trans (by linarith [Real.add_one_le_exp (-q_lb)])
    have h0_le : 0 ≤ 1 - (muCol m).real Tω := sub_nonneg.mpr measureReal_le_one
    have hpow_le : (1 - (muCol m).real Tω) ^ (n - k) ≤ 1 / 4 := by
      calc (1 - (muCol m).real Tω) ^ (n - k)
          ≤ (Real.exp (-q_lb)) ^ (n - k) := pow_le_pow_left₀ h0_le h1_le _
        _ = Real.exp (-(((n - k : ℕ) : ℝ) * q_lb)) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ Real.exp (-Real.log 4) := Real.exp_le_exp.mpr (by linarith [htail])
        _ = 1 / 4 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
    have hm_pre : MeasurableSet (Prod.mk ω ⁻¹' S₁) := hS₁_meas.preimage measurable_prodMk_left
    rw [probReal_compl_eq_one_sub hm_pre] at hpi
    linarith
  have hind_le : ∀ ω, (goodEnv (m := m) k D i₀).indicator (fun _ ↦ (3 / 4 : ℝ)) ω ≤
      (muCols m D).real (Prod.mk ω ⁻¹' S₁) := fun ω ↦ by
    by_cases hω : ω ∈ goodEnv (m := m) k D i₀
    · simp only [Set.indicator_of_mem hω]; exact hcol_lb ω hω
    · simp only [Set.indicator_of_notMem hω]; exact measureReal_nonneg
  have hm_cols : Integrable (fun ω ↦ (muCols m D).real (Prod.mk ω ⁻¹' S₁)) (muEnv m n D) :=
    Integrable.of_bound
      ((measurable_measure_prodMk_left hS₁_meas).ennreal_toReal).aestronglyMeasurable 1
      (ae_of_all _ fun _ ↦ by rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  have hint_ind : ∫ ω, (goodEnv (m := m) k D i₀).indicator (fun _ ↦ (3 / 4 : ℝ)) ω ∂muEnv m n D =
      (muEnv m n D).real (goodEnv (m := m) k D i₀) * (3 / 4 : ℝ) := by
    rw [integral_indicator (measurableSet_goodEnv D i₀), setIntegral_const, smul_eq_mul]
  have hhalf_le : (1 / 2 : ℝ) ≤ (muEnv m n D).real (goodEnv (m := m) k D i₀) * (3 / 4 : ℝ) := by
    linarith [prob_goodEnv_ge hD (by omega) hm160 hi₀]
  refine hhalf_le.trans (hint_ind.symm.trans_le ?_)
  refine (integral_mono ((integrable_const _).indicator (measurableSet_goodEnv D i₀)) hm_cols
    hind_le).trans (hprod_int.symm.trans_le hS₁_le)

private lemma log_nat_le_rpow_eventually {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n : ℕ in atTop, Real.log (n : ℝ) ≤ (n : ℝ) ^ r := by
  have ho : ∀ᶠ n : ℕ in atTop, ‖Real.log (n : ℝ)‖ ≤ 1 * ‖(n : ℝ) ^ r‖ :=
    tendsto_natCast_atTop_atTop.eventually ((_root_.isLittleO_log_rpow_atTop hr).bound zero_lt_one)
  have hlog : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  filter_upwards [ho, hlog, eventually_ge_atTop 1] with n h1 h2 hn1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  rw [Real.norm_of_nonneg (zero_le_one.trans h2), one_mul,
    Real.norm_of_nonneg (Real.rpow_pos_of_pos hn_pos r).le] at h1
  exact h1

/-- **Boundary counterexample to unrestricted sublinear Z-channel LSE achievability**
(`thm:ZchannelQGT` item 1, `main.tex:383-395`; Table 1 Row 10, `main.tex:174, 924-926`):
at `p = 1 / 2` and the growing sublinear sparsity `k(n) = ⌊n / log n⌋` (`k(n) → ∞`,
`k(n) / n → 0`, and `n^θ < k(n)` eventually for every `θ ∈ (0, 1)`), for every `C > 0` and
`m(n) = ⌈C k(n) log(n / k(n)) / log(1 + 2 C_p)⌉`, every measurable LSE decoder incurs worst-case
and support-wise recovery error probability at least `1 / 2` eventually. -/
theorem refute_zchannel_lse_sublinear :
    let p : unitInterval := halfUnitInterval
    let k : ℕ → ℕ := fun n ↦ Nat.floor ((n : ℝ) / Real.log n)
    (0 < (p : ℝ) ∧ (p : ℝ) < 1) ∧
    Tendsto k atTop atTop ∧
    Tendsto (fun n ↦ (k n : ℝ) / n) atTop (𝓝 0) ∧
    (∀ θ ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ θ < (k n : ℝ)) ∧
    ∀ C : ℝ, 0 < C →
      let m : ℕ → ℕ := fun n ↦
        Nat.ceil (C * ((k n : ℝ) * Real.log ((n : ℝ) / k n) /
          Real.log (1 + 2 * zChannelCp (p : ℝ))))
      (∀ᶠ n : ℕ in atTop,
        C * ((k n : ℝ) * Real.log ((n : ℝ) / k n) /
          Real.log (1 + 2 * zChannelCp (p : ℝ))) ≤ (m n : ℝ)) ∧
      (∀ {dec : ∀ n, Matrix (Fin (m n)) (Fin n) ℝ → (Fin (m n) → ℝ) → Finset (Fin n)},
        (∀ n, Measurable
          (fun q : Matrix (Fin (m n)) (Fin n) ℝ × (Fin (m n) → ℝ) ↦ dec n q.1 q.2)) →
        (∀ᶠ n : ℕ in atTop, ∀ A,
          IsLSEMinimizer (m n) n (k n) (1 - (p : ℝ)) A (dec n A)) →
        (∀ᶠ n : ℕ in atTop, ∀ D ∈ sparseSubsets n (k n),
          (1 / 2 : ℝ) ≤ ((bernoulliMatrixMeasure (m n) n).prod
            (zChannelNoiseMeasure (m n) n p)).real
              {q | dec n q.1 (zChannelObs q.1 q.2 D) ≠ D}) ∧
        ¬ Tendsto (fun n ↦
          ⨆ D ∈ sparseSubsets n (k n),
            ((bernoulliMatrixMeasure (m n) n).prod
              (zChannelNoiseMeasure (m n) n p)).real
              {q | dec n q.1 (zChannelObs q.1 q.2 D) ≠ D}) atTop (𝓝 0) ∧
        ∀ D_seq : ∀ n, Finset (Fin n),
          (∀ᶠ n : ℕ in atTop, D_seq n ∈ sparseSubsets n (k n)) →
          ¬ Tendsto (fun n ↦
            ((bernoulliMatrixMeasure (m n) n).prod
              (zChannelNoiseMeasure (m n) n p)).real
              {q | dec n q.1 (zChannelObs q.1 q.2 (D_seq n)) ≠ D_seq n}) atTop (𝓝 0)) := by
  intro p k
  have hp01 : 0 < (p : ℝ) ∧ (p : ℝ) < 1 := by
    dsimp [p]; rw [coe_halfUnitInterval]; exact ⟨by norm_num, by norm_num⟩
  have hcp_half : zChannelCp (p : ℝ) = 1 / 2 := by
    dsimp [p]; rw [coe_halfUnitInterval, zChannelCp_half]
  have hlog2_eq : Real.log (1 + 2 * zChannelCp (p : ℝ)) = Real.log 2 := by
    rw [hcp_half]; norm_num
  have hlog_atTop : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hdiv_ge_sqrt : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) / Real.log n := by
    filter_upwards [log_nat_le_rpow_eventually (by norm_num : (0 : ℝ) < 1 / 2),
      hlog_atTop.eventually_gt_atTop 0, eventually_ge_atTop 1] with n hlog_le hlog_pos hn1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    rw [le_div_iff₀ hlog_pos]
    calc (n : ℝ) ^ (1 / 2 : ℝ) * Real.log n
        ≤ (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left hlog_le (Real.rpow_nonneg hn_pos.le _)
      _ = (n : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
  have hdiv_atTop : Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log n) atTop atTop :=
    tendsto_atTop_mono' atTop hdiv_ge_sqrt
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop)
  have hk_atTop : Tendsto k atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun M ↦ eventually_atTop.mp ?_
    filter_upwards [hdiv_atTop.eventually_ge_atTop (M : ℝ)] with n hn
    exact Nat.le_floor hn
  have hk_div_n : Tendsto (fun n ↦ (k n : ℝ) / n) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_inv_atTop_zero.comp hlog_atTop) (Eventually.of_forall fun _ ↦ by positivity) ?_
    filter_upwards [hlog_atTop.eventually_gt_atTop 0, eventually_ge_atTop 1] with n hlog_pos hn1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hk_le : (k n : ℝ) ≤ (n : ℝ) / Real.log n := Nat.floor_le (div_nonneg hn_pos.le hlog_pos.le)
    calc (k n : ℝ) / n ≤ ((n : ℝ) / Real.log n) / n := div_le_div_of_nonneg_right hk_le hn_pos.le
      _ = (Real.log n)⁻¹ := by field_simp [hn_pos.ne', hlog_pos.ne']
  have hk_gt_rpow : ∀ θ ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ θ < (k n : ℝ) := by
    intro θ hθ
    have hr : 0 < (1 - θ) / 2 := by linarith [hθ.2]
    have hdiff_atTop : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((1 - θ) / 2) - 3) atTop atTop :=
      ((tendsto_rpow_atTop hr).comp tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds
    filter_upwards [log_nat_le_rpow_eventually hr, hlog_atTop.eventually_gt_atTop 0,
      hdiff_atTop.eventually_gt_atTop 0, eventually_ge_atTop 1] with n hlog_le hlog_pos hdiff hn1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hr1 : 1 ≤ (n : ℝ) ^ θ := Real.one_le_rpow (by exact_mod_cast hn1) hθ.1.le
    have hmul : (n : ℝ) ^ θ + 2 ≤ (n : ℝ) ^ θ * (n : ℝ) ^ ((1 - θ) / 2) := by nlinarith
    have hrp : (n : ℝ) ^ θ * (n : ℝ) ^ ((1 - θ) / 2) * Real.log n ≤
        (n : ℝ) ^ θ * ((n : ℝ) ^ ((1 - θ) / 2) * (n : ℝ) ^ ((1 - θ) / 2)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_le (by positivity))
        (by positivity)
    have hexp_eq : (n : ℝ) ^ θ * ((n : ℝ) ^ ((1 - θ) / 2) * (n : ℝ) ^ ((1 - θ) / 2)) = n := by
      rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
      convert Real.rpow_one (n : ℝ) using 2; ring
    have hlt : (n : ℝ) ^ θ + 1 < (n : ℝ) / Real.log n := by
      rw [lt_div_iff₀ hlog_pos]
      calc ((n : ℝ) ^ θ + 1) * Real.log n
          < ((n : ℝ) ^ θ + 2) * Real.log n := by nlinarith [hlog_pos]
        _ ≤ ((n : ℝ) ^ θ * (n : ℝ) ^ ((1 - θ) / 2)) * Real.log n :=
            mul_le_mul_of_nonneg_right hmul hlog_pos.le
        _ ≤ (n : ℝ) := hrp.trans_eq hexp_eq
    linarith [Nat.lt_floor_add_one ((n : ℝ) / Real.log n)]
  refine ⟨hp01, hk_atTop, hk_div_n, hk_gt_rpow, fun C hC ↦ ?_⟩
  intro m
  refine ⟨Eventually.of_forall fun _ ↦ Nat.le_ceil _, fun {dec} hdec_meas hdec_lse ↦ ?_⟩
  have h_n_div_k_ge : ∀ᶠ n : ℕ in atTop, Real.log (n : ℝ) ≤ (n : ℝ) / k n := by
    filter_upwards [hk_atTop.eventually_ge_atTop 1, hlog_atTop.eventually_gt_atTop 0] with n hk1
        hlog_pos
    have hk_pos : (0 : ℝ) < k n := Nat.cast_pos.mpr hk1
    have hk_le : (k n : ℝ) ≤ (n : ℝ) / Real.log n := Nat.floor_le (by positivity)
    exact (le_div_iff₀ hk_pos).mpr (by
      calc Real.log n * (k n : ℝ) ≤ Real.log n * ((n : ℝ) / Real.log n) :=
            mul_le_mul_of_nonneg_left hk_le hlog_pos.le
        _ = (n : ℝ) := by field_simp [hlog_pos.ne'])
  have h16k_le_m : ∀ᶠ n : ℕ in atTop, 16 * k n ≤ m n := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    filter_upwards [h_n_div_k_ge, hlog_atTop.eventually_ge_atTop (Real.exp (16 * Real.log 2 / C))]
      with n hdiv hlog_big
    have hlog_div : 16 * Real.log 2 / C ≤ Real.log ((n : ℝ) / k n) := by
      have h1 : 16 * Real.log 2 / C ≤ Real.log (Real.log (n : ℝ)) := by
        rw [← Real.log_exp (16 * Real.log 2 / C)]
        exact Real.log_le_log (Real.exp_pos _) hlog_big
      exact h1.trans (Real.log_le_log (lt_of_lt_of_le (Real.exp_pos _) hlog_big) hdiv)
    have hm_real : 16 * (k n : ℝ) ≤ (m n : ℝ) := by
      have h1 : 16 ≤ C * Real.log ((n : ℝ) / k n) / Real.log 2 := by
        rw [le_div_iff₀ hlog2_pos]
        calc 16 * Real.log 2 = C * (16 * Real.log 2 / C) := by field_simp [hC.ne']
          _ ≤ C * Real.log ((n : ℝ) / k n) := mul_le_mul_of_nonneg_left hlog_div hC.le
      have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (k n))
      have h3 : (k n : ℝ) * (C * Real.log ((n : ℝ) / k n) / Real.log 2) =
          C * ((k n : ℝ) * Real.log ((n : ℝ) / k n) /
            Real.log (1 + 2 * zChannelCp (p : ℝ))) := by
        rw [hlog2_eq]; ring
      exact (by linarith : 16 * (k n : ℝ) ≤ (k n : ℝ) * 16).trans ((h2.trans_eq h3).trans
        (Nat.le_ceil _))
    exact_mod_cast hm_real
  have htail_ev : ∀ᶠ n : ℕ in atTop,
      Real.log 4 ≤ (1 / 2 : ℝ) * Real.exp (-19520 * (m n : ℝ) / k n) * ((n - k n : ℕ) : ℝ) := by
    let A_c : ℝ := 19520 * C / Real.log 2
    let N_c : ℕ := Nat.ceil A_c
    let B_c : ℝ := 19520 * (C + 1)
    let r : ℝ := (1 : ℝ) / (N_c + 1)
    have hr_pos : 0 < r := by dsimp [r]; positivity
    have hcoeff_pos : 0 < (1 / 4 : ℝ) * Real.exp (-B_c) := by positivity
    have hgrow := ((tendsto_rpow_atTop hr_pos).comp tendsto_natCast_atTop_atTop).const_mul_atTop
      hcoeff_pos
    filter_upwards [hk_atTop.eventually_ge_atTop 1, hdiv_atTop.eventually_ge_atTop 2,
      hk_div_n.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      hlog_atTop.eventually_ge_atTop (Real.exp 1), log_nat_le_rpow_eventually hr_pos,
      hgrow.eventually_ge_atTop (Real.log 4), eventually_ge_atTop 1]
      with n hk1 hdiv2 hkn_half hlog_e hlog_rpow hbig hn1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hk_pos : (0 : ℝ) < k n := Nat.cast_pos.mpr hk1
    have hlog_ge1 : 1 ≤ Real.log (n : ℝ) :=
      le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hlog_e
    have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
    have hk_lb : (n : ℝ) / (2 * Real.log n) ≤ (k n : ℝ) := by
      have : (n : ℝ) / Real.log n - 1 ≤ (k n : ℝ) :=
        sub_le_iff_le_add.mpr (Nat.lt_floor_add_one _).le
      have : (1 : ℝ) ≤ (n : ℝ) / (2 * Real.log n) := by
        rw [one_le_div (by positivity)]; linarith [(le_div_iff₀ hlog_pos).mp hdiv2]
      rw [show (n : ℝ) / (2 * Real.log n) = (n : ℝ) / Real.log n - (n : ℝ) / (2 * Real.log n) by
        ring]
      linarith
    have hdiv_ub : (n : ℝ) / k n ≤ 2 * Real.log n := by
      rw [div_le_iff₀ hk_pos]
      have := mul_le_mul_of_nonneg_right hk_lb (by positivity : 0 ≤ 2 * Real.log n)
      calc (n : ℝ) = (n : ℝ) / (2 * Real.log n) * (2 * Real.log n) := by
            field_simp [hlog_pos.ne']
        _ ≤ (k n : ℝ) * (2 * Real.log n) := this
        _ = 2 * Real.log n * (k n : ℝ) := by ring
    have hk_le_half_n : (k n : ℝ) ≤ (1 / 2 : ℝ) * n := by
      simpa using (div_le_iff₀ hn_pos).mp hkn_half
    have hkn_nat : k n ≤ n := by exact_mod_cast (by linarith : (k n : ℝ) ≤ n)
    have hsub_ge : (1 / 2 : ℝ) * n ≤ ((n - k n : ℕ) : ℝ) := by
      rw [Nat.cast_sub hkn_nat]; linarith
    have hlog_nk_pos : 0 < Real.log ((n : ℝ) / k n) :=
      Real.log_pos ((one_lt_div hk_pos).mpr (by linarith))
    have hm_ub : (m n : ℝ) ≤ C * ((k n : ℝ) * Real.log ((n : ℝ) / k n) / Real.log 2) + 1 := by
      have harg_nn : 0 ≤ C * ((k n : ℝ) * Real.log ((n : ℝ) / k n) /
          Real.log (1 + 2 * zChannelCp (p : ℝ))) := by
        rw [hlog2_eq]; exact mul_nonneg hC.le (div_nonneg (mul_nonneg hk_pos.le hlog_nk_pos.le)
          (Real.log_pos (by norm_num)).le)
      exact (Nat.ceil_lt_add_one harg_nn).le.trans_eq (by rw [hlog2_eq])
    have hlog_nk_ub : Real.log ((n : ℝ) / k n) ≤ Real.log 2 + Real.log (Real.log n) := by
      calc Real.log ((n : ℝ) / k n)
          ≤ Real.log (2 * Real.log n) := Real.log_le_log (div_pos hn_pos hk_pos) hdiv_ub
        _ = Real.log 2 + Real.log (Real.log n) := Real.log_mul (by norm_num) hlog_pos.ne'
    have hexp_arg : 19520 * (m n : ℝ) / k n ≤ A_c * Real.log (Real.log n) + B_c := by
      have hk1_r : (1 : ℝ) ≤ k n := by exact_mod_cast hk1
      have hm_div_k :
          (m n : ℝ) / k n ≤ C / Real.log 2 * (Real.log 2 + Real.log (Real.log n)) + 1 := by
        calc (m n : ℝ) / k n
            ≤ (C * ((k n : ℝ) * Real.log ((n : ℝ) / k n) / Real.log 2) + 1) / k n :=
              div_le_div_of_nonneg_right hm_ub hk_pos.le
          _ = C / Real.log 2 * Real.log ((n : ℝ) / k n) + 1 / k n := by
              field_simp [hk_pos.ne', (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
          _ ≤ C / Real.log 2 * (Real.log 2 + Real.log (Real.log n)) + 1 :=
              add_le_add (mul_le_mul_of_nonneg_left hlog_nk_ub (div_nonneg hC.le
                (Real.log_pos (by norm_num)).le)) ((div_le_one hk_pos).mpr hk1_r)
      have hid : C / Real.log 2 * (Real.log 2 + Real.log (Real.log n)) + 1 =
          (C / Real.log 2) * Real.log (Real.log n) + (C + 1) := by
        have hl2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
        field_simp [hl2]; ring
      rw [hid] at hm_div_k
      calc 19520 * (m n : ℝ) / k n = 19520 * ((m n : ℝ) / k n) := by ring
        _ ≤ 19520 * ((C / Real.log 2) * Real.log (Real.log n) + (C + 1)) :=
            mul_le_mul_of_nonneg_left hm_div_k (by norm_num)
        _ = A_c * Real.log (Real.log n) + B_c := by dsimp [A_c, B_c]; ring
    have hloglog_nn : 0 ≤ Real.log (Real.log (n : ℝ)) := Real.log_nonneg hlog_ge1
    have hAc_le_Nc : A_c * Real.log (Real.log n) ≤ Real.log ((Real.log n) ^ N_c) := by
      rw [Real.log_pow]
      exact mul_le_mul_of_nonneg_right (Nat.le_ceil A_c) hloglog_nn
    have hlog_pow_le : (Real.log (n : ℝ)) ^ N_c ≤ (n : ℝ) ^ ((N_c : ℝ) * r) := by
      calc (Real.log (n : ℝ)) ^ N_c
          ≤ ((n : ℝ) ^ r) ^ N_c := pow_le_pow_left₀ hlog_pos.le hlog_rpow N_c
        _ = (n : ℝ) ^ ((N_c : ℝ) * r) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le, mul_comm]
    have hexp_lb : Real.exp (-B_c) * ((n : ℝ) ^ ((N_c : ℝ) * r))⁻¹ ≤
        Real.exp (-19520 * (m n : ℝ) / k n) := by
      have h1 : Real.exp (-B_c) * ((Real.log (n : ℝ)) ^ N_c)⁻¹ =
          Real.exp (-(Real.log ((Real.log n) ^ N_c) + B_c)) := by
        rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg,
          Real.exp_log (pow_pos hlog_pos _), mul_comm]
      have h2 : Real.exp (-(Real.log ((Real.log n) ^ N_c) + B_c)) ≤
          Real.exp (-19520 * (m n : ℝ) / k n) := by
        refine Real.exp_le_exp.mpr ?_
        have heq : (-19520 * (m n : ℝ) / k n) = -(19520 * (m n : ℝ) / k n) := by ring
        linarith [hexp_arg, hAc_le_Nc]
      have h3 : ((n : ℝ) ^ ((N_c : ℝ) * r))⁻¹ ≤ ((Real.log (n : ℝ)) ^ N_c)⁻¹ :=
        inv_anti₀ (pow_pos hlog_pos _) hlog_pow_le
      exact (mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le).trans (h1 ▸ h2)
    have hr_split : ((n : ℝ) ^ ((N_c : ℝ) * r))⁻¹ * (n : ℝ) = (n : ℝ) ^ r := by
      rw [← Real.rpow_neg hn_pos.le]
      nth_rw 2 [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hn_pos]
      congr 1; dsimp [r]; field_simp [(by positivity : (N_c : ℝ) + 1 ≠ 0)]; ring
    calc Real.log 4
        ≤ (1 / 4 : ℝ) * Real.exp (-B_c) * (n : ℝ) ^ r := hbig
      _ = (1 / 2 : ℝ) * (Real.exp (-B_c) * ((n : ℝ) ^ ((N_c : ℝ) * r))⁻¹) * ((1 / 2 : ℝ) * n) := by
          rw [← hr_split]; ring
      _ ≤ (1 / 2 : ℝ) * Real.exp (-19520 * (m n : ℝ) / k n) * ((n - k n : ℕ) : ℝ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hexp_lb (by positivity)) hsub_ge (by positivity)
            (by positivity)
  have herr_ev : ∀ᶠ n : ℕ in atTop, ∀ D ∈ sparseSubsets n (k n),
      (1 / 2 : ℝ) ≤ ((bernoulliMatrixMeasure (m n) n).prod
        (zChannelNoiseMeasure (m n) n p)).real {q | dec n q.1 (zChannelObs q.1 q.2 D) ≠ D} := by
    filter_upwards [h16k_le_m, hk_atTop.eventually_ge_atTop 3276800,
      htail_ev, hdec_lse] with n hmk hk_big htail hlse_n
    have hm160 : 160 ≤ m n := by omega
    intro D hD
    exact zchannel_lse_error_ge_half_of_bounds hm160 hk_big hmk htail hD (hdec_meas n) hlse_n
  refine ⟨herr_ev, ?_, fun D_seq hD_seq htend ↦ ?_⟩
  · intro htend
    obtain ⟨n, ⟨h1, h2⟩, hkn_lt⟩ := ((herr_ev.and (htend.eventually (eventually_lt_nhds
      (by norm_num : (0 : ℝ) < 1 / 2)))).and (hk_div_n.eventually (eventually_lt_nhds
      (by norm_num : (0 : ℝ) < 1 / 2)))).exists
    have hkn : k n ≤ n := by
      by_cases hn0 : n = 0
      · subst hn0; simp [k]
      · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
        have hkn_r : (k n : ℝ) ≤ n := by linarith [(div_lt_iff₀ hn_pos).mp hkn_lt]
        exact Nat.cast_le.mp hkn_r
    obtain ⟨D₀, hD₀⟩ := sparseSubsets_nonempty_iff.mpr hkn
    have hsup : (1 / 2 : ℝ) ≤ ⨆ D ∈ sparseSubsets n (k n),
        ((bernoulliMatrixMeasure (m n) n).prod
          (zChannelNoiseMeasure (m n) n p)).real {q | dec n q.1 (zChannelObs q.1 q.2 D) ≠ D} := by
      have hbd : BddAbove (Set.range fun D : Finset (Fin n) ↦
          ⨆ (_ : D ∈ sparseSubsets n (k n)), ((bernoulliMatrixMeasure (m n) n).prod
            (zChannelNoiseMeasure (m n) n p)).real
              {q | dec n q.1 (zChannelObs q.1 q.2 D) ≠ D}) :=
        Set.Finite.bddAbove (Set.finite_range _)
      exact (h1 D₀ hD₀).trans ((by simp [hD₀] : _ ≤ ⨆ (_ : D₀ ∈ sparseSubsets n (k n)),
        ((bernoulliMatrixMeasure (m n) n).prod (zChannelNoiseMeasure (m n) n p)).real
          {q | dec n q.1 (zChannelObs q.1 q.2 D₀) ≠ D₀}).trans (le_ciSup hbd D₀))
    linarith
  · obtain ⟨n, ⟨h1, h2⟩, h3⟩ := ((herr_ev.and hD_seq).and (htend.eventually (eventually_lt_nhds
      (by norm_num : (0 : ℝ) < 1 / 2)))).exists
    linarith [h1 (D_seq n) h2]

/-- Joint non-vacuity witness instantiating `refute_zchannel_lse_sublinear` at `C = 1`
(Table 1 Row 10's unit-prefactor formula `main.tex:174, 924-926`) with the canonical
measurable LSE decoder `lseMinimizer`. -/
theorem refute_zchannel_lse_sublinear_witness :
    let p : unitInterval := halfUnitInterval
    let k : ℕ → ℕ := fun n ↦ Nat.floor ((n : ℝ) / Real.log n)
    let m : ℕ → ℕ := fun n ↦
      Nat.ceil ((k n : ℝ) * Real.log ((n : ℝ) / k n) /
        Real.log (1 + 2 * zChannelCp (p : ℝ)))
    (∀ᶠ n : ℕ in atTop, ∀ D ∈ sparseSubsets n (k n),
      (1 / 2 : ℝ) ≤ ((bernoulliMatrixMeasure (m n) n).prod
        (zChannelNoiseMeasure (m n) n p)).real
          {q | lseMinimizer (m n) n (k n) (1 - (p : ℝ)) q.1 (zChannelObs q.1 q.2 D) ≠ D}) ∧
    ¬ Tendsto (fun n ↦
      ⨆ D ∈ sparseSubsets n (k n),
        ((bernoulliMatrixMeasure (m n) n).prod
          (zChannelNoiseMeasure (m n) n p)).real
          {q | lseMinimizer (m n) n (k n) (1 - (p : ℝ)) q.1
            (zChannelObs q.1 q.2 D) ≠ D}) atTop (𝓝 0) := by
  intro p k m
  obtain ⟨_, _, hk_div_n, _, hC⟩ := refute_zchannel_lse_sublinear
  obtain ⟨_, hdec⟩ := hC 1 zero_lt_one
  let m₁ : ℕ → ℕ := fun n ↦
    Nat.ceil (1 * ((k n : ℝ) * Real.log ((n : ℝ) / k n) /
      Real.log (1 + 2 * zChannelCp (p : ℝ))))
  have hm_eq : m = m₁ := by funext n; simp [m, m₁]
  have hgoal : ∀ (m' : ℕ → ℕ), m₁ = m' →
      (∀ᶠ n : ℕ in atTop, ∀ D ∈ sparseSubsets n (k n),
        (1 / 2 : ℝ) ≤ ((bernoulliMatrixMeasure (m' n) n).prod
          (zChannelNoiseMeasure (m' n) n p)).real
            {q | lseMinimizer (m' n) n (k n) (1 - (p : ℝ)) q.1
              (zChannelObs q.1 q.2 D) ≠ D}) ∧
      ¬ Tendsto (fun n ↦
        ⨆ D ∈ sparseSubsets n (k n),
          ((bernoulliMatrixMeasure (m' n) n).prod
            (zChannelNoiseMeasure (m' n) n p)).real
            {q | lseMinimizer (m' n) n (k n) (1 - (p : ℝ)) q.1
              (zChannelObs q.1 q.2 D) ≠ D}) atTop (𝓝 0) := by
    rintro m' rfl
    have hlse : ∀ᶠ n : ℕ in atTop, ∀ A, IsLSEMinimizer (m₁ n) n (k n) (1 - (p : ℝ)) A
        (lseMinimizer (m₁ n) n (k n) (1 - (p : ℝ)) A) := by
      filter_upwards [hk_div_n.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
        with n hkn_lt A
      have hkn : k n ≤ n := by
        by_cases hn0 : n = 0
        · subst hn0; simp [k]
        · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
          have hkn_r : (k n : ℝ) ≤ n := by linarith [(div_lt_iff₀ hn_pos).mp hkn_lt]
          exact Nat.cast_le.mp hkn_r
      exact isLSEMinimizer_lseMinimizer hkn (1 - (p : ℝ)) A
    obtain ⟨h1, h2, _⟩ := hdec (dec := fun n A ↦ lseMinimizer (m₁ n) n (k n) (1 - (p : ℝ)) A)
      (fun n ↦ measurable_prod_lseMinimizer _ n _ _) hlse
    exact ⟨h1, h2⟩
  exact hgoal m hm_eq.symm

end LSEFailureProof

end Papers.arxiv_2601_11797
