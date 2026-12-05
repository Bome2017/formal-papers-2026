module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Divit Rawal, Nikita Zhivotovskiy,
   "Majority-of-Three is Optimal", arXiv:2606.13614 (v1), https://arxiv.org/abs/2606.13614v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_13614.ConditionalTail

import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Overlap Moment Recursion and Two-Block Overlap Bound

This module proves Proposition `prop:moment` of Divit Rawal and Nikita Zhivotovskiy
(*Majority-of-Three is Optimal*, `arXiv:2606.13614v1`):

## Main declarations

- `Papers.arxiv_2606_13614.measurable_overlap`: joint measurability of
  $(S, T) \mapsto P(A(S) \cap A(T))$.
- `Papers.arxiv_2606_13614.integral_overlap_pow_eq_weightedOverlapMoment`: Fubini
  double-counting moment identity $\mathbb{E}_{S, T}[P(A(S) \cap A(T))^q] = M_q$.
- `Papers.arxiv_2606_13614.weightedOverlapMoment_succ_le`: one-step contraction
  $M_k \le \frac{960}{m} M_{k-1}$ for $1 \le k \le q$.
- `Papers.arxiv_2606_13614.weightedOverlapMoment_le_of_le`,
  `Papers.arxiv_2606_13614.overlap_moment_le`: iterated moment estimate
  $\mathbb{E}_{S, T}[P(A(S) \cap A(T))^q] \le (62400 \frac{d + q}{m})^q$.
- `Papers.arxiv_2606_13614.overlap_lpNorm_le`: Proposition `prop:moment`, establishing
  $\|P(A(S) \cap A(T))\|_{L_q} \le 62400 \frac{d + q}{m}$ for independent $S, T \sim P^{\otimes m}$
  and every integer $q \ge 1$.

## Source correspondence

- `main.tex` (`arXiv:2606.13614v1`): Section 2,
  Proposition `prop:moment`; Section 3, equations `\eqref{eq:momentfubini}`,
  `\eqref{eq:onestepcontraction}`, `\eqref{eq:momentbound}`, `\eqref{eq:twopartsareequal}`,
  `\eqref{eq:integral}`, `\eqref{usedlem}`, and `\eqref{eq:varchange}`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2606_13614

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

section OverlapMomentHelpers

private lemma momentIntegrand_le_bound {d q k : ℕ} {p : ℝ} (hp1 : p ≤ 1) :
    momentIntegrand d q k p ≤ (64 * ((d : ℝ) + (q : ℝ)) + 1) ^ (q - k) := by
  let r₀ : ℝ := 64 * ((d : ℝ) + (q : ℝ)) + 1
  have hr₀_ge1 : 1 ≤ r₀ := by
    dsimp [r₀]
    have hd_nn : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have hq_nn : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    linarith
  have hr₀_pos : 0 < r₀ := lt_of_lt_of_le zero_lt_one hr₀_ge1
  by_cases hp0 : 0 < p
  · rw [momentIntegrand_of_pos d q k hp0]
    let u : ℝ := Real.log (1 / p)
    have hu_nn : 0 ≤ u := Real.log_nonneg ((one_le_div hp0).mpr hp1)
    have hlog_eq : 64 * ((d : ℝ) + (q : ℝ)) + Real.log (Real.exp 1 / p) = r₀ + u := by
      have hsplit : Real.log (Real.exp 1 / p) = 1 + u := by
        rw [show Real.exp 1 / p = Real.exp 1 * (1 / p) by ring,
          Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]
      dsimp [r₀]
      rw [hsplit]
      ring
    have hbase_eq : r₀ + u = r₀ * (1 + u / r₀) := by
      have hr₀_ne : r₀ ≠ 0 := hr₀_pos.ne'
      field_simp
    have hexp1 : 1 + u / r₀ ≤ Real.exp (u / r₀) := by
      linarith [Real.add_one_le_exp (u / r₀)]
    have hpow1 : (1 + u / r₀) ^ (q - k) ≤ Real.exp ((q - k : ℕ) * (u / r₀)) := by
      have h1 : 0 ≤ 1 + u / r₀ := by positivity
      refine (pow_le_pow_left₀ h1 hexp1 (q - k)).trans_eq ?_
      rw [← Real.exp_nat_mul]
    have hle_r₀ : ((q - k : ℕ) : ℝ) ≤ r₀ := by
      have h1 : (q - k : ℕ) ≤ q := Nat.sub_le q k
      have h2 : ((q - k : ℕ) : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr h1
      have hd_nn : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      dsimp [r₀]
      linarith
    have hexp2 : Real.exp (((q - k : ℕ) : ℝ) * (u / r₀)) ≤ 1 / p := by
      have hmul : ((q - k : ℕ) : ℝ) * (u / r₀) ≤ u := by
        rw [show ((q - k : ℕ) : ℝ) * (u / r₀) = (((q - k : ℕ) : ℝ) / r₀) * u by ring]
        have hdiv_le : ((q - k : ℕ) : ℝ) / r₀ ≤ 1 := (div_le_one hr₀_pos).mpr hle_r₀
        nlinarith
      refine (Real.exp_le_exp.mpr hmul).trans_eq ?_
      exact Real.exp_log (one_div_pos.mpr hp0)
    have hrpow_le : (r₀ + u) ^ (q - k) ≤ r₀ ^ (q - k) * (1 / p) := by
      rw [hbase_eq, mul_pow]
      exact mul_le_mul_of_nonneg_left (hpow1.trans hexp2) (pow_nonneg hr₀_pos.le _)
    have hprod_le : p ^ 2 * (r₀ + u) ^ (q - k) ≤ r₀ ^ (q - k) := by
      calc p ^ 2 * (r₀ + u) ^ (q - k)
          ≤ p ^ 2 * (r₀ ^ (q - k) * (1 / p)) :=
            mul_le_mul_of_nonneg_left hrpow_le (sq_nonneg p)
        _ = p * r₀ ^ (q - k) := by
            have hp_ne : p ≠ 0 := hp0.ne'
            field_simp
        _ ≤ 1 * r₀ ^ (q - k) :=
            mul_le_mul_of_nonneg_right hp1 (pow_nonneg hr₀_pos.le _)
        _ = r₀ ^ (q - k) := one_mul _
    rw [hlog_eq]
    exact hprod_le
  · rw [momentIntegrand_of_nonpos d q k (not_lt.mp hp0)]
    exact pow_nonneg hr₀_pos.le _

private lemma integrable_momentIntegrand {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] {m : ℕ}
    {A : (Fin m → α) → Set α} (hA : MeasurableSet {p : (Fin m → α) × α | p.2 ∈ A p.1})
    (d q k : ℕ) :
    Integrable (fun x : Fin k → α ↦ momentIntegrand d q k (jointInclusionProb P A x))
      (Measure.pi fun _ : Fin k ↦ P) := by
  let μk : Measure (Fin k → α) := Measure.pi fun _ : Fin k ↦ P
  have hmeas : Measurable (fun x : Fin k → α ↦ momentIntegrand d q k (jointInclusionProb P A x)) :=
    (measurable_momentIntegrand d q k).comp (measurable_jointInclusionProb P hA)
  refine (integrable_const ((64 * ((d : ℝ) + (q : ℝ)) + 1) ^ (q - k))).mono'
    hmeas.aestronglyMeasurable (ae_of_all μk fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg
    (momentIntegrand_nonneg d q k (jointInclusionProb_le_one P A x))]
  exact momentIntegrand_le_bound (jointInclusionProb_le_one P A x)

private lemma integrableOn_exp_neg_mul_Ioi {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-c * u)) (Ioi 0) := by
  have hderiv : ∀ u ∈ Ici (0 : ℝ),
      HasDerivAt (fun t : ℝ ↦ -c⁻¹ * Real.exp (-c * t)) (Real.exp (-c * u)) u := fun u _ ↦ by
    have h0 : HasDerivAt (fun t : ℝ ↦ Real.exp (-c * t)) (Real.exp (-c * u) * -c) u := by
      simpa using ((hasDerivAt_id u).const_mul (-c)).exp
    convert h0.const_mul (-c⁻¹) using 1
    have hc_ne : c ≠ 0 := hc.ne'
    field_simp
  have hlim : Tendsto (fun t : ℝ ↦ -c⁻¹ * Real.exp (-c * t)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ ↦ -c * t) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hc)
    simpa using (tendsto_const_nhds (x := -c⁻¹)).mul (tendsto_exp_atBot.comp h0)
  exact integrableOn_Ioi_deriv_of_nonneg' hderiv (fun u _ ↦ (Real.exp_pos _).le) hlim

private lemma integrableOn_exp_neg_mul_r_add_pow {r : ℝ} (hr : 0 < r) {s : ℕ}
    (hsr : (s : ℝ) ≤ r) :
    IntegrableOn (fun u : ℝ ↦ 2 * Real.exp (-2 * u) * (r + u) ^ s) (Ioi 0) := by
  have hint_base : IntegrableOn (fun u : ℝ ↦ (2 * r ^ s) * Real.exp (-u)) (Ioi 0) :=
    ((integrableOn_exp_neg_mul_Ioi one_pos).const_mul (2 * r ^ s)).congr
      (ae_of_all _ fun u ↦ by simp)
  have hmeas : AEStronglyMeasurable (fun u : ℝ ↦ 2 * Real.exp (-2 * u) * (r + u) ^ s)
      (volume.restrict (Ioi 0)) := by
    refine Continuous.aestronglyMeasurable ?_
    exact (continuous_const.mul (continuous_const.mul continuous_id).rexp).mul
      ((continuous_const.add continuous_id).pow s)
  refine hint_base.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu0 : 0 ≤ u := le_of_lt hu
  have hru_nn : 0 ≤ r + u := by linarith
  have hbase : r + u = r * (1 + u / r) := by
    have hr_ne : r ≠ 0 := hr.ne'
    field_simp
  have hexp1 : 1 + u / r ≤ Real.exp (u / r) := by
    linarith [Real.add_one_le_exp (u / r)]
  have hpow : (r + u) ^ s ≤ r ^ s * Real.exp u := by
    rw [hbase, mul_pow]
    have h1 : (1 + u / r) ^ s ≤ Real.exp ((s : ℝ) * (u / r)) := by
      refine (pow_le_pow_left₀ (by positivity) hexp1 s).trans_eq ?_
      rw [← Real.exp_nat_mul]
    have h2 : Real.exp ((s : ℝ) * (u / r)) ≤ Real.exp u := by
      refine Real.exp_le_exp.mpr ?_
      rw [show (s : ℝ) * (u / r) = ((s : ℝ) / r) * u by ring]
      nlinarith [(div_le_one hr).mpr hsr]
    exact mul_le_mul_of_nonneg_left (h1.trans h2) (pow_nonneg hr.le s)
  rw [Real.norm_of_nonneg (by positivity)]
  calc 2 * Real.exp (-2 * u) * (r + u) ^ s
      ≤ 2 * Real.exp (-2 * u) * (r ^ s * Real.exp u) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = (2 * r ^ s) * (Real.exp (-2 * u) * Real.exp u) := by ring
    _ = (2 * r ^ s) * Real.exp (-u) := by
        rw [← Real.exp_add]
        congr 2
        ring

private lemma phi_le_integral_Ioi {r : ℝ} (hr : 0 < r) {s : ℕ} (hsr : (s : ℝ) ≤ r)
    {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) :
    y ^ 2 * (r - Real.log y) ^ s ≤
      ∫ u : ℝ in Ioi 0,
        ({u : ℝ | Real.exp (-u) < y}).indicator
          (fun u ↦ 2 * Real.exp (-2 * u) * (r + u) ^ s) u := by
  let t₀ : ℝ := -Real.log y
  have ht₀_nn : 0 ≤ t₀ := by
    dsimp [t₀]
    linarith [Real.log_nonpos hy0.le hy1]
  let g : ℝ → ℝ := fun u ↦ -Real.exp (-2 * u) * (r + u) ^ s
  let g' : ℝ → ℝ := fun u ↦
    2 * Real.exp (-2 * u) * (r + u) ^ s - (s : ℝ) * Real.exp (-2 * u) * (r + u) ^ (s - 1)
  have hderiv : ∀ u ∈ Ici t₀, HasDerivAt g (g' u) u := fun u _ ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ -Real.exp (-2 * u)) (2 * Real.exp (-2 * u)) u := by
      have h0 : HasDerivAt (fun u : ℝ ↦ Real.exp (-2 * u)) (Real.exp (-2 * u) * (-2)) u := by
        simpa using ((hasDerivAt_id u).const_mul (-2 : ℝ)).exp
      convert h0.neg using 1
      ring
    have h2 : HasDerivAt (fun u : ℝ ↦ (r + u) ^ s) ((s : ℝ) * (r + u) ^ (s - 1)) u := by
      have hadd : HasDerivAt (fun u : ℝ ↦ r + u) 1 u := by
        simpa using (hasDerivAt_id u).const_add r
      convert hadd.pow s using 1
      ring
    convert h1.mul h2 using 1
    dsimp [g']
    ring
  have hg'_nonneg : ∀ u ∈ Ioi t₀, 0 ≤ g' u := fun u hu ↦ by
    have hu_nn : 0 ≤ u := ht₀_nn.trans (le_of_lt hu)
    have hru_nn : 0 ≤ r + u := by linarith
    rcases s with _ | s'
    · dsimp [g']
      simp only [pow_zero, mul_one, CharP.cast_eq_zero, zero_mul, sub_zero]
      positivity
    · have hpow_eq : (r + u) ^ (s' + 1) = (r + u) ^ s' * (r + u) := pow_succ (r + u) s'
      have hfactor : g' u =
          Real.exp (-2 * u) * (r + u) ^ s' * (2 * (r + u) - ((s' : ℝ) + 1)) := by
        dsimp [g']
        rw [hpow_eq]
        push_cast
        ring
      have hpos_lin : 0 ≤ 2 * (r + u) - ((s' : ℝ) + 1) := by
        have hs1 : ((s' : ℝ) + 1) ≤ r := by exact_mod_cast hsr
        linarith
      rw [hfactor]
      positivity
  have hg_tendsto : Tendsto g atTop (𝓝 0) := by
    have hbound_neg : ∀ᶠ u in atTop, -(r ^ s * Real.exp (-u)) ≤ g u := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu0
      have hbase : r + u = r * (1 + u / r) := by
        have hr_ne : r ≠ 0 := hr.ne'
        field_simp
      have hexp1 : 1 + u / r ≤ Real.exp (u / r) := by
        linarith [Real.add_one_le_exp (u / r)]
      have hpow : (r + u) ^ s ≤ r ^ s * Real.exp u := by
        rw [hbase, mul_pow]
        have h1 : (1 + u / r) ^ s ≤ Real.exp ((s : ℝ) * (u / r)) := by
          refine (pow_le_pow_left₀ (by positivity) hexp1 s).trans_eq ?_
          rw [← Real.exp_nat_mul]
        have h2 : Real.exp ((s : ℝ) * (u / r)) ≤ Real.exp u := by
          refine Real.exp_le_exp.mpr ?_
          rw [show (s : ℝ) * (u / r) = ((s : ℝ) / r) * u by ring]
          nlinarith [(div_le_one hr).mpr hsr]
        exact mul_le_mul_of_nonneg_left (h1.trans h2) (pow_nonneg hr.le s)
      dsimp [g]
      have hle : Real.exp (-2 * u) * (r + u) ^ s ≤ r ^ s * Real.exp (-u) := by
        calc Real.exp (-2 * u) * (r + u) ^ s
            ≤ Real.exp (-2 * u) * (r ^ s * Real.exp u) :=
              mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le
          _ = r ^ s * (Real.exp (-2 * u) * Real.exp u) := by ring
          _ = r ^ s * Real.exp (-u) := by
              rw [← Real.exp_add]
              congr 2
              ring
      linarith
    have hg_nonpos : ∀ᶠ u in atTop, g u ≤ 0 := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu0
      have hru_nn : 0 ≤ r + u := by linarith
      dsimp [g]
      have hnn : 0 ≤ Real.exp (-2 * u) * (r + u) ^ s := by positivity
      linarith
    have hlim_neg : Tendsto (fun u : ℝ ↦ -(r ^ s * Real.exp (-u))) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul tendsto_exp_neg_atTop_nhds_zero).neg
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_neg tendsto_const_nhds
      hbound_neg hg_nonpos
  have hint_g' : IntegrableOn g' (Ioi t₀) :=
    integrableOn_Ioi_deriv_of_nonneg' hderiv hg'_nonneg hg_tendsto
  have heftc : ∫ u in Ioi t₀, g' u = y ^ 2 * (r - Real.log y) ^ s := by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hg'_nonneg hg_tendsto, zero_sub]
    dsimp [g, t₀]
    rw [show -2 * -Real.log y = ((2 : ℕ) : ℝ) * Real.log y by ring,
      Real.exp_nat_mul, Real.exp_log hy0]
    ring
  let h : ℝ → ℝ := fun u ↦ 2 * Real.exp (-2 * u) * (r + u) ^ s
  have hint_h0 : IntegrableOn h (Ioi 0) := integrableOn_exp_neg_mul_r_add_pow hr hsr
  have hint_ht₀ : IntegrableOn h (Ioi t₀) := hint_h0.mono_set (Ioi_subset_Ioi ht₀_nn)
  have hmono_Ioi : ∫ u in Ioi t₀, g' u ≤ ∫ u in Ioi t₀, h u := by
    refine setIntegral_mono_on hint_g' hint_ht₀ measurableSet_Ioi fun u hu ↦ ?_
    have hu_nn : 0 ≤ u := ht₀_nn.trans (le_of_lt hu)
    have hru_nn : 0 ≤ r + u := by linarith
    have hsub_nn : 0 ≤ (s : ℝ) * Real.exp (-2 * u) * (r + u) ^ (s - 1) := by positivity
    dsimp [g', h]
    linarith
  have hIoi_eq : ∫ u in Ioi t₀, h u =
      ∫ u in Ioi 0, ({u : ℝ | Real.exp (-u) < y}).indicator h u := by
    have hset_eq : {u : ℝ | Real.exp (-u) < y} = Ioi t₀ := by
      ext u
      rw [mem_ofPred_eq, mem_Ioi, ← Real.log_lt_log_iff (Real.exp_pos _) hy0, Real.log_exp]
      dsimp [t₀]
      exact neg_lt
    have hsub_eq : Ioi (0 : ℝ) ∩ Ioi t₀ = Ioi t₀ := inter_eq_right.mpr (Ioi_subset_Ioi ht₀_nn)
    rw [hset_eq, setIntegral_indicator measurableSet_Ioi, hsub_eq]
  exact heftc ▸ (hmono_Ioi.trans_eq hIoi_eq)

private lemma integrableOn_exp_neg_mul_63_64 :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-(63 / 64 * u))) (Ioi 0) := by
  simpa only [← neg_mul] using integrableOn_exp_neg_mul_Ioi (by norm_num : (0 : ℝ) < 63 / 64)

private lemma hasDerivAt_mul_exp_neg_mul_63_64 (u : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ -((64 / 63 : ℝ) * t + (64 / 63 : ℝ) ^ 2) * Real.exp (-(63 / 64 * t)))
      (u * Real.exp (-(63 / 64 * u))) u := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -((64 / 63 : ℝ) * t + (64 / 63 : ℝ) ^ 2))
      (-(64 / 63 : ℝ)) u := by
    have hlin : HasDerivAt (fun t : ℝ ↦ (64 / 63 : ℝ) * t + (64 / 63 : ℝ) ^ 2)
        (64 / 63 : ℝ) u := by
      simpa using ((hasDerivAt_id u).const_mul (64 / 63 : ℝ)).add_const ((64 / 63 : ℝ) ^ 2)
    exact hlin.neg
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-(63 / 64 * t)))
      (Real.exp (-(63 / 64 * u)) * -(63 / 64 : ℝ)) u := by
    simpa using ((hasDerivAt_id u).const_mul (63 / 64 : ℝ)).neg.exp
  convert h1.mul h2 using 1
  ring

private lemma tendsto_exp_neg_mul_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ ↦ Real.exp (-(c * t))) atTop (𝓝 0) :=
  (tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hc))).congr
    fun _ ↦ by dsimp; rw [neg_mul]

private lemma tendsto_mul_exp_neg_mul_63_64 :
    Tendsto
      (fun t : ℝ ↦ -((64 / 63 : ℝ) * t + (64 / 63 : ℝ) ^ 2) * Real.exp (-(63 / 64 * t)))
      atTop (𝓝 0) := by
  have hlim_exp : Tendsto (fun t : ℝ ↦ Real.exp (-(63 / 64 * t))) atTop (𝓝 0) :=
    tendsto_exp_neg_mul_atTop (by norm_num)
  have hlim_prod : Tendsto (fun t : ℝ ↦ t * Real.exp (-(63 / 64 * t))) atTop (𝓝 0) := by
    have h0 : ∀ᶠ t : ℝ in atTop, 0 ≤ t * Real.exp (-(63 / 64 * t)) := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      positivity
    have h1 : ∀ᶠ t : ℝ in atTop,
        t * Real.exp (-(63 / 64 * t)) ≤ (128 / 63 : ℝ) * Real.exp (-(63 / 128 * t)) := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t _
      have hexp1 : 63 / 128 * t + 1 ≤ Real.exp (63 / 128 * t) :=
        Real.add_one_le_exp (63 / 128 * t)
      have ht_le : t ≤ (128 / 63 : ℝ) * Real.exp (63 / 128 * t) := by linarith
      calc t * Real.exp (-(63 / 64 * t))
          ≤ ((128 / 63 : ℝ) * Real.exp (63 / 128 * t)) * Real.exp (-(63 / 64 * t)) :=
            mul_le_mul_of_nonneg_right ht_le (Real.exp_pos _).le
        _ = (128 / 63 : ℝ) * (Real.exp (63 / 128 * t) * Real.exp (-(63 / 64 * t))) := by ring
        _ = (128 / 63 : ℝ) * Real.exp (-(63 / 128 * t)) := by
            rw [← Real.exp_add]
            congr 2
            ring
    have hlim_top : Tendsto (fun t : ℝ ↦ (128 / 63 : ℝ) * Real.exp (-(63 / 128 * t)))
        atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (128 / 63 : ℝ))).mul
        (tendsto_exp_neg_mul_atTop (by norm_num : (0 : ℝ) < 63 / 128))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_top h0 h1
  have hcomb : Tendsto (fun t : ℝ ↦
      -((64 / 63 : ℝ) * (t * Real.exp (-(63 / 64 * t))) +
        (64 / 63 : ℝ) ^ 2 * Real.exp (-(63 / 64 * t)))) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds.mul hlim_prod).add (tendsto_const_nhds.mul hlim_exp)).neg
  refine hcomb.congr fun t ↦ ?_
  ring

private lemma integrableOn_mul_exp_neg_mul_63_64 :
    IntegrableOn (fun u : ℝ ↦ u * Real.exp (-(63 / 64 * u))) (Ioi 0) :=
  integrableOn_Ioi_deriv_of_nonneg'
    (fun u _ ↦ hasDerivAt_mul_exp_neg_mul_63_64 u)
    (fun u hu ↦ mul_nonneg (le_of_lt (mem_Ioi.mp hu)) (Real.exp_pos (-(63 / 64 * u))).le)
    tendsto_mul_exp_neg_mul_63_64

private lemma gamma_linear_exp_integral_le :
    (∫ u : ℝ in Ioi 0, (1 + u) * Real.exp (-(63 / 64 * u))) ≤ 3 := by
  have hcongr : ∫ u : ℝ in Ioi 0, (1 + u) * Real.exp (-(63 / 64 * u)) =
      ∫ u : ℝ in Ioi 0, (Real.exp (-(63 / 64 * u)) + u * Real.exp (-(63 / 64 * u))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    ring
  rw [hcongr, integral_add integrableOn_exp_neg_mul_63_64 integrableOn_mul_exp_neg_mul_63_64]
  have heval0 : ∫ u : ℝ in Ioi 0, Real.exp (-(63 / 64 * u)) = 64 / 63 := by
    have hderiv0 : ∀ u ∈ Ici (0 : ℝ),
        HasDerivAt (fun t : ℝ ↦ -(64 / 63 : ℝ) * Real.exp (-(63 / 64 * t)))
          (Real.exp (-(63 / 64 * u))) u := fun u _ ↦ by
      have h0 : HasDerivAt (fun t : ℝ ↦ Real.exp (-(63 / 64 * t)))
          (Real.exp (-(63 / 64 * u)) * -(63 / 64 : ℝ)) u := by
        simpa using ((hasDerivAt_id u).const_mul (63 / 64 : ℝ)).neg.exp
      convert h0.const_mul (-(64 / 63 : ℝ)) using 1
      ring
    have hlim0 : Tendsto (fun t : ℝ ↦ -(64 / 63 : ℝ) * Real.exp (-(63 / 64 * t))) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := -(64 / 63 : ℝ))).mul
        (tendsto_exp_neg_mul_atTop (by norm_num : (0 : ℝ) < 63 / 64))
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv0 (fun u _ ↦ (Real.exp_pos _).le) hlim0]
    norm_num
  have heval1 : ∫ u : ℝ in Ioi 0, u * Real.exp (-(63 / 64 * u)) = 4096 / 3969 := by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg'
      (fun u _ ↦ hasDerivAt_mul_exp_neg_mul_63_64 u)
      (fun u hu ↦ mul_nonneg (le_of_lt (mem_Ioi.mp hu)) (Real.exp_pos (-(63 / 64 * u))).le)
      tendsto_mul_exp_neg_mul_63_64]
    norm_num
  rw [heval0, heval1]
  norm_num

private lemma fiber_moment_step_le {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P]
    {𝒞 : Set (Set α)} {d m q k' : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) (hk : k' + 1 ≤ q)
    (hvc : ProbabilityTheory.vcDim 𝒞 = (d : ℕ∞))
    (hmeas : ∀ R ∈ 𝒞, MeasurableSet R)
    (hsep : ProbabilityTheory.HasCountablePointwiseDense (ProbabilityTheory.indicatorClass 𝒞))
    (A : (Fin m → α) → Set α)
    (hA_mem : ∀ S, A S ∈ 𝒞)
    (hA_disj : ∀ S (i : Fin m), S i ∉ A S)
    (hA_meas : MeasurableSet {p : (Fin m → α) × α | p.2 ∈ A p.1})
    (z : Fin k' → α) :
    ∫ xk : α, momentIntegrand d q (k' + 1)
        (condInclusionProb P A z xk * jointInclusionProb P A z) ∂P ≤
      (960 / (m : ℝ)) * momentIntegrand d q k' (jointInclusionProb P A z) := by
  let pz : ℝ := jointInclusionProb P A z
  let s : ℕ := q - (k' + 1)
  have hs_succ : s + 1 = q - k' := by omega
  have hpz0 : 0 ≤ pz := jointInclusionProb_nonneg P A z
  have hpz1 : pz ≤ 1 := jointInclusionProb_le_one P A z
  by_cases hpz_zero : pz = 0
  · have hzero_int : (fun xk : α ↦ momentIntegrand d q (k' + 1)
        (condInclusionProb P A z xk * pz)) = fun _ ↦ 0 := by
      ext xk
      simp [hpz_zero]
    change ∫ xk : α, momentIntegrand d q (k' + 1) (condInclusionProb P A z xk * pz) ∂P ≤
      (960 / (m : ℝ)) * momentIntegrand d q k' pz
    rw [hzero_int, integral_zero, hpz_zero, momentIntegrand_zero, mul_zero]
  · have hpz_pos : 0 < pz := lt_of_le_of_ne hpz0 (Ne.symm hpz_zero)
    let r : ℝ := 64 * ((d : ℝ) + (q : ℝ)) + Real.log (Real.exp 1 / pz)
    have hlog_pz_nn : 0 ≤ Real.log (Real.exp 1 / pz) :=
      Real.log_nonneg ((one_le_div hpz_pos).mpr (hpz1.trans (Real.one_le_exp zero_le_one)))
    have hr_ge : 64 * ((d : ℝ) + (q : ℝ)) ≤ r := by dsimp [r]; linarith
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hr_pos : 0 < r := by
      have hq_nn : (0 : ℝ) ≤ q := Nat.cast_nonneg q
      linarith
    have hsr : (s : ℝ) ≤ r := by
      have hs_le_q : s ≤ q := Nat.sub_le q (k' + 1)
      have hs_le_q' : (s : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hs_le_q
      linarith
    let h : ℝ → ℝ := fun u ↦ 2 * Real.exp (-2 * u) * (r + u) ^ s
    let μu : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
    have hint_h : Integrable h μu := integrableOn_exp_neg_mul_r_add_pow hr_pos hsr
    let S_joint : Set (α × ℝ) := {p : α × ℝ | Real.exp (-p.2) < condInclusionProb P A z p.1}
    have hS_meas : MeasurableSet S_joint :=
      measurableSet_lt (continuous_id.neg.rexp.measurable.comp measurable_snd)
        ((measurable_condInclusionProb P hA_meas z).comp measurable_fst)
    have hint_joint : Integrable (S_joint.indicator (fun p : α × ℝ ↦ h p.2)) (P.prod μu) := by
      have hprod : Integrable (fun p : α × ℝ ↦ (1 : ℝ) * h p.2) (P.prod μu) :=
        MeasureTheory.Integrable.mul_prod (integrable_const (1 : ℝ)) hint_h
      have hmeas_ind : AEStronglyMeasurable (S_joint.indicator (fun p : α × ℝ ↦ h p.2))
          (P.prod μu) := by
        have hm : Measurable (S_joint.indicator (fun p : α × ℝ ↦ h p.2)) :=
          (((continuous_const.mul (continuous_const.mul continuous_id).rexp).mul
            ((continuous_const.add continuous_id).pow s)).measurable.comp
            measurable_snd).indicator hS_meas
        exact hm.aestronglyMeasurable
      refine hprod.mono' hmeas_ind ?_
      have hae : ∀ᵐ p : α × ℝ ∂(P.prod μu), p.2 ∈ Ioi (0 : ℝ) := by
        rw [ae_iff]
        have hset : {p : α × ℝ | ¬ p.2 ∈ Ioi (0 : ℝ)} =
            (Set.univ : Set α) ×ˢ (Ioi (0 : ℝ))ᶜ := by ext p; simp
        rw [hset, Measure.prod_prod, Measure.restrict_apply measurableSet_Ioi.compl,
          compl_inter_self, measure_empty, mul_zero]
      filter_upwards [hae] with p hp2
      have hru_nn : 0 ≤ r + p.2 := by linarith [mem_Ioi.mp hp2]
      have hh_nn : 0 ≤ h p.2 := by dsimp [h]; positivity
      by_cases hpS : p ∈ S_joint
      · rw [indicator_of_mem hpS, one_mul, Real.norm_of_nonneg hh_nn]
      · rw [indicator_of_notMem hpS, norm_zero, one_mul]
        exact hh_nn
    have hfubini :
        (∫ xk : α, (∫ u : ℝ, S_joint.indicator (fun p : α × ℝ ↦ h p.2) (xk, u) ∂μu) ∂P) =
        ∫ u : ℝ, h u * P.real {xk : α | Real.exp (-u) < condInclusionProb P A z xk} ∂μu := by
      have hswap := integral_integral_swap
        (f := fun xk u ↦ S_joint.indicator (fun p : α × ℝ ↦ h p.2) (xk, u)) hint_joint
      refine hswap.trans (integral_congr_ae (ae_of_all μu fun u ↦ ?_))
      have hsec_meas : MeasurableSet {xk : α | Real.exp (-u) < condInclusionProb P A z xk} :=
        measurableSet_lt measurable_const (measurable_condInclusionProb P hA_meas z)
      have hind_eq : (fun xk : α ↦ S_joint.indicator (fun p : α × ℝ ↦ h p.2) (xk, u)) =
          fun xk : α ↦ ({xk : α | Real.exp (-u) < condInclusionProb P A z xk}).indicator
            (fun _ ↦ h u) xk := by
        ext xk
        by_cases hmem : Real.exp (-u) < condInclusionProb P A z xk
        · have hS : (xk, u) ∈ S_joint := hmem
          rw [indicator_of_mem hS, indicator_of_mem hmem]
        · have hS : (xk, u) ∉ S_joint := hmem
          rw [indicator_of_notMem hS, indicator_of_notMem hmem]
      dsimp only
      rw [hind_eq, integral_indicator hsec_meas, integral_const, smul_eq_mul, mul_comm,
        measureReal_def, Measure.restrict_apply MeasurableSet.univ, univ_inter, ← measureReal_def]
    have hpt_xk : ∀ xk : α,
        momentIntegrand d q (k' + 1) (condInclusionProb P A z xk * pz) ≤
          pz ^ 2 * ∫ u : ℝ, S_joint.indicator (fun p : α × ℝ ↦ h p.2) (xk, u) ∂μu :=
      fun xk ↦ by
        have hind_eq : (fun u : ℝ ↦ S_joint.indicator (fun p : α × ℝ ↦ h p.2) (xk, u)) =
            ({u : ℝ | Real.exp (-u) < condInclusionProb P A z xk}).indicator h := by
          ext u
          by_cases hmem : Real.exp (-u) < condInclusionProb P A z xk
          · have hS : (xk, u) ∈ S_joint := hmem
            rw [indicator_of_mem hS, indicator_of_mem hmem]
          · have hS : (xk, u) ∉ S_joint := hmem
            rw [indicator_of_notMem hS, indicator_of_notMem hmem]
        rw [hind_eq]
        by_cases hy0 : 0 < condInclusionProb P A z xk
        · let y : ℝ := condInclusionProb P A z xk
          have hy1 : y ≤ 1 := condInclusionProb_le_one P A z xk
          have hyp_pos : 0 < y * pz := mul_pos hy0 hpz_pos
          have hlog_eq : 64 * ((d : ℝ) + (q : ℝ)) + Real.log (Real.exp 1 / (y * pz)) =
              r - Real.log y := by
            have hsplit : Real.log (Real.exp 1 / (y * pz)) =
                Real.log (Real.exp 1 / pz) - Real.log y := by
              rw [show Real.exp 1 / (y * pz) = (Real.exp 1 / pz) * y⁻¹ by ring,
                Real.log_mul (by positivity) (by positivity), Real.log_inv, sub_eq_add_neg]
            dsimp [r]
            rw [hsplit]
            ring
          change momentIntegrand d q (k' + 1) (y * pz) ≤ pz ^ 2 * _
          rw [momentIntegrand_of_pos d q (k' + 1) hyp_pos, hlog_eq,
            show (y * pz) ^ 2 * (r - Real.log y) ^ s =
              pz ^ 2 * (y ^ 2 * (r - Real.log y) ^ s) by ring]
          exact mul_le_mul_of_nonneg_left
            (phi_le_integral_Ioi hr_pos hsr hy0 hy1) (sq_nonneg pz)
        · have hy_zero : condInclusionProb P A z xk = 0 :=
            le_antisymm (not_lt.mp hy0) (condInclusionProb_nonneg P A z xk)
          rw [hy_zero, zero_mul, momentIntegrand_zero]
          refine mul_nonneg (sq_nonneg pz) (integral_nonneg fun u ↦ ?_)
          refine indicator_nonneg (fun v hv ↦
            absurd (mem_ofPred_eq.mp hv) (Real.exp_pos (-v)).not_gt) u
    have hint_lhs : Integrable (fun xk : α ↦
        momentIntegrand d q (k' + 1) (condInclusionProb P A z xk * pz)) P := by
      have hmeas_lhs : Measurable (fun xk : α ↦
          momentIntegrand d q (k' + 1) (condInclusionProb P A z xk * pz)) :=
        (measurable_momentIntegrand d q (k' + 1)).comp
          ((measurable_condInclusionProb P hA_meas z).mul_const pz)
      refine (integrable_const ((64 * ((d : ℝ) + (q : ℝ)) + 1) ^ s)).mono'
        hmeas_lhs.aestronglyMeasurable (ae_of_all P fun xk ↦ ?_)
      have hle1 : condInclusionProb P A z xk * pz ≤ 1 := by
        nlinarith [condInclusionProb_nonneg P A z xk, condInclusionProb_le_one P A z xk]
      rw [Real.norm_eq_abs, abs_of_nonneg (momentIntegrand_nonneg d q (k' + 1) hle1)]
      exact momentIntegrand_le_bound hle1
    have hint_rhs_xk : Integrable (fun xk : α ↦
        pz ^ 2 * ∫ u : ℝ, S_joint.indicator (fun p : α × ℝ ↦ h p.2) (xk, u) ∂μu) P :=
      hint_joint.integral_prod_left.const_mul (pz ^ 2)
    have hint_step1 :
        ∫ xk : α, momentIntegrand d q (k' + 1) (condInclusionProb P A z xk * pz) ∂P ≤
        pz ^ 2 *
          ∫ u : ℝ, h u * P.real {xk : α | Real.exp (-u) < condInclusionProb P A z xk} ∂μu := by
      have h1 := integral_mono hint_lhs hint_rhs_xk hpt_xk
      rw [integral_const_mul, hfubini] at h1
      exact h1
    let g₁ : ℝ → ℝ := fun u ↦ h u * P.real {xk : α | Real.exp (-u) < condInclusionProb P A z xk}
    let g₂ : ℝ → ℝ := fun u ↦ (320 / (m : ℝ)) * r ^ (s + 1) *
      ((1 + u) * Real.exp (-(63 / 64 * u)))
    have hint_g₁ : Integrable g₁ μu := by
      have hmeas_g₁ : Measurable g₁ := by
        have hm_h : Measurable h :=
          ((continuous_const.mul (continuous_const.mul continuous_id).rexp).mul
            ((continuous_const.add continuous_id).pow s)).measurable
        have hm_p : Measurable (fun u : ℝ ↦
            P.real {xk : α | Real.exp (-u) < condInclusionProb P A z xk}) := by
          have heq : (fun u : ℝ ↦
              P.real {xk : α | Real.exp (-u) < condInclusionProb P A z xk}) = fun u : ℝ ↦
              (∫⁻ xk : α, S_joint.indicator (fun _ : α × ℝ ↦ (1 : ℝ≥0∞)) (xk, u) ∂P).toReal := by
            ext u
            have hsec : MeasurableSet {xk : α | Real.exp (-u) < condInclusionProb P A z xk} :=
              measurableSet_lt measurable_const (measurable_condInclusionProb P hA_meas z)
            have hlint : ∫⁻ xk : α,
                S_joint.indicator (fun _ : α × ℝ ↦ (1 : ℝ≥0∞)) (xk, u) ∂P =
                P {xk : α | Real.exp (-u) < condInclusionProb P A z xk} := by
              rw [← lintegral_indicator_one hsec]
              refine lintegral_congr_ae (ae_of_all P fun xk ↦ ?_)
              by_cases hx : Real.exp (-u) < condInclusionProb P A z xk <;>
                simp [S_joint, hx]
            rw [hlint, measureReal_def]
          rw [heq]
          exact (Measurable.lintegral_prod_left'
            (measurable_const.indicator hS_meas)).ennreal_toReal
        exact hm_h.mul hm_p
      refine hint_h.mono' hmeas_g₁.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hru_nn : 0 ≤ r + u := by linarith [mem_Ioi.mp hu]
      have hh_nn : 0 ≤ h u := by dsimp [h]; positivity
      have hp_le1 : P.real {xk : α | Real.exp (-u) < condInclusionProb P A z xk} ≤ 1 :=
        (measureReal_mono (subset_univ _)).trans_eq probReal_univ
      rw [Real.norm_of_nonneg (mul_nonneg hh_nn measureReal_nonneg)]
      exact mul_le_of_le_one_right hh_nn hp_le1
    have hint_g₂ : Integrable g₂ μu := by
      have hsum : Integrable (fun u : ℝ ↦
          Real.exp (-(63 / 64 * u)) + u * Real.exp (-(63 / 64 * u))) μu :=
        integrableOn_exp_neg_mul_63_64.add integrableOn_mul_exp_neg_mul_63_64
      have hmul := hsum.const_mul ((320 / (m : ℝ)) * r ^ (s + 1))
      refine hmul.congr (ae_of_all μu fun u ↦ ?_)
      dsimp [g₂]
      ring
    have hpt_u : ∀ᵐ u : ℝ ∂μu, g₁ u ≤ g₂ u := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu_pos : 0 < u := mem_Ioi.mp hu
      let a : ℝ := Real.exp (-u)
      have ha0 : 0 < a := Real.exp_pos (-u)
      have ha1 : a ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have htail := condInclusionProb_tail_le P hd hm hvc hmeas hsep A hA_mem hA_disj hA_meas
        z hpz_pos ha0 ha1
      have hlog_ea : Real.log (Real.exp 1 / a) = 1 + u := by
        rw [show Real.exp 1 / a = Real.exp (1 + u) by
          dsimp [a]; rw [Real.exp_add, Real.exp_neg, div_inv_eq_mul], Real.log_exp]
      rw [hlog_ea] at htail
      have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
      have hlin_bound : (d : ℝ) * (1 + u) + Real.log (Real.exp 1 / pz) ≤ r * (1 + u) := by
        have h1 : Real.log (Real.exp 1 / pz) ≤ Real.log (Real.exp 1 / pz) * (1 + u) :=
          le_mul_of_one_le_right hlog_pz_nn (by linarith)
        have h2 : (d : ℝ) + Real.log (Real.exp 1 / pz) ≤ r := by dsimp [r]; linarith
        calc (d : ℝ) * (1 + u) + Real.log (Real.exp 1 / pz)
            ≤ (d : ℝ) * (1 + u) + Real.log (Real.exp 1 / pz) * (1 + u) := by linarith
          _ = ((d : ℝ) + Real.log (Real.exp 1 / pz)) * (1 + u) := by ring
          _ ≤ r * (1 + u) := mul_le_mul_of_nonneg_right h2 (by linarith)
      have h64s : 64 * (s : ℝ) ≤ r := by
        have hs_le_q : (s : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr (Nat.sub_le q (k' + 1))
        linarith
      have hpow_ru : (r + u) ^ s ≤ r ^ s * Real.exp (u / 64) := by
        have hbase : r + u = r * (1 + u / r) := by
          have hr_ne : r ≠ 0 := hr_pos.ne'
          field_simp
        have hexp1 : 1 + u / r ≤ Real.exp (u / r) := by
          linarith [Real.add_one_le_exp (u / r)]
        have h1 : (1 + u / r) ^ s ≤ Real.exp ((s : ℝ) * (u / r)) := by
          refine (pow_le_pow_left₀ (by positivity) hexp1 s).trans_eq ?_
          rw [← Real.exp_nat_mul]
        have h2 : Real.exp ((s : ℝ) * (u / r)) ≤ Real.exp (u / 64) := by
          refine Real.exp_le_exp.mpr ?_
          rw [show (s : ℝ) * (u / r) = ((s : ℝ) / r) * u by ring,
            show u / 64 = (1 / 64 : ℝ) * u by ring]
          have hdiv : (s : ℝ) / r ≤ 1 / 64 := by
            rw [div_le_div_iff₀ hr_pos (by norm_num)]
            linarith
          exact mul_le_mul_of_nonneg_right hdiv hu_pos.le
        rw [hbase, mul_pow]
        exact mul_le_mul_of_nonneg_left (h1.trans h2) (pow_nonneg hr_pos.le s)
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      have htail' : P.real {xk : α | Real.exp (-u) < condInclusionProb P A z xk} ≤
          (160 / (Real.exp (-u) * (m : ℝ))) * (r * (1 + u)) :=
        htail.trans (mul_le_mul_of_nonneg_left hlin_bound (by positivity))
      have hru_nn : 0 ≤ r + u := by linarith
      have hh_nn : 0 ≤ h u := by dsimp [h]; positivity
      calc g₁ u
          = h u * P.real {xk : α | Real.exp (-u) < condInclusionProb P A z xk} := rfl
        _ ≤ h u * ((160 / (Real.exp (-u) * (m : ℝ))) * (r * (1 + u))) :=
            mul_le_mul_of_nonneg_left htail' hh_nn
        _ = (2 * Real.exp (-2 * u) * (r + u) ^ s) *
              ((160 / (Real.exp (-u) * (m : ℝ))) * (r * (1 + u))) := rfl
        _ ≤ (2 * Real.exp (-2 * u) * (r ^ s * Real.exp (u / 64))) *
              ((160 / (Real.exp (-u) * (m : ℝ))) * (r * (1 + u))) := by
            gcongr
        _ = g₂ u := by
            dsimp [g₂]
            have hexp_comb : Real.exp (-2 * u) * Real.exp (u / 64) / Real.exp (-u) =
                Real.exp (-(63 / 64 * u)) := by
              rw [div_eq_mul_inv, ← Real.exp_neg, neg_neg, ← Real.exp_add, ← Real.exp_add]
              congr 1
              ring
            rw [pow_succ r s]
            calc (2 * Real.exp (-2 * u) * (r ^ s * Real.exp (u / 64))) *
                  ((160 / (Real.exp (-u) * (m : ℝ))) * (r * (1 + u)))
                = (320 / (m : ℝ)) * (r ^ s * r) *
                    ((1 + u) * (Real.exp (-2 * u) * Real.exp (u / 64) / Real.exp (-u))) := by
                  ring
              _ = (320 / (m : ℝ)) * (r ^ s * r) * ((1 + u) * Real.exp (-(63 / 64 * u))) := by
                  rw [hexp_comb]
    have hint_u_mono : (∫ u : ℝ, g₁ u ∂μu) ≤ ∫ u : ℝ, g₂ u ∂μu :=
      integral_mono_ae hint_g₁ hint_g₂ hpt_u
    have hint_g₂_le : (∫ u : ℝ, g₂ u ∂μu) ≤ (960 / (m : ℝ)) * r ^ (s + 1) := by
      have hconst : ∫ u : ℝ, g₂ u ∂μu =
          ((320 / (m : ℝ)) * r ^ (s + 1)) *
            ∫ u : ℝ in Ioi 0, (1 + u) * Real.exp (-(63 / 64 * u)) := by
        dsimp [g₂]
        exact integral_const_mul ((320 / (m : ℝ)) * r ^ (s + 1))
          (fun u : ℝ ↦ (1 + u) * Real.exp (-(63 / 64 * u)))
      rw [hconst]
      have hcoeff_nn : 0 ≤ (320 / (m : ℝ)) * r ^ (s + 1) := by positivity
      calc ((320 / (m : ℝ)) * r ^ (s + 1)) *
            ∫ u : ℝ in Ioi 0, (1 + u) * Real.exp (-(63 / 64 * u))
          ≤ ((320 / (m : ℝ)) * r ^ (s + 1)) * 3 :=
            mul_le_mul_of_nonneg_left gamma_linear_exp_integral_le hcoeff_nn
        _ = (960 / (m : ℝ)) * r ^ (s + 1) := by ring
    have hfinal :
        ∫ xk : α, momentIntegrand d q (k' + 1) (condInclusionProb P A z xk * pz) ∂P ≤
        pz ^ 2 * ((960 / (m : ℝ)) * r ^ (s + 1)) :=
      hint_step1.trans (mul_le_mul_of_nonneg_left (hint_u_mono.trans hint_g₂_le) (sq_nonneg pz))
    refine hfinal.trans_eq ?_
    rw [momentIntegrand_of_pos d q k' hpz_pos, hs_succ]
    dsimp [r]
    ring

end OverlapMomentHelpers

/-! ### 1. Measurability and Fubini Moment Identity -/

section OverlapMoments

/-- Joint measurability of $(S, T) \mapsto P(A(S) \cap A(T))$ when $A$ is jointly measurable. -/
theorem measurable_overlap {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] {m : ℕ}
    {A : (Fin m → α) → Set α} (hA : MeasurableSet {p : (Fin m → α) × α | p.2 ∈ A p.1}) :
    Measurable (fun p : (Fin m → α) × (Fin m → α) ↦ P.real (A p.1 ∩ A p.2)) := by
  let K : Set (((Fin m → α) × (Fin m → α)) × α) :=
    {q | q.2 ∈ A q.1.1 ∧ q.2 ∈ A q.1.2}
  have hK_meas : MeasurableSet K := by
    have heq : K =
        ((fun q : ((Fin m → α) × (Fin m → α)) × α ↦ (q.1.1, q.2)) ⁻¹'
          {r : (Fin m → α) × α | r.2 ∈ A r.1}) ∩
        ((fun q : ((Fin m → α) × (Fin m → α)) × α ↦ (q.1.2, q.2)) ⁻¹'
          {r : (Fin m → α) × α | r.2 ∈ A r.1}) := by
      ext q; simp [K]
    rw [heq]
    exact (hA.preimage ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).inter
      (hA.preimage ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have heq : (fun p : (Fin m → α) × (Fin m → α) ↦ P.real (A p.1 ∩ A p.2)) = fun p ↦
      (∫⁻ x : α, K.indicator (1 : (((Fin m → α) × (Fin m → α)) × α) → ℝ≥0∞)
        (p, x) ∂P).toReal := by
    ext p
    have hsec_meas : MeasurableSet (A p.1 ∩ A p.2) :=
      (hA.preimage (measurable_const.prodMk measurable_id)).inter
        (hA.preimage (measurable_const.prodMk measurable_id))
    have hlint : ∫⁻ x : α,
        K.indicator (1 : (((Fin m → α) × (Fin m → α)) × α) → ℝ≥0∞) (p, x) ∂P =
        P (A p.1 ∩ A p.2) := by
      rw [← lintegral_indicator_one hsec_meas]
      refine lintegral_congr_ae (ae_of_all P fun x ↦ ?_)
      by_cases hx : x ∈ A p.1 ∩ A p.2
      · have hK : (p, x) ∈ K := hx
        dsimp only; rw [indicator_of_mem hx, indicator_of_mem hK]; rfl
      · have hK : (p, x) ∉ K := hx
        dsimp only; rw [indicator_of_notMem hx, indicator_of_notMem hK]
    rw [hlint, measureReal_def]
  rw [heq]
  exact (Measurable.lintegral_prod_right' (measurable_const.indicator hK_meas)).ennreal_toReal

/-- Fubini double-counting identity `\eqref{eq:momentfubini}`:
for independent $S, T \sim P^{\otimes m}$,
\[
  \mathbb{E}_{S, T}\bigl[P(A(S) \cap A(T))^q\bigr] = M_q.
\] -/
theorem integral_overlap_pow_eq_weightedOverlapMoment {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] {m : ℕ}
    {A : (Fin m → α) → Set α} (hA : MeasurableSet {p : (Fin m → α) × α | p.2 ∈ A p.1})
    (d q : ℕ) :
    ∫ p : (Fin m → α) × (Fin m → α), P.real (A p.1 ∩ A p.2) ^ q
        ∂((Measure.pi fun _ : Fin m ↦ P).prod (Measure.pi fun _ : Fin m ↦ P)) =
      weightedOverlapMoment P A d q q := by
  let μm : Measure (Fin m → α) := Measure.pi fun _ : Fin m ↦ P
  let μProd : Measure ((Fin m → α) × (Fin m → α)) := μm.prod μm
  let μq : Measure (Fin q → α) := Measure.pi fun _ : Fin q ↦ P
  let H : Set (((Fin m → α) × (Fin m → α)) × (Fin q → α)) :=
    {r | ∀ j : Fin q, r.2 j ∈ A r.1.1 ∧ r.2 j ∈ A r.1.2}
  have hH_meas : MeasurableSet H := by
    have heq : H = ⋂ j : Fin q,
        (((fun r : ((Fin m → α) × (Fin m → α)) × (Fin q → α) ↦ (r.1.1, r.2 j)) ⁻¹'
          {s : (Fin m → α) × α | s.2 ∈ A s.1}) ∩
         ((fun r : ((Fin m → α) × (Fin m → α)) × (Fin q → α) ↦ (r.1.2, r.2 j)) ⁻¹'
          {s : (Fin m → α) × α | s.2 ∈ A s.1})) := by
      ext r; simp [H]
    rw [heq]
    exact MeasurableSet.iInter fun j ↦
      (hA.preimage ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_pi_apply j).comp measurable_snd))).inter
      (hA.preimage ((measurable_snd.comp measurable_fst).prodMk
        ((measurable_pi_apply j).comp measurable_snd)))
  have hint_H : Integrable (H.indicator (fun _ ↦ (1 : ℝ))) (μProd.prod μq) :=
    (integrable_const (1 : ℝ)).indicator hH_meas
  have hL :
      ∫ p : (Fin m → α) × (Fin m → α),
        (∫ X : Fin q → α, H.indicator (fun _ ↦ (1 : ℝ)) (p, X) ∂μq) ∂μProd =
      ∫ p : (Fin m → α) × (Fin m → α), P.real (A p.1 ∩ A p.2) ^ q ∂μProd := by
    refine integral_congr_ae (ae_of_all μProd fun p ↦ ?_)
    have hsec_meas : MeasurableSet (A p.1 ∩ A p.2) :=
      (hA.preimage (measurable_const.prodMk measurable_id)).inter
        (hA.preimage (measurable_const.prodMk measurable_id))
    have hpi_meas : MeasurableSet (Set.pi Set.univ (fun _ : Fin q ↦ A p.1 ∩ A p.2)) :=
      MeasurableSet.univ_pi fun _ ↦ hsec_meas
    have hind_eq : (fun X : Fin q → α ↦ H.indicator (fun _ ↦ (1 : ℝ)) (p, X)) =
        (Set.pi Set.univ (fun _ : Fin q ↦ A p.1 ∩ A p.2)).indicator (fun _ ↦ (1 : ℝ)) := by
      ext X
      by_cases hX : X ∈ Set.pi Set.univ (fun _ : Fin q ↦ A p.1 ∩ A p.2)
      · have hH : (p, X) ∈ H := fun j ↦ hX j (mem_univ j)
        rw [indicator_of_mem hH, indicator_of_mem hX]
      · have hH : (p, X) ∉ H := fun h ↦ hX fun j _ ↦ h j
        rw [indicator_of_notMem hH, indicator_of_notMem hX]
    dsimp only
    rw [hind_eq, integral_indicator hpi_meas, integral_const, smul_eq_mul, mul_one,
      measureReal_def, Measure.restrict_apply MeasurableSet.univ, univ_inter,
      Measure.pi_pi (fun _ : Fin q ↦ P) (fun _ : Fin q ↦ A p.1 ∩ A p.2),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow]
    rfl
  have hR :
      ∫ X : Fin q → α,
        (∫ p : (Fin m → α) × (Fin m → α), H.indicator (fun _ ↦ (1 : ℝ)) (p, X) ∂μProd) ∂μq =
      weightedOverlapMoment P A d q q := by
    rw [weightedOverlapMoment_def]
    refine integral_congr_ae (ae_of_all μq fun X ↦ ?_)
    have hprod_meas : MeasurableSet (condEvent A X ×ˢ condEvent A X) :=
      (measurableSet_condEvent hA X).prod (measurableSet_condEvent hA X)
    have hind_eq : (fun p : (Fin m → α) × (Fin m → α) ↦ H.indicator (fun _ ↦ (1 : ℝ)) (p, X)) =
        (condEvent A X ×ˢ condEvent A X).indicator (fun _ ↦ (1 : ℝ)) := by
      ext p
      by_cases hp : p ∈ condEvent A X ×ˢ condEvent A X
      · have hH : (p, X) ∈ H := fun j ↦
          ⟨(mem_condEvent_iff A X p.1).mp hp.1 j, (mem_condEvent_iff A X p.2).mp hp.2 j⟩
        rw [indicator_of_mem hH, indicator_of_mem hp]
      · have hH : (p, X) ∉ H := fun h ↦
          hp ⟨(mem_condEvent_iff A X p.1).mpr fun j ↦ (h j).1,
            (mem_condEvent_iff A X p.2).mpr fun j ↦ (h j).2⟩
        rw [indicator_of_notMem hH, indicator_of_notMem hp]
    dsimp only
    rw [hind_eq, integral_indicator hprod_meas, integral_const, smul_eq_mul, mul_one,
      measureReal_def, Measure.restrict_apply MeasurableSet.univ, univ_inter,
      Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def,
      ← jointInclusionProb_def P A X, ← sq,
      momentIntegrand_eq_sq d q (jointInclusionProb_nonneg P A X)]
  rw [← hL, ← hR]
  exact integral_integral_swap (f := fun p X ↦ H.indicator (fun _ ↦ (1 : ℝ)) (p, X)) hint_H

/-- One-step overlap moment contraction `\eqref{eq:onestepcontraction}`:
for $1 \le k \le q$,
\[
  M_k \le \frac{960}{m} M_{k-1}.
\] -/
theorem weightedOverlapMoment_succ_le {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P]
    {𝒞 : Set (Set α)} {d m q k' : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) (hk : k' + 1 ≤ q)
    (hvc : ProbabilityTheory.vcDim 𝒞 = (d : ℕ∞))
    (hmeas : ∀ R ∈ 𝒞, MeasurableSet R)
    (hsep : ProbabilityTheory.HasCountablePointwiseDense (ProbabilityTheory.indicatorClass 𝒞))
    (A : (Fin m → α) → Set α)
    (hA_mem : ∀ S, A S ∈ 𝒞)
    (hA_disj : ∀ S (i : Fin m), S i ∉ A S)
    (hA_meas : MeasurableSet {p : (Fin m → α) × α | p.2 ∈ A p.1}) :
    weightedOverlapMoment P A d q (k' + 1) ≤
      (960 / (m : ℝ)) * weightedOverlapMoment P A d q k' := by
  let μk' : Measure (Fin k' → α) := Measure.pi fun _ : Fin k' ↦ P
  let μk : Measure (Fin (k' + 1) → α) := Measure.pi fun _ : Fin (k' + 1) ↦ P
  let e : (Fin (k' + 1) → α) ≃ᵐ α × (Fin k' → α) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k' + 1) ↦ α) (Fin.last k')
  have hmp : MeasurePreserving e.symm (P.prod μk') μk :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (k' + 1) ↦ P) (Fin.last k')).symm
  have he_last : ∀ (xk : α) (z : Fin k' → α), e.symm (xk, z) (Fin.last k') = xk := by
    intro xk z
    simp [e]
  have he_init : ∀ (xk : α) (z : Fin k' → α), Fin.init (e.symm (xk, z)) = z := by
    intro xk z
    ext j
    rw [Fin.init_def]
    simp [e]
  have hint_prod : Integrable (fun p : α × (Fin k' → α) ↦
      momentIntegrand d q (k' + 1) (jointInclusionProb P A (e.symm p))) (P.prod μk') :=
    hmp.integrable_comp_of_integrable (integrable_momentIntegrand P hA_meas d q (k' + 1))
  have hrewrite : weightedOverlapMoment P A d q (k' + 1) =
      ∫ z : Fin k' → α, (∫ xk : α, momentIntegrand d q (k' + 1)
        (condInclusionProb P A z xk * jointInclusionProb P A z) ∂P) ∂μk' := by
    rw [weightedOverlapMoment_def, ← hmp.integral_comp', integral_prod_symm _ hint_prod]
    refine integral_congr_ae (ae_of_all μk' fun z ↦ integral_congr_ae (ae_of_all P fun xk ↦ ?_))
    dsimp only
    rw [jointInclusionProb_succ P A (e.symm (xk, z)), he_init xk z, he_last xk z]
  rw [hrewrite, weightedOverlapMoment_def, ← integral_const_mul]
  have hint_lhs : Integrable (fun z : Fin k' → α ↦
      ∫ xk : α, momentIntegrand d q (k' + 1)
        (condInclusionProb P A z xk * jointInclusionProb P A z) ∂P) μk' := by
    convert hint_prod.integral_prod_right using 2 with z
    congr 1 with xk
    rw [jointInclusionProb_succ P A (e.symm (xk, z)), he_init xk z, he_last xk z]
  have hint_rhs : Integrable (fun z : Fin k' → α ↦
      (960 / (m : ℝ)) * momentIntegrand d q k' (jointInclusionProb P A z)) μk' :=
    (integrable_momentIntegrand P hA_meas d q k').const_mul (960 / (m : ℝ))
  exact integral_mono hint_lhs hint_rhs fun z ↦
    fiber_moment_step_le P hd hm hk hvc hmeas hsep A hA_mem hA_disj hA_meas z

/-- Iterated overlap moment bound: for every $k \le q$,
\[
  M_k \le \left(\frac{960}{m}\right)^k \bigl(64(d + q) + 1\bigr)^q.
\] -/
theorem weightedOverlapMoment_le_of_le {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P]
    {𝒞 : Set (Set α)} {d m q k : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) (hk : k ≤ q)
    (hvc : ProbabilityTheory.vcDim 𝒞 = (d : ℕ∞))
    (hmeas : ∀ R ∈ 𝒞, MeasurableSet R)
    (hsep : ProbabilityTheory.HasCountablePointwiseDense (ProbabilityTheory.indicatorClass 𝒞))
    (A : (Fin m → α) → Set α)
    (hA_mem : ∀ S, A S ∈ 𝒞)
    (hA_disj : ∀ S (i : Fin m), S i ∉ A S)
    (hA_meas : MeasurableSet {p : (Fin m → α) × α | p.2 ∈ A p.1}) :
    weightedOverlapMoment P A d q k ≤
      (960 / (m : ℝ)) ^ k * (64 * ((d : ℝ) + (q : ℝ)) + 1) ^ q := by
  induction k with
  | zero =>
    rw [weightedOverlapMoment_zero, pow_zero, one_mul]
  | succ k' ih =>
    have hk' : k' ≤ q := by omega
    have hstep := weightedOverlapMoment_succ_le P hd hm hk hvc hmeas hsep A hA_mem hA_disj hA_meas
    have hrec := mul_le_mul_of_nonneg_left (ih hk') (by positivity : 0 ≤ 960 / (m : ℝ))
    refine hstep.trans (hrec.trans_eq ?_)
    rw [pow_succ']
    ring

/-- Explicit $q$-th overlap moment bound `\eqref{eq:momentbound}`:
for independent $S, T \sim P^{\otimes m}$ and every $q \ge 1$,
\[
  \mathbb{E}_{S, T}\bigl[P(A(S) \cap A(T))^q\bigr]
  \le \left(62400\,\frac{d + q}{m}\right)^q.
\] -/
theorem overlap_moment_le {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P]
    {𝒞 : Set (Set α)} {d m q : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    (hvc : ProbabilityTheory.vcDim 𝒞 = (d : ℕ∞))
    (hmeas : ∀ R ∈ 𝒞, MeasurableSet R)
    (hsep : ProbabilityTheory.HasCountablePointwiseDense (ProbabilityTheory.indicatorClass 𝒞))
    (A : (Fin m → α) → Set α)
    (hA_mem : ∀ S, A S ∈ 𝒞)
    (hA_disj : ∀ S (i : Fin m), S i ∉ A S)
    (hA_meas : MeasurableSet {p : (Fin m → α) × α | p.2 ∈ A p.1}) :
    ∫ p : (Fin m → α) × (Fin m → α), P.real (A p.1 ∩ A p.2) ^ q
        ∂((Measure.pi fun _ : Fin m ↦ P).prod (Measure.pi fun _ : Fin m ↦ P)) ≤
      (62400 * (((d : ℝ) + (q : ℝ)) / (m : ℝ))) ^ q := by
  rw [integral_overlap_pow_eq_weightedOverlapMoment P hA_meas d q]
  have hle := weightedOverlapMoment_le_of_le P hd hm (le_refl q) hvc hmeas hsep
    A hA_mem hA_disj hA_meas
  refine hle.trans ?_
  have hd1 : (1 : ℝ) ≤ (d : ℝ) + (q : ℝ) := by
    have hd' : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
    have hq' : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    linarith
  have hbase : 64 * ((d : ℝ) + (q : ℝ)) + 1 ≤ 65 * ((d : ℝ) + (q : ℝ)) := by linarith
  have hpow : (64 * ((d : ℝ) + (q : ℝ)) + 1) ^ q ≤ (65 * ((d : ℝ) + (q : ℝ))) ^ q :=
    pow_le_pow_left₀ (by positivity) hbase q
  have hmul : (960 / (m : ℝ)) ^ q * (64 * ((d : ℝ) + (q : ℝ)) + 1) ^ q ≤
      (960 / (m : ℝ)) ^ q * (65 * ((d : ℝ) + (q : ℝ))) ^ q :=
    mul_le_mul_of_nonneg_left hpow (by positivity)
  refine hmul.trans_eq ?_
  rw [← mul_pow]
  congr 1
  ring

/-- **Proposition `prop:moment` (`arXiv:2606.13614v1`)**:
Let $P$ be a probability measure on $\alpha$, let $\mathcal{C}$ be a measurable VC class of subsets
of $\alpha$ with $\mathrm{VC}(\mathcal{C}) = d \ge 1$ whose indicator class admits a countable
pointwise-dense subclass, and let $A : \alpha^m \to \mathcal{C}$ ($m \ge 1$) be a jointly
measurable deterministic selector satisfying $A(S) \cap S = \emptyset$ for every $S$. For
independent $S, T \sim P^{\otimes m}$ and every integer $q \ge 1$,
\[
  \bigl\|P(A(S) \cap A(T))\bigr\|_{L_q} \le 62400\,\frac{d + q}{m}.
\] -/
theorem overlap_lpNorm_le {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P]
    {𝒞 : Set (Set α)} {d m q : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) (hq : 1 ≤ q)
    (hvc : ProbabilityTheory.vcDim 𝒞 = (d : ℕ∞))
    (hmeas : ∀ R ∈ 𝒞, MeasurableSet R)
    (hsep : ProbabilityTheory.HasCountablePointwiseDense (ProbabilityTheory.indicatorClass 𝒞))
    (A : (Fin m → α) → Set α)
    (hA_mem : ∀ S, A S ∈ 𝒞)
    (hA_disj : ∀ S (i : Fin m), S i ∉ A S)
    (hA_meas : MeasurableSet {p : (Fin m → α) × α | p.2 ∈ A p.1}) :
    MeasureTheory.lpNorm (fun p : (Fin m → α) × (Fin m → α) ↦ P.real (A p.1 ∩ A p.2)) q
        ((Measure.pi fun _ : Fin m ↦ P).prod (Measure.pi fun _ : Fin m ↦ P)) ≤
      62400 * (((d : ℝ) + (q : ℝ)) / (m : ℝ)) := by
  let μProd : Measure ((Fin m → α) × (Fin m → α)) :=
    (Measure.pi fun _ : Fin m ↦ P).prod (Measure.pi fun _ : Fin m ↦ P)
  let f : (Fin m → α) × (Fin m → α) → ℝ := fun p ↦ P.real (A p.1 ∩ A p.2)
  have hf_meas : AEStronglyMeasurable f μProd :=
    (measurable_overlap P hA_meas).aestronglyMeasurable
  have hq0 : ((q : ℝ≥0∞)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq_top : ((q : ℝ≥0∞)) ≠ ∞ := ENNReal.natCast_ne_top q
  have hlp : MeasureTheory.lpNorm f q μProd =
      (∫ p, f p ^ q ∂μProd) ^ (q : ℝ)⁻¹ := by
    rw [MeasureTheory.lpNorm_eq_integral_norm_rpow_toReal hq0 hq_top hf_meas,
      ENNReal.toReal_natCast]
    congr 1
    refine integral_congr_ae (ae_of_all μProd fun p ↦ ?_)
    dsimp only [f]
    rw [Real.norm_of_nonneg measureReal_nonneg, Real.rpow_natCast]
  rw [hlp]
  have hmom := overlap_moment_le P hd hm (q := q) hvc hmeas hsep A hA_mem hA_disj hA_meas
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hrhs_nn : 0 ≤ 62400 * (((d : ℝ) + (q : ℝ)) / (m : ℝ)) := by positivity
  have hrpow := Real.rpow_le_rpow (integral_nonneg fun _ ↦ pow_nonneg measureReal_nonneg q)
    hmom (inv_nonneg.mpr hq_pos.le)
  refine hrpow.trans_eq ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul hrhs_nn, mul_inv_cancel₀ hq_pos.ne', Real.rpow_one]

end OverlapMoments

end Papers.arxiv_2606_13614
