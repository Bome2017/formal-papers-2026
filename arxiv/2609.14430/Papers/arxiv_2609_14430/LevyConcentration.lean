module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Osekowski, "On the weighted weak-type
   constant for the dyadic square function", arXiv:2609.14430, https://arxiv.org/abs/2609.14430.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_14430.LevyAsymptotics

import Mathlib.MeasureTheory.Measure.LevyConvergence

/-!
# Lévy Continuity and Uniform Tail Concentration for Lemma 2.5

This module proves the pointwise characteristic-function convergence
$\psi_{\eta_N}(t) \to \exp(3 i t / 8)$, deduces weak convergence of the law of $\eta_N$ to
$\delta_{3/8}$ via Lévy's continuity theorem, and establishes Lemma 2.5 (`\label{prob}`,
`\eqref{limit}`) of Adam Osękowski (`arXiv:2609.14430`):
$$\mathbb{P}\left(\sum_{k=1}^{2^N} \xi_k \ge N 2^{N-2}\right) \ge \frac{1}{3}$$
for all sufficiently large $N$, uniformly over all probability spaces and independent realizations
of `HasOsekowskiXiLaw N`.

## Main declarations

* `Papers.arxiv_2609_14430.tendsto_osekowskiRemainder`: pointwise convergence
  $r_N(t) \to 3 i t / 8$.
* `Papers.arxiv_2609_14430.tendsto_osekowskiEtaCharFun`: pointwise characteristic-function limit
  $\psi_{\xi_1}(t/(N 2^N))^{2^N} \to \exp(3 i t / 8)$.
* `Papers.arxiv_2609_14430.osekowskiEtaProbMeasure`,
  `Papers.arxiv_2609_14430.tendsto_osekowskiEtaProbMeasure`,
  `Papers.arxiv_2609_14430.tendsto_osekowskiEtaMeasure_real_Ici`: weak convergence of $\eta_N$ to
  $\delta_{3/8}$ and Portmanteau convergence $\mathbb{P}(\eta_N \ge 1/4) \to 1$.
* `Papers.arxiv_2609_14430.measureReal_sum_osekowskiXi_ge_eq`,
  `Papers.arxiv_2609_14430.eventually_measureReal_sum_osekowskiXi_ge`,
  `Papers.arxiv_2609_14430.exists_nat_measureReal_sum_osekowskiXi_ge`: uniform eventual
  concentration lower bound $\mathbb{P}(\sum_{k=1}^{2^N} \xi_k \ge N 2^{N-2}) \ge 1/3$.

## Source correspondence

* `weak_square_example.tex`, Section 2.2, Lemma 2.5 (`\label{prob}`, lines 384–423) and display
  `\eqref{limit}` (line 365): `tendsto_osekowskiRemainder`, `tendsto_osekowskiEtaCharFun`,
  `tendsto_osekowskiEtaProbMeasure`, `tendsto_osekowskiEtaMeasure_real_Ici`,
  `measureReal_sum_osekowskiXi_ge_eq`, `eventually_measureReal_sum_osekowskiXi_ge`,
  `exists_nat_measureReal_sum_osekowskiXi_ge`.

## Formalization Notes

None.
-/

public section

open Filter Asymptotics MeasureTheory
open scoped Topology ENNReal

namespace Papers.arxiv_2609_14430

private lemma tendsto_cutoff_sub_half_div :
    Tendsto (fun N : ℕ ↦ ((osekowskiCutoff N : ℝ) - (N : ℝ) / 2) / (N : ℝ)) atTop (𝓝 (0 : ℝ)) := by
  refine squeeze_zero_norm' (a := fun N : ℕ ↦ (Real.sqrt (N : ℝ))⁻¹ + (N : ℝ)⁻¹) ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hle1 : (⌊(N : ℝ) / 2 + Real.sqrt (Real.log (N : ℝ))⌋₊ : ℝ) ≤
        (N : ℝ) / 2 + Real.sqrt (Real.log (N : ℝ)) :=
      Nat.floor_le (by positivity)
    have hle2 : (N : ℝ) / 2 + Real.sqrt (Real.log (N : ℝ)) <
        (⌊(N : ℝ) / 2 + Real.sqrt (Real.log (N : ℝ))⌋₊ : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have habs : |(osekowskiCutoff N : ℝ) - (N : ℝ) / 2| ≤ Real.sqrt (Real.log (N : ℝ)) + 1 := by
      rw [osekowskiCutoff_def, abs_le]
      have hsqrt_nonneg : 0 ≤ Real.sqrt (Real.log (N : ℝ)) := Real.sqrt_nonneg _
      constructor <;> linarith
    have hsqrt_le : Real.sqrt (Real.log (N : ℝ)) ≤ Real.sqrt (N : ℝ) :=
      Real.sqrt_le_sqrt (by linarith [Real.log_le_sub_one_of_pos hN_pos])
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hN_pos]
    calc
      |(osekowskiCutoff N : ℝ) - (N : ℝ) / 2| / (N : ℝ)
        ≤ (Real.sqrt (N : ℝ) + 1) / (N : ℝ) := by
          gcongr
          linarith
      _ = (Real.sqrt (N : ℝ))⁻¹ + (N : ℝ)⁻¹ := by
          rw [add_div, one_div]
          congr 1
          have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) :=
            Real.mul_self_sqrt hN_pos.le
          have hsqrt_ne : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
          field_simp
          linarith
  · have h1 : Tendsto (fun N : ℕ ↦ (Real.sqrt (N : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have h2 : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa using h1.add h2

private lemma tendsto_const_div_one_sub_inv_four_pow (c : ℂ) (k : ℂ) (hk : k ≠ 0) :
    Tendsto (fun N : ℕ ↦ c / (k * (1 - (4 : ℂ)⁻¹ ^ N))) atTop (𝓝 (c / k)) := by
  have hpow : Tendsto (fun N : ℕ ↦ (4 : ℂ)⁻¹ ^ N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by norm_num)
  have hsub : Tendsto (fun N : ℕ ↦ (1 : ℂ) - (4 : ℂ)⁻¹ ^ N) atTop (𝓝 (1 - 0)) :=
    (tendsto_const_nhds (x := (1 : ℂ))).sub hpow
  rw [sub_zero] at hsub
  have hden : Tendsto (fun N : ℕ ↦ k * (1 - (4 : ℂ)⁻¹ ^ N)) atTop (𝓝 (k * 1)) :=
    (tendsto_const_nhds (x := k)).mul hsub
  rw [mul_one] at hden
  exact (tendsto_const_nhds (x := c)).div hden hk

/-- Pointwise limit $r_N(t) \to 3 i t / 8$ as $N \to \infty$ for every $t \in \mathbb{R}$. -/
theorem tendsto_osekowskiRemainder (t : ℝ) :
    Tendsto (fun N : ℕ ↦ osekowskiRemainder N t) atTop
      (𝓝 (3 * Complex.I * (t : ℂ) / 8)) := by
  have hI1 : Tendsto (fun N : ℕ ↦ (2 : ℂ) ^ N * osekowskiTermI1 N t) atTop (𝓝 0) :=
    (osekowskiTermI1_isLittleO t).tendsto_div_nhds_zero.congr fun N ↦ by
      rw [inv_pow, div_inv_eq_mul, mul_comm]
  have hI2 : Tendsto (fun N : ℕ ↦ (2 : ℂ) ^ N * osekowskiTermI2 N t) atTop (𝓝 0) :=
    (osekowskiTermI2_isLittleO t).tendsto_div_nhds_zero.congr fun N ↦ by
      rw [inv_pow, div_inv_eq_mul, mul_comm]
  have hmain :=
    tendsto_const_div_one_sub_inv_four_pow (3 * Complex.I * (t : ℂ)) 8 (by norm_num)
  have herr1 :
      Tendsto
        (fun N : ℕ ↦
          (2 : ℂ) ^ N * (((4 : ℂ)⁻¹ ^ N - (4 : ℂ)⁻¹ ^ osekowskiCutoff N) / (1 - (4 : ℂ)⁻¹ ^ N)))
        atTop (𝓝 0) := by
    have hreal :
        Tendsto
          (fun N : ℕ ↦
            (2 : ℝ) ^ N *
              (((4 : ℝ)⁻¹ ^ N - (4 : ℝ)⁻¹ ^ osekowskiCutoff N) / (1 - (4 : ℝ)⁻¹ ^ N)))
          atTop (𝓝 0) := by
      refine squeeze_zero_norm'
        (a := fun N : ℕ ↦
          ((2 : ℝ)⁻¹ ^ N + 4 * (4 : ℝ) ^ (-Real.sqrt (Real.log N))) / |1 - (4 : ℝ)⁻¹ ^ N|) ?_ ?_
      · filter_upwards [eventually_ge_atTop 1] with N hN
        have h2N_pos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
        rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos h2N_pos, mul_div_assoc']
        gcongr
        have htri : |(4 : ℝ)⁻¹ ^ N - (4 : ℝ)⁻¹ ^ osekowskiCutoff N| ≤
            (4 : ℝ)⁻¹ ^ N + (4 : ℝ)⁻¹ ^ osekowskiCutoff N := by
          have h1 : 0 ≤ (4 : ℝ)⁻¹ ^ N := by positivity
          have h2 : 0 ≤ (4 : ℝ)⁻¹ ^ osekowskiCutoff N := by positivity
          rw [abs_le]
          constructor <;> linarith
        have h24 : (2 : ℝ) ^ N * (4 : ℝ)⁻¹ ^ N = (2 : ℝ)⁻¹ ^ N := by
          rw [← mul_pow]
          norm_num
        have hcut : (2 : ℝ) ^ N * (4 : ℝ)⁻¹ ^ osekowskiCutoff N ≤
            4 * (4 : ℝ) ^ (-Real.sqrt (Real.log N)) := by
          have hb := inv_four_pow_cutoff_le N
          have hrpow :
              (4 : ℝ) ^ (-((N : ℝ) / 2) - Real.sqrt (Real.log N)) =
                (2 : ℝ)⁻¹ ^ N * (4 : ℝ) ^ (-Real.sqrt (Real.log N)) := by
            have hsub : -((N : ℝ) / 2) - Real.sqrt (Real.log N) =
                (-((N : ℝ) / 2)) + (-Real.sqrt (Real.log N)) := by ring
            rw [hsub, Real.rpow_add (by norm_num), four_rpow_neg_half_nat]
          calc
            (2 : ℝ) ^ N * (4 : ℝ)⁻¹ ^ osekowskiCutoff N
              ≤ (2 : ℝ) ^ N *
                  (4 * ((2 : ℝ)⁻¹ ^ N * (4 : ℝ) ^ (-Real.sqrt (Real.log N)))) := by
                gcongr
                exact hb.trans_eq (by rw [hrpow])
            _ = 4 * ((2 : ℝ) ^ N * (2 : ℝ)⁻¹ ^ N) * (4 : ℝ) ^ (-Real.sqrt (Real.log N)) := by ring
            _ = 4 * (4 : ℝ) ^ (-Real.sqrt (Real.log N)) := by
                rw [← mul_pow]
                norm_num
        calc
          (2 : ℝ) ^ N * |(4 : ℝ)⁻¹ ^ N - (4 : ℝ)⁻¹ ^ osekowskiCutoff N|
            ≤ (2 : ℝ) ^ N * ((4 : ℝ)⁻¹ ^ N + (4 : ℝ)⁻¹ ^ osekowskiCutoff N) := by gcongr
          _ = (2 : ℝ) ^ N * (4 : ℝ)⁻¹ ^ N + (2 : ℝ) ^ N * (4 : ℝ)⁻¹ ^ osekowskiCutoff N :=
              mul_add _ _ _
          _ ≤ (2 : ℝ)⁻¹ ^ N + 4 * (4 : ℝ) ^ (-Real.sqrt (Real.log N)) := by
              rw [h24]
              gcongr
      · have hnum :
            Tendsto (fun N : ℕ ↦ (2 : ℝ)⁻¹ ^ N + 4 * (4 : ℝ) ^ (-Real.sqrt (Real.log N)))
              atTop (𝓝 0) := by
          have hp : Tendsto (fun N : ℕ ↦ (2 : ℝ)⁻¹ ^ N) atTop (𝓝 0) :=
            tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
          simpa using hp.add (tendsto_const_nhds.mul tendsto_four_rpow_neg_sqrt_log)
        have hden : Tendsto (fun N : ℕ ↦ |1 - (4 : ℝ)⁻¹ ^ N|) atTop (𝓝 1) := by
          have hp : Tendsto (fun N : ℕ ↦ (4 : ℝ)⁻¹ ^ N) atTop (𝓝 0) :=
            tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
          have hsub : Tendsto (fun N : ℕ ↦ (1 : ℝ) - (4 : ℝ)⁻¹ ^ N) atTop (𝓝 (1 - 0)) :=
            (tendsto_const_nhds (x := (1 : ℝ))).sub hp
          rw [sub_zero] at hsub
          simpa using hsub.abs
        rw [show (0 : ℝ) = 0 / 1 by ring]
        exact hnum.div hden one_ne_zero
    rw [← Complex.ofReal_zero]
    exact (Complex.continuous_ofReal.continuousAt.tendsto.comp hreal).congr fun N ↦ by
      dsimp only [Function.comp_apply]
      push_cast
      rfl
  have herr2 :
      Tendsto
        (fun N : ℕ ↦
          (3 * Complex.I * (t : ℂ)) / (4 * (1 - (4 : ℂ)⁻¹ ^ N)) *
            (((osekowskiCutoff N : ℂ) - (N : ℂ) / 2) / (N : ℂ)))
        atTop (𝓝 0) := by
    have hfac1 :=
      tendsto_const_div_one_sub_inv_four_pow (3 * Complex.I * (t : ℂ)) 4 (by norm_num)
    have hfac2 :
        Tendsto (fun N : ℕ ↦ (((osekowskiCutoff N : ℂ) - (N : ℂ) / 2) / (N : ℂ))) atTop (𝓝 0) := by
      rw [← Complex.ofReal_zero]
      exact (Complex.continuous_ofReal.continuousAt.tendsto.comp
        tendsto_cutoff_sub_half_div).congr fun N ↦ by
        dsimp only [Function.comp_apply]
        push_cast
        rfl
    simpa using hfac1.mul hfac2
  have hI3 :
      Tendsto (fun N : ℕ ↦ (2 : ℂ) ^ N * (osekowskiTermI3 N t - 1)) atTop
        (𝓝 (3 * Complex.I * (t : ℂ) / 8)) := by
    have hsum := (hmain.add herr1).add herr2
    simp only [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [osekowskiTermI3_eq hN t]
    set d : ℂ := 1 - (4 : ℂ)⁻¹ ^ N
    have hd : d ≠ 0 := one_sub_inv_four_pow_complex_ne_zero hN
    have h2N_ne : (2 : ℂ) ^ N ≠ 0 := pow_ne_zero N (by norm_num)
    have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hd, hN_ne, h2N_ne]
    ring
  have htot := (hI1.add hI2).add hI3
  simp only [add_zero, zero_add] at htot
  refine htot.congr fun N ↦ ?_
  rw [osekowskiRemainder_def, osekowskiXiCharFun_eq_add_terms]
  ring

/-- Pointwise characteristic-function convergence:
$\psi_{\xi_1}(t / (N 2^N))^{2^N} \to \exp(3 i t / 8)$ as $N \to \infty$ for every
$t \in \mathbb{R}$. -/
theorem tendsto_osekowskiEtaCharFun (t : ℝ) :
    Tendsto
      (fun N : ℕ ↦ (osekowskiXiCharFun N (t / ((N : ℝ) * (2 : ℝ) ^ N))) ^ (2 ^ N))
      atTop
      (𝓝 (Complex.exp (3 * Complex.I * (t : ℂ) / 8))) := by
  let z : ℂ := 3 * Complex.I * (t : ℂ) / 8
  let f : ℕ → ℂ := fun m ↦ 1 + osekowskiRemainder (Nat.log 2 m) t / (m : ℂ)
  have hlog : Tendsto (Nat.log 2) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    exact ⟨2 ^ b, fun m hm ↦ Nat.le_log_of_pow_le Nat.one_lt_two hm⟩
  have hrem_log : Tendsto (fun m : ℕ ↦ osekowskiRemainder (Nat.log 2 m) t - z) atTop (𝓝 0) := by
    rw [← sub_self z]
    exact ((tendsto_osekowskiRemainder t).comp hlog).sub_const z
  have hf_littleO : (fun m : ℕ ↦ f m - (1 + z / (m : ℂ))) =o[atTop] (fun m : ℕ ↦ 1 / (m : ℂ)) := by
    have hprod :
        (fun m : ℕ ↦ (osekowskiRemainder (Nat.log 2 m) t - z) * (1 / (m : ℂ))) =o[atTop]
          (fun m : ℕ ↦ (1 : ℂ) * (1 / (m : ℂ))) :=
      ((isLittleO_one_iff ℂ).mpr hrem_log).mul_isBigO
        (isBigO_refl (fun m : ℕ ↦ 1 / (m : ℂ)) atTop)
    refine hprod.congr' ?_ ?_
    · filter_upwards with m
      dsimp [f]
      ring
    · filter_upwards with m
      exact one_mul _
  have hpow_m : Tendsto (fun m : ℕ ↦ f m ^ m) atTop (𝓝 (Complex.exp z)) :=
    Complex.tendsto_pow_exp_of_isLittleO_sub_add_div z hf_littleO
  have h2pow : Tendsto (fun N : ℕ ↦ 2 ^ N) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt Nat.one_lt_two
  refine (hpow_m.comp h2pow).congr (fun N ↦ ?_)
  dsimp [f]
  rw [Nat.log_pow Nat.one_lt_two N, Nat.cast_pow, Nat.cast_ofNat,
    ← osekowskiXiCharFun_eq_one_add_remainder_div]

/-- Canonical normalized-sum distribution bundled as a `ProbabilityMeasure ℝ`. -/
noncomputable def osekowskiEtaProbMeasure (N : ℕ) : ProbabilityMeasure ℝ :=
  ⟨osekowskiEtaMeasure N, inferInstance⟩

lemma osekowskiEtaProbMeasure_def (N : ℕ) :
    osekowskiEtaProbMeasure N = ⟨osekowskiEtaMeasure N, inferInstance⟩ := by
  rfl

@[simp, grind =]
lemma coe_osekowskiEtaProbMeasure (N : ℕ) :
    (osekowskiEtaProbMeasure N : Measure ℝ) = osekowskiEtaMeasure N := by
  rfl

/-- Weak convergence of `osekowskiEtaProbMeasure N` to the Dirac mass $\delta_{3/8}$ on
$\mathbb{R}$, deduced from Lévy's continuity theorem. -/
theorem tendsto_osekowskiEtaProbMeasure :
    Tendsto osekowskiEtaProbMeasure atTop
      (𝓝 (⟨Measure.dirac (3 / 8 : ℝ), inferInstance⟩ : ProbabilityMeasure ℝ)) := by
  refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr fun t ↦ ?_
  have hdirac :
      charFun (Measure.dirac (3 / 8 : ℝ)) t = Complex.exp (3 * Complex.I * (t : ℂ) / 8) := by
    rw [charFun_dirac]
    congr 1
    simp only [RCLike.inner_apply, conj_trivial]
    push_cast
    ring
  simp only [coe_osekowskiEtaProbMeasure, ProbabilityMeasure.coe_mk, hdirac]
  refine (tendsto_osekowskiEtaCharFun t).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  exact (charFun_osekowskiEtaMeasure hN t).symm

/-- By Portmanteau's theorem, the probability `(osekowskiEtaMeasure N).real (Set.Ici (1 / 4))`
converges to $1$ as $N \to \infty$. -/
theorem tendsto_osekowskiEtaMeasure_real_Ici :
    Tendsto (fun N : ℕ ↦ (osekowskiEtaMeasure N).real (Set.Ici (1 / 4 : ℝ))) atTop (𝓝 1) := by
  let δ : ProbabilityMeasure ℝ := ⟨Measure.dirac (3 / 8 : ℝ), inferInstance⟩
  have hbdry : (δ : Measure ℝ) (frontier (Set.Ici (1 / 4 : ℝ))) = 0 := by
    rw [frontier_Ici]
    simp only [δ, ProbabilityMeasure.coe_mk, Measure.dirac_apply' _ (measurableSet_singleton _)]
    exact Set.indicator_of_notMem (by norm_num : (3 / 8 : ℝ) ∉ ({(1 / 4 : ℝ)} : Set ℝ)) _
  have hmeas :=
    ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
      tendsto_osekowskiEtaProbMeasure hbdry
  have hδ_val : (δ : Measure ℝ) (Set.Ici (1 / 4 : ℝ)) = 1 := by
    simp only [δ, ProbabilityMeasure.coe_mk, Measure.dirac_apply' _ measurableSet_Ici]
    exact Set.indicator_of_mem (by norm_num : (3 / 8 : ℝ) ∈ Set.Ici (1 / 4 : ℝ)) _
  rw [hδ_val] at hmeas
  rw [← ENNReal.toReal_one]
  exact ((ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hmeas).congr fun N ↦ rfl

/-- Eventually for large $N$, `(osekowskiEtaMeasure N).real (Set.Ici (1 / 4))` is at least
$1 / 3$. -/
theorem eventually_osekowskiEtaMeasure_real_Ici_ge :
    ∀ᶠ N : ℕ in atTop,
      (1 / 3 : ℝ) ≤ (osekowskiEtaMeasure N).real (Set.Ici (1 / 4 : ℝ)) :=
  tendsto_osekowskiEtaMeasure_real_Ici.eventually (Ici_mem_nhds (by norm_num))

/-- Exact identity relating the upper-tail probability of $\sum_{k=1}^{2^N} \xi_k \ge N 2^{N-2}$
to `(osekowskiEtaMeasure N).real (Set.Ici (1 / 4))` for any $N \ge 1$ and any independent
realization of `HasOsekowskiXiLaw N`. -/
theorem measureReal_sum_osekowskiXi_ge_eq {N : ℕ} (hN : 1 ≤ N)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {ξ : Fin (2 ^ N) → Ω → ℝ} (hindep : ProbabilityTheory.iIndepFun ξ P)
    (hlaw : ∀ k, HasOsekowskiXiLaw N P (ξ k)) :
    P.real {ω | (N : ℝ) * (2 : ℝ) ^ ((N : ℤ) - 2) ≤ ∑ k : Fin (2 ^ N), ξ k ω} =
      (osekowskiEtaMeasure N).real (Set.Ici (1 / 4 : ℝ)) := by
  have hset :
      {ω | (N : ℝ) * (2 : ℝ) ^ ((N : ℤ) - 2) ≤ ∑ k : Fin (2 ^ N), ξ k ω} =
        osekowskiEtaSum N ξ ⁻¹' Set.Ici (1 / 4 : ℝ) := by
    have hN_pos : (0 : ℝ) < (N : ℝ) * (2 : ℝ) ^ N := by
      have h1 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      positivity
    have hthresh :
        (N : ℝ) * (2 : ℝ) ^ ((N : ℤ) - 2) = (1 / 4 : ℝ) * ((N : ℝ) * (2 : ℝ) ^ N) := by
      have hzpow : (2 : ℝ) ^ ((N : ℤ) - 2) = (2 : ℝ) ^ N * (1 / 4 : ℝ) := by
        rw [sub_eq_add_neg, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
        norm_num
      rw [hzpow]
      ring
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ici, osekowskiEtaSum_apply, hthresh,
      le_div_iff₀ hN_pos]
  rw [hset, ← map_measureReal_apply_of_aemeasurable
      (aemeasurable_osekowskiEtaSum fun k ↦ (hlaw k).aemeasurable) measurableSet_Ici,
    map_osekowskiEtaSum_eq hN P hindep hlaw]

universe u in
/-- Uniform eventual concentration lower bound: for all sufficiently large $N \in \mathbb{N}$,
every family of $2^N$ independent random variables $\xi_k$ with law `HasOsekowskiXiLaw N` on any
probability space $(\Omega, P)$ satisfies
$\mathbb{P}\big(\sum_{k=1}^{2^N} \xi_k \ge N 2^{N-2}\big) \ge 1 / 3$. -/
theorem eventually_measureReal_sum_osekowskiXi_ge :
    ∀ᶠ N : ℕ in Filter.atTop,
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ξ : Fin (2 ^ N) → Ω → ℝ),
        ProbabilityTheory.iIndepFun ξ P →
        (∀ k, HasOsekowskiXiLaw N P (ξ k)) →
        1 / 3 ≤ P.real {ω | (N : ℝ) * (2 : ℝ) ^ ((N : ℤ) - 2) ≤ ∑ k : Fin (2 ^ N), ξ k ω} := by
  filter_upwards [eventually_ge_atTop 1, eventually_osekowskiEtaMeasure_real_Ici_ge] with N hN hge
    Ω _ P _ ξ hindep hlaw
  rwa [measureReal_sum_osekowskiXi_ge_eq hN P hindep hlaw]

universe u in
/-- Explicit threshold form of `eventually_measureReal_sum_osekowskiXi_ge`: there exists
$N_0 \in \mathbb{N}$ such that for all $N \ge N_0$ and every independent family $\xi$ of $2^N$
copies of `HasOsekowskiXiLaw N`,
$\mathbb{P}\big(\sum_{k=1}^{2^N} \xi_k \ge N 2^{N-2}\big) \ge 1 / 3$. -/
theorem exists_nat_measureReal_sum_osekowskiXi_ge :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ξ : Fin (2 ^ N) → Ω → ℝ),
        ProbabilityTheory.iIndepFun ξ P →
        (∀ k, HasOsekowskiXiLaw N P (ξ k)) →
        1 / 3 ≤ P.real {ω | (N : ℝ) * (2 : ℝ) ^ ((N : ℤ) - 2) ≤ ∑ k : Fin (2 ^ N), ξ k ω} :=
  eventually_atTop.mp eventually_measureReal_sum_osekowskiXi_ge

end Papers.arxiv_2609_14430
