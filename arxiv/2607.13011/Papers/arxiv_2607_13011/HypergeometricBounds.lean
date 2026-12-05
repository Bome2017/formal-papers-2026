module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Grigorescu, Shreya Nasa, Cameron
   Seth, "Testing the Independent Set Property in Hypergraphs", arXiv:2607.13011,
   https://arxiv.org/abs/2607.13011. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Probability.Distributions.Hypergeometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import TauCeti.Probability.Distributions.Hypergeometric.Moments
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Factorial.Cast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hypergeometric Concentration and Anticoncentration Bounds

Probabilistic bounds for `TauCeti.Probability.hypergeometricMeasure N K m`, proving:

* **Lemma 2 (`lem2`, `main.tex:505-509`)**: the multiplicative Chernoff upper tail bound
  `Pr[X ≥ ϑ] ≤ exp (-(ϑ - μ)^2 / (ϑ + μ))` for `ϑ ≥ μ = m K / N`, proved unconditionally from
  factorial-moment MGF domination by the binomial law
  (`integral_descFactorial_hypergeometricMeasure`).
* **Cantelli one-sided bounds** for the hypergeometric law, used both for completeness (small
  variance) and for analyzing the Appendix A construction.
* **Fourth central moment bound** `E[(X - μ)^4] ≤ 3 σ^4 + σ^2` and universal lower bound
  `Pr[X ≥ ⌊μ⌋₊] ≥ 1 / 16` for completeness of the natural hypergraph tester.
* **Elementary upper-tail anticoncentration** via unimodality, Chebyshev peak lower bound, and the
  exact consecutive-weight ratio of the hypergeometric distribution, used for Appendix A.

## Main results

* `Papers.arxiv_2607_13011.hypergeometric_chernoff_upper`: Lemma 2 (`lem2`, `main.tex:505-509`).
* `Papers.arxiv_2607_13011.hypergeometric_cantelli_upper`: one-sided Cantelli upper tail bound.
* `Papers.arxiv_2607_13011.hypergeometric_ge_floor_mean_ge_one_sixteenth`: universal completeness
  lower bound `Pr[X ≥ ⌊m K / N⌋₊] ≥ 1 / 16`.
* `Papers.arxiv_2607_13011.hypergeometric_upper_tail_lower_bound`: non-asymptotic upper-tail
  anticoncentration bound for the hypergeometric distribution.
-/

public section

open Finset MeasureTheory ProbabilityTheory TauCeti.Probability

namespace Papers.arxiv_2607_13011

/-! ### Part 1: Lemma 2 — Hypergeometric Chernoff Bound (`lem2`, `main.tex:505-509`) -/

private theorem descFactorial_mul_pow_le {K N r : ℕ} (hK : K ≤ N) :
    (K.descFactorial r : ℝ) * (N : ℝ) ^ r ≤ (K : ℝ) ^ r * (N.descFactorial r : ℝ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
    push_cast
    by_cases hKr : K ≤ r
    · have h0 : K - r = 0 := Nat.sub_eq_zero_of_le hKr
      rw [h0, Nat.cast_zero, zero_mul, zero_mul]
      positivity
    · have hKgt : r < K := Nat.lt_of_not_ge hKr
      have hNgt : r < N := lt_of_lt_of_le hKgt hK
      have hstep : ((K - r : ℕ) : ℝ) * (N : ℝ) ≤ (K : ℝ) * ((N - r : ℕ) : ℝ) := by
        rw [Nat.cast_sub hKgt.le, Nat.cast_sub hNgt.le]
        have hKr' : (K : ℝ) ≤ (N : ℝ) := by exact_mod_cast hK
        nlinarith
      calc
        ((K - r : ℕ) : ℝ) * (K.descFactorial r : ℝ) * ((N : ℝ) ^ r * (N : ℝ))
            = ((K - r : ℕ) : ℝ) * (N : ℝ) * ((K.descFactorial r : ℝ) * (N : ℝ) ^ r) := by ring
        _ ≤ (K : ℝ) * ((N - r : ℕ) : ℝ) * ((K : ℝ) ^ r * (N.descFactorial r : ℝ)) :=
          mul_le_mul hstep ih (by positivity) (by positivity)
        _ = (K : ℝ) ^ r * (K : ℝ) * (((N - r : ℕ) : ℝ) * (N.descFactorial r : ℝ)) := by ring

private theorem descFactorial_div_le_pow {K N r : ℕ} (hK : K ≤ N) (hr : r ≤ N) (hN : 0 < N) :
    (K.descFactorial r : ℝ) / (N.descFactorial r : ℝ) ≤ ((K : ℝ) / (N : ℝ)) ^ r := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hNdf_pos : (0 : ℝ) < (N.descFactorial r : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr hr
  rw [div_pow, div_le_div_iff₀ hNdf_pos (pow_pos hNpos r)]
  exact descFactorial_mul_pow_le hK

/-- Binomial-dominated MGF bound for the hypergeometric law at nonnegative arguments `t ≥ 0`. -/
theorem mgf_hypergeometric_le {N K m : ℕ} (hK : K ≤ N) (hm : m ≤ N) {t : ℝ} (ht : 0 ≤ t) :
    mgf id ((hypergeometricMeasure N K m).map (Nat.cast : ℕ → ℝ)) t ≤
      Real.exp (((m : ℝ) * (K : ℝ) / (N : ℝ)) * (Real.exp t - 1)) := by
  by_cases hN : N = 0
  · subst hN
    have hK0 : K = 0 := Nat.eq_zero_of_le_zero hK
    have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
    subst hK0; subst hm0
    simp [mgf]
  have hNpos : 0 < N := Nat.pos_of_ne_zero hN
  rw [mgf_id_map_cast_hypergeometricMeasure hK t]
  set u : ℝ := Real.exp t - 1
  have hu : 0 ≤ u := sub_nonneg.mpr (Real.one_le_exp ht)
  have hexp_expand : ∀ k ∈ Finset.range (m + 1),
      Real.exp (t * (k : ℝ)) =
        ∑ r ∈ Finset.range (m + 1), ((k.descFactorial r : ℝ) / (r.factorial : ℝ)) * u ^ r := by
    intro k hk
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have h1 : Real.exp (t * (k : ℝ)) = (u + 1) ^ k := by
      rw [mul_comm, Real.exp_nat_mul]
      simp [u]
    rw [h1, add_pow]
    have htrunc : ∑ r ∈ Finset.range (k + 1), u ^ r * 1 ^ (k - r) * (k.choose r : ℝ) =
        ∑ r ∈ Finset.range (m + 1), u ^ r * 1 ^ (k - r) * (k.choose r : ℝ) := by
      apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hkm))
      intro r _ hrk
      have hlt : k < r := by
        rw [Finset.mem_range] at hrk
        omega
      simp [Nat.choose_eq_zero_of_lt hlt]
    rw [htrunc]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hfac : (0 : ℝ) < (r.factorial : ℝ) := by positivity
    have hch : (k.choose r : ℝ) = (k.descFactorial r : ℝ) / (r.factorial : ℝ) := by
      rw [eq_div_iff hfac.ne']
      exact_mod_cast (mul_comm (k.choose r) r.factorial).trans
        (Nat.descFactorial_eq_factorial_mul_choose k r).symm
    simp only [one_pow, mul_one, hch]
    ring
  calc
    ∑ k ∈ Finset.range (m + 1), (hypergeometricWeight N K m k).toReal * Real.exp (t * (k : ℝ))
        = ∑ k ∈ Finset.range (m + 1),
            (hypergeometricWeight N K m k).toReal *
              ∑ r ∈ Finset.range (m + 1),
                ((k.descFactorial r : ℝ) / (r.factorial : ℝ)) * u ^ r := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [hexp_expand k hk]
    _ = ∑ r ∈ Finset.range (m + 1),
          (u ^ r / (r.factorial : ℝ)) *
            ∑ k ∈ Finset.range (m + 1),
              (hypergeometricWeight N K m k).toReal * (k.descFactorial r : ℝ) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    _ = ∑ r ∈ Finset.range (m + 1),
          (u ^ r / (r.factorial : ℝ)) *
            ((m.descFactorial r : ℝ) * (K.descFactorial r : ℝ) / (N.descFactorial r : ℝ)) := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          congr 1
          have hint := integral_descFactorial_hypergeometricMeasure hK hm r
          rw [integral_hypergeometricMeasure _ hK] at hint
          simpa only [smul_eq_mul] using hint
    _ ≤ ∑ r ∈ Finset.range (m + 1),
          ((K : ℝ) / (N : ℝ) * u) ^ r * 1 ^ (m - r) * (m.choose r : ℝ) := by
          refine Finset.sum_le_sum fun r hr ↦ ?_
          have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          have hrN : r ≤ N := hrm.trans hm
          have hfac : (0 : ℝ) < (r.factorial : ℝ) := by positivity
          have hmch : (m.descFactorial r : ℝ) / (r.factorial : ℝ) = (m.choose r : ℝ) := by
            rw [div_eq_iff hfac.ne']
            exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose m r).trans (mul_comm _ _)
          have hdom := descFactorial_div_le_pow hK hrN hNpos
          have hrew : (u ^ r / (r.factorial : ℝ)) *
              ((m.descFactorial r : ℝ) * (K.descFactorial r : ℝ) / (N.descFactorial r : ℝ)) =
              ((m.descFactorial r : ℝ) / (r.factorial : ℝ)) * u ^ r *
                ((K.descFactorial r : ℝ) / (N.descFactorial r : ℝ)) := by ring
          rw [hrew, hmch, one_pow, mul_one, mul_pow]
          have hgoal : (m.choose r : ℝ) * u ^ r *
              ((K.descFactorial r : ℝ) / (N.descFactorial r : ℝ)) ≤
              (m.choose r : ℝ) * u ^ r * ((K : ℝ) / (N : ℝ)) ^ r :=
            mul_le_mul_of_nonneg_left hdom (by positivity)
          linarith
    _ = ((K : ℝ) / (N : ℝ) * u + 1) ^ m := (add_pow _ 1 m).symm
    _ ≤ (Real.exp ((K : ℝ) / (N : ℝ) * u)) ^ m := by
          gcongr
          exact Real.add_one_le_exp _
    _ = Real.exp (((m : ℝ) * (K : ℝ) / (N : ℝ)) * u) := by
          rw [← Real.exp_nat_mul]
          congr 1
          ring

/-- **Lemma 2 (Chernoff's bound for hypergeometric distributions)** (`lem2`, `main.tex:505-509`):
for `X ~ H(N, K, m)` with `K ≤ N`, `m ≤ N`, and any `ϑ ≥ E[X] = m K / N`,
`Pr[X ≥ ϑ] ≤ exp (-(ϑ - E[X])^2 / (ϑ + E[X]))`. -/
theorem hypergeometric_chernoff_upper {N K m : ℕ} (hK : K ≤ N) (hm : m ≤ N) {ϑ : ℝ}
    (hϑ : (m : ℝ) * (K : ℝ) / (N : ℝ) ≤ ϑ) :
    (hypergeometricMeasure N K m).real {k : ℕ | ϑ ≤ (k : ℝ)} ≤
      Real.exp (-((ϑ - (m : ℝ) * (K : ℝ) / (N : ℝ)) ^ 2 /
        (ϑ + (m : ℝ) * (K : ℝ) / (N : ℝ)))) := by
  set μ : ℝ := (m : ℝ) * (K : ℝ) / (N : ℝ)
  let _ : IsProbabilityMeasure (hypergeometricMeasure N K m) :=
    isProbabilityMeasure_hypergeometricMeasure hK hm
  have hμ_nonneg : 0 ≤ μ := by positivity
  rcases eq_or_lt_of_le hμ_nonneg with hμ0 | hμpos
  · have hdirac : hypergeometricMeasure N K m = Measure.dirac 0 := by
      have hcases : m = 0 ∨ K = 0 ∨ N = 0 := by
        by_contra hall
        push Not at hall
        have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hall.1
        have hK0 : (0 : ℝ) < (K : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hall.2.1
        have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hall.2.2
        have : 0 < μ := by positivity
        linarith
      rcases hcases with rfl | rfl | rfl
      · exact hypergeometricMeasure_zero_sample hK
      · exact hypergeometricMeasure_eq_dirac_of_support hK hm (by omega)
      · have hK0 : K = 0 := Nat.eq_zero_of_le_zero hK
        have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
        subst hK0; subst hm0
        exact hypergeometricMeasure_zero_sample le_rfl
    rcases eq_or_lt_of_le (show 0 ≤ ϑ by linarith) with rfl | hϑpos
    · rw [← hμ0]
      simp
    · rw [hdirac, measureReal_def, Measure.dirac_apply' _ MeasurableSet.of_discrete]
      have h0not : (0 : ℕ) ∉ {k : ℕ | ϑ ≤ (k : ℝ)} := by
        simp [not_le.mpr hϑpos]
      simp [Set.indicator_of_notMem h0not, Real.exp_nonneg]
  · set δ : ℝ := (ϑ - μ) / μ
    have hδ : 0 ≤ δ := div_nonneg (sub_nonneg.mpr hϑ) hμpos.le
    have h1δ : 0 < 1 + δ := by linarith
    have hϑ_eq : ϑ = (1 + δ) * μ := by
      dsimp [δ]
      field_simp [hμpos.ne']
      ring
    set t : ℝ := Real.log (1 + δ)
    have ht : 0 ≤ t := Real.log_nonneg (by linarith)
    set ν : Measure ℝ := (hypergeometricMeasure N K m).map (Nat.cast : ℕ → ℝ)
    have hmap : (hypergeometricMeasure N K m).real {k : ℕ | ϑ ≤ (k : ℝ)} =
        ν.real {x : ℝ | ϑ ≤ x} := by
      rw [measureReal_def, measureReal_def]
      change ((hypergeometricMeasure N K m) ((Nat.cast : ℕ → ℝ) ⁻¹' Set.Ici ϑ)).toReal =
        ((Measure.map (Nat.cast : ℕ → ℝ) (hypergeometricMeasure N K m)) (Set.Ici ϑ)).toReal
      rw [Measure.map_apply Measurable.of_discrete measurableSet_Ici]
    rw [hmap]
    have hmarkov : ν.real {x : ℝ | ϑ ≤ x} ≤ Real.exp (-t * ϑ) * mgf id ν t :=
      measure_ge_le_exp_mul_mgf ϑ ht (integrable_map_cast_hypergeometricMeasure _ N K m)
    have hmgf : mgf id ν t ≤ Real.exp (μ * (Real.exp t - 1)) :=
      mgf_hypergeometric_le hK hm ht
    have hexp_t : Real.exp t = 1 + δ := Real.exp_log h1δ
    calc
      ν.real {x : ℝ | ϑ ≤ x}
          ≤ Real.exp (-t * ϑ) * Real.exp (μ * (Real.exp t - 1)) :=
        hmarkov.trans (mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le)
      _ = Real.exp (μ * (δ - (1 + δ) * Real.log (1 + δ))) := by
        rw [← Real.exp_add, hexp_t, hϑ_eq]
        congr 1
        dsimp [t]
        ring
      _ ≤ Real.exp (-(δ ^ 2 * μ / (2 + δ))) := by
        apply Real.exp_le_exp.mpr
        have hlog : 2 * δ / (δ + 2) ≤ Real.log (1 + δ) := Real.le_log_one_add_of_nonneg hδ
        have hstep : μ * (δ - (1 + δ) * Real.log (1 + δ)) ≤
            μ * (δ - (1 + δ) * (2 * δ / (δ + 2))) := by
          gcongr
        have halg : μ * (δ - (1 + δ) * (2 * δ / (δ + 2))) = -(δ ^ 2 * μ / (2 + δ)) := by
          have h2δ : (0 : ℝ) < 2 + δ := by linarith
          have hδ2 : (0 : ℝ) < δ + 2 := by linarith
          field_simp [h2δ.ne', hδ2.ne']
          ring
        linarith
      _ = Real.exp (-((ϑ - μ) ^ 2 / (ϑ + μ))) := by
        congr 1
        dsimp [δ]
        have hden : (0 : ℝ) < ϑ + μ := by linarith
        have h2d : (0 : ℝ) < 2 + (ϑ - μ) / μ := by
          have : 0 ≤ (ϑ - μ) / μ := hδ
          linarith
        field_simp [hμpos.ne', hden.ne', h2d.ne']
        ring

/-! ### Part 2: Cantelli Inequalities for Hypergeometric Distributions -/

private theorem isProb_map_cast {N K m : ℕ} (hK : K ≤ N) (hm : m ≤ N) :
    IsProbabilityMeasure ((hypergeometricMeasure N K m).map (Nat.cast : ℕ → ℝ)) := by
  let _ := isProbabilityMeasure_hypergeometricMeasure hK hm
  exact ⟨by
    rw [Measure.map_apply Measurable.of_discrete MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩

private theorem integral_sub_mean_eq_zero {N K m : ℕ} (hK : K ≤ N) (hm : m ≤ N) :
    ∫ x, (x - (m : ℝ) * (K : ℝ) / (N : ℝ)) ∂((hypergeometricMeasure N K m).map Nat.cast) = 0 := by
  let _ := isProb_map_cast hK hm
  rw [integral_sub (integrable_map_cast_hypergeometricMeasure _ N K m) (integrable_const _),
    integral_id_map_cast_hypergeometricMeasure hK hm, integral_const]
  simp

private theorem integral_sq_sub_mean_eq_variance {N K m : ℕ} (hK : K ≤ N) (hm : m ≤ N) :
    ∫ x, (x - (m : ℝ) * (K : ℝ) / (N : ℝ)) ^ 2
        ∂((hypergeometricMeasure N K m).map (Nat.cast : ℕ → ℝ)) =
      variance id ((hypergeometricMeasure N K m).map (Nat.cast : ℕ → ℝ)) := by
  rw [variance_eq_integral measurable_id.aemeasurable]
  simp only [id_eq, integral_id_map_cast_hypergeometricMeasure hK hm]

/-- Signed one-sided Cantelli inequality for the hypergeometric law (`s = 1` or `s = -1`). -/
private theorem hypergeometric_cantelli_signed {N K m : ℕ} (hK : K ≤ N) (hm : m ≤ N)
    {s a : ℝ} (hs : s ^ 2 = 1) (ha : 0 < a) :
    (hypergeometricMeasure N K m).real
        {k : ℕ | a ≤ s * ((k : ℝ) - (m : ℝ) * (K : ℝ) / (N : ℝ))} ≤
      variance id ((hypergeometricMeasure N K m).map (Nat.cast : ℕ → ℝ)) /
        (variance id ((hypergeometricMeasure N K m).map (Nat.cast : ℕ → ℝ)) + a ^ 2) := by
  set μ : ℝ := (m : ℝ) * (K : ℝ) / (N : ℝ)
  set ν : Measure ℝ := (hypergeometricMeasure N K m).map (Nat.cast : ℕ → ℝ)
  set v : ℝ := variance id ν
  let _ : IsProbabilityMeasure (hypergeometricMeasure N K m) :=
    isProbabilityMeasure_hypergeometricMeasure hK hm
  let _ : IsProbabilityMeasure ν := isProb_map_cast hK hm
  have hv_nonneg : 0 ≤ v := variance_nonneg id ν
  set E : Set ℝ := {x : ℝ | a ≤ s * (x - μ)}
  have hE_meas : MeasurableSet E :=
    measurableSet_le measurable_const ((measurable_id.sub_const μ).const_mul s)
  have hmap : (hypergeometricMeasure N K m).real {k : ℕ | a ≤ s * ((k : ℝ) - μ)} = ν.real E := by
    rw [measureReal_def, measureReal_def]
    change ((hypergeometricMeasure N K m) ((Nat.cast : ℕ → ℝ) ⁻¹' E)).toReal =
      ((Measure.map (Nat.cast : ℕ → ℝ) (hypergeometricMeasure N K m)) E).toReal
    rw [Measure.map_apply Measurable.of_discrete hE_meas]
  rw [hmap]
  set b : ℝ := v / a
  have hb : 0 ≤ b := div_nonneg hv_nonneg ha.le
  have hab : 0 < a + b := by linarith
  have hpoint : ∀ x : ℝ, E.indicator (fun _ ↦ (a + b) ^ 2) x ≤ (s * (x - μ) + b) ^ 2 := by
    intro x
    by_cases hx : x ∈ E
    · rw [Set.indicator_of_mem hx]
      have h1 : a + b ≤ s * (x - μ) + b := by linarith [show a ≤ s * (x - μ) from hx]
      nlinarith
    · rw [Set.indicator_of_notMem hx]
      exact sq_nonneg _
  have hint_ind : ∫ x, E.indicator (fun _ ↦ (a + b) ^ 2) x ∂ν = ν.real E * (a + b) ^ 2 := by
    rw [integral_indicator hE_meas, setIntegral_const, smul_eq_mul]
  have hint_rhs : ∫ x, (s * (x - μ) + b) ^ 2 ∂ν = v + b ^ 2 := by
    have hexp : (fun x : ℝ ↦ (s * (x - μ) + b) ^ 2) =
        fun x ↦ (x - μ) ^ 2 + (2 * s * b * (x - μ) + b ^ 2) := by
      funext x
      have : (s * (x - μ) + b) ^ 2 = s ^ 2 * (x - μ) ^ 2 + (2 * s * b * (x - μ) + b ^ 2) := by
        ring
      rw [this, hs, one_mul]
    have hi1 : Integrable (fun x : ℝ ↦ (x - μ) ^ 2) ν :=
      integrable_map_cast_hypergeometricMeasure _ N K m
    have hi2 : Integrable (fun x : ℝ ↦ 2 * s * b * (x - μ)) ν :=
      integrable_map_cast_hypergeometricMeasure _ N K m
    have hi3 : Integrable (fun _ : ℝ ↦ b ^ 2) ν := integrable_const _
    have hi23 : Integrable (fun x : ℝ ↦ 2 * s * b * (x - μ) + b ^ 2) ν := hi2.add hi3
    rw [hexp, integral_add hi1 hi23, integral_add hi2 hi3,
      integral_const_mul, integral_sub_mean_eq_zero hK hm,
      integral_sq_sub_mean_eq_variance hK hm, integral_const]
    simp [v, ν]
  have hineq : ν.real E * (a + b) ^ 2 ≤ v + b ^ 2 := by
    rw [← hint_ind, ← hint_rhs]
    exact integral_mono (Integrable.indicator (integrable_const _) hE_meas)
      (integrable_map_cast_hypergeometricMeasure _ N K m) hpoint
  have hden : 0 < v + a ^ 2 := by positivity
  rw [le_div_iff₀ hden]
  have halg : (v + b ^ 2) * (v + a ^ 2) = v * (a + b) ^ 2 := by
    dsimp [b]
    field_simp [ha.ne']
    ring
  have hmul : ν.real E * (a + b) ^ 2 * (v + a ^ 2) ≤ (v + b ^ 2) * (v + a ^ 2) :=
    mul_le_mul_of_nonneg_right hineq hden.le
  rw [halg] at hmul
  have hab2 : 0 < (a + b) ^ 2 := sq_pos_of_pos hab
  nlinarith

/-- One-sided Cantelli upper tail inequality for the hypergeometric law. -/
theorem hypergeometric_cantelli_upper {N K m : ℕ} (hK : K ≤ N) (hm : m ≤ N) {a : ℝ} (ha : 0 < a) :
    (hypergeometricMeasure N K m).real {k : ℕ | (m : ℝ) * (K : ℝ) / (N : ℝ) + a ≤ (k : ℝ)} ≤
      variance id ((hypergeometricMeasure N K m).map (Nat.cast : ℕ → ℝ)) /
        (variance id ((hypergeometricMeasure N K m).map (Nat.cast : ℕ → ℝ)) + a ^ 2) := by
  have hset : {k : ℕ | (m : ℝ) * (K : ℝ) / (N : ℝ) + a ≤ (k : ℝ)} =
      {k : ℕ | a ≤ (1 : ℝ) * ((k : ℝ) - (m : ℝ) * (K : ℝ) / (N : ℝ))} := by
    ext k; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith
  rw [hset]
  exact hypergeometric_cantelli_signed hK hm (by norm_num) ha

/-- One-sided Cantelli lower tail inequality for the hypergeometric law. -/
theorem hypergeometric_cantelli_lower {N K m : ℕ} (hK : K ≤ N) (hm : m ≤ N) {a : ℝ} (ha : 0 < a) :
    (hypergeometricMeasure N K m).real {k : ℕ | (k : ℝ) ≤ (m : ℝ) * (K : ℝ) / (N : ℝ) - a} ≤
      variance id ((hypergeometricMeasure N K m).map (Nat.cast : ℕ → ℝ)) /
        (variance id ((hypergeometricMeasure N K m).map (Nat.cast : ℕ → ℝ)) + a ^ 2) := by
  have hset : {k : ℕ | (k : ℝ) ≤ (m : ℝ) * (K : ℝ) / (N : ℝ) - a} =
      {k : ℕ | a ≤ (-1 : ℝ) * ((k : ℝ) - (m : ℝ) * (K : ℝ) / (N : ℝ))} := by
    ext k; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith
  rw [hset]
  exact hypergeometric_cantelli_signed hK hm (by norm_num) ha

/-! ### Part 3: Fourth Central Moment and Universal Completeness Bound `Pr[X ≥ ⌊μ⌋₊] ≥ 1 / 16` -/

private theorem bilinear_hypergeometric_kurtosis_nonneg {N P Q : ℝ} (hN : 4 ≤ N)
    (hPlo : N - 1 ≤ P) (hPhi : P ≤ N ^ 2 / 4) (hQlo : N - 1 ≤ Q) (hQhi : Q ≤ N ^ 2 / 4) :
    0 ≤ N ^ 2 * (N - 1) * (P + Q - (N - 1)) - (5 * N - 6) * P * Q := by
  set α : ℝ := N ^ 2 / 4 - P
  set β : ℝ := P - (N - 1)
  set γ : ℝ := N ^ 2 / 4 - Q
  set δ : ℝ := Q - (N - 1)
  have hα : 0 ≤ α := sub_nonneg.mpr hPhi
  have hβ : 0 ≤ β := sub_nonneg.mpr hPlo
  have hγ : 0 ≤ γ := sub_nonneg.mpr hQhi
  have hδ : 0 ≤ δ := sub_nonneg.mpr hQlo
  have hsum : 0 < (N - 2) ^ 2 / 4 := by nlinarith
  have hcornerLL : 0 ≤ (N - 1) ^ 2 * (N - 2) * (N - 3) := by nlinarith
  have hcornerLU : 0 ≤ N ^ 2 * (N - 1) * (N - 2) * (N - 3) / 4 := by nlinarith
  have hcornerUU : 0 ≤ N ^ 2 * (3 * N ^ 3 - 18 * N ^ 2 + 32 * N - 16) / 16 := by
    have hd : 0 ≤ N - 4 := by linarith
    have hpoly : 3 * N ^ 3 - 18 * N ^ 2 + 32 * N - 16 =
        3 * (N - 4) ^ 3 + 18 * (N - 4) ^ 2 + 32 * (N - 4) + 16 := by ring
    rw [hpoly]
    positivity
  have hid : ((N - 2) ^ 2 / 4) ^ 2 *
        (N ^ 2 * (N - 1) * (P + Q - (N - 1)) - (5 * N - 6) * P * Q) =
      α * γ * ((N - 1) ^ 2 * (N - 2) * (N - 3)) +
      (α * δ + β * γ) * (N ^ 2 * (N - 1) * (N - 2) * (N - 3) / 4) +
      β * δ * (N ^ 2 * (3 * N ^ 3 - 18 * N ^ 2 + 32 * N - 16) / 16) := by
    dsimp [α, β, γ, δ]
    ring
  have hrhs : 0 ≤ α * γ * ((N - 1) ^ 2 * (N - 2) * (N - 3)) +
      (α * δ + β * γ) * (N ^ 2 * (N - 1) * (N - 2) * (N - 3) / 4) +
      β * δ * (N ^ 2 * (3 * N ^ 3 - 18 * N ^ 2 + 32 * N - 16) / 16) := by
    positivity
  rw [← hid] at hrhs
  exact nonneg_of_mul_nonneg_right hrhs (sq_pos_of_pos hsum)

private theorem cast_descFactorial_eq (n : ℕ) :
    (n.descFactorial 1 : ℝ) = (n : ℝ) ∧
    (n.descFactorial 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) ∧
    (n.descFactorial 3 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) ∧
    (n.descFactorial 4 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · cases n with
    | zero => simp
    | succ n => simp [Nat.descFactorial_succ]; ring
  · rcases n with _ | _ | n
    · simp
    · simp
    · simp [Nat.descFactorial_succ]; ring
  · rcases n with _ | _ | _ | n
    · simp
    · simp
    · simp
    · simp [Nat.descFactorial_succ]; ring

private theorem nat_support_dist_le_one_of_lt_four {N K m k : ℕ}
    (hN0 : 0 < N) (hN4 : N < 4) (hK : K ≤ N) (hm : m ≤ N)
    (hkK : k ≤ K) (hkm : k ≤ m) (hsub : m - k ≤ N - K) :
    k * N ≤ m * K + N ∧ m * K ≤ (k + 1) * N := by
  interval_cases N <;> interval_cases K <;> omega

private theorem fourth_moment_alg_le {NR KR mR : ℝ}
    (hNR4 : 4 ≤ NR) (hK1 : 1 ≤ KR) (hKlt : KR ≤ NR - 1)
    (hm1 : 1 ≤ mR) (hmlt : mR ≤ NR - 1) :
    mR * (mR - 1) * (mR - 2) * (mR - 3) * (KR * (KR - 1) * (KR - 2) * (KR - 3)) /
        (NR * (NR - 1) * (NR - 2) * (NR - 3)) +
      (6 - 4 * (mR * KR / NR)) *
        (mR * (mR - 1) * (mR - 2) * (KR * (KR - 1) * (KR - 2)) / (NR * (NR - 1) * (NR - 2))) +
      (7 - 12 * (mR * KR / NR) + 6 * (mR * KR / NR) ^ 2) *
        (mR * (mR - 1) * (KR * (KR - 1)) / (NR * (NR - 1))) +
      (1 - 4 * (mR * KR / NR) + 6 * (mR * KR / NR) ^ 2 - 4 * (mR * KR / NR) ^ 3) *
        (mR * KR / NR) +
      (mR * KR / NR) ^ 4 ≤
    3 * (mR * (KR / NR) * (1 - KR / NR) * ((NR - mR) / (NR - 1))) ^ 2 +
      mR * (KR / NR) * (1 - KR / NR) * ((NR - mR) / (NR - 1)) := by
  have hPlo : NR - 1 ≤ KR * (NR - KR) := by nlinarith only [hK1, hKlt]
  have hPhi : KR * (NR - KR) ≤ NR ^ 2 / 4 := by
    nlinarith only [sq_nonneg (2 * KR - NR)]
  have hQlo : NR - 1 ≤ mR * (NR - mR) := by nlinarith only [hm1, hmlt]
  have hQhi : mR * (NR - mR) ≤ NR ^ 2 / 4 := by
    nlinarith only [sq_nonneg (2 * mR - NR)]
  have hbil := bilinear_hypergeometric_kurtosis_nonneg hNR4 hPlo hPhi hQlo hQhi
  have hPpos : 0 < KR * (NR - KR) := by linarith
  have hQpos : 0 < mR * (NR - mR) := by linarith
  have hN0 : 0 < NR := by linarith
  have hN1 : 0 < NR - 1 := by linarith
  have hN2 : 0 < NR - 2 := by linarith
  have hN3 : 0 < NR - 3 := by linarith
  have hden_pos : 0 < NR ^ 4 * (NR - 1) ^ 2 * (NR - 2) * (NR - 3) := by positivity
  have hfact :
      3 * (mR * (KR / NR) * (1 - KR / NR) * ((NR - mR) / (NR - 1))) ^ 2 +
        mR * (KR / NR) * (1 - KR / NR) * ((NR - mR) / (NR - 1)) -
      (mR * (mR - 1) * (mR - 2) * (mR - 3) * (KR * (KR - 1) * (KR - 2) * (KR - 3)) /
          (NR * (NR - 1) * (NR - 2) * (NR - 3)) +
        (6 - 4 * (mR * KR / NR)) *
          (mR * (mR - 1) * (mR - 2) * (KR * (KR - 1) * (KR - 2)) / (NR * (NR - 1) * (NR - 2))) +
        (7 - 12 * (mR * KR / NR) + 6 * (mR * KR / NR) ^ 2) *
          (mR * (mR - 1) * (KR * (KR - 1)) / (NR * (NR - 1))) +
        (1 - 4 * (mR * KR / NR) + 6 * (mR * KR / NR) ^ 2 - 4 * (mR * KR / NR) ^ 3) *
          (mR * KR / NR) + (mR * KR / NR) ^ 4) =
      6 * (KR * (NR - KR)) * (mR * (NR - mR)) *
        (NR ^ 2 * (NR - 1) * (KR * (NR - KR) + mR * (NR - mR) - (NR - 1)) -
          (5 * NR - 6) * (KR * (NR - KR)) * (mR * (NR - mR))) /
        (NR ^ 4 * (NR - 1) ^ 2 * (NR - 2) * (NR - 3)) := by
    field_simp [hN0.ne', hN1.ne', hN2.ne', hN3.ne']
    ring
  have hnn : 0 ≤
      6 * (KR * (NR - KR)) * (mR * (NR - mR)) *
        (NR ^ 2 * (NR - 1) * (KR * (NR - KR) + mR * (NR - mR) - (NR - 1)) -
          (5 * NR - 6) * (KR * (NR - KR)) * (mR * (NR - mR))) /
        (NR ^ 4 * (NR - 1) ^ 2 * (NR - 2) * (NR - 3)) :=
    div_nonneg (by positivity) hden_pos.le
  linarith

/-- The fourth central moment of a hypergeometric random variable satisfies
`E[(X - μ)^4] ≤ 3 * Var(X)^2 + Var(X)` for all valid parameters `K ≤ N`, `m ≤ N`. -/
theorem hypergeometric_fourth_central_moment_le {N K m : ℕ} (hK : K ≤ N) (hm : m ≤ N) :
    ∫ x, (x - (m : ℝ) * (K : ℝ) / (N : ℝ)) ^ 4
        ∂((hypergeometricMeasure N K m).map (Nat.cast : ℕ → ℝ)) ≤
      3 * variance id ((hypergeometricMeasure N K m).map (Nat.cast : ℕ → ℝ)) ^ 2 +
        variance id ((hypergeometricMeasure N K m).map (Nat.cast : ℕ → ℝ)) := by
  set ν : Measure ℝ := (hypergeometricMeasure N K m).map (Nat.cast : ℕ → ℝ)
  set μ : ℝ := (m : ℝ) * (K : ℝ) / (N : ℝ)
  set v : ℝ := variance id ν
  let _ : IsProbabilityMeasure (hypergeometricMeasure N K m) :=
    isProbabilityMeasure_hypergeometricMeasure hK hm
  let _ : IsProbabilityMeasure ν := isProb_map_cast hK hm
  by_cases hN4 : N < 4
  · have hpt : ∀ k ∈ Finset.range (m + 1),
        (hypergeometricWeight N K m k).toReal * ((k : ℝ) - μ) ^ 4 ≤
          (hypergeometricWeight N K m k).toReal * ((k : ℝ) - μ) ^ 2 := by
      intro k _
      by_cases hw : hypergeometricWeight N K m k = 0
      · simp [hw]
      have hsupp := (hypergeometricWeight_ne_zero_iff N K m k).mp hw
      have hle1 : |((k : ℝ) - μ)| ≤ 1 := by
        rw [abs_le]
        by_cases hN0 : N = 0
        · subst hN0
          have hK0 : K = 0 := by omega
          have hm0 : m = 0 := by omega
          have hk0 : k = 0 := by omega
          subst hK0; subst hm0; subst hk0
          simp [μ]
        · have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
          obtain ⟨hnat1, hnat2⟩ := nat_support_dist_le_one_of_lt_four
            (Nat.pos_of_ne_zero hN0) hN4 hK hm hsupp.1 hsupp.2.1 hsupp.2.2
          have hr1 : (k : ℝ) * (N : ℝ) ≤ (m : ℝ) * (K : ℝ) + (N : ℝ) := by exact_mod_cast hnat1
          have hr2 : (m : ℝ) * (K : ℝ) ≤ ((k : ℝ) + 1) * (N : ℝ) := by exact_mod_cast hnat2
          have hμ1 : (k : ℝ) - 1 ≤ μ := by
            dsimp [μ]; rw [le_div_iff₀ hNpos]; linarith
          have hμ2 : μ ≤ (k : ℝ) + 1 := by
            dsimp [μ]; rw [div_le_iff₀ hNpos]; linarith
          constructor <;> linarith
      have hsq : ((k : ℝ) - μ) ^ 2 ≤ 1 := by
        rw [← sq_abs]
        nlinarith only [hle1, abs_nonneg ((k : ℝ) - μ)]
      have hpow : ((k : ℝ) - μ) ^ 4 ≤ ((k : ℝ) - μ) ^ 2 := by
        have hnn : 0 ≤ ((k : ℝ) - μ) ^ 2 := sq_nonneg _
        nlinarith only [hsq, hnn, show ((k : ℝ) - μ) ^ 4 = ((k : ℝ) - μ) ^ 2 * ((k : ℝ) - μ) ^ 2
          by ring]
      exact mul_le_mul_of_nonneg_left hpow ENNReal.toReal_nonneg
    have hle_v : ∫ x, (x - μ) ^ 4 ∂ν ≤ v := by
      have hv_eq : v = ∫ x, (x - μ) ^ 2 ∂ν := (integral_sq_sub_mean_eq_variance hK hm).symm
      rw [hv_eq]
      dsimp only [ν]
      rw [integral_map_cast_hypergeometricMeasure _ hK,
        integral_map_cast_hypergeometricMeasure _ hK]
      simp only [smul_eq_mul]
      exact Finset.sum_le_sum hpt
    have hv_nn : 0 ≤ v := variance_nonneg id ν
    nlinarith only [hle_v, hv_nn]
  have hNge4 : 4 ≤ N := le_of_not_gt hN4
  by_cases hdeg : K = 0 ∨ K = N ∨ m = 0 ∨ m = N
  · have hNpos : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    have hzero : v = 0 := by
      rw [show v = variance id ν from rfl, variance_id_map_cast_hypergeometricMeasure hK hm]
      rcases hdeg with rfl | rfl | rfl | rfl <;> simp [hNpos]
    have hdirac : ∃ c : ℕ, hypergeometricMeasure N K m = Measure.dirac c ∧ (c : ℝ) = μ := by
      rcases hdeg with rfl | rfl | rfl | rfl
      · exact ⟨0, hypergeometricMeasure_eq_dirac_of_support hK hm (by omega), by simp [μ]⟩
      · exact ⟨m, hypergeometricMeasure_eq_dirac_of_support hK hm (by omega),
          by simp [μ, mul_div_cancel_right₀ _ hNpos]⟩
      · exact ⟨0, hypergeometricMeasure_zero_sample hK, by simp [μ]⟩
      · exact ⟨K, hypergeometricMeasure_full_sample hK,
          by simp [μ, mul_div_cancel_left₀ _ hNpos]⟩
    obtain ⟨c, hc, hce⟩ := hdirac
    have hν : ν = Measure.dirac (c : ℝ) := by
      simp [ν, hc, Measure.map_dirac' Measurable.of_discrete]
    rw [show ∫ x, (x - μ) ^ 4 ∂ν = ∫ x, (x - μ) ^ 4 ∂Measure.dirac (c : ℝ) by rw [hν],
      integral_dirac, hce, sub_self]
    norm_num [hzero]
  push Not at hdeg
  obtain ⟨hK0, hKN, hm0, hmN⟩ := hdeg
  have hK1 : 1 ≤ K := Nat.pos_of_ne_zero hK0
  have hKlt : K ≤ N - 1 := by omega
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
  have hmlt : m ≤ N - 1 := by omega
  have hint_df : ∀ r : ℕ, ∫ k, (k.descFactorial r : ℝ) ∂hypergeometricMeasure N K m =
      (m.descFactorial r : ℝ) * (K.descFactorial r : ℝ) / (N.descFactorial r : ℝ) :=
    fun r ↦ integral_descFactorial_hypergeometricMeasure hK hm r
  have hexp4 : ∀ k : ℕ, ((k : ℝ) - μ) ^ 4 =
      (k.descFactorial 4 : ℝ) + (6 - 4 * μ) * (k.descFactorial 3 : ℝ) +
      (7 - 12 * μ + 6 * μ ^ 2) * (k.descFactorial 2 : ℝ) +
      (1 - 4 * μ + 6 * μ ^ 2 - 4 * μ ^ 3) * (k.descFactorial 1 : ℝ) + μ ^ 4 := by
    intro k
    obtain ⟨h1, h2, h3, h4⟩ := cast_descFactorial_eq k
    rw [h1, h2, h3, h4]
    ring
  have hLHS : ∫ x, (x - μ) ^ 4 ∂ν =
      (m.descFactorial 4 : ℝ) * (K.descFactorial 4 : ℝ) / (N.descFactorial 4 : ℝ) +
      (6 - 4 * μ) * ((m.descFactorial 3 : ℝ) * (K.descFactorial 3 : ℝ) / (N.descFactorial 3 : ℝ)) +
      (7 - 12 * μ + 6 * μ ^ 2) *
        ((m.descFactorial 2 : ℝ) * (K.descFactorial 2 : ℝ) / (N.descFactorial 2 : ℝ)) +
      (1 - 4 * μ + 6 * μ ^ 2 - 4 * μ ^ 3) *
        ((m.descFactorial 1 : ℝ) * (K.descFactorial 1 : ℝ) / (N.descFactorial 1 : ℝ)) + μ ^ 4 := by
    rw [integral_map Measurable.of_discrete.aemeasurable
      (integrable_map_cast_hypergeometricMeasure _ N K m).aestronglyMeasurable]
    simp_rw [hexp4]
    have hi := fun f : ℕ → ℝ ↦ integrable_hypergeometricMeasure f N K m
    rw [integral_add (hi _) (integrable_const _), integral_add (hi _) (hi _),
      integral_add (hi _) (hi _), integral_add (hi _) (hi _)]
    simp_rw [integral_const_mul, hint_df]
    rw [integral_const]
    simp
  rw [hLHS, show v = variance id ν from rfl, variance_id_map_cast_hypergeometricMeasure hK hm]
  obtain ⟨hm_1, hm_2, hm_3, hm_4⟩ := cast_descFactorial_eq m
  obtain ⟨hK_1, hK_2, hK_3, hK_4⟩ := cast_descFactorial_eq K
  obtain ⟨hN_1, hN_2, hN_3, hN_4⟩ := cast_descFactorial_eq N
  rw [hm_1, hm_2, hm_3, hm_4, hK_1, hK_2, hK_3, hK_4, hN_1, hN_2, hN_3, hN_4]
  have hNR4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNge4
  have hK1r : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
  have hKltr : (K : ℝ) ≤ (N : ℝ) - 1 := by
    have : (K : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast hKlt
    rw [Nat.cast_sub (by omega), Nat.cast_one] at this
    exact this
  have hm1r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hmltr : (m : ℝ) ≤ (N : ℝ) - 1 := by
    have : (m : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast hmlt
    rw [Nat.cast_sub (by omega), Nat.cast_one] at this
    exact this
  exact fourth_moment_alg_le hNR4 hK1r hKltr hm1r hmltr

/-- Universal completeness anticoncentration bound for the hypergeometric law:
for all valid parameters `K ≤ N`, `m ≤ N`, `Pr[X ≥ ⌊m K / N⌋₊] ≥ 1 / 16`. -/
theorem hypergeometric_ge_floor_mean_ge_one_sixteenth {N K m : ℕ} (hK : K ≤ N) (hm : m ≤ N) :
    (1 / 16 : ℝ) ≤
      (hypergeometricMeasure N K m).real
        {k : ℕ | (⌊(m : ℝ) * (K : ℝ) / (N : ℝ)⌋₊ : ℝ) ≤ (k : ℝ)} := by
  set μ : ℝ := (m : ℝ) * (K : ℝ) / (N : ℝ)
  set ν : Measure ℝ := (hypergeometricMeasure N K m).map (Nat.cast : ℕ → ℝ)
  set v : ℝ := variance id ν
  let _ : IsProbabilityMeasure (hypergeometricMeasure N K m) :=
    isProbabilityMeasure_hypergeometricMeasure hK hm
  let _ : IsProbabilityMeasure ν := isProb_map_cast hK hm
  have hv_nonneg : 0 ≤ v := variance_nonneg id ν
  have hsub_nat : {k : ℕ | μ - 1 < (k : ℝ)} ⊆ {k : ℕ | (⌊μ⌋₊ : ℝ) ≤ (k : ℝ)} := by
    intro k hk
    change (⌊μ⌋₊ : ℝ) ≤ (k : ℝ)
    have hlt : μ < ((k + 1 : ℕ) : ℝ) := by push_cast; linarith [show μ - 1 < (k : ℝ) from hk]
    have hle : ⌊μ⌋₊ < k + 1 := (Nat.floor_lt' (by omega)).mpr hlt
    exact_mod_cast Nat.lt_succ_iff.mp hle
  by_cases hv1 : v ≤ 1
  · have hcant := hypergeometric_cantelli_lower hK hm (a := 1) zero_lt_one
    have hle_half : (hypergeometricMeasure N K m).real {k : ℕ | (k : ℝ) ≤ μ - 1} ≤ 1 / 2 := by
      have hv_bound : v / (v + 1 ^ 2) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]
        linarith
      exact hcant.trans hv_bound
    have hcompl : (hypergeometricMeasure N K m).real {k : ℕ | μ - 1 < (k : ℝ)} =
        1 - (hypergeometricMeasure N K m).real {k : ℕ | (k : ℝ) ≤ μ - 1} := by
      have hset : {k : ℕ | μ - 1 < (k : ℝ)} = ({k : ℕ | (k : ℝ) ≤ μ - 1})ᶜ := by
        ext k; simp [not_le]
      rw [hset, probReal_compl_eq_one_sub MeasurableSet.of_discrete]
    have hmono : (hypergeometricMeasure N K m).real {k : ℕ | μ - 1 < (k : ℝ)} ≤
        (hypergeometricMeasure N K m).real {k : ℕ | (⌊μ⌋₊ : ℝ) ≤ (k : ℝ)} :=
      measureReal_mono hsub_nat
    linarith
  · have hv_gt1 : 1 < v := lt_of_not_ge hv1
    set σ : ℝ := Real.sqrt v
    have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (by linarith)
    have hσ2 : σ ^ 2 = v := Real.sq_sqrt hv_nonneg
    have hσ4 : σ ^ 4 = v ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hσ2]
    have hm4 : ∫ x, (x - μ) ^ 4 ∂ν ≤ 4 * σ ^ 4 := by
      have h := hypergeometric_fourth_central_moment_le hK hm
      have hv4 : 3 * v ^ 2 + v ≤ 4 * v ^ 2 := by nlinarith
      rw [hσ4]
      exact h.trans hv4
    have hpoly : ∀ x : ℝ, 12 * σ ^ 2 * (x - μ) ^ 2 ≤
        16 * σ ^ 3 * |x - μ| + (x - μ) ^ 4 := by
      intro x
      set u : ℝ := |x - μ|
      have hu : 0 ≤ u := abs_nonneg _
      have hu2 : (x - μ) ^ 2 = u ^ 2 := (sq_abs _).symm
      have hu4 : (x - μ) ^ 4 = u ^ 4 := by
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, hu2]
      rw [hu2, hu4]
      have hfac : 16 * σ ^ 3 * u + u ^ 4 - 12 * σ ^ 2 * u ^ 2 =
          u * (u - 2 * σ) ^ 2 * (u + 4 * σ) := by ring
      have hnn : 0 ≤ u * (u - 2 * σ) ^ 2 * (u + 4 * σ) := by positivity
      linarith
    have hint_abs_ge : σ / 2 ≤ ∫ x, |x - μ| ∂ν := by
      have hmono := integral_mono (integrable_map_cast_hypergeometricMeasure _ N K m)
        (integrable_map_cast_hypergeometricMeasure _ N K m) hpoly
      rw [integral_const_mul, integral_add (integrable_map_cast_hypergeometricMeasure _ N K m)
        (integrable_map_cast_hypergeometricMeasure _ N K m), integral_const_mul,
        integral_sq_sub_mean_eq_variance hK hm] at hmono
      have hstep : 12 * σ ^ 4 ≤ 16 * σ ^ 3 * (∫ x, |x - μ| ∂ν) + 4 * σ ^ 4 := by
        have hv_eq : v = σ ^ 2 := hσ2.symm
        nlinarith
      have hσ3 : 0 < σ ^ 3 := pow_pos hσ_pos 3
      nlinarith
    have hpos_eq : ∫ x, max (x - μ) 0 ∂ν = (1 / 2 : ℝ) * ∫ x, |x - μ| ∂ν := by
      have hpw : (fun x : ℝ ↦ max (x - μ) 0) =
          fun x ↦ (1 / 2 : ℝ) * |x - μ| + (1 / 2 : ℝ) * (x - μ) := by
        funext x
        rcases le_or_gt 0 (x - μ) with h | h
        · rw [max_eq_left h, abs_of_nonneg h]; ring
        · rw [max_eq_right h.le, abs_of_neg h]; ring
      rw [hpw, integral_add (integrable_map_cast_hypergeometricMeasure _ N K m)
        (integrable_map_cast_hypergeometricMeasure _ N K m),
        integral_const_mul, integral_const_mul, integral_sub_mean_eq_zero hK hm,
        mul_zero, add_zero]
    have hpos_ge : σ / 4 ≤ ∫ x, max (x - μ) 0 ∂ν := by linarith
    set E : Set ℝ := {x : ℝ | μ < x}
    have hE_meas : MeasurableSet E := measurableSet_Ioi
    have hcs : (∫ x, max (x - μ) 0 ∂ν) ^ 2 ≤ v * ν.real E := by
      have hdisc : ∀ t : ℝ, 0 ≤ ∫ x, (E.indicator (fun _ ↦ t) x - max (x - μ) 0) ^ 2 ∂ν :=
        fun t ↦ integral_nonneg fun x ↦ sq_nonneg _
      have hexp : ∀ t : ℝ, ∫ x, (E.indicator (fun _ ↦ t) x - max (x - μ) 0) ^ 2 ∂ν ≤
          t ^ 2 * ν.real E - 2 * t * (∫ x, max (x - μ) 0 ∂ν) + v := by
        intro t
        have hpt : ∀ x : ℝ, (E.indicator (fun _ ↦ t) x - max (x - μ) 0) ^ 2 ≤
            E.indicator (fun _ ↦ t ^ 2) x - 2 * t * max (x - μ) 0 + (x - μ) ^ 2 := by
          intro x
          by_cases hx : μ < x
          · have hnn : 0 ≤ x - μ := sub_nonneg.mpr hx.le
            rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, max_eq_left hnn]
            ring_nf; exact le_rfl
          · have hnp : x - μ ≤ 0 := sub_nonpos.mpr (le_of_not_gt hx)
            rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, max_eq_right hnp]
            nlinarith [sq_nonneg (x - μ)]
        have hi1 : Integrable (fun x : ℝ ↦ (E.indicator (fun _ ↦ t) x - max (x - μ) 0) ^ 2) ν :=
          integrable_map_cast_hypergeometricMeasure _ N K m
        have hi2 : Integrable (fun x : ℝ ↦ E.indicator (fun _ ↦ t ^ 2) x) ν :=
          (integrable_const _).indicator hE_meas
        have hi3 : Integrable (fun x : ℝ ↦ 2 * t * max (x - μ) 0) ν :=
          integrable_map_cast_hypergeometricMeasure _ N K m
        have hi4 : Integrable (fun x : ℝ ↦ (x - μ) ^ 2) ν :=
          integrable_map_cast_hypergeometricMeasure _ N K m
        have hi23 : Integrable
            (fun x : ℝ ↦ E.indicator (fun _ ↦ t ^ 2) x - 2 * t * max (x - μ) 0) ν :=
          hi2.sub hi3
        have hi234 : Integrable
            (fun x : ℝ ↦ E.indicator (fun _ ↦ t ^ 2) x - 2 * t * max (x - μ) 0 + (x - μ) ^ 2) ν :=
          hi23.add hi4
        have hle := integral_mono hi1 hi234 hpt
        have hrhs : ∫ x, (E.indicator (fun _ ↦ t ^ 2) x - 2 * t * max (x - μ) 0 + (x - μ) ^ 2) ∂ν =
            t ^ 2 * ν.real E - 2 * t * (∫ x, max (x - μ) 0 ∂ν) + v := by
          rw [integral_add hi23 hi4, integral_sub hi2 hi3,
            integral_indicator hE_meas, setIntegral_const, smul_eq_mul,
            integral_const_mul, integral_sq_sub_mean_eq_variance hK hm]
          ring
        exact hle.trans hrhs.le
      by_cases hE0 : ν.real E = 0
      · have hq := fun t : ℝ ↦ (hdisc t).trans (hexp t)
        rw [hE0] at hq
        have hlin : ∀ t : ℝ, 2 * t * (∫ x, max (x - μ) 0 ∂ν) ≤ v := by
          intro t; linarith [hq t]
        have hpos_int : 0 < ∫ x, max (x - μ) 0 ∂ν := by linarith
        have hbad := hlin (v / (∫ x, max (x - μ) 0 ∂ν) + 1)
        have : 2 * (v / (∫ x, max (x - μ) 0 ∂ν) + 1) * (∫ x, max (x - μ) 0 ∂ν) =
            2 * v + 2 * ∫ x, max (x - μ) 0 ∂ν := by
          field_simp [hpos_int.ne']
        linarith
      · have hEpos : 0 < ν.real E := lt_of_le_of_ne measureReal_nonneg (Ne.symm hE0)
        have hq := (hdisc ((∫ x, max (x - μ) 0 ∂ν) / ν.real E)).trans
          (hexp ((∫ x, max (x - μ) 0 ∂ν) / ν.real E))
        have halg : ((∫ x, max (x - μ) 0 ∂ν) / ν.real E) ^ 2 * ν.real E -
            2 * ((∫ x, max (x - μ) 0 ∂ν) / ν.real E) * (∫ x, max (x - μ) 0 ∂ν) + v =
            v - (∫ x, max (x - μ) 0 ∂ν) ^ 2 / ν.real E := by
          field_simp [hEpos.ne']; ring
        rw [halg] at hq
        have : (∫ x, max (x - μ) 0 ∂ν) ^ 2 / ν.real E ≤ v := by linarith
        exact (div_le_iff₀ hEpos).mp this
    have hE_ge : (1 / 16 : ℝ) ≤ ν.real E := by
      have hsq : σ ^ 2 / 16 ≤ (∫ x, max (x - μ) 0 ∂ν) ^ 2 := by nlinarith
      rw [hσ2] at hsq
      have hv_pos : 0 < v := by linarith
      nlinarith
    have hmap : (hypergeometricMeasure N K m).real {k : ℕ | μ < (k : ℝ)} = ν.real E := by
      dsimp only [ν]
      rw [measureReal_def, measureReal_def, Measure.map_apply Measurable.of_discrete hE_meas]
      rfl
    have hsub_gt : {k : ℕ | μ < (k : ℝ)} ⊆ {k : ℕ | (⌊μ⌋₊ : ℝ) ≤ (k : ℝ)} := by
      intro k hk
      exact hsub_nat (by change μ - 1 < (k : ℝ); linarith [show μ < (k : ℝ) from hk])
    exact hE_ge.trans (by rw [← hmap]; exact measureReal_mono hsub_gt)

/-! ### Part 4: Elementary Upper-Tail Anticoncentration (for Appendix A) -/

/-- Exact ratio recurrence for consecutive hypergeometric weights:
`(k + 1) * (N - K - m + k + 1) * p(k + 1) = (K - k) * (m - k) * p(k)` for `k < m` and
`m ≤ N - K + k + 1`. -/
theorem hypergeometricWeight_succ_mul {N K m k : ℕ} (hK : K ≤ N) (hm : m ≤ N)
    (hk : k < m) :
    ((k + 1 : ℕ) : ℝ) * ((N - K - (m - (k + 1)) : ℕ) : ℝ) *
        (hypergeometricMeasure N K m).real {k + 1} =
      ((K - k : ℕ) : ℝ) * ((m - k : ℕ) : ℝ) *
        (hypergeometricMeasure N K m).real {k} := by
  rw [hypergeometricMeasure_real_singleton hK (k + 1), hypergeometricMeasure_real_singleton hK k]
  simp only [Nat.succ_le_of_lt hk, hk.le, ↓reduceIte]
  by_cases hKk : K < k + 1
  · have h1 : K.choose (k + 1) = 0 := Nat.choose_eq_zero_of_lt hKk
    by_cases hKk' : K ≤ k
    · have h2 : K - k = 0 := Nat.sub_eq_zero_of_le hKk'
      simp [h1, h2]
    · omega
  have hKge : k + 1 ≤ K := le_of_not_gt hKk
  have hchooseK : (k + 1) * K.choose (k + 1) = (K - k) * K.choose k := by
    have := Nat.choose_succ_right_eq K k
    linarith
  have hmk : m - k = (m - (k + 1)) + 1 := by omega
  have hchooseNK : (N - K - (m - (k + 1))) * (N - K).choose (m - (k + 1)) =
      (m - k) * (N - K).choose (m - k) := by
    have := Nat.choose_succ_right_eq (N - K) (m - (k + 1))
    rw [← hmk] at this
    linarith
  have hK_r : ((k + 1 : ℕ) : ℝ) * (K.choose (k + 1) : ℝ) =
      ((K - k : ℕ) : ℝ) * (K.choose k : ℝ) := by exact_mod_cast hchooseK
  have hNK_r : ((N - K - (m - (k + 1)) : ℕ) : ℝ) * ((N - K).choose (m - (k + 1)) : ℝ) =
      ((m - k : ℕ) : ℝ) * ((N - K).choose (m - k) : ℝ) := by exact_mod_cast hchooseNK
  have hNch : (N.choose m : ℝ) ≠ 0 := by exact_mod_cast Nat.choose_ne_zero hm
  field_simp [hNch]
  calc
    ((k + 1 : ℕ) : ℝ) * ((N - K - (m - (k + 1)) : ℕ) : ℝ) *
        (K.choose (k + 1) : ℝ) * ((N - K).choose (m - (k + 1)) : ℝ)
        = (((k + 1 : ℕ) : ℝ) * (K.choose (k + 1) : ℝ)) *
          (((N - K - (m - (k + 1)) : ℕ) : ℝ) * ((N - K).choose (m - (k + 1)) : ℝ)) := by ring
    _ = (((K - k : ℕ) : ℝ) * (K.choose k : ℝ)) *
          (((m - k : ℕ) : ℝ) * ((N - K).choose (m - k) : ℝ)) := by rw [hK_r, hNK_r]
    _ = ((K - k : ℕ) : ℝ) * ((m - k : ℕ) : ℝ) *
          (K.choose k : ℝ) * ((N - K).choose (m - k) : ℝ) := by ring

/-- Unimodality of the hypergeometric distribution: the mode `k* = ⌊(K + 1)(m + 1)/(N + 2)⌋₊`
maximizes the singleton probability mass over all `k : ℕ`. -/
theorem hypergeometric_singleton_le_mode {N K m : ℕ} (hK : K ≤ N) (hm : m ≤ N) (k : ℕ) :
    (hypergeometricMeasure N K m).real {k} ≤
      (hypergeometricMeasure N K m).real {((K + 1) * (m + 1)) / (N + 2)} := by
  set kstar := ((K + 1) * (m + 1)) / (N + 2)
  have hinc : ∀ j : ℕ, j < kstar →
      (hypergeometricMeasure N K m).real {j} ≤ (hypergeometricMeasure N K m).real {j + 1} := by
    intro j hj
    have hmul : (j + 1) * (N + 2) ≤ (K + 1) * (m + 1) := by
      have : j + 1 ≤ kstar := Nat.succ_le_of_lt hj
      exact (Nat.le_div_iff_mul_le (by omega)).mp this
    have hjm : j < m := by
      by_contra h
      have hge : m ≤ j := le_of_not_gt h
      have : (m + 1) * (N + 2) ≤ (j + 1) * (N + 2) := Nat.mul_le_mul_right _ (by omega)
      have : (K + 1) * (m + 1) < (m + 1) * (N + 2) := by
        rw [mul_comm (m + 1)]
        exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      omega
    have hjK : j < K := by
      by_contra h
      have hge : K ≤ j := le_of_not_gt h
      have : (K + 1) * (N + 2) ≤ (j + 1) * (N + 2) := Nat.mul_le_mul_right _ (by omega)
      have : (K + 1) * (m + 1) < (K + 1) * (N + 2) :=
        Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      omega
    by_cases hlo : m - j ≤ N - K
    · have hrec := hypergeometricWeight_succ_mul hK hm hjm
      have hden_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) * ((N - K - (m - (j + 1)) : ℕ) : ℝ) := by
        have h1 : 0 < N - K - (m - (j + 1)) := by omega
        positivity
      have hge_coeff : ((j + 1 : ℕ) : ℝ) * ((N - K - (m - (j + 1)) : ℕ) : ℝ) ≤
          ((K - j : ℕ) : ℝ) * ((m - j : ℕ) : ℝ) := by
        have hnat : (j + 1) * (N - K - (m - (j + 1))) ≤ (K - j) * (m - j) := by
          zify [hK, hm, hjm.le, hjK.le, show m - (j + 1) ≤ N - K by omega,
            show j + 1 ≤ m by omega] at hmul ⊢
          nlinarith
        exact_mod_cast hnat
      have hp0 : 0 ≤ (hypergeometricMeasure N K m).real {j} := measureReal_nonneg
      nlinarith
    · have h0 : (hypergeometricMeasure N K m).real {j} = 0 := by
        rw [hypergeometricMeasure_real_singleton hK j]
        simp [hjm.le, Nat.choose_eq_zero_of_lt (lt_of_not_ge hlo)]
      rw [h0]
      exact measureReal_nonneg
  have hdec : ∀ j : ℕ, kstar ≤ j →
      (hypergeometricMeasure N K m).real {j + 1} ≤ (hypergeometricMeasure N K m).real {j} := by
    intro j hj
    have hmul : (K + 1) * (m + 1) < (j + 1) * (N + 2) := by
      have hlt : kstar < j + 1 := Nat.lt_succ_of_le hj
      exact (Nat.div_lt_iff_lt_mul (by omega)).mp hlt
    by_cases hjm : j < m
    · by_cases hlo : m - j ≤ N - K
      · have hrec := hypergeometricWeight_succ_mul hK hm hjm
        have hden_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) * ((N - K - (m - (j + 1)) : ℕ) : ℝ) := by
          have h1 : 0 < N - K - (m - (j + 1)) := by omega
          positivity
        have hle_coeff : ((K - j : ℕ) : ℝ) * ((m - j : ℕ) : ℝ) ≤
            ((j + 1 : ℕ) : ℝ) * ((N - K - (m - (j + 1)) : ℕ) : ℝ) := by
          by_cases hjK : K ≤ j
          · rw [Nat.sub_eq_zero_of_le hjK, Nat.cast_zero, zero_mul]
            exact hden_pos.le
          · have hnat : (K - j) * (m - j) ≤ (j + 1) * (N - K - (m - (j + 1))) := by
              zify [hK, hm, hjm.le, show j ≤ K by omega, show m - (j + 1) ≤ N - K by omega,
                show j + 1 ≤ m by omega] at hmul ⊢
              nlinarith
            exact_mod_cast hnat
        have hp0 : 0 ≤ (hypergeometricMeasure N K m).real {j} := measureReal_nonneg
        nlinarith
      · have hlo' : N - K < m - j := lt_of_not_ge hlo
        by_cases hlo2 : m - (j + 1) ≤ N - K
        · exfalso
          have h1 : (j + 1) + (N - K) = m := by omega
          have h2 : (j + 1) * (N + 2) ≤ (K + 1) * (m + 1) := by
            zify [hK, hm] at h1 ⊢
            nlinarith
          omega
        · rw [hypergeometricMeasure_real_singleton hK (j + 1)]
          simp [Nat.succ_le_of_lt hjm, Nat.choose_eq_zero_of_lt (lt_of_not_ge hlo2),
            measureReal_nonneg]
    · rw [hypergeometricMeasure_real_singleton hK (j + 1)]
      simp [show ¬ (j + 1 ≤ m) by omega, measureReal_nonneg]
  rcases le_or_gt k kstar with hle | hgt
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
    have hstep : ∀ r : ℕ, k + r ≤ kstar →
        (hypergeometricMeasure N K m).real {k} ≤ (hypergeometricMeasure N K m).real {k + r} := by
      intro r hr
      induction r with
      | zero => simp
      | succ r ih =>
        exact (ih (by omega)).trans (by simpa [Nat.add_assoc] using hinc (k + r) (by omega))
    rw [hd]
    exact hstep d (by omega)
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hgt.le
    have hstep : ∀ r : ℕ,
        (hypergeometricMeasure N K m).real {kstar + r} ≤
          (hypergeometricMeasure N K m).real {kstar} := by
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
        exact le_trans (by simpa [Nat.add_assoc] using hdec (kstar + r) (by omega)) ih
    rw [hd]
    exact hstep d

/-- Elementary Chebyshev lower bound on the mode mass of a hypergeometric distribution:
`p(k*) ≥ 2 / (3 * (2 * √3 * σ + 1))` (and in particular `≥ 3 / (4 * (4 * σ + 1))`) where
`σ = √(Var(X))`. -/
theorem hypergeometric_mode_ge_chebyshev {N K m : ℕ} (hK : K ≤ N) (hm : m ≤ N) :
    3 / (4 * (4 * Real.sqrt
        (variance id ((hypergeometricMeasure N K m).map (Nat.cast : ℕ → ℝ))) + 1)) ≤
      (hypergeometricMeasure N K m).real {((K + 1) * (m + 1)) / (N + 2)} := by
  set μ : ℝ := (m : ℝ) * (K : ℝ) / (N : ℝ)
  set ν : Measure ℝ := (hypergeometricMeasure N K m).map (Nat.cast : ℕ → ℝ)
  set v : ℝ := variance id ν
  set σ : ℝ := Real.sqrt v
  set kstar : ℕ := ((K + 1) * (m + 1)) / (N + 2)
  let _ : IsProbabilityMeasure (hypergeometricMeasure N K m) :=
    isProbabilityMeasure_hypergeometricMeasure hK hm
  let _ : IsProbabilityMeasure ν := isProb_map_cast hK hm
  have hv_nonneg : 0 ≤ v := variance_nonneg id ν
  have hσ_nonneg : 0 ≤ σ := Real.sqrt_nonneg v
  by_cases hv0 : v = 0
  · have hσ0 : σ = 0 := by simp [σ, hv0]
    have hge : 1 ≤ (hypergeometricMeasure N K m).real {kstar} := by
      have hvar0 : ∫ x, (x - μ) ^ 2 ∂ν = 0 := by
        rw [integral_sq_sub_mean_eq_variance hK hm]; exact hv0
      have hsum0 : ∑ k ∈ Finset.range (m + 1),
          (hypergeometricWeight N K m k).toReal * ((k : ℝ) - μ) ^ 2 = 0 := by
        rw [integral_map_cast_hypergeometricMeasure _ hK] at hvar0
        simpa [smul_eq_mul] using hvar0
      have hsum1 : ∑ k ∈ Finset.range (m + 1), (hypergeometricMeasure N K m).real {k} = 1 := by
        have h := sum_hypergeometricWeight hK hm
        have hreal : (∑ k ∈ Finset.range (m + 1), hypergeometricWeight N K m k).toReal = 1 := by
          rw [h]; simp
        rw [ENNReal.toReal_sum (fun k _ ↦ hypergeometricWeight_ne_top N K m k hm)] at hreal
        refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans hreal
        rw [measureReal_def, hypergeometricMeasure_singleton hK k]
      have hpos : ∃ k ∈ Finset.range (m + 1), 0 < (hypergeometricMeasure N K m).real {k} := by
        by_contra hall
        push Not at hall
        have : ∑ k ∈ Finset.range (m + 1), (hypergeometricMeasure N K m).real {k} ≤ 0 :=
          Finset.sum_nonpos hall
        linarith
      obtain ⟨k₀, hk₀, hpk₀⟩ := hpos
      have halleq : ∀ k ∈ Finset.range (m + 1), k ≠ k₀ →
          (hypergeometricMeasure N K m).real {k} = 0 := by
        have hterm0 : ∀ k ∈ Finset.range (m + 1),
            (hypergeometricWeight N K m k).toReal * ((k : ℝ) - μ) ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
            mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)).mp hsum0
        have hk₀_eq : (k₀ : ℝ) = μ := by
          have h1 := hterm0 k₀ hk₀
          have hne : (hypergeometricWeight N K m k₀).toReal ≠ 0 := by
            rw [← hypergeometricMeasure_singleton hK k₀, ← measureReal_def]
            exact hpk₀.ne'
          have hsq0 : ((k₀ : ℝ) - μ) ^ 2 = 0 := (mul_eq_zero.mp h1).resolve_left hne
          linarith [sq_eq_zero_iff.mp hsq0]
        intro k hk hne
        have h1 := hterm0 k hk
        have hne_sq : ((k : ℝ) - μ) ^ 2 ≠ 0 := by
          rw [← hk₀_eq]
          intro hsq
          have heq : (k : ℝ) = (k₀ : ℝ) := by linarith [sq_eq_zero_iff.mp hsq]
          exact hne (by exact_mod_cast heq)
        have h0 := (mul_eq_zero.mp h1).resolve_right hne_sq
        rw [measureReal_def, hypergeometricMeasure_singleton hK k]
        exact h0
      have h1 : (hypergeometricMeasure N K m).real {k₀} = 1 := by
        rw [← hsum1, Finset.sum_eq_single k₀]
        · intro k hk hne; exact halleq k hk hne
        · intro hnot; exact absurd hk₀ hnot
      exact h1.symm.le.trans (hypergeometric_singleton_le_mode hK hm k₀)
    change 3 / (4 * (4 * σ + 1)) ≤ (hypergeometricMeasure N K m).real {kstar}
    rw [hσ0]
    linarith
  have hv_pos : 0 < v := lt_of_le_of_ne hv_nonneg (Ne.symm hv0)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hv_pos
  have hσ2 : σ ^ 2 = v := Real.sq_sqrt hv_nonneg
  have hcheb : (hypergeometricMeasure N K m).real {k : ℕ | 2 * σ ≤ |(k : ℝ) - μ|} ≤ 1 / 4 := by
    set B : Set ℝ := {x : ℝ | 2 * σ ≤ |x - μ|}
    have hB_meas : MeasurableSet B :=
      (isClosed_le continuous_const
        (continuous_abs.comp (continuous_id.sub continuous_const))).measurableSet
    have hmap : (hypergeometricMeasure N K m).real {k : ℕ | 2 * σ ≤ |(k : ℝ) - μ|} =
        ν.real B := by
      dsimp only [ν]
      rw [measureReal_def, measureReal_def, Measure.map_apply Measurable.of_discrete hB_meas]
      rfl
    rw [hmap]
    have hpt : ∀ x : ℝ, B.indicator (fun _ ↦ (2 * σ) ^ 2) x ≤ (x - μ) ^ 2 := by
      intro x
      by_cases hx : 2 * σ ≤ |x - μ|
      · rw [Set.indicator_of_mem hx, ← sq_abs (x - μ)]
        nlinarith
      · rw [Set.indicator_of_notMem hx]
        exact sq_nonneg _
    have hint := integral_mono ((integrable_const _).indicator hB_meas)
      (integrable_map_cast_hypergeometricMeasure _ N K m) hpt
    rw [integral_indicator hB_meas, setIntegral_const, smul_eq_mul,
      integral_sq_sub_mean_eq_variance hK hm] at hint
    have h4v : (2 * σ) ^ 2 = 4 * v := by nlinarith
    rw [h4v] at hint
    change ν.real B * (4 * v) ≤ v at hint
    nlinarith
  set lo : ℕ := ⌈μ - 2 * σ⌉₊
  set hi : ℕ := ⌊μ + 2 * σ⌋₊
  have hsub : {k : ℕ | |(k : ℝ) - μ| < 2 * σ} ⊆ (Finset.Icc lo hi : Set ℕ) := by
    intro k hk
    have habs : |(k : ℝ) - μ| < 2 * σ := hk
    rw [abs_lt] at habs
    rw [Finset.mem_coe, Finset.mem_Icc]
    refine ⟨Nat.ceil_le.mpr (by linarith), Nat.le_floor (by linarith)⟩
  have hcompl : (3 / 4 : ℝ) ≤ (hypergeometricMeasure N K m).real (Finset.Icc lo hi : Set ℕ) := by
    have hset : {k : ℕ | |(k : ℝ) - μ| < 2 * σ} = ({k : ℕ | 2 * σ ≤ |(k : ℝ) - μ|})ᶜ := by
      ext k; simp [not_le]
    have h1 : (hypergeometricMeasure N K m).real {k : ℕ | |(k : ℝ) - μ| < 2 * σ} =
        1 - (hypergeometricMeasure N K m).real {k : ℕ | 2 * σ ≤ |(k : ℝ) - μ|} := by
      rw [hset, probReal_compl_eq_one_sub MeasurableSet.of_discrete]
    have h2 : (hypergeometricMeasure N K m).real {k : ℕ | |(k : ℝ) - μ| < 2 * σ} ≤
        (hypergeometricMeasure N K m).real (Finset.Icc lo hi : Set ℕ) :=
      measureReal_mono hsub
    linarith
  have hsum_le : (hypergeometricMeasure N K m).real (Finset.Icc lo hi : Set ℕ) ≤
      ((Finset.Icc lo hi).card : ℝ) * (hypergeometricMeasure N K m).real {kstar} := by
    rw [← sum_measureReal_singleton]
    calc
      ∑ k ∈ Finset.Icc lo hi, (hypergeometricMeasure N K m).real {k}
          ≤ ∑ _k ∈ Finset.Icc lo hi, (hypergeometricMeasure N K m).real {kstar} :=
        Finset.sum_le_sum fun k _ ↦ hypergeometric_singleton_le_mode hK hm k
      _ = ((Finset.Icc lo hi).card : ℝ) * (hypergeometricMeasure N K m).real {kstar} := by
        rw [Finset.sum_const, nsmul_eq_mul]
  have hcard_le : ((Finset.Icc lo hi).card : ℝ) ≤ 4 * σ + 1 := by
    rw [Nat.card_Icc]
    by_cases hle : lo ≤ hi
    · rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
      have hhi : (hi : ℝ) ≤ μ + 2 * σ := Nat.floor_le (by positivity)
      have hlo : μ - 2 * σ ≤ (lo : ℝ) := Nat.le_ceil _
      linarith
    · have h0 : hi + 1 - lo = 0 := by omega
      rw [h0, Nat.cast_zero]
      linarith
  have hden_pos : 0 < 4 * (4 * σ + 1) := by positivity
  rw [div_le_iff₀ hden_pos]
  have hp0 : 0 ≤ (hypergeometricMeasure N K m).real {kstar} := measureReal_nonneg
  nlinarith

private theorem one_sub_ge_exp_neg_three_halves {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 3) :
    Real.exp (-(3 / 2 * x)) ≤ 1 - x := by
  have h1 : 1 + 3 / 2 * x ≤ Real.exp (3 / 2 * x) := by linarith [Real.add_one_le_exp (3 / 2 * x)]
  have h2 : 1 ≤ (1 - x) * (1 + 3 / 2 * x) := by nlinarith
  have h3 : 1 ≤ (1 - x) * Real.exp (3 / 2 * x) :=
    h2.trans (mul_le_mul_of_nonneg_left h1 (by linarith))
  rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
  linarith [show (1 - x) * Real.exp (3 / 2 * x) = (1 - x) * Real.exp (3 / 2 * x) from rfl]

private theorem hypergeometric_upper_step_ratio {N K m j : ℕ} {v : ℝ}
    (hK : K ≤ N) (hm : m ≤ N) (hN : 20 ≤ N) (hKm : 10 * m ≤ N - K)
    (hv_pos : 0 < v)
    (hv_le_prod : v ≤ ((m : ℝ) * (K : ℝ) / (N : ℝ)) * (((N - K : ℕ) : ℝ) / (N : ℝ)))
    (hmode_ge_mean : (m : ℝ) * (K : ℝ) / (N : ℝ) ≤ ((((K + 1) * (m + 1)) / (N + 2) : ℕ) : ℝ) + 1)
    (hk_lt_min : ((K + 1) * (m + 1)) / (N + 2) + j < min K m)
    (hsmall : 4 * ((j : ℝ) + 1) ≤ v) :
    Real.exp (-((2 * ((j : ℝ) + 1)) / v)) *
        (hypergeometricMeasure N K m).real {((K + 1) * (m + 1)) / (N + 2) + j} ≤
      (hypergeometricMeasure N K m).real {((K + 1) * (m + 1)) / (N + 2) + j + 1} := by
  set kstar : ℕ := ((K + 1) * (m + 1)) / (N + 2)
  set k : ℕ := kstar + j
  have hkm : k < m := lt_of_lt_of_le hk_lt_min (min_le_right _ _)
  have hkK : k < K := lt_of_lt_of_le hk_lt_min (min_le_left _ _)
  have hrec := hypergeometricWeight_succ_mul hK hm hkm
  set D : ℝ := ((k + 1 : ℕ) : ℝ) * ((N - K - (m - (k + 1)) : ℕ) : ℝ)
  set num : ℝ := ((K - k : ℕ) : ℝ) * ((m - k : ℕ) : ℝ)
  have hD_ge : (9 / 10 : ℝ) * (N : ℝ) * v ≤ D := by
    have hk1_ge : (m : ℝ) * (K : ℝ) / (N : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
      have : (kstar : ℝ) + 1 ≤ ((k + 1 : ℕ) : ℝ) := by
        simp only [k]; push_cast; linarith
      exact hmode_ge_mean.trans this
    have hNK_ge : (9 / 10 : ℝ) * ((N - K : ℕ) : ℝ) ≤ ((N - K - (m - (k + 1)) : ℕ) : ℝ) := by
      have h1 : m - (k + 1) ≤ m := Nat.sub_le _ _
      have h2 : 9 * (N - K) ≤ 10 * (N - K - (m - (k + 1))) := by omega
      have h2r : (9 : ℝ) * ((N - K : ℕ) : ℝ) ≤
          10 * ((N - K - (m - (k + 1)) : ℕ) : ℝ) := by exact_mod_cast h2
      linarith
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    calc
      (9 / 10 : ℝ) * (N : ℝ) * v
          ≤ (9 / 10 : ℝ) * (N : ℝ) *
              (((m : ℝ) * (K : ℝ) / (N : ℝ)) * (((N - K : ℕ) : ℝ) / (N : ℝ))) :=
        mul_le_mul_of_nonneg_left hv_le_prod (by positivity)
      _ = ((m : ℝ) * (K : ℝ) / (N : ℝ)) * ((9 / 10 : ℝ) * ((N - K : ℕ) : ℝ)) := by
        field_simp [hNpos.ne']
      _ ≤ ((k + 1 : ℕ) : ℝ) * ((N - K - (m - (k + 1)) : ℕ) : ℝ) :=
        mul_le_mul hk1_ge hNK_ge (by positivity) (by positivity)
  have hD_pos : 0 < D := lt_of_lt_of_le (by positivity) hD_ge
  have hdiff_le : D - num ≤ ((j : ℝ) + 1) * ((N : ℝ) + 2) := by
    have hsub_le : m - (k + 1) ≤ N - K := (Nat.sub_le m (k + 1)).trans (by omega)
    have hD_minus : D - num = ((k + 1 : ℕ) : ℝ) * ((N : ℝ) + 2) -
        ((K : ℝ) + 1) * ((m : ℝ) + 1) := by
      dsimp [D, num]
      rw [Nat.cast_sub hsub_le, Nat.cast_sub hK,
        Nat.cast_sub (Nat.succ_le_of_lt hkm), Nat.cast_sub hkK.le, Nat.cast_sub hkm.le]
      push_cast
      ring
    have hkstar_le : (kstar : ℝ) * ((N : ℝ) + 2) ≤ ((K : ℝ) + 1) * ((m : ℝ) + 1) := by
      have h1 : kstar * (N + 2) ≤ (K + 1) * (m + 1) := Nat.div_mul_le_self _ _
      exact_mod_cast h1
    rw [hD_minus]
    have hk_eq : ((k + 1 : ℕ) : ℝ) = (kstar : ℝ) + ((j : ℝ) + 1) := by
      simp only [k]; push_cast; ring
    rw [hk_eq]
    nlinarith only [hkstar_le]
  have hdiff_le2 : D - num ≤ (11 / 10 : ℝ) * ((j : ℝ) + 1) * (N : ℝ) := by
    have hN20 : (20 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hj_nn : (0 : ℝ) ≤ (j : ℝ) + 1 := by positivity
    nlinarith only [hdiff_le, hN20, hj_nn]
  set x : ℝ := (4 / 3 : ℝ) * ((j : ℝ) + 1) / v
  have hx0 : 0 ≤ x := by positivity
  have hx_third : x ≤ 1 / 3 := by
    rw [div_le_iff₀ hv_pos]
    linarith
  have hnum_ge : (1 - x) * D ≤ num := by
    have hxD : (D - num) / D ≤ x := by
      rw [div_le_iff₀ hD_pos]
      calc
        D - num ≤ (11 / 10 : ℝ) * ((j : ℝ) + 1) * (N : ℝ) := hdiff_le2
        _ ≤ (12 / 10 : ℝ) * ((j : ℝ) + 1) * (N : ℝ) := by
          have hjN : (0 : ℝ) ≤ ((j : ℝ) + 1) * (N : ℝ) := by positivity
          linarith
        _ = x * ((9 / 10 : ℝ) * (N : ℝ) * v) := by
          dsimp [x]; field_simp [hv_pos.ne']; ring
        _ ≤ x * D := mul_le_mul_of_nonneg_left hD_ge hx0
    have h1 : D - num ≤ x * D := (div_le_iff₀ hD_pos).mp hxD
    linarith
  have hexp_le : Real.exp (-((2 * ((j : ℝ) + 1)) / v)) ≤ 1 - x := by
    have : -((2 * ((j : ℝ) + 1)) / v) = -(3 / 2 * x) := by dsimp [x]; ring
    rw [this]
    exact one_sub_ge_exp_neg_three_halves hx0 hx_third
  have hD_exp : Real.exp (-((2 * ((j : ℝ) + 1)) / v)) * D ≤ num :=
    (mul_le_mul_of_nonneg_right hexp_le hD_pos.le).trans hnum_ge
  have hp0 : 0 ≤ (hypergeometricMeasure N K m).real {k} := measureReal_nonneg
  have hmul := mul_le_mul_of_nonneg_right hD_exp hp0
  have hrec' : D * (hypergeometricMeasure N K m).real {k + 1} =
      num * (hypergeometricMeasure N K m).real {k} := hrec
  have hmul' : D * (Real.exp (-((2 * ((j : ℝ) + 1)) / v)) *
      (hypergeometricMeasure N K m).real {k}) ≤
      D * (hypergeometricMeasure N K m).real {k + 1} := by
    rw [hrec']
    linarith
  exact le_of_mul_le_mul_left hmul' hD_pos

/-- Non-asymptotic upper-tail anticoncentration bound for the hypergeometric law:
if `N ≥ 20`, `10 * m ≤ N - K`, `σ = √(Var(X)) ≥ 8`, `6 * (a + 2) ≤ σ`, and `thresh` lies within
`a * σ` above the mode `k*` with `thresh + ⌊σ⌋₊ < min K m`, then
`Pr[X ≥ thresh] ≥ (3 / 20) * exp (-(a + 2)^2)`. -/
theorem hypergeometric_upper_tail_lower_bound {N K m thresh : ℕ} {a σ : ℝ}
    (hK : K ≤ N) (hm : m ≤ N) (hN : 20 ≤ N)
    (hKm : 10 * m ≤ N - K)
    (hσ_eq : σ = Real.sqrt (variance id ((hypergeometricMeasure N K m).map (Nat.cast : ℕ → ℝ))))
    (ha0 : 0 ≤ a)
    (hσ8 : 8 ≤ σ)
    (hstep_small : 6 * (a + 2) ≤ σ)
    (hthr_lo : ((K + 1) * (m + 1)) / (N + 2) ≤ thresh)
    (hthr_hi : (thresh : ℝ) ≤ (((K + 1) * (m + 1)) / (N + 2) : ℕ) + a * σ)
    (hhi_le : thresh + ⌊σ⌋₊ < min K m) :
    (3 / 20 : ℝ) * Real.exp (-((a + 2) ^ 2)) ≤
      (hypergeometricMeasure N K m).real {k : ℕ | thresh ≤ k} := by
  set ν : Measure ℝ := (hypergeometricMeasure N K m).map (Nat.cast : ℕ → ℝ)
  set v : ℝ := variance id ν
  set kstar : ℕ := ((K + 1) * (m + 1)) / (N + 2)
  set w : ℕ := ⌊σ⌋₊
  have hσ_pos : 0 < σ := by linarith
  have hv_nonneg : 0 ≤ v := variance_nonneg id ν
  have hσ2 : σ ^ 2 = v := by rw [hσ_eq]; exact Real.sq_sqrt hv_nonneg
  have hv_pos : 0 < v := by nlinarith only [hσ_pos, hσ2]
  have hpeak : 3 / (4 * (4 * σ + 1)) ≤ (hypergeometricMeasure N K m).real {kstar} := by
    rw [hσ_eq]
    exact hypergeometric_mode_ge_chebyshev hK hm
  have hmode_ge_mean : (m : ℝ) * (K : ℝ) / (N : ℝ) ≤ (kstar : ℝ) + 1 := by
    have h1 : ((K + 1) * (m + 1) : ℝ) < ((kstar + 1 : ℕ) : ℝ) * ((N + 2 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_lt_iff_lt_mul (by omega)).mp (Nat.lt_succ_self kstar)
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    rw [div_le_iff₀ hNpos]
    push_cast at h1
    have hK_le : (K : ℝ) ≤ (N : ℝ) := by exact_mod_cast hK
    have hm_le : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hm
    nlinarith only [h1, hK_le, hm_le]
  have hm1 : 1 ≤ m := by
    have : 0 < min K m := Nat.zero_lt_of_lt hhi_le
    omega
  have hv_le_prod : v ≤ ((m : ℝ) * (K : ℝ) / (N : ℝ)) * (((N - K : ℕ) : ℝ) / (N : ℝ)) := by
    rw [show v = variance id ν from rfl, variance_id_map_cast_hypergeometricMeasure hK hm]
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
      have : (20 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    have hcorr : ((N : ℝ) - (m : ℝ)) / ((N : ℝ) - 1) ≤ 1 := by
      rw [div_le_one hN1]
      have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      linarith
    have h1m : 1 - (K : ℝ) / (N : ℝ) = ((N - K : ℕ) : ℝ) / (N : ℝ) := by
      rw [Nat.cast_sub hK]
      field_simp [hNpos.ne']
    rw [h1m]
    have hprod_nn : 0 ≤ (m : ℝ) * ((K : ℝ) / (N : ℝ)) * (((N - K : ℕ) : ℝ) / (N : ℝ)) := by
      positivity
    calc
      (m : ℝ) * ((K : ℝ) / (N : ℝ)) * (((N - K : ℕ) : ℝ) / (N : ℝ)) *
          (((N : ℝ) - (m : ℝ)) / ((N : ℝ) - 1))
          ≤ (m : ℝ) * ((K : ℝ) / (N : ℝ)) * (((N - K : ℕ) : ℝ) / (N : ℝ)) * 1 :=
        mul_le_mul_of_nonneg_left hcorr hprod_nn
      _ = ((m : ℝ) * (K : ℝ) / (N : ℝ)) * (((N - K : ℕ) : ℝ) / (N : ℝ)) := by ring
  set T : ℕ := thresh + w - kstar
  have hT_le : (T : ℝ) ≤ (a + 1) * σ := by
    have h1 : kstar ≤ thresh + w := le_trans hthr_lo (Nat.le_add_right _ _)
    rw [Nat.cast_sub h1, Nat.cast_add]
    have hw_le : (w : ℝ) ≤ σ := Nat.floor_le hσ_pos.le
    linarith
  have hstep_ratio : ∀ j : ℕ, j < T →
      Real.exp (-((2 * ((j : ℝ) + 1)) / v)) *
          (hypergeometricMeasure N K m).real {kstar + j} ≤
        (hypergeometricMeasure N K m).real {kstar + j + 1} := by
    intro j hj
    have hk_lt_min : kstar + j < min K m := by
      have : kstar + T = thresh + w := by omega
      omega
    have hsmall : 4 * ((j : ℝ) + 1) ≤ v := by
      have hj_le : (j : ℝ) + 1 ≤ (T : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hj
      have hj_bound : (j : ℝ) + 1 ≤ (a + 1) * σ := hj_le.trans hT_le
      have h4 : 4 * (a + 1) ≤ σ := by linarith
      nlinarith only [hj_bound, h4, hσ_pos, hσ2]
    exact hypergeometric_upper_step_ratio hK hm hN hKm hv_pos hv_le_prod
      hmode_ge_mean hk_lt_min hsmall
  have hpoint_lb : ∀ t : ℕ, t ≤ T →
      Real.exp (-((a + 2) ^ 2)) * (hypergeometricMeasure N K m).real {kstar} ≤
        (hypergeometricMeasure N K m).real {kstar + t} := by
    intro t ht
    have hind : ∀ r : ℕ, r ≤ T →
        Real.exp (-(((r : ℝ) * ((r : ℝ) + 1)) / v)) *
            (hypergeometricMeasure N K m).real {kstar} ≤
          (hypergeometricMeasure N K m).real {kstar + r} := by
      intro r hr
      induction r with
      | zero => simp
      | succ r ih =>
        have hprev := ih (Nat.le_of_succ_le hr)
        have hstep := hstep_ratio r (Nat.lt_of_succ_le hr)
        have hmul := mul_le_mul_of_nonneg_left hprev
          (Real.exp_pos (-((2 * ((r : ℝ) + 1)) / v))).le
        have hcomb : Real.exp (-((2 * ((r : ℝ) + 1)) / v)) *
            (Real.exp (-(((r : ℝ) * ((r : ℝ) + 1)) / v)) *
              (hypergeometricMeasure N K m).real {kstar}) =
            Real.exp (-((((r + 1 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) + 1)) / v)) *
              (hypergeometricMeasure N K m).real {kstar} := by
          rw [← mul_assoc, ← Real.exp_add]
          congr 2
          push_cast
          field_simp [hv_pos.ne']
          ring
        rw [hcomb] at hmul
        exact hmul.trans (by simpa [Nat.add_assoc] using hstep)
    have h1 := hind t ht
    have hexp_mono : Real.exp (-((a + 2) ^ 2)) ≤
        Real.exp (-(((t : ℝ) * ((t : ℝ) + 1)) / v)) := by
      apply Real.exp_le_exp.mpr
      rw [neg_le_neg_iff, div_le_iff₀ hv_pos, ← hσ2]
      have ht_le : (t : ℝ) ≤ (a + 1) * σ := (Nat.cast_le.mpr ht).trans hT_le
      have ht1 : (t : ℝ) + 1 ≤ (a + 2) * σ := by nlinarith only [ht_le, hσ8]
      have ht0 : 0 ≤ (t : ℝ) := by positivity
      have ht_le2 : (t : ℝ) ≤ (a + 2) * σ := by nlinarith only [ht_le, hσ_pos]
      nlinarith only [ht1, ht_le2, ht0, ha0, hσ_pos]
    exact (mul_le_mul_of_nonneg_right hexp_mono measureReal_nonneg).trans h1
  let _ : IsProbabilityMeasure (hypergeometricMeasure N K m) :=
    isProbabilityMeasure_hypergeometricMeasure hK hm
  have hsub : (Finset.Ico thresh (thresh + w) : Set ℕ) ⊆ {k : ℕ | thresh ≤ k} := by
    intro k hk
    rw [Finset.mem_coe, Finset.mem_Ico] at hk
    exact hk.1
  have hsum_ge : ((w : ℝ) * (Real.exp (-((a + 2) ^ 2)) *
      (hypergeometricMeasure N K m).real {kstar})) ≤
      (hypergeometricMeasure N K m).real {k : ℕ | thresh ≤ k} := by
    calc
      (w : ℝ) * (Real.exp (-((a + 2) ^ 2)) * (hypergeometricMeasure N K m).real {kstar})
          = ∑ _k ∈ Finset.Ico thresh (thresh + w),
              Real.exp (-((a + 2) ^ 2)) * (hypergeometricMeasure N K m).real {kstar} := by
        rw [Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel_left, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.Ico thresh (thresh + w), (hypergeometricMeasure N K m).real {k} := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        rw [Finset.mem_Ico] at hk
        have htk : k = kstar + (k - kstar) := by omega
        rw [htk]
        exact hpoint_lb (k - kstar) (by omega)
      _ = (hypergeometricMeasure N K m).real (Finset.Ico thresh (thresh + w) : Set ℕ) :=
        sum_measureReal_singleton _
      _ ≤ (hypergeometricMeasure N K m).real {k : ℕ | thresh ≤ k} :=
        measureReal_mono hsub
  have hw_ge : (7 / 8 : ℝ) * σ ≤ (w : ℝ) := by
    have h1 : σ - 1 < (w : ℝ) := Nat.sub_one_lt_floor σ
    linarith
  have hcoef : (3 / 20 : ℝ) ≤ (w : ℝ) * (3 / (4 * (4 * σ + 1))) := by
    have hden : 0 < 4 * (4 * σ + 1) := by positivity
    rw [mul_div_assoc', le_div_iff₀ hden]
    nlinarith
  have hmul_peak : (3 / 20 : ℝ) * Real.exp (-((a + 2) ^ 2)) ≤
      (w : ℝ) * (Real.exp (-((a + 2) ^ 2)) * (hypergeometricMeasure N K m).real {kstar}) := by
    have hexp_pos : 0 ≤ Real.exp (-((a + 2) ^ 2)) := (Real.exp_pos _).le
    have h1 : (w : ℝ) * (3 / (4 * (4 * σ + 1))) ≤
        (w : ℝ) * (hypergeometricMeasure N K m).real {kstar} :=
      mul_le_mul_of_nonneg_left hpeak (by positivity)
    have h2 : (3 / 20 : ℝ) * Real.exp (-((a + 2) ^ 2)) ≤
        (w : ℝ) * (hypergeometricMeasure N K m).real {kstar} * Real.exp (-((a + 2) ^ 2)) :=
      mul_le_mul_of_nonneg_right (hcoef.trans h1) hexp_pos
    linarith
  exact hmul_peak.trans hsum_ge

end Papers.arxiv_2607_13011
