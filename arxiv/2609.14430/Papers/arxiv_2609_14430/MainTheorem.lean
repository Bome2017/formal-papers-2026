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

public import Papers.arxiv_2609_14430.ExampleLowerBound

/-!
# Sharp Weighted Weak-Type $(2, 2)$ Constant for the Dyadic Square Function (Theorem 1.2)

This module establishes the main theorem of Adam Osękowski (`arXiv:2609.14430`,
`weak_square_example.tex`, Theorem 1.2, lines 144–147 & 378–382):

> For any $c \ge 1$, there exists a dyadic $A_2^d$ weight $w$ on $[0, 1)$ with $[w]_{A_2^d} \ge c$
> and a function $f \in L^2(w)$ such that
> $$\|S(f)\|_{L^{2,\infty}(w)} > \frac{e^{-2}}{48}
>   \bigl([w]_{A_2^d} \log(1 + [w]_{A_2^d})\bigr)^{1/2} \|f\|_{L^2(w)}.$$

It also includes a concrete $N = 2$ non-vacuity verification confirming that `exampleWeight 2`
and `exampleFunc 2` are non-degenerate inhabitants of the hypotheses with $[w]_{A_2^d} \ge 2$.

## Main declarations

* `Papers.arxiv_2609_14430.eWeakL2Norm`, `Papers.arxiv_2609_14430.weakL2Norm`: the
  extended and real-valued weak-$L^{2,\infty}(w)$ norms on $[0, 1)$.
* `Papers.arxiv_2609_14430.exists_weight_dyadicSquareFunction_weakL2_gt`: **Theorem 1.2**.
* `Papers.arxiv_2609_14430.nonvacuity_example_two`: concrete $N = 2$ intended-domain witness.

## Source correspondence

* `weak_square_example.tex`, Section 1 (line 68) & Theorem 1.2 (`\label{mainthm}`, lines 144–147)
  & Section 2.2 Proof of Theorem 1.2 (lines 378–382):
  `eWeakL2Norm`, `weakL2Norm`, `exists_weight_dyadicSquareFunction_weakL2_gt`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2609_14430

/-! ### Weighted Weak-$L^{2,\infty}(w)$ Norm on $[0, 1)$ -/

/-- Extended weak-$L^{2,\infty}(w)$ norm
$\sup_{t > 0} t \, w(\{x \in [0, 1) \mid |g(x)| \ge t\})^{1/2}$ on `unitIntervalIco`. -/
noncomputable def eWeakL2Norm (w g : ℝ → ℝ) : ℝ≥0∞ :=
  ⨆ (t : ℝ) (_ : 0 < t),
    ENNReal.ofReal t * (eWeightMeasure volume w {x ∈ unitIntervalIco | t ≤ |g x|}) ^ (1 / 2 : ℝ)

/-- Real-valued weak-$L^{2,\infty}(w)$ norm `(eWeakL2Norm w g).toReal`. -/
noncomputable def weakL2Norm (w g : ℝ → ℝ) : ℝ :=
  (eWeakL2Norm w g).toReal

/-- Chebyshev-level lower bound on `eWeakL2Norm w g` for any `0 < t`. -/
theorem ofReal_mul_eWeightMeasure_le_eWeakL2Norm (w g : ℝ → ℝ) {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal t * (eWeightMeasure volume w {x ∈ unitIntervalIco | t ≤ |g x|}) ^ (1 / 2 : ℝ) ≤
      eWeakL2Norm w g :=
  le_iSup₂ (f := fun (s : ℝ) (_ : 0 < s) ↦
    ENNReal.ofReal s * (eWeightMeasure volume w {x ∈ unitIntervalIco | s ≤ |g x|}) ^ (1 / 2 : ℝ))
    t ht

/-- Upper bound `eWeakL2Norm w g ≤ eWeightedLpNorm volume unitIntervalIco w 2 g` (weak $L^2$ is
bounded by strong $L^2$). -/
theorem eWeakL2Norm_le_eWeightedLpNorm (w : ℝ → ℝ) {g : ℝ → ℝ} (hg : Measurable g) :
    eWeakL2Norm w g ≤ eWeightedLpNorm volume unitIntervalIco w 2 g := by
  refine iSup₂_le fun t ht ↦ ?_
  have hsq : (ENNReal.ofReal t *
      (eWeightMeasure volume w {x ∈ unitIntervalIco | t ≤ |g x|}) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) ≤
      eWeightedLpNorm volume unitIntervalIco w 2 g ^ (2 : ℝ) := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
      show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg ht.le (by norm_num),
      eWeightedLpNorm_rpow _ _ _ (by norm_num), eWeightMeasure_apply]
    have hmeas_s : MeasurableSet {x ∈ unitIntervalIco | t ≤ |g x|} :=
      measurableSet_unitIntervalIco.inter (measurableSet_le measurable_const hg.norm)
    calc ENNReal.ofReal (t ^ (2 : ℝ)) * ∫⁻ x in {x ∈ unitIntervalIco | t ≤ |g x|},
            ENNReal.ofReal (w x) ∂volume
        = ∫⁻ x in {x ∈ unitIntervalIco | t ≤ |g x|},
            ENNReal.ofReal (t ^ (2 : ℝ)) * ENNReal.ofReal (w x) ∂volume :=
          (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      _ ≤ ∫⁻ x in {x ∈ unitIntervalIco | t ≤ |g x|},
            ENNReal.ofReal (|g x| ^ (2 : ℝ)) * ENNReal.ofReal (w x) ∂volume := by
          refine setLIntegral_mono' hmeas_s fun x hx ↦ ?_
          gcongr
          exact hx.2
      _ ≤ ∫⁻ x in unitIntervalIco,
            ENNReal.ofReal (|g x| ^ (2 : ℝ)) * ENNReal.ofReal (w x) ∂volume :=
          lintegral_mono_set (sep_subset _ _)
  calc ENNReal.ofReal t *
        (eWeightMeasure volume w {x ∈ unitIntervalIco | t ≤ |g x|}) ^ (1 / 2 : ℝ)
      = ((ENNReal.ofReal t *
          (eWeightMeasure volume w {x ∈ unitIntervalIco | t ≤ |g x|}) ^ (1 / 2 : ℝ)) ^ (2 : ℝ)) ^
          (1 / 2 : ℝ) := by rw [← ENNReal.rpow_mul]; norm_num
    _ ≤ (eWeightedLpNorm volume unitIntervalIco w 2 g ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow hsq (by norm_num)
    _ = eWeightedLpNorm volume unitIntervalIco w 2 g := by rw [← ENNReal.rpow_mul]; norm_num

private lemma eWeakL2Norm_lt_top_of_bddOn {w g : ℝ → ℝ} {B : ℝ}
    (hB : ∀ x ∈ unitIntervalIco, |g x| ≤ B)
    (hw_fin : eWeightMeasure volume w unitIntervalIco < ∞) :
    eWeakL2Norm w g < ∞ := by
  have hle : eWeakL2Norm w g ≤
      ENNReal.ofReal B * (eWeightMeasure volume w unitIntervalIco) ^ (1 / 2 : ℝ) := by
    refine iSup₂_le fun t _ ↦ ?_
    by_cases htB : t ≤ B
    · have hsub : {x ∈ unitIntervalIco | t ≤ |g x|} ⊆ unitIntervalIco := sep_subset _ _
      have hm : eWeightMeasure volume w {x ∈ unitIntervalIco | t ≤ |g x|} ≤
          eWeightMeasure volume w unitIntervalIco := lintegral_mono_set hsub
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal htB)
        (ENNReal.rpow_le_rpow hm (by norm_num))
    · push Not at htB
      have hemp : {x ∈ unitIntervalIco | t ≤ |g x|} = ∅ := by
        ext x
        simp only [Set.mem_sep_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro hx
        linarith [hB x hx]
      rw [hemp, eWeightMeasure_apply, setLIntegral_empty,
        ENNReal.zero_rpow_of_pos (by norm_num), mul_zero]
      exact zero_le
  exact lt_of_le_of_lt hle
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hw_fin.ne))

private lemma bddOn_uncenteredDyadicSquareFunction1D_dyadicStepEval
    {g : ℕ → ℕ → ℝ} (hg : IsDyadicStepMartingale g) (M : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ x ∈ unitIntervalIco,
      |uncenteredDyadicSquareFunction1D (dyadicStepEval g M) x| ≤ B := by
  let B0 : ℝ := 1 +
    (∑ j ∈ Finset.range (2 ^ 0), |g 0 j|) ^ 2 +
    ∑ n ∈ Finset.range M,
      (∑ j ∈ Finset.range (2 ^ (n + 1)), |g (n + 1) j| +
       ∑ j ∈ Finset.range (2 ^ n), |g n j|) ^ 2
  refine ⟨B0, by positivity, fun x hx ↦ ?_⟩
  rw [uncenteredDyadicSquareFunction1D_dyadicStepEval hg M x,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  have hstep_le : ∀ k : ℕ, |dyadicStepEval g k x| ≤ ∑ j ∈ Finset.range (2 ^ k), |g k j| := by
    intro k
    rw [dyadicStepEval_of_mem g k hx]
    exact Finset.single_le_sum (f := fun j ↦ |g k j|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_range.mpr (unitDyadicIdx_lt_two_pow hx))
  have hsq0 : (dyadicStepEval g 0 x) ^ 2 ≤ (∑ j ∈ Finset.range (2 ^ 0), |g 0 j|) ^ 2 := by
    calc (dyadicStepEval g 0 x) ^ 2 = |dyadicStepEval g 0 x| ^ 2 := (sq_abs _).symm
      _ ≤ (∑ j ∈ Finset.range (2 ^ 0), |g 0 j|) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (hstep_le 0) 2
  have hsqn : ∀ n ∈ Finset.range M,
      (dyadicStepEval g (n + 1) x - dyadicStepEval g n x) ^ 2 ≤
      (∑ j ∈ Finset.range (2 ^ (n + 1)), |g (n + 1) j| +
       ∑ j ∈ Finset.range (2 ^ n), |g n j|) ^ 2 := by
    intro n _
    have habs : |dyadicStepEval g (n + 1) x - dyadicStepEval g n x| ≤
        ∑ j ∈ Finset.range (2 ^ (n + 1)), |g (n + 1) j| +
        ∑ j ∈ Finset.range (2 ^ n), |g n j| :=
      (abs_sub _ _).trans (add_le_add (hstep_le (n + 1)) (hstep_le n))
    calc (dyadicStepEval g (n + 1) x - dyadicStepEval g n x) ^ 2
        = |dyadicStepEval g (n + 1) x - dyadicStepEval g n x| ^ 2 := (sq_abs _).symm
      _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hinside : (dyadicStepEval g 0 x) ^ 2 +
      ∑ n ∈ Finset.range M, (dyadicStepEval g (n + 1) x - dyadicStepEval g n x) ^ 2 ≤ B0 ^ 2 := by
    have hsum_nn : 0 ≤ ∑ n ∈ Finset.range M,
        (∑ j ∈ Finset.range (2 ^ (n + 1)), |g (n + 1) j| +
         ∑ j ∈ Finset.range (2 ^ n), |g n j|) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hB1 : 1 ≤ B0 := by
      dsimp only [B0]
      linarith [sq_nonneg (∑ j ∈ Finset.range (2 ^ 0), |g 0 j|)]
    calc (dyadicStepEval g 0 x) ^ 2 +
          ∑ n ∈ Finset.range M, (dyadicStepEval g (n + 1) x - dyadicStepEval g n x) ^ 2
        ≤ (∑ j ∈ Finset.range (2 ^ 0), |g 0 j|) ^ 2 +
          ∑ n ∈ Finset.range M,
            (∑ j ∈ Finset.range (2 ^ (n + 1)), |g (n + 1) j| +
             ∑ j ∈ Finset.range (2 ^ n), |g n j|) ^ 2 :=
          add_le_add hsq0 (Finset.sum_le_sum hsqn)
      _ ≤ B0 := by dsimp only [B0]; linarith
      _ ≤ B0 ^ 2 := by nlinarith
  exact (Real.sqrt_le_sqrt hinside).trans_eq (Real.sqrt_sq (by positivity))

/-! ### Theorem 1.2 -/

/-- **Theorem 1.2** (`weak_square_example.tex`, lines 144–147 & 378–382):
For any $c \ge 1$, there exists a dyadic $A_2^d$ weight $w$ on $[0, 1)$ with $[w]_{A_2^d} \ge c$
and a function $f \in L^2(w)$ such that
$$\|S(f)\|_{L^{2,\infty}(w)} > \frac{e^{-2}}{48\sqrt{3}}
  \bigl([w]_{A_2^d} \log(1 + [w]_{A_2^d})\bigr)^{1/2} \|f\|_{L^2(w)}.$$ -/
theorem exists_weight_dyadicSquareFunction_weakL2_gt (c : ℝ) (hc : 1 ≤ c) :
    ∃ (w : ℝ → ℝ) (f : ℝ → ℝ),
      IsWeightOn volume (dyadicSubintervals1D unitIntervalIco) unitIntervalIco w ∧
      eFamilyApChar volume (dyadicSubintervals1D unitIntervalIco)
        (fun x ↦ ENNReal.ofReal (w x)) 2 < ∞ ∧
      c ≤ (eFamilyApChar volume (dyadicSubintervals1D unitIntervalIco)
        (fun x ↦ ENNReal.ofReal (w x)) 2).toReal ∧
      MemWeightedLp volume unitIntervalIco w 2 f ∧
      (Real.exp (-2) / (48 * Real.sqrt 3)) *
        Real.sqrt ((eFamilyApChar volume (dyadicSubintervals1D unitIntervalIco)
          (fun x ↦ ENNReal.ofReal (w x)) 2).toReal *
          Real.log (1 + (eFamilyApChar volume (dyadicSubintervals1D unitIntervalIco)
            (fun x ↦ ENNReal.ofReal (w x)) 2).toReal)) *
        weightedLpNorm volume unitIntervalIco w 2 f <
        weakL2Norm w (uncenteredDyadicSquareFunction1D f) := by
  have hexp2 : (2 : ℝ) < Real.exp 1 := by
    have := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
    linarith
  have hlog2_lt : Real.log 2 < 1 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp2
  have hlin_tendsto : Tendsto (fun N : ℕ ↦ (N : ℝ) * (1 - Real.log 2)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.mpr hlog2_lt)
  have hlog_ev : ∀ᶠ N : ℕ in atTop, Real.log (1 + 6 * (2 : ℝ) ^ N) < (N : ℝ) := by
    filter_upwards [eventually_ge_atTop 2, hlin_tendsto.eventually_gt_atTop (Real.log 8)] with
      N hN hlin
    have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ N := by
      calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
        _ ≤ (2 : ℝ) ^ N := pow_le_pow_right₀ (by norm_num) hN
    calc Real.log (1 + 6 * (2 : ℝ) ^ N)
        ≤ Real.log (8 * (2 : ℝ) ^ N) := Real.log_le_log (by positivity) (by linarith)
      _ = Real.log 8 + (N : ℝ) * Real.log 2 := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      _ < (N : ℝ) := by linarith
  have hc_ev : ∀ᶠ N : ℕ in atTop, c ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ N :=
    (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).eventually_ge_atTop c
  obtain ⟨N, hN, hlogN, hcN, hmeasN⟩ :=
    ((eventually_ge_atTop 2).and
      (hlog_ev.and (hc_ev.and eventually_exampleWeight_squareFun_ge))).exists
  refine ⟨exampleWeight N, exampleFunc N, isWeightOn_exampleWeight hN, ?_, ?_, ?_, ?_⟩
  · exact (exampleWeight_ap2_bounds hN).2.2
  · exact hcN.trans (exampleWeight_ap2_bounds hN).1
  · exact (exampleFunc_weightedLpNorm_le hN).1
  · set w := exampleWeight N
    set f := exampleFunc N
    set ap2 := (eFamilyApChar volume (dyadicSubintervals1D unitIntervalIco)
      (fun x ↦ ENNReal.ofReal (w x)) 2).toReal
    have hap_lo : (1 / 2 : ℝ) * (2 : ℝ) ^ N ≤ ap2 := (exampleWeight_ap2_bounds hN).1
    have hap_hi : ap2 ≤ 6 * (2 : ℝ) ^ N := (exampleWeight_ap2_bounds hN).2.1
    have hc_ap2 : c ≤ ap2 := hcN.trans hap_lo
    have hap_pos : 0 < ap2 := lt_of_lt_of_le zero_lt_one (hc.trans hc_ap2)
    have hlog_lt : Real.log (1 + ap2) < (N : ℝ) :=
      (Real.log_le_log (by linarith) (by linarith)).trans_lt hlogN
    have hlog_nn : 0 ≤ Real.log (1 + ap2) := Real.log_nonneg (by linarith)
    have hap_log_lt : ap2 * Real.log (1 + ap2) < 6 * (2 : ℝ) ^ N * (N : ℝ) :=
      mul_lt_mul_of_nonneg_of_pos' hap_hi hlog_lt hlog_nn (by positivity)
    have hsqrt_ap_lt :
        Real.sqrt (ap2 * Real.log (1 + ap2)) < Real.sqrt (6 * (2 : ℝ) ^ N * (N : ℝ)) :=
      Real.sqrt_lt_sqrt (mul_nonneg hap_pos.le hlog_nn) hap_log_lt
    have hnorm_le : weightedLpNorm volume unitIntervalIco w 2 f ≤ Real.sqrt (8 * (2 : ℝ) ^ N) :=
      (exampleFunc_weightedLpNorm_le hN).2
    have hnorm_nn : 0 ≤ weightedLpNorm volume unitIntervalIco w 2 f :=
      weightedLpNorm_nonneg _ _ _ _ _
    have hsqrt8_pos : 0 < Real.sqrt (8 * (2 : ℝ) ^ N) := Real.sqrt_pos.mpr (by positivity)
    have hexp_pos : 0 < Real.exp (-2) / (48 * Real.sqrt 3) := by positivity
    have hupper :
        (Real.exp (-2) / (48 * Real.sqrt 3)) * Real.sqrt (ap2 * Real.log (1 + ap2)) *
          weightedLpNorm volume unitIntervalIco w 2 f <
        (Real.exp (-2) / (48 * Real.sqrt 3)) * Real.sqrt (6 * (2 : ℝ) ^ N * (N : ℝ)) *
          Real.sqrt (8 * (2 : ℝ) ^ N) := by
      calc (Real.exp (-2) / (48 * Real.sqrt 3)) * Real.sqrt (ap2 * Real.log (1 + ap2)) *
            weightedLpNorm volume unitIntervalIco w 2 f
          ≤ (Real.exp (-2) / (48 * Real.sqrt 3)) * Real.sqrt (ap2 * Real.log (1 + ap2)) *
              Real.sqrt (8 * (2 : ℝ) ^ N) := by gcongr
        _ < (Real.exp (-2) / (48 * Real.sqrt 3)) * Real.sqrt (6 * (2 : ℝ) ^ N * (N : ℝ)) *
              Real.sqrt (8 * (2 : ℝ) ^ N) := by gcongr
    -- Lower bound `weakL2Norm w (S f)` via Chebyshev at `t = √(N * 2^{N-2})` and Lemma 2.4
    let t : ℝ := Real.sqrt ((N : ℝ) * (2 : ℝ) ^ (N - 2))
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have ht_pos : 0 < t := Real.sqrt_pos.mpr (by positivity)
    have ht_sq : t ^ 2 = (N : ℝ) * (2 : ℝ) ^ (N - 2) := Real.sq_sqrt (by positivity)
    let E := {x ∈ unitIntervalIco |
      (N : ℝ) * (2 : ℝ) ^ (N - 2) ≤ (uncenteredDyadicSquareFunction1D f x) ^ 2}
    have hset_eq : {x ∈ unitIntervalIco | t ≤ |uncenteredDyadicSquareFunction1D f x|} = E := by
      ext x
      simp only [Set.mem_sep_iff, E]
      refine and_congr_right fun _ ↦ ?_
      rw [abs_of_nonneg (uncenteredDyadicSquareFunction1D_nonneg f x),
        ← sq_le_sq₀ ht_pos.le (uncenteredDyadicSquareFunction1D_nonneg f x), ht_sq]
    have hw_int : IntegrableOn w unitIntervalIco volume := integrableOn_dyadicStepEval _ _
    have hw_nn : ∀ᵐ x ∂volume.restrict unitIntervalIco, 0 ≤ w x := by
      rw [ae_restrict_iff' measurableSet_unitIntervalIco]
      exact Filter.Eventually.of_forall fun x hx ↦ (exampleWeight_pos_of_mem hN hx).le
    have hw_unit_fin : eWeightMeasure volume w unitIntervalIco < ∞ := by
      rw [eWeightMeasure_apply, ← ofReal_integral_eq_lintegral_ofReal hw_int hw_nn]
      exact ENNReal.ofReal_lt_top
    obtain ⟨B, _, hB⟩ := bddOn_uncenteredDyadicSquareFunction1D_dyadicStepEval
      ((isDyadicStepMartingale_prod_iff.mp
        (isDyadicStepMartingale_prod_iff.mp (isDyadicStepMartingale_multiStep hN)).2).2)
      (exampleHorizon N)
    have hweak_fin : eWeakL2Norm w (uncenteredDyadicSquareFunction1D f) < ∞ :=
      eWeakL2Norm_lt_top_of_bddOn hB hw_unit_fin
    have hE_ew : eWeightMeasure volume w E = ENNReal.ofReal (weightMeasure volume w E) := by
      rw [eWeightMeasure_apply, weightMeasure_apply]
      refine (ofReal_integral_eq_lintegral_ofReal (hw_int.mono_set (sep_subset _ _)) ?_).symm
      exact ae_restrict_of_ae_restrict_of_subset (sep_subset _ _) hw_nn
    have hcheb : ENNReal.ofReal t * (ENNReal.ofReal (weightMeasure volume w E)) ^ (1 / 2 : ℝ) ≤
        eWeakL2Norm w (uncenteredDyadicSquareFunction1D f) := by
      rw [← hE_ew, ← hset_eq]
      exact ofReal_mul_eWeightMeasure_le_eWeakL2Norm w (uncenteredDyadicSquareFunction1D f) ht_pos
    have hcheb_real :
        t * Real.sqrt (weightMeasure volume w E) ≤
          weakL2Norm w (uncenteredDyadicSquareFunction1D f) := by
      have h1 := ENNReal.toReal_mono hweak_fin.ne hcheb
      have hE_meas : MeasurableSet E :=
        measurableSet_unitIntervalIco.inter
          (measurableSet_le measurable_const
            ((measurable_uncenteredDyadicSquareFunction1D f).pow_const 2))
      have hE_nn : 0 ≤ weightMeasure volume w E :=
        setIntegral_nonneg hE_meas fun x hx ↦ (exampleWeight_pos_of_mem hN hx.1).le
      have hrpow :
          (ENNReal.ofReal (weightMeasure volume w E) ^ (1 / 2 : ℝ)).toReal =
            Real.sqrt (weightMeasure volume w E) := by
        rw [← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hE_nn, ← Real.sqrt_eq_rpow]
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal ht_pos.le, hrpow] at h1
      exact h1
    have hprod_eq :
        ((N : ℝ) * (2 : ℝ) ^ (N - 2)) * ((1 / 36 : ℝ) * Real.exp (-4) * (2 : ℝ) ^ N) =
        ((Real.exp (-2) / (48 * Real.sqrt 3)) * Real.sqrt (6 * (2 : ℝ) ^ N * (N : ℝ)) *
          Real.sqrt (8 * (2 : ℝ) ^ N)) ^ 2 := by
      have h2N : (2 : ℝ) ^ N = 4 * (2 : ℝ) ^ (N - 2) := by
        have heq : N = (N - 2) + 2 := by omega
        nth_rw 1 [heq]
        rw [pow_add]
        ring
      have hexp4 : Real.exp (-4) = (Real.exp (-2)) ^ 2 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [mul_pow, mul_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num),
        Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), h2N, hexp4]
      ring
    have hlower :
        (Real.exp (-2) / (48 * Real.sqrt 3)) * Real.sqrt (6 * (2 : ℝ) ^ N * (N : ℝ)) *
          Real.sqrt (8 * (2 : ℝ) ^ N) ≤
        weakL2Norm w (uncenteredDyadicSquareFunction1D f) := by
      calc (Real.exp (-2) / (48 * Real.sqrt 3)) * Real.sqrt (6 * (2 : ℝ) ^ N * (N : ℝ)) *
            Real.sqrt (8 * (2 : ℝ) ^ N)
          = Real.sqrt (((Real.exp (-2) / (48 * Real.sqrt 3)) *
              Real.sqrt (6 * (2 : ℝ) ^ N * (N : ℝ)) *
              Real.sqrt (8 * (2 : ℝ) ^ N)) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ = Real.sqrt (((N : ℝ) * (2 : ℝ) ^ (N - 2)) *
              ((1 / 36 : ℝ) * Real.exp (-4) * (2 : ℝ) ^ N)) := by rw [hprod_eq]
        _ = t * Real.sqrt ((1 / 36 : ℝ) * Real.exp (-4) * (2 : ℝ) ^ N) := by
            rw [Real.sqrt_mul (by positivity)]
        _ ≤ t * Real.sqrt (weightMeasure volume w E) := by
            gcongr
        _ ≤ weakL2Norm w (uncenteredDyadicSquareFunction1D f) := hcheb_real
    exact hupper.trans_le hlower

/-- Concrete $N = 2$ non-vacuity witness confirming that `exampleWeight 2` and `exampleFunc 2`
inhabit all hypotheses of Theorem 1.2 with $[w]_{A_2^d} \ge 2$. -/
theorem nonvacuity_example_two :
    IsWeightOn volume (dyadicSubintervals1D unitIntervalIco) unitIntervalIco (exampleWeight 2) ∧
    eFamilyApChar volume (dyadicSubintervals1D unitIntervalIco)
      (fun x ↦ ENNReal.ofReal (exampleWeight 2 x)) 2 < ∞ ∧
    2 ≤ (eFamilyApChar volume (dyadicSubintervals1D unitIntervalIco)
      (fun x ↦ ENNReal.ofReal (exampleWeight 2 x)) 2).toReal ∧
    MemWeightedLp volume unitIntervalIco (exampleWeight 2) 2 (exampleFunc 2) := by
  refine ⟨isWeightOn_exampleWeight (by decide), (exampleWeight_ap2_bounds (by decide)).2.2, ?_,
    (exampleFunc_weightedLpNorm_le (by decide)).1⟩
  have htwo : (2 : ℝ) ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (2 : ℕ) := by norm_num
  exact htwo.trans (exampleWeight_ap2_bounds (by decide : 2 ≤ 2)).1

end Papers.arxiv_2609_14430
