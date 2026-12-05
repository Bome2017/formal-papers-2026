module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sichen Wang, Zhipeng Lu, "On Completion
   Times under Memoryless Catastrophe", arXiv:2609.16566, https://arxiv.org/abs/2609.16566.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_16566.CouponCollector
public import TauCeti.Probability.Distributions.Gumbel.Basic
import PaperLib.Probability.CentralLimitTheorem.MgfConvergence
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.Harmonic.Bounds
import TauCeti.Probability.Distributions.Gumbel.Transforms

/-!
# Coupon Collector with Reset: Gumbel Limit and Sharp Two-Sided Kolmogorov Bound

This module completes the formalization of §6.4 (`\label{sec:ccp-sharp}`, `Theorem 6.4`
`\label{thm:ccp-sharp}`) of `arXiv:2609.16566` under standard Lean axioms, publicly re-exporting
`CouponCollector`:
1. **Classical (`m = 0`) Gumbel limit and discontinuous phase transition**: proves that the
   standardized classical coupon collector law `(T₀ - n * log n) / n` (`standardizedCcpBaseLaw n`)
   converges weakly in `ProbabilityMeasure ℝ` to `gumbelMeasure 0 1` via Euler's product limit for
   `Real.Gamma` and Curtiss's MGF continuity theorem, and packages the discontinuous `m = 0` to
   `m ≥ 1` Gumbel-to-Exponential transition (`ccp_gumbel_to_exponential_phase_transition`).
2. **Sharp two-sided CCP Kolmogorov bound (`Theorem 6.4`)**: combines the variable-`q` Bridge
Theorem upper bound with the
   product-PGF Laplace-transform lower bound at `θ_n = √(log n)` to prove
   `d_K(W_n, Exp(1)) ∈ [(1 - ε) |α_n|, (2 + ε) |α_n|]` eventually as `n → ∞` for each fixed
   `m ≥ 1`.

## Main declarations

* `Papers.arxiv_2609_16566.standardizedCcpBaseLaw`,
  `isProbabilityMeasure_standardizedCcpBaseLaw`,
  `tendsto_ccpBaseLaw_gumbelMeasure`, `ccp_gumbel_to_exponential_phase_transition` — classical
  Gumbel limit and discontinuous phase transition (§6.4.3).
* `Papers.arxiv_2609_16566.eventually_two_sided_kolmogorovSmirnovDist_ccpCompletionLaw` —
  sharp two-sided Kolmogorov bound (`Theorem 6.4`).

## Source correspondence

* `arXiv:2609.16566`, §6.4 (`\label{sec:ccp-sharp}`, `Theorem 6.4` `\label{thm:ccp-sharp}`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_16566

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### §6.4.3 Classical Gumbel Limit (`m = 0`) and Phase Transition -/

/-- Standardized classical (`m = 0`) coupon collector base law `(T₀ - n * log n) / n`. -/
def standardizedCcpBaseLaw (n : ℕ) : Measure ℝ :=
  (ccpBaseLaw n).map (fun k : ℕ ↦ ((k : ℝ) - (n : ℝ) * Real.log (n : ℝ)) / (n : ℝ))

/-- Unapplied defining equation for `standardizedCcpBaseLaw`. -/
theorem standardizedCcpBaseLaw_def : standardizedCcpBaseLaw = fun n : ℕ ↦
    (ccpBaseLaw n).map (fun k : ℕ ↦ ((k : ℝ) - (n : ℝ) * Real.log (n : ℝ)) / (n : ℝ)) := by
  rfl

/-- Evaluation equation for `standardizedCcpBaseLaw`. -/
@[simp] theorem standardizedCcpBaseLaw_apply (n : ℕ) : standardizedCcpBaseLaw n =
    (ccpBaseLaw n).map (fun k : ℕ ↦ ((k : ℝ) - (n : ℝ) * Real.log (n : ℝ)) / (n : ℝ)) := by
  rfl

/-- `standardizedCcpBaseLaw n` is a probability measure on `ℝ` for every `n`. -/
theorem isProbabilityMeasure_standardizedCcpBaseLaw (n : ℕ) :
    IsProbabilityMeasure (standardizedCcpBaseLaw n) := by
  let _ := isProbabilityMeasure_ccpBaseLaw n
  rw [standardizedCcpBaseLaw_apply]
  exact (Measure.isProbabilityMeasure_map_iff (.of_discrete)).mpr inferInstance

private lemma ccpBaseLaw_exp_div_abs_lt_one {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : t < 1) :
    ∀ k ∈ Finset.range n, |(k : ℝ) * Real.exp (t / (n : ℝ)) / (n : ℝ)| < 1 := by
  intro k hk
  have hk_lt : k < n := Finset.mem_range.mp hk
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hk_le : (k : ℝ) ≤ (n : ℝ) - 1 := by exact_mod_cast (by omega : k ≤ n - 1)
  have hexp_pos : 0 < Real.exp (t / (n : ℝ)) := Real.exp_pos _
  have h1m : (n : ℝ) - 1 < (n : ℝ) - t := by linarith
  have hdiv : ((n : ℝ) - 1) / (n : ℝ) < 1 - t / (n : ℝ) := by
    rw [show 1 - t / (n : ℝ) = ((n : ℝ) - t) / (n : ℝ) by field_simp]
    exact div_lt_div_of_pos_right h1m hn_pos
  have hadd : 1 - t / (n : ℝ) ≤ Real.exp (-t / (n : ℝ)) := by
    rw [neg_div]; linarith [Real.add_one_le_exp (-(t / (n : ℝ)))]
  have hinv : Real.exp (-t / (n : ℝ)) = (Real.exp (t / (n : ℝ)))⁻¹ := by
    rw [neg_div, Real.exp_neg]
  have hmul : (1 - t / (n : ℝ)) * Real.exp (t / (n : ℝ)) ≤ 1 := by
    calc (1 - t / (n : ℝ)) * Real.exp (t / (n : ℝ))
        ≤ (Real.exp (t / (n : ℝ)))⁻¹ * Real.exp (t / (n : ℝ)) :=
          mul_le_mul_of_nonneg_right (hadd.trans_eq hinv) hexp_pos.le
      _ = 1 := inv_mul_cancel₀ hexp_pos.ne'
  rw [abs_of_nonneg (by positivity)]
  calc (k : ℝ) * Real.exp (t / (n : ℝ)) / (n : ℝ)
      = ((k : ℝ) / (n : ℝ)) * Real.exp (t / (n : ℝ)) := by ring
    _ ≤ (((n : ℝ) - 1) / (n : ℝ)) * Real.exp (t / (n : ℝ)) := by gcongr
    _ < (1 - t / (n : ℝ)) * Real.exp (t / (n : ℝ)) := mul_lt_mul_of_pos_right hdiv hexp_pos
    _ ≤ 1 := hmul

private lemma exp_sub_one_sub_le_two_sq {x : ℝ} (hx : x ≤ 1 / 2) :
    0 ≤ Real.exp x - (1 + x) ∧ Real.exp x - (1 + x) ≤ 2 * x ^ 2 := by
  refine ⟨by linarith [Real.add_one_le_exp x], ?_⟩
  have h1x_ge : 1 / 2 ≤ 1 - x := by linarith
  have h1x_pos : 0 < 1 - x := by linarith
  have hexp_inv : 1 - x ≤ (Real.exp x)⁻¹ := by
    rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-x)]
  have hexp_le : Real.exp x ≤ (1 - x)⁻¹ :=
    (le_inv_comm₀ (Real.exp_pos x) h1x_pos).mpr hexp_inv
  have hid : (1 - x)⁻¹ - (1 + x) = x ^ 2 / (1 - x) := by
    field_simp [h1x_pos.ne']; ring
  have hle : x ^ 2 / (1 - x) ≤ 2 * x ^ 2 := by
    rw [div_le_iff₀ h1x_pos]
    nlinarith [sq_nonneg x]
  linarith

private lemma one_sub_sum_le_prod_one_sub {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1) :
    1 - ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 - f i) ∧ ∏ i ∈ s, (1 - f i) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    have ha := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1 := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    obtain ⟨ih_lb, ih_ub⟩ := ih hfs
    have hprod_nn : 0 ≤ ∏ i ∈ s, (1 - f i) :=
      Finset.prod_nonneg fun i hi ↦ sub_nonneg.mpr (hfs i hi).2
    have h1a_nn : 0 ≤ 1 - f a := sub_nonneg.mpr ha.2
    have hsum_nn : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg fun i hi ↦ (hfs i hi).1
    rw [Finset.sum_insert has, Finset.prod_insert has]
    refine ⟨?_, (mul_le_mul (by linarith [ha.1]) ih_ub hprod_nn zero_le_one).trans_eq (mul_one _)⟩
    have hmul : (1 - f a) * (1 - ∑ i ∈ s, f i) ≤ (1 - f a) * ∏ i ∈ s, (1 - f i) :=
      mul_le_mul_of_nonneg_left ih_lb h1a_nn
    have hcross : 0 ≤ f a * ∑ i ∈ s, f i := mul_nonneg ha.1 hsum_nn
    linarith

private lemma prod_range_add_one_cast_eq_factorial (n : ℕ) :
    ∏ j ∈ Finset.range n, ((j + 1 : ℕ) : ℝ) = (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.prod_range_succ, ih, Nat.factorial_succ]; push_cast; ring

private lemma sum_range_add_one_inv_eq_harmonic (n : ℕ) :
    ∑ j ∈ Finset.range n, ((j + 1 : ℕ) : ℝ)⁻¹ = (harmonic n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, harmonic_succ]; push_cast; rfl

private lemma standardizedCcpBaseLaw_integrable_and_mgf {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : t < 1) :
    Integrable (fun x : ℝ ↦ Real.exp (t * x)) (standardizedCcpBaseLaw n) ∧
      mgf id (standardizedCcpBaseLaw n) t =
        (n : ℝ) ^ (-t) * pgf id (ccpBaseLaw n) (Real.exp (t / (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hexp_eq : ∀ k : ℕ,
      Real.exp (t * (((k : ℝ) - (n : ℝ) * Real.log (n : ℝ)) / (n : ℝ))) =
        (n : ℝ) ^ (-t) * (Real.exp (t / (n : ℝ))) ^ k := fun k ↦ by
    have hn_rpow : (n : ℝ) ^ (-t) = Real.exp (-t * Real.log (n : ℝ)) := by
      rw [Real.rpow_def_of_pos hn_pos, mul_comm]
    rw [hn_rpow, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1; field_simp; ring
  have hint_pow : Integrable (fun k : ℕ ↦ (Real.exp (t / (n : ℝ))) ^ k) (ccpBaseLaw n) :=
    integrable_pow_ccpBaseLaw (ccpBaseLaw_exp_div_abs_lt_one hn ht)
  have hint_k : Integrable
      (fun k : ℕ ↦ Real.exp (t * (((k : ℝ) - (n : ℝ) * Real.log (n : ℝ)) / (n : ℝ))))
      (ccpBaseLaw n) :=
    (hint_pow.const_mul ((n : ℝ) ^ (-t))).congr (Eventually.of_forall fun k ↦ (hexp_eq k).symm)
  refine ⟨(integrable_map_measure (by fun_prop) .of_discrete).mpr hint_k, ?_⟩
  rw [mgf, standardizedCcpBaseLaw_apply, integral_map .of_discrete (by fun_prop)]
  simp_rw [id_eq, hexp_eq]
  rw [integral_const_mul, pgf_def]; rfl

/-- Classical (`m = 0`) coupon collector Gumbel limit:
`standardizedCcpBaseLaw n = Law((T₀ - n * log n) / n)` converges weakly in `ProbabilityMeasure ℝ`
to `gumbelMeasure 0 1` as `n → ∞`. -/
theorem tendsto_ccpBaseLaw_gumbelMeasure :
    Tendsto (β := ProbabilityMeasure ℝ)
      (fun n : ℕ ↦ ⟨standardizedCcpBaseLaw n, isProbabilityMeasure_standardizedCcpBaseLaw n⟩)
      atTop (𝓝 ⟨gumbelMeasure 0 1, isProbabilityMeasure_gumbelMeasure one_pos 0⟩) := by
  refine ProbabilityTheory.tendsto_probabilityMeasure_of_tendsto_mgf (δ := 1 / 2) (by norm_num)
    (fun t ht ↦ (integrable_exp_mul_id_gumbelMeasure_iff one_pos).mpr (by linarith [ht.2]))
    (fun t ht ↦ eventually_ge_atTop 1 |>.mono fun n hn ↦
      (standardizedCcpBaseLaw_integrable_and_mgf hn (by linarith [ht.2])).1)
    fun t ht ↦ ?_
  simp only [ProbabilityMeasure.coe_mk]
  have ht1 : t < 1 := by linarith only [ht.2]
  have ht1' : t < 1 / 1 := by simpa using ht1
  rw [mgf_id_gumbelMeasure one_pos ht1', zero_mul, Real.exp_zero, one_mul, one_mul]
  let s_n : ℕ → ℝ := fun n ↦ (n : ℝ) * (1 - Real.exp (-t / (n : ℝ)))
  let u : ℕ → ℕ → ℝ := fun n j ↦ (t - s_n n) / (((j + 1 : ℕ) : ℝ) - s_n n)
  let R : ℕ → ℝ := fun n ↦ ∏ j ∈ Finset.range n, (1 - u n j)
  let Q : ℕ → ℝ := fun n ↦ ((n + 1 - t : ℝ) / (n : ℝ)) * Real.GammaSeq (1 - t) n
  have hQ_tend : Tendsto Q atTop (𝓝 (Real.Gamma (1 - t))) := by
    have hrat : Tendsto (fun n : ℕ ↦ (1 : ℝ) + (1 - t) / (n : ℝ)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add
        ((tendsto_const_nhds (x := 1 - t)).div_atTop tendsto_natCast_atTop_atTop)
    have hlin : Tendsto (fun n : ℕ ↦ (n + 1 - t : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
      refine hrat.congr' (eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_)
      have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
      dsimp only; field_simp; ring
    simpa [Q] using hlin.mul (Real.GammaSeq_tendsto_Gamma (1 - t))
  have hs_bound : ∀ {n : ℕ}, 1 ≤ n → 0 ≤ t - s_n n ∧ t - s_n n ≤ 1 / (2 * (n : ℝ)) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hx_le : -t / (n : ℝ) ≤ 1 / 2 := by
      have hnt : -t ≤ 1 / 2 := by linarith [ht.1]
      exact (div_le_div_of_nonneg_right hnt hn_pos.le).trans
        (div_le_self (by norm_num) hn_ge1)
    have hb := exp_sub_one_sub_le_two_sq hx_le
    have hdiff_eq : t - s_n n = (n : ℝ) * (Real.exp (-t / (n : ℝ)) - (1 + (-t / (n : ℝ)))) := by
      dsimp [s_n]; field_simp [hn_pos.ne']; ring
    have htsq : t ^ 2 ≤ 1 / 4 := by
      have : |t| < 1 / 2 := abs_lt.mpr ht
      nlinarith [abs_nonneg t, sq_abs t]
    rw [hdiff_eq]
    refine ⟨mul_nonneg hn_pos.le hb.1, ?_⟩
    calc (n : ℝ) * (Real.exp (-t / (n : ℝ)) - (1 + -t / (n : ℝ)))
        ≤ (n : ℝ) * (2 * (-t / (n : ℝ)) ^ 2) := mul_le_mul_of_nonneg_left hb.2 hn_pos.le
      _ = 2 * t ^ 2 / (n : ℝ) := by field_simp [hn_pos.ne']
      _ ≤ 2 * (1 / 4) / (n : ℝ) := by gcongr
      _ = 1 / (2 * (n : ℝ)) := by ring
  have hR_bounds : ∀ {n : ℕ}, 1 ≤ n →
      1 - (1 + Real.log (n : ℝ)) / (n : ℝ) ≤ R n ∧ R n ≤ 1 := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    obtain ⟨hdiff_nn, hdiff_le⟩ := hs_bound hn
    have hu_bnd : ∀ j ∈ Finset.range n, 0 ≤ u n j ∧ u n j ≤ 1 := fun j _ ↦ by
      have hj1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ j + 1)
      have hden_ge : ((j + 1 : ℕ) : ℝ) / 2 ≤ ((j + 1 : ℕ) : ℝ) - s_n n := by
        have hsn_le : s_n n ≤ 1 / 2 := by linarith [ht.2]
        linarith
      have hden_pos : 0 < ((j + 1 : ℕ) : ℝ) - s_n n := by linarith
      refine ⟨div_nonneg hdiff_nn hden_pos.le, (div_le_one hden_pos).mpr ?_⟩
      calc t - s_n n ≤ 1 / (2 * (n : ℝ)) := hdiff_le
        _ ≤ 1 / 2 := by
            have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            exact div_le_div_of_nonneg_left zero_le_one zero_lt_two (by linarith)
        _ ≤ ((j + 1 : ℕ) : ℝ) / 2 := by linarith
        _ ≤ ((j + 1 : ℕ) : ℝ) - s_n n := hden_ge
    obtain ⟨hprod_lb, hprod_ub⟩ := one_sub_sum_le_prod_one_sub (Finset.range n) hu_bnd
    have hsum_le : ∑ j ∈ Finset.range n, u n j ≤ (1 + Real.log (n : ℝ)) / (n : ℝ) := by
      have hterm : ∀ j ∈ Finset.range n, u n j ≤ (n : ℝ)⁻¹ * ((j + 1 : ℕ) : ℝ)⁻¹ := fun j _ ↦ by
        have hj1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ j + 1)
        have hden_ge : ((j + 1 : ℕ) : ℝ) / 2 ≤ ((j + 1 : ℕ) : ℝ) - s_n n := by
          have hsn_le : s_n n ≤ 1 / 2 := by linarith [ht.2]
          linarith
        calc u n j = (t - s_n n) / (((j + 1 : ℕ) : ℝ) - s_n n) := rfl
          _ ≤ (1 / (2 * (n : ℝ))) / (((j + 1 : ℕ) : ℝ) / 2) :=
              div_le_div₀ (by positivity) hdiff_le (by positivity) hden_ge
          _ = (n : ℝ)⁻¹ * ((j + 1 : ℕ) : ℝ)⁻¹ := by
              have hj_ne : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
              field_simp [hn_pos.ne', hj_ne]
      calc ∑ j ∈ Finset.range n, u n j
          ≤ ∑ j ∈ Finset.range n, (n : ℝ)⁻¹ * ((j + 1 : ℕ) : ℝ)⁻¹ := Finset.sum_le_sum hterm
        _ = (n : ℝ)⁻¹ * (harmonic n : ℝ) := by
            rw [← Finset.mul_sum, sum_range_add_one_inv_eq_harmonic]
        _ ≤ (n : ℝ)⁻¹ * (1 + Real.log (n : ℝ)) := by
            have := harmonic_le_one_add_log n
            gcongr
        _ = (1 + Real.log (n : ℝ)) / (n : ℝ) := by ring
    exact ⟨by linarith, hprod_ub⟩
  have hR_tend : Tendsto R atTop (𝓝 1) := by
    have hlog_div : Tendsto (fun n : ℕ ↦ (1 + Real.log (n : ℝ)) / (n : ℝ)) atTop (𝓝 0) := by
      have hlo := (isLittleO_log_rpow_atTop (r := (1 : ℝ)) zero_lt_one).tendsto_div_nhds_zero
      have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
        (hlo.comp tendsto_natCast_atTop_atTop).congr fun n ↦ by simp
      have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      simpa [add_div, one_div] using hinv.add hlog
    have hlb_tend : Tendsto (fun n : ℕ ↦ 1 - (1 + Real.log (n : ℝ)) / (n : ℝ)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hlog_div
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlb_tend tendsto_const_nhds
      (eventually_ge_atTop 1 |>.mono fun n hn ↦ (hR_bounds hn).1)
      (eventually_ge_atTop 1 |>.mono fun n hn ↦ (hR_bounds hn).2)
  have hmgf_eq : ∀ {n : ℕ}, 1 ≤ n → mgf id (standardizedCcpBaseLaw n) t = R n * Q n := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [(standardizedCcpBaseLaw_integrable_and_mgf hn ht1).2,
      pgf_ccpBaseLaw (ccpBaseLaw_exp_div_abs_lt_one hn ht1)]
    let z := Real.exp (t / (n : ℝ))
    have hz_pos : 0 < z := Real.exp_pos _
    have hinv_z : z⁻¹ = 1 - s_n n / (n : ℝ) := by
      dsimp [z, s_n]; rw [← Real.exp_neg, neg_div]; field_simp [hn_pos.ne']; ring
    have hprod_refl : ∏ k ∈ Finset.range n, (((n - k : ℕ) : ℝ) * z / (n : ℝ)) /
        (1 - (k : ℝ) * z / (n : ℝ)) =
        ∏ j ∈ Finset.range n, ((j + 1 : ℕ) : ℝ) / (((j + 1 : ℕ) : ℝ) - s_n n) := by
      rw [← Finset.prod_range_reflect (fun k ↦ (((n - k : ℕ) : ℝ) * z / (n : ℝ)) /
        (1 - (k : ℝ) * z / (n : ℝ))) n]
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hj_lt : j < n := Finset.mem_range.mp hj
      have hnk1 : n - (n - 1 - j) = j + 1 := by omega
      have hnk2 : ((n - 1 - j : ℕ) : ℝ) = (n : ℝ) - ((j + 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : j ≤ n - 1), Nat.cast_sub (by omega : 1 ≤ n)]
        push_cast; ring
      have hj_den : ((j + 1 : ℕ) : ℝ) - s_n n ≠ 0 := by
        have hsn_le : s_n n ≤ t := by linarith [(hs_bound hn).1]
        have hj1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ j + 1)
        linarith
      have hz_eq : 1 - ((n : ℝ) - ((j + 1 : ℕ) : ℝ)) * z / (n : ℝ) =
          z * (((j + 1 : ℕ) : ℝ) - s_n n) / (n : ℝ) := by
        have : z * z⁻¹ = 1 := mul_inv_cancel₀ hz_pos.ne'
        calc 1 - ((n : ℝ) - ((j + 1 : ℕ) : ℝ)) * z / (n : ℝ)
            = z * z⁻¹ - ((n : ℝ) - ((j + 1 : ℕ) : ℝ)) * z / (n : ℝ) := by rw [this]
          _ = z * (1 - s_n n / (n : ℝ)) - ((n : ℝ) - ((j + 1 : ℕ) : ℝ)) * z / (n : ℝ) := by
              rw [hinv_z]
          _ = z * (((j + 1 : ℕ) : ℝ) - s_n n) / (n : ℝ) := by field_simp [hn_pos.ne']; ring
      rw [hnk1, hnk2, hz_eq]; field_simp [hn_pos.ne', hz_pos.ne', hj_den]
    have hR_prod : R n * ∏ j ∈ Finset.range n, ((j + 1 : ℕ) : ℝ) / (((j + 1 : ℕ) : ℝ) - t) =
        ∏ j ∈ Finset.range n, ((j + 1 : ℕ) : ℝ) / (((j + 1 : ℕ) : ℝ) - s_n n) := by
      dsimp [R]; rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hj_t : ((j + 1 : ℕ) : ℝ) - t ≠ 0 := by
        have hj1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ j + 1)
        linarith
      have hj_s : ((j + 1 : ℕ) : ℝ) - s_n n ≠ 0 := by
        have hsn_le : s_n n ≤ t := by linarith [(hs_bound hn).1]
        have hj1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ j + 1)
        linarith
      dsimp [u]; field_simp [hj_t, hj_s]; ring
    have hgamma_eq : (n : ℝ) ^ (-t) *
        ∏ j ∈ Finset.range n, ((j + 1 : ℕ) : ℝ) / (((j + 1 : ℕ) : ℝ) - t) = Q n := by
      dsimp [Q]; rw [Real.GammaSeq, Finset.prod_div_distrib, prod_range_add_one_cast_eq_factorial,
        Finset.prod_range_succ (f := fun j : ℕ ↦ (1 - t) + (j : ℝ)) n]
      have hden_eq : ∏ j ∈ Finset.range n, (((j + 1 : ℕ) : ℝ) - t) =
          ∏ j ∈ Finset.range n, ((1 - t) + (j : ℝ)) :=
        Finset.prod_congr rfl fun j _ ↦ by push_cast; ring
      have hprod_ne : ∏ j ∈ Finset.range n, ((1 - t) + (j : ℝ)) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_
        have : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j; linarith
      have hlast_ne : (1 - t) + (n : ℝ) ≠ 0 := by linarith
      have hrpow : (n : ℝ) ^ (1 - t) = (n : ℝ) * (n : ℝ) ^ (-t) := by
        rw [show (1 - t : ℝ) = 1 + (-t) by ring, Real.rpow_add hn_pos, Real.rpow_one]
      rw [hden_eq, hrpow]; field_simp [hn_pos.ne', hprod_ne, hlast_ne]; ring
    rw [hprod_refl, ← hgamma_eq, mul_left_comm (R n), hR_prod]
  refine ((hR_tend.mul hQ_tend).congr' (eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_))
    |>.trans (by simp)
  exact (hmgf_eq hn).symm

/-- Discontinuous Gumbel-to-Exponential phase transition in the CCP:
at `m = 0`, `(T₀ - n * log n) / n` converges weakly to `gumbelMeasure 0 1` and
`Var(T₀)/E[T₀]^2 → 0`; for every fixed `m ≥ 1`, `T_n / E[T_n]` converges in Kolmogorov distance
and weakly to `expMeasure 1`, `Var(T_n)/E[T_n]^2 → 1`, and `E[T_n] ~ n^(m + 1) / (m * m!)`. -/
theorem ccp_gumbel_to_exponential_phase_transition :
    (Tendsto (β := ProbabilityMeasure ℝ)
        (fun n : ℕ ↦ ⟨standardizedCcpBaseLaw n, isProbabilityMeasure_standardizedCcpBaseLaw n⟩)
        atTop (𝓝 ⟨gumbelMeasure 0 1, isProbabilityMeasure_gumbelMeasure one_pos 0⟩) ∧
      Tendsto (fun n : ℕ ↦ variance (fun t : ℕ ↦ (t : ℝ)) (ccpBaseLaw n) /
          (∫ t : ℕ, (t : ℝ) ∂(ccpBaseLaw n)) ^ 2) atTop (𝓝 0)) ∧
    (∀ {m : ℕ} (hm : 1 ≤ m),
      Tendsto (fun n : ℕ ↦ kolmogorovSmirnovDist
        (normalizedCompletionLaw (ccpBaseLaw n) (ccpResetRate n m)) (expMeasure 1))
        atTop (𝓝 0) ∧
      Tendsto (β := ProbabilityMeasure ℝ)
        (fun n : ℕ ↦ ⟨normalizedCompletionLaw (ccpBaseLaw (n + 1)) (ccpResetRate (n + 1) m),
          let _ := isProbabilityMeasure_ccpBaseLaw (n + 1)
          isProbabilityMeasure_normalizedCompletionLaw
            (ccpBaseLaw_singleton_zero (by omega)) (ccpResetRate_mem_Ioo (by omega) hm)⟩)
        atTop (𝓝 ⟨expMeasure 1, isProbabilityMeasure_expMeasure one_pos⟩) ∧
      Tendsto (fun n : ℕ ↦ variance (fun t : ℕ ↦ (t : ℝ)) (ccpCompletionLaw n m) /
          (∫ t : ℕ, (t : ℝ) ∂(ccpCompletionLaw n m)) ^ 2) atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ ↦ (∫ t : ℕ, (t : ℝ) ∂(ccpCompletionLaw n m)) /
          ((n : ℝ) ^ (m + 1) / ((m : ℝ) * (m.factorial : ℝ)))) atTop (𝓝 1)) :=
  ⟨⟨tendsto_ccpBaseLaw_gumbelMeasure, tendsto_coeffVar_ccpBaseLaw_zero⟩, fun hm ↦
    ⟨tendsto_kolmogorovSmirnovDist_ccpCompletionLaw_zero hm,
      tendsto_normalizedCompletionLaw_ccpBaseLaw_expMeasure hm,
      tendsto_coeffVar_ccpCompletionLaw_one hm,
      tendsto_integral_ccpCompletionLaw_div hm⟩⟩

/-! ### §6.4 Theorem 6.4: Sharp Two-Sided CCP Kolmogorov Bound -/

private lemma log_one_add_sub_bounds {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ y - Real.log (1 + y) ∧ y - Real.log (1 + y) ≤ y ^ 2 / 2 := by
  refine ⟨by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + y)], ?_⟩
  let f : ℝ → ℝ := fun t ↦ Real.log (1 + t) - (t - t ^ 2 / 2)
  have hf_diff : ∀ t ≥ (0 : ℝ), HasDerivAt f (t ^ 2 / (1 + t)) t := fun t ht ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ Real.log (1 + u)) (1 / (1 + t)) t := by
      have hadd : HasDerivAt (fun u : ℝ ↦ 1 + u) 1 t := by
        simpa using (hasDerivAt_id' t).const_add 1
      simpa [one_div] using hadd.log (by linarith)
    have h2 : HasDerivAt (fun u : ℝ ↦ u - u ^ 2 / 2) (1 - (2 : ℝ) * t ^ (2 - 1) / 2) t :=
      (hasDerivAt_id' t).sub ((hasDerivAt_pow 2 t).div_const 2)
    refine (h1.sub h2).congr_deriv ?_
    have h1t : 1 + t ≠ 0 := by linarith
    field_simp; ring
  have hf_mono : MonotoneOn f (Set.Ici (0 : ℝ)) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t ht ↦ (hf_diff t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hf_diff t (by
        rw [interior_Ici] at ht; exact ht.le)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        have ht0 : 0 ≤ t := by rw [interior_Ici] at ht; exact ht.le
        rw [(hf_diff t ht0).deriv]
        exact div_nonneg (sq_nonneg t) (by linarith)
  have h0y := hf_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hy) hy
  dsimp [f] at h0y; norm_num at h0y; linarith

private lemma tendsto_ccpHarmonic_atTop (m : ℕ) :
    Tendsto (fun n : ℕ ↦ ccpHarmonic n m 1) atTop atTop := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.log ((n + m : ℕ) : ℝ) - (harmonic m : ℝ))
      atTop atTop :=
    (Real.tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop).comp
      (tendsto_add_atTop_nat m))).atTop_add (tendsto_const_nhds (x := -(harmonic m : ℝ)))
  refine tendsto_atTop_mono (fun n ↦ ?_) hlog
  rw [ccpHarmonic_one_eq_sub]
  have h1 : Real.log (((n + m : ℕ) : ℝ) + 1) ≤ (harmonic (n + m) : ℝ) := by
    simpa using log_add_one_le_harmonic (n + m)
  have h2 : Real.log ((n + m : ℕ) : ℝ) ≤ Real.log (((n + m : ℕ) : ℝ) + 1) := by
    rcases eq_or_ne (n + m) 0 with h0 | hne
    · rw [h0]; simp
    · exact Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)) (by linarith)
  linarith

private lemma sum_Icc_inv_sq_le_two (a b : ℕ) (ha : 1 ≤ a) :
    ∑ j ∈ Finset.Icc a b, (1 : ℝ) / (j : ℝ) ^ 2 ≤ 2 := by
  have htel : ∑ j ∈ Finset.Icc a b, (1 : ℝ) / (j : ℝ) ^ 2 ≤
      ∑ j ∈ Finset.Icc 1 (max b 1), (1 : ℝ) / (j : ℝ) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc ha (le_max_left b 1))
      fun _ _ _ ↦ by positivity
  suffices h : ∀ N : ℕ,
      ∑ j ∈ Finset.Icc 1 N, (1 : ℝ) / (j : ℝ) ^ 2 ≤ 2 - 1 / ((max N 1 : ℕ) : ℝ) by
    have hpos : (0 : ℝ) ≤ 1 / ((max (max b 1) 1 : ℕ) : ℝ) := by positivity
    exact htel.trans ((h (max b 1)).trans (by linarith))
  intro N
  induction N with
  | zero => norm_num
  | succ N ih =>
    rcases eq_or_ne N 0 with rfl | hN0
    · norm_num [Finset.Icc_self]
    · have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), max_eq_left (by omega : 1 ≤ N + 1)]
      rw [max_eq_left (by omega : 1 ≤ N)] at ih
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
      have hstep : (1 : ℝ) / ((N + 1 : ℕ) : ℝ) ^ 2 ≤
          1 / (N : ℝ) - 1 / ((N + 1 : ℕ) : ℝ) := by
        push_cast; rw [← sub_nonneg, show 1 / (N : ℝ) - 1 / ((N : ℝ) + 1) -
          1 / ((N : ℝ) + 1) ^ 2 = 1 / ((N : ℝ) * ((N : ℝ) + 1) ^ 2) by
          field_simp; ring]; positivity
      linarith

private lemma sum_range_sub_div_eq_harmonic {n m : ℕ} :
    ∑ k ∈ Finset.range n, (k : ℝ) / ((n + m - k : ℕ) : ℝ) =
      ((n : ℝ) + (m : ℝ)) * ccpHarmonic n m 1 - (n : ℝ) := by
  have hbij : ∑ k ∈ Finset.range n, (k : ℝ) / ((n + m - k : ℕ) : ℝ) =
      ∑ j ∈ Finset.Icc (m + 1) (n + m), (((n : ℝ) + (m : ℝ)) / (j : ℝ) - 1) := by
    refine Finset.sum_bij (fun k _ ↦ n + m - k)
      (fun k hk ↦ Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp hk; omega, by omega⟩)
      (fun k₁ hk₁ k₂ hk₂ _ ↦ by
        have := Finset.mem_range.mp hk₁; have := Finset.mem_range.mp hk₂; omega)
      (fun j hj ↦ by rcases Finset.mem_Icc.mp hj with ⟨h1, h2⟩; exact ⟨n + m - j,
        Finset.mem_range.mpr (by omega), by omega⟩)
      fun k hk ↦ ?_
    have hk_lt : k < n := Finset.mem_range.mp hk
    have hj_pos : (0 : ℝ) < ((n + m - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hadd : (k : ℝ) + ((n + m - k : ℕ) : ℝ) = (n : ℝ) + (m : ℝ) := by
      exact_mod_cast Nat.add_sub_of_le (by omega : k ≤ n + m)
    field_simp; linarith
  rw [hbij, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc,
    show n + m + 1 - (m + 1) = n by omega, nsmul_eq_mul, mul_one, ccpHarmonic_apply,
    Finset.mul_sum]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma n_le_ccpBinom_sub_one {n m : ℕ} (hm : 1 ≤ m) :
    (n : ℝ) ≤ (ccpBinom n m : ℝ) - 1 := by
  have h1 : n + 1 = (n + 1).choose n := (Nat.choose_succ_self_right n).symm
  have h2 : (n + 1).choose n ≤ (n + m).choose n := Nat.choose_le_choose n (by omega)
  rw [ccpBinom_apply, le_sub_iff_add_le]; exact_mod_cast (by omega : n + 1 ≤ (n + m).choose n)

private lemma sqrt_le_self_of_one_le {x : ℝ} (hx : 1 ≤ x) : Real.sqrt x ≤ x := by
  have hsq : x ≤ x ^ 2 := by nlinarith
  calc Real.sqrt x ≤ Real.sqrt (x ^ 2) := Real.sqrt_le_sqrt hsq
    _ = x := Real.sqrt_sq (by linarith)

private def ccpLbTheta (n : ℕ) : ℝ := Real.sqrt (Real.log (n : ℝ))

private def ccpLbEps (m n : ℕ) : ℝ :=
  ccpLbTheta n / memMean (ccpBaseLaw n) (ccpResetRate n m)

private def ccpLbW (m n : ℕ) : ℝ := Real.exp (-ccpLbEps m n)

private def ccpLbDelta (m n : ℕ) : ℝ := 1 - ccpLbW m n

private def ccpLbC (m n : ℕ) : ℝ :=
  pgf id (ccpBaseLaw n) (ccpLbW m n * ccpSurvivalProb n m) /
    memSuccessProb (ccpBaseLaw n) (ccpResetRate n m)

private def ccpLbA (m n : ℕ) : ℝ :=
  ccpLbC m n * (ccpSurvivalProb n m / ccpResetRate n m) * ccpLbDelta m n

private def ccpLbB (m n : ℕ) : ℝ :=
  (ccpLbDelta m n / (ccpResetRate n m * memSuccessProb (ccpBaseLaw n) (ccpResetRate n m)) -
    ccpLbTheta n) - ccpLbC m n * ccpLbDelta m n

private lemma tendsto_memSuccessProb_ccp_zero {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun n : ℕ ↦ memSuccessProb (ccpBaseLaw n) (ccpResetRate n m)) atTop (𝓝 0) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hC := (tendsto_ccpBinom_div m).inv₀ one_ne_zero
  have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ m / (m.factorial : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (((tendsto_pow_atTop (by omega : m ≠ 0)).comp
      tendsto_natCast_atTop_atTop).atTop_div_const hfac_pos)
  refine ((by simpa using hC.mul hinv : Tendsto _ atTop (𝓝 (0 : ℝ)))).congr'
    (eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_)
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hc_ne : ((Nat.choose (n + m) n : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right n m)).ne'
  dsimp only; rw [memSuccessProb_ccpBaseLaw hn hm, ccpBinom_apply]
  field_simp [hm_pos.ne', hfac_pos.ne']

private lemma eventually_abs_memAlpha_ccp_pos {m : ℕ} (hm : 1 ≤ m) :
    ∀ᶠ n : ℕ in atTop, 0 < |memAlpha (ccpBaseLaw n) (ccpResetRate n m)| := by
  filter_upwards [eventually_ge_atTop 1, (tendsto_ccpHarmonic_atTop m).eventually_ge_atTop 2]
    with n hn hH
  have hc_gt : (1 : ℝ) < (ccpBinom n m : ℝ) := by exact_mod_cast one_lt_ccpBinom hn hm
  have hs_lt : ccpSurvivalProb n m < 1 := (ccpSurvivalProb_mem_Ioo hn hm).2
  have h1 : 1 < (m : ℝ) * ccpHarmonic n m 1 := by
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    nlinarith
  have hneg : ccpSurvivalProb n m - (m : ℝ) * ccpHarmonic n m 1 < 0 := by linarith
  have hα_neg : memAlpha (ccpBaseLaw n) (ccpResetRate n m) < 0 := by
    rw [memAlpha_ccpBaseLaw hn hm]
    exact div_neg_of_neg_of_pos hneg (sub_pos.mpr hc_gt)
  exact abs_pos.mpr hα_neg.ne

private lemma tendsto_ccpLbTheta_atTop : Tendsto ccpLbTheta atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

private lemma tendsto_ccpLbTheta_div_nat_zero :
    Tendsto (fun n : ℕ ↦ ccpLbTheta n / (n : ℝ)) atTop (𝓝 0) := by
  have hlo := (isLittleO_log_rpow_atTop (r := (1 : ℝ)) zero_lt_one).tendsto_div_nhds_zero
  have hlog_n : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    (hlo.comp tendsto_natCast_atTop_atTop).congr fun n ↦ by simp
  refine squeeze_zero' (eventually_ge_atTop 2 |>.mono fun n hn ↦ by
      dsimp [ccpLbTheta]; positivity)
    (eventually_ge_atTop 3 |>.mono fun n hn ↦ ?_) hlog_n
  have h1 : 1 ≤ Real.log (n : ℝ) :=
    (by linarith [Real.log_three_gt_d9] : (1 : ℝ) ≤ Real.log 3).trans
      (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
  exact div_le_div_of_nonneg_right (sqrt_le_self_of_one_le h1) (Nat.cast_nonneg n)

private lemma tendsto_ccpLbTheta_alpha_zero {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun n : ℕ ↦ ccpLbTheta n * |memAlpha (ccpBaseLaw n) (ccpResetRate n m)|)
      atTop (𝓝 0) := by
  have hlog_half : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ))
      atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (r := (1 / 2 : ℝ)) (by norm_num)).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop
  have hsq_n : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) ^ 2 / (n : ℝ)) atTop (𝓝 0) := by
    have hp2 : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ)) ^ 2)
        atTop (𝓝 0) := by simpa using hlog_half.pow 2
    refine hp2.congr' (eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    dsimp only; rw [div_pow]; congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
  have hθ_log_nm : Tendsto (fun n : ℕ ↦ ccpLbTheta n * ((m.factorial : ℝ) * (m : ℝ) *
      Real.log (n : ℝ) / (n : ℝ) ^ m)) atTop (𝓝 0) := by
    refine squeeze_zero' (eventually_ge_atTop 2 |>.mono fun n _ ↦ by
        dsimp [ccpLbTheta]; positivity)
      (eventually_ge_atTop 3 |>.mono fun n hn ↦ ?_)
      (by simpa using hsq_n.const_mul ((m.factorial : ℝ) * (m : ℝ)))
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have h1 : 1 ≤ Real.log (n : ℝ) :=
      (by linarith [Real.log_three_gt_d9] : (1 : ℝ) ≤ Real.log 3).trans
        (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
    have hsq : ccpLbTheta n ≤ Real.log (n : ℝ) := sqrt_le_self_of_one_le h1
    have hpow : (n : ℝ) ≤ (n : ℝ) ^ m := le_self_pow₀ hn1 (by omega)
    calc ccpLbTheta n * ((m.factorial : ℝ) * (m : ℝ) * Real.log (n : ℝ) / (n : ℝ) ^ m)
        ≤ Real.log (n : ℝ) * ((m.factorial : ℝ) * (m : ℝ) * Real.log (n : ℝ) / (n : ℝ)) := by
          gcongr
      _ = (m.factorial : ℝ) * (m : ℝ) * (Real.log (n : ℝ) ^ 2 / (n : ℝ)) := by ring
  have hlim : Tendsto (fun n : ℕ ↦
      (|memAlpha (ccpBaseLaw n) (ccpResetRate n m)| /
          ((m.factorial : ℝ) * (m : ℝ) * Real.log (n : ℝ) / (n : ℝ) ^ m)) *
        (ccpLbTheta n * ((m.factorial : ℝ) * (m : ℝ) * Real.log (n : ℝ) / (n : ℝ) ^ m)))
      atTop (𝓝 0) := by
    have h := (tendsto_abs_memAlpha_ccpBaseLaw_div hm).mul hθ_log_nm
    rwa [one_mul] at h
  refine hlim.congr' (eventually_ge_atTop 3 |>.mono fun n hn ↦ ?_)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden_ne : (m.factorial : ℝ) * (m : ℝ) * Real.log (n : ℝ) / (n : ℝ) ^ m ≠ 0 := by positivity
  dsimp only; field_simp

private lemma ccpLbC_mem {m : ℕ} (hm : 1 ≤ m) {n : ℕ} (hn : 2 ≤ n) :
    0 < ccpLbC m n ∧ ccpLbC m n ≤ 1 ∧ 0 < ccpLbEps m n ∧ ccpLbW m n ∈ Set.Ioo (0 : ℝ) 1 ∧
      ccpLbC m n = ∏ k ∈ Finset.range n,
        (ccpLbW m n / (1 + (k : ℝ) * ccpLbDelta m n / ((n + m - k : ℕ) : ℝ))) := by
  let _ := isProbabilityMeasure_ccpBaseLaw n
  have hn1 : 1 ≤ n := by omega
  have hμ_pos : 0 < memMean (ccpBaseLaw n) (ccpResetRate n m) :=
    memMean_pos (ccpBaseLaw_singleton_zero hn1) (ccpResetRate_mem_Ioo hn1 hm)
  have hθ_pos_n : 0 < ccpLbTheta n :=
    Real.sqrt_pos.mpr (Real.log_pos (by exact_mod_cast hn))
  have heps_pos : 0 < ccpLbEps m n := div_pos hθ_pos_n hμ_pos
  have hw_mem : ccpLbW m n ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith)⟩
  have hδ_nn : 0 ≤ ccpLbDelta m n := by dsimp [ccpLbDelta]; linarith [hw_mem.2]
  have hs_mem := ccpSurvivalProb_mem_Ioo hn1 hm
  have hs_ne : ccpSurvivalProb n m ≠ 0 := hs_mem.1.ne'
  let u := ccpLbW m n * ccpSurvivalProb n m
  have hu_le : |u| ≤ 1 := by
    rw [abs_of_nonneg (mul_nonneg hw_mem.1.le hs_mem.1.le)]
    exact (mul_le_mul hw_mem.2.le hs_mem.2.le hs_mem.1.le zero_le_one).trans_eq (mul_one _)
  have hs_le : |ccpSurvivalProb n m| ≤ 1 := by
    rw [abs_of_pos hs_mem.1]; exact hs_mem.2.le
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hnm_pos : (0 : ℝ) < (n : ℝ) + (m : ℝ) := by positivity
  have hp_eq : memSuccessProb (ccpBaseLaw n) (ccpResetRate n m) =
      pgf id (ccpBaseLaw n) (ccpSurvivalProb n m) := by
    rw [memSuccessProb_apply, one_sub_ccpResetRate (by omega)]
  have hc_prod : ccpLbC m n = ∏ k ∈ Finset.range n,
      (ccpLbW m n / (1 + (k : ℝ) * ccpLbDelta m n / ((n + m - k : ℕ) : ℝ))) := by
    dsimp [ccpLbC]; rw [hp_eq, pgf_ccpBaseLaw_of_abs_le_one hn1 hu_le,
      pgf_ccpBaseLaw_of_abs_le_one hn1 hs_le, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hk_lt : k < n := Finset.mem_range.mp hk
    have hnk_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hk_lt)
    have hden_pos : (0 : ℝ) < ((n + m - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hadd : (k : ℝ) + ((n + m - k : ℕ) : ℝ) = (n : ℝ) + (m : ℝ) := by
      exact_mod_cast Nat.add_sub_of_le (by omega : k ≤ n + m)
    have hs1 : 1 - (k : ℝ) * ccpSurvivalProb n m / (n : ℝ) =
        ((n + m - k : ℕ) : ℝ) / ((n : ℝ) + (m : ℝ)) := by
      rw [ccpSurvivalProb_apply]; field_simp [hn_pos.ne']; linarith
    have hu1 : 1 - (k : ℝ) * u / (n : ℝ) =
        (((n + m - k : ℕ) : ℝ) / ((n : ℝ) + (m : ℝ))) *
          (1 + (k : ℝ) * ccpLbDelta m n / ((n + m - k : ℕ) : ℝ)) := by
      dsimp [u, ccpLbDelta]; rw [ccpSurvivalProb_apply]
      field_simp [hn_pos.ne', hden_pos.ne']; linarith
    have h1x_ne : 1 + (k : ℝ) * ccpLbDelta m n / ((n + m - k : ℕ) : ℝ) ≠ 0 := by positivity
    rw [hu1, hs1]; dsimp [u]
    field_simp [hn_pos.ne', hnk_pos.ne', hs_ne, hden_pos.ne', hnm_pos.ne', h1x_ne]
  have hc_pos : 0 < ccpLbC m n := by
    rw [hc_prod]; refine Finset.prod_pos fun k hk ↦ ?_
    have hden_pos : (0 : ℝ) < ((n + m - k : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (by have := Finset.mem_range.mp hk; omega)
    exact div_pos hw_mem.1 (by positivity)
  have hc_le : ccpLbC m n ≤ 1 := by
    rw [hc_prod]; refine Finset.prod_le_one₀ (fun k hk ↦ ?_) fun k hk ↦ ?_
    · have hden_pos : (0 : ℝ) < ((n + m - k : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (by have := Finset.mem_range.mp hk; omega)
      exact div_nonneg hw_mem.1.le (by positivity)
    · have hden_pos : (0 : ℝ) < ((n + m - k : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (by have := Finset.mem_range.mp hk; omega)
      have hterm_nn : 0 ≤ (k : ℝ) * ccpLbDelta m n / ((n + m - k : ℕ) : ℝ) := by positivity
      exact (div_le_one (by positivity)).mpr (by linarith [hw_mem.2])
  exact ⟨hc_pos, hc_le, heps_pos, hw_mem, hc_prod⟩

private lemma ccpLbC_log_formula {m : ℕ} (hm : 1 ≤ m) {n : ℕ} (hn : 2 ≤ n) :
    Real.log (ccpLbC m n) =
      -(ccpLbEps m n * ((n : ℝ) + (m : ℝ)) * ccpHarmonic n m 1) +
        (ccpLbEps m n - ccpLbDelta m n) * (((n : ℝ) + (m : ℝ)) * ccpHarmonic n m 1 - (n : ℝ)) +
        ∑ k ∈ Finset.range n, ((k : ℝ) * ccpLbDelta m n / ((n + m - k : ℕ) : ℝ) -
          Real.log (1 + (k : ℝ) * ccpLbDelta m n / ((n + m - k : ℕ) : ℝ))) := by
  obtain ⟨_, _, _, hw_mem, hc_prod⟩ := ccpLbC_mem hm hn
  have hδ_nn : 0 ≤ ccpLbDelta m n := by dsimp [ccpLbDelta]; linarith [hw_mem.2]
  rw [hc_prod, Real.log_prod fun k hk ↦ by
    have hden_pos : (0 : ℝ) < ((n + m - k : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (by have := Finset.mem_range.mp hk; omega)
    exact (div_pos hw_mem.1 (by positivity)).ne']
  have hterm : ∀ k ∈ Finset.range n,
      Real.log (ccpLbW m n / (1 + (k : ℝ) * ccpLbDelta m n / ((n + m - k : ℕ) : ℝ))) =
        -ccpLbEps m n - (k : ℝ) * ccpLbDelta m n / ((n + m - k : ℕ) : ℝ) +
          ((k : ℝ) * ccpLbDelta m n / ((n + m - k : ℕ) : ℝ) -
            Real.log (1 + (k : ℝ) * ccpLbDelta m n / ((n + m - k : ℕ) : ℝ))) := fun k hk ↦ by
    have hden_pos : (0 : ℝ) < ((n + m - k : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (by have := Finset.mem_range.mp hk; omega)
    rw [Real.log_div hw_mem.1.ne' (by positivity),
      show Real.log (ccpLbW m n) = -ccpLbEps m n from Real.log_exp _]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    show ∑ k ∈ Finset.range n, (k : ℝ) * ccpLbDelta m n / ((n + m - k : ℕ) : ℝ) =
      ccpLbDelta m n * ∑ k ∈ Finset.range n, (k : ℝ) / ((n + m - k : ℕ) : ℝ) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring,
    sum_range_sub_div_eq_harmonic]
  ring

private lemma ccpLbC_asymptotics {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (ccpLbC m) atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ ↦ (1 - ccpLbC m n) /
        (ccpLbTheta n * |memAlpha (ccpBaseLaw n) (ccpResetRate n m)|)) atTop (𝓝 1) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hH_atTop := tendsto_ccpHarmonic_atTop m
  have hα_pos := eventually_abs_memAlpha_ccp_pos hm
  have hθ_atTop := tendsto_ccpLbTheta_atTop
  have hθ_pos : ∀ᶠ n : ℕ in atTop, 0 < ccpLbTheta n := hθ_atTop.eventually_gt_atTop 0
  have hθ_div_n := tendsto_ccpLbTheta_div_nat_zero
  have hθ_α_zero := tendsto_ccpLbTheta_alpha_zero hm
  let s : ℕ → ℝ := fun n ↦ ccpSurvivalProb n m
  let α : ℕ → ℝ := fun n ↦ memAlpha (ccpBaseLaw n) (ccpResetRate n m)
  have heps_zero : Tendsto (ccpLbEps m) atTop (𝓝 0) := by
    have hle : ∀ᶠ n : ℕ in atTop,
        0 ≤ ccpLbEps m n ∧ ccpLbEps m n ≤ (m : ℝ) * (ccpLbTheta n / (n : ℝ)) / (n : ℝ) := by
      filter_upwards [eventually_ge_atTop 2] with n hn
      let _ := isProbabilityMeasure_ccpBaseLaw n
      have hn1 : 1 ≤ n := by omega
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      have hθp : 0 < ccpLbTheta n := Real.sqrt_pos.mpr (Real.log_pos (by exact_mod_cast hn))
      have hμ_pos : 0 < memMean (ccpBaseLaw n) (ccpResetRate n m) :=
        memMean_pos (ccpBaseLaw_singleton_zero hn1) (ccpResetRate_mem_Ioo hn1 hm)
      refine ⟨(div_pos hθp hμ_pos).le, ?_⟩
      have hc1_ge := n_le_ccpBinom_sub_one (n := n) hm
      dsimp [ccpLbEps]; rw [memMean_ccpBaseLaw hn1 hm]
      have hμ_ge : ((n : ℝ) / (m : ℝ)) * (n : ℝ) ≤
          ((n : ℝ) + (m : ℝ)) / (m : ℝ) * ((ccpBinom n m : ℝ) - 1) := by gcongr; linarith
      calc ccpLbTheta n / (((n : ℝ) + (m : ℝ)) / (m : ℝ) * ((ccpBinom n m : ℝ) - 1))
          ≤ ccpLbTheta n / (((n : ℝ) / (m : ℝ)) * (n : ℝ)) :=
            div_le_div_of_nonneg_left hθp.le (by positivity) hμ_ge
        _ = (m : ℝ) * (ccpLbTheta n / (n : ℝ)) / (n : ℝ) := by
            field_simp [hm_pos.ne', hn_pos.ne']
    refine squeeze_zero' (hle.mono fun _ h ↦ h.1) (hle.mono fun _ h ↦ h.2) ?_
    simpa using ((hθ_div_n.const_mul (m : ℝ)).div_atTop tendsto_natCast_atTop_atTop)
  have hT1_ratio : Tendsto (fun n : ℕ ↦
      ccpLbEps m n * ((n : ℝ) + (m : ℝ)) * ccpHarmonic n m 1 / (ccpLbTheta n * |α n|))
      atTop (𝓝 1) := by
    have hden_atTop : Tendsto (fun n : ℕ ↦ (m : ℝ) * ccpHarmonic n m 1 - s n) atTop atTop := by
      have ht : Tendsto (fun n : ℕ ↦ (m : ℝ) * ccpHarmonic n m 1 - 1) atTop atTop :=
        (hH_atTop.const_mul_atTop hm_pos).atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))
      refine tendsto_atTop_mono' atTop (eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_) ht
      linarith [(ccpSurvivalProb_mem_Ioo hn hm).2]
    have hrat_zero : Tendsto (fun n : ℕ ↦ s n / ((m : ℝ) * ccpHarmonic n m 1 - s n))
        atTop (𝓝 0) := by
      have hinv : Tendsto (fun n : ℕ ↦ ((m : ℝ) * ccpHarmonic n m 1 - s n)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp hden_atTop
      refine squeeze_zero' (hden_atTop.eventually_gt_atTop 0 |>.and (eventually_ge_atTop 1)
          |>.mono fun n ⟨hd, hn⟩ ↦ div_nonneg (ccpSurvivalProb_mem_Ioo hn hm).1.le hd.le)
        (hden_atTop.eventually_gt_atTop 0 |>.and (eventually_ge_atTop 1)
          |>.mono fun n ⟨hd, hn⟩ ↦ ?_) hinv
      exact div_le_div_of_nonneg_right (ccpSurvivalProb_mem_Ioo hn hm).2.le hd.le |>.trans_eq
        (one_div _)
    have hadd1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + s n / ((m : ℝ) * ccpHarmonic n m 1 - s n))
        atTop (𝓝 1) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).add hrat_zero
      rwa [add_zero] at h
    refine hadd1.congr' ?_
    filter_upwards [eventually_ge_atTop 2, hH_atTop.eventually_ge_atTop 2,
      hden_atTop.eventually_gt_atTop 0] with n hn hH hd
    let _ := isProbabilityMeasure_ccpBaseLaw n
    have hn1 : 1 ≤ n := by omega
    have hθp : 0 < ccpLbTheta n := Real.sqrt_pos.mpr (Real.log_pos (by exact_mod_cast hn))
    have hc_gt : (1 : ℝ) < (ccpBinom n m : ℝ) := by exact_mod_cast one_lt_ccpBinom hn1 hm
    have hc1_pos : 0 < (ccpBinom n m : ℝ) - 1 := sub_pos.mpr hc_gt
    have hs_lt : s n < 1 := (ccpSurvivalProb_mem_Ioo hn1 hm).2
    have h1 : 1 < (m : ℝ) * ccpHarmonic n m 1 := by
      have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      nlinarith
    have hα_eq : |α n| = ((m : ℝ) * ccpHarmonic n m 1 - s n) / ((ccpBinom n m : ℝ) - 1) := by
      dsimp only [α, s]; rw [memAlpha_ccpBaseLaw hn1 hm, abs_div, abs_of_pos hc1_pos,
        abs_of_neg (by linarith), neg_sub]
    have heps_eq : ccpLbEps m n =
        ccpLbTheta n * (m : ℝ) / (((n : ℝ) + (m : ℝ)) * ((ccpBinom n m : ℝ) - 1)) := by
      dsimp [ccpLbEps]; rw [memMean_ccpBaseLaw hn1 hm]
      have hnm_ne : (n : ℝ) + (m : ℝ) ≠ 0 := by positivity
      field_simp [hm_pos.ne', hc1_pos.ne', hnm_ne]
    have hnm_ne : (n : ℝ) + (m : ℝ) ≠ 0 := by positivity
    rw [heps_eq, hα_eq]; field_simp [hθp.ne', hc1_pos.ne', hnm_ne, hd.ne']; ring
  have hT2_ratio : Tendsto (fun n : ℕ ↦
      ((ccpLbEps m n - ccpLbDelta m n) *
          (((n : ℝ) + (m : ℝ)) * ccpHarmonic n m 1 - (n : ℝ))) /
        (ccpLbTheta n * |α n|)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n : ℕ ↦ (ccpLbEps m n / 2) *
        (ccpLbEps m n * ((n : ℝ) + (m : ℝ)) * ccpHarmonic n m 1 / (ccpLbTheta n * |α n|)))
        atTop (𝓝 0) := by
      have h := (heps_zero.div_const 2).mul hT1_ratio
      simpa only [zero_div, zero_mul] using h
    refine squeeze_zero' ?_ ?_ hlim
    · filter_upwards [eventually_ge_atTop 2, hα_pos, hθ_pos] with n hn hαp hθp
      obtain ⟨_, _, heps_pos, _, _⟩ := ccpLbC_mem hm hn
      have hdiff_nn : 0 ≤ ccpLbEps m n - ccpLbDelta m n := by
        dsimp [ccpLbDelta, ccpLbW]; linarith [(exp_neg_sub_linear_bounds heps_pos.le).1]
      have hharm_nn : 0 ≤ ((n : ℝ) + (m : ℝ)) * ccpHarmonic n m 1 - (n : ℝ) := by
        rw [← sum_range_sub_div_eq_harmonic]
        exact Finset.sum_nonneg fun k hk ↦ div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg _)
      exact div_nonneg (mul_nonneg hdiff_nn hharm_nn) (mul_pos hθp hαp).le
    · filter_upwards [eventually_ge_atTop 2, hα_pos, hθ_pos] with n hn hαp hθp
      obtain ⟨_, _, heps_pos, _, _⟩ := ccpLbC_mem hm hn
      have hdiff_bounds := exp_neg_sub_linear_bounds heps_pos.le
      have hdiff_le : ccpLbEps m n - ccpLbDelta m n ≤ ccpLbEps m n ^ 2 / 2 := by
        dsimp [ccpLbDelta, ccpLbW]; linarith [hdiff_bounds.2]
      have hharm_le : ((n : ℝ) + (m : ℝ)) * ccpHarmonic n m 1 - (n : ℝ) ≤
          ((n : ℝ) + (m : ℝ)) * ccpHarmonic n m 1 := by
        linarith [show (0 : ℝ) ≤ (n : ℝ) by positivity]
      have hharm_nn : 0 ≤ ((n : ℝ) + (m : ℝ)) * ccpHarmonic n m 1 - (n : ℝ) := by
        rw [← sum_range_sub_div_eq_harmonic]
        exact Finset.sum_nonneg fun k hk ↦ div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg _)
      have hmul : (ccpLbEps m n - ccpLbDelta m n) *
            (((n : ℝ) + (m : ℝ)) * ccpHarmonic n m 1 - (n : ℝ)) ≤
          (ccpLbEps m n / 2) * (ccpLbEps m n * ((n : ℝ) + (m : ℝ)) * ccpHarmonic n m 1) := by
        calc (ccpLbEps m n - ccpLbDelta m n) *
              (((n : ℝ) + (m : ℝ)) * ccpHarmonic n m 1 - (n : ℝ))
            ≤ (ccpLbEps m n ^ 2 / 2) * (((n : ℝ) + (m : ℝ)) * ccpHarmonic n m 1) :=
              mul_le_mul hdiff_le hharm_le hharm_nn (by positivity)
          _ = (ccpLbEps m n / 2) * (ccpLbEps m n * ((n : ℝ) + (m : ℝ)) * ccpHarmonic n m 1) := by
              ring
      exact (div_le_div_of_nonneg_right hmul (mul_pos hθp hαp).le).trans_eq (by ring)
  have hT3_ratio : Tendsto (fun n : ℕ ↦
      (∑ k ∈ Finset.range n, ((k : ℝ) * ccpLbDelta m n / ((n + m - k : ℕ) : ℝ) -
        Real.log (1 + (k : ℝ) * ccpLbDelta m n / ((n + m - k : ℕ) : ℝ)))) /
        (ccpLbTheta n * |α n|)) atTop (𝓝 0) := by
    have hub : Tendsto (fun n : ℕ ↦ (m : ℝ) ^ 2 * (ccpLbTheta n / (n : ℝ))) atTop (𝓝 0) := by
      simpa using hθ_div_n.const_mul ((m : ℝ) ^ 2)
    refine squeeze_zero' ?_ ?_ hub
    · filter_upwards [eventually_ge_atTop 2, hα_pos, hθ_pos] with n hn hαp hθp
      obtain ⟨_, _, _, hw_mem, _⟩ := ccpLbC_mem hm hn
      have hδ_nn : 0 ≤ ccpLbDelta m n := by dsimp [ccpLbDelta]; linarith [hw_mem.2]
      refine div_nonneg (Finset.sum_nonneg fun k hk ↦ ?_) (mul_pos hθp hαp).le
      have hden_pos : (0 : ℝ) < ((n + m - k : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (by have := Finset.mem_range.mp hk; omega)
      exact (log_one_add_sub_bounds (div_nonneg (mul_nonneg (Nat.cast_nonneg k) hδ_nn)
        hden_pos.le)).1
    · filter_upwards [eventually_ge_atTop 2, hα_pos, hθ_pos, hH_atTop.eventually_ge_atTop 2]
        with n hn hαp hθp hH
      let _ := isProbabilityMeasure_ccpBaseLaw n
      obtain ⟨_, _, heps_pos, hw_mem, _⟩ := ccpLbC_mem hm hn
      have hn1 : 1 ≤ n := by omega
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      have hδ_nn : 0 ≤ ccpLbDelta m n := by dsimp [ccpLbDelta]; linarith [hw_mem.2]
      have hδ_le : ccpLbDelta m n ≤ ccpLbEps m n := by
        dsimp [ccpLbDelta, ccpLbW]; linarith [Real.add_one_le_exp (-ccpLbEps m n)]
      have hc1_ge := n_le_ccpBinom_sub_one (n := n) hm
      have hc1_pos : 0 < (ccpBinom n m : ℝ) - 1 := by linarith
      have hs_lt : s n < 1 := (ccpSurvivalProb_mem_Ioo hn1 hm).2
      have h1 : 1 ≤ (m : ℝ) * ccpHarmonic n m 1 - s n := by
        have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        nlinarith
      have hα_eq : |α n| = ((m : ℝ) * ccpHarmonic n m 1 - s n) / ((ccpBinom n m : ℝ) - 1) := by
        dsimp only [α, s]; rw [memAlpha_ccpBaseLaw hn1 hm, abs_div, abs_of_pos hc1_pos,
          abs_of_neg (by linarith), neg_sub]
      have hsum_le : ∑ k ∈ Finset.range n,
            ((k : ℝ) * ccpLbDelta m n / ((n + m - k : ℕ) : ℝ) -
              Real.log (1 + (k : ℝ) * ccpLbDelta m n / ((n + m - k : ℕ) : ℝ))) ≤
          (n : ℝ) ^ 2 * ccpLbEps m n ^ 2 := by
        have hterm : ∀ k ∈ Finset.range n,
            ((k : ℝ) * ccpLbDelta m n / ((n + m - k : ℕ) : ℝ) -
              Real.log (1 + (k : ℝ) * ccpLbDelta m n / ((n + m - k : ℕ) : ℝ))) ≤
            (1 / 2 : ℝ) * ((n : ℝ) ^ 2 * ccpLbEps m n ^ 2) *
              ((1 : ℝ) / ((n + m - k : ℕ) : ℝ) ^ 2) := fun k hk ↦ by
          have hk_lt : k < n := Finset.mem_range.mp hk
          have hden_pos : (0 : ℝ) < ((n + m - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          have hxk_nn : 0 ≤ (k : ℝ) * ccpLbDelta m n / ((n + m - k : ℕ) : ℝ) := by positivity
          have hb := (log_one_add_sub_bounds hxk_nn).2
          have hkδ_le : (k : ℝ) * ccpLbDelta m n ≤ (n : ℝ) * ccpLbEps m n :=
            mul_le_mul (by exact_mod_cast hk_lt.le) hδ_le hδ_nn hn_pos.le
          have hkδ_nn : 0 ≤ (k : ℝ) * ccpLbDelta m n := mul_nonneg (Nat.cast_nonneg k) hδ_nn
          have hnε_nn : 0 ≤ (n : ℝ) * ccpLbEps m n := mul_nonneg hn_pos.le heps_pos.le
          calc (k : ℝ) * ccpLbDelta m n / ((n + m - k : ℕ) : ℝ) -
                Real.log (1 + (k : ℝ) * ccpLbDelta m n / ((n + m - k : ℕ) : ℝ))
              ≤ ((k : ℝ) * ccpLbDelta m n / ((n + m - k : ℕ) : ℝ)) ^ 2 / 2 := hb
            _ = (1 / 2 : ℝ) * (((k : ℝ) * ccpLbDelta m n) ^ 2) *
                ((1 : ℝ) / ((n + m - k : ℕ) : ℝ) ^ 2) := by ring
            _ ≤ (1 / 2 : ℝ) * ((n : ℝ) ^ 2 * ccpLbEps m n ^ 2) *
                ((1 : ℝ) / ((n + m - k : ℕ) : ℝ) ^ 2) := by
                gcongr
                simpa [mul_pow] using sq_le_sq' (by linarith only [hkδ_nn, hnε_nn]) hkδ_le
        have hbij : ∑ k ∈ Finset.range n, (1 : ℝ) / ((n + m - k : ℕ) : ℝ) ^ 2 =
            ∑ j ∈ Finset.Icc (m + 1) (n + m), (1 : ℝ) / (j : ℝ) ^ 2 :=
          Finset.sum_bij (fun k _ ↦ n + m - k)
            (fun k hk ↦ Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp hk; omega, by omega⟩)
            (fun k₁ hk₁ k₂ hk₂ _ ↦ by
              have := Finset.mem_range.mp hk₁; have := Finset.mem_range.mp hk₂; omega)
            (fun j hj ↦ by rcases Finset.mem_Icc.mp hj with ⟨h1, h2⟩; exact ⟨n + m - j,
              Finset.mem_range.mpr (by omega), by omega⟩) fun _ _ ↦ rfl
        calc ∑ k ∈ Finset.range n,
                ((k : ℝ) * ccpLbDelta m n / ((n + m - k : ℕ) : ℝ) -
                  Real.log (1 + (k : ℝ) * ccpLbDelta m n / ((n + m - k : ℕ) : ℝ)))
            ≤ ∑ k ∈ Finset.range n, (1 / 2 : ℝ) * ((n : ℝ) ^ 2 * ccpLbEps m n ^ 2) *
                ((1 : ℝ) / ((n + m - k : ℕ) : ℝ) ^ 2) := Finset.sum_le_sum hterm
          _ = (1 / 2 : ℝ) * ((n : ℝ) ^ 2 * ccpLbEps m n ^ 2) *
                ∑ j ∈ Finset.Icc (m + 1) (n + m), (1 : ℝ) / (j : ℝ) ^ 2 := by
              rw [← Finset.mul_sum, hbij]
          _ ≤ (1 / 2 : ℝ) * ((n : ℝ) ^ 2 * ccpLbEps m n ^ 2) * 2 := by
              gcongr; exact sum_Icc_inv_sq_le_two (m + 1) (n + m) (by omega)
          _ = (n : ℝ) ^ 2 * ccpLbEps m n ^ 2 := by ring
      have heps_eq : ccpLbEps m n =
          ccpLbTheta n * (m : ℝ) / (((n : ℝ) + (m : ℝ)) * ((ccpBinom n m : ℝ) - 1)) := by
        dsimp [ccpLbEps]; rw [memMean_ccpBaseLaw hn1 hm]
        have hnm_ne : (n : ℝ) + (m : ℝ) ≠ 0 := by positivity
        field_simp [hm_pos.ne', hc1_pos.ne', hnm_ne]
      have hnm_ge : (n : ℝ) ≤ (n : ℝ) + (m : ℝ) := by linarith
      have hrat_le : ((n : ℝ) ^ 2 * ccpLbEps m n ^ 2) / (ccpLbTheta n * |α n|) ≤
          (m : ℝ) ^ 2 * (ccpLbTheta n / (n : ℝ)) := by
        rw [heps_eq, hα_eq]
        have hnm_pos : (0 : ℝ) < (n : ℝ) + (m : ℝ) := by positivity
        have heq : (n : ℝ) ^ 2 * (ccpLbTheta n * (m : ℝ) / (((n : ℝ) + (m : ℝ)) *
              ((ccpBinom n m : ℝ) - 1))) ^ 2 /
            (ccpLbTheta n * (((m : ℝ) * ccpHarmonic n m 1 - s n) / ((ccpBinom n m : ℝ) - 1))) =
            ((n : ℝ) / ((n : ℝ) + (m : ℝ))) ^ 2 *
              (((m : ℝ) ^ 2 * ccpLbTheta n) /
                (((ccpBinom n m : ℝ) - 1) * ((m : ℝ) * ccpHarmonic n m 1 - s n))) := by
          have hmH_ne : (m : ℝ) * ccpHarmonic n m 1 - s n ≠ 0 := by linarith
          field_simp [hθp.ne', hnm_pos.ne', hc1_pos.ne', hmH_ne]
        rw [heq]
        have h1_le : ((n : ℝ) / ((n : ℝ) + (m : ℝ))) ^ 2 ≤ 1 := by
          have : (n : ℝ) / ((n : ℝ) + (m : ℝ)) ≤ 1 := (div_le_one hnm_pos).mpr hnm_ge
          have hnn : 0 ≤ (n : ℝ) / ((n : ℝ) + (m : ℝ)) := by positivity
          nlinarith
        have hden_ge : (n : ℝ) * 1 ≤
            ((ccpBinom n m : ℝ) - 1) * ((m : ℝ) * ccpHarmonic n m 1 - s n) :=
          mul_le_mul hc1_ge h1 zero_le_one hc1_pos.le
        calc ((n : ℝ) / ((n : ℝ) + (m : ℝ))) ^ 2 *
              (((m : ℝ) ^ 2 * ccpLbTheta n) /
                (((ccpBinom n m : ℝ) - 1) * ((m : ℝ) * ccpHarmonic n m 1 - s n)))
            ≤ 1 * (((m : ℝ) ^ 2 * ccpLbTheta n) / ((n : ℝ) * 1)) :=
              mul_le_mul h1_le (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge)
                (by positivity) zero_le_one
          _ = (m : ℝ) ^ 2 * (ccpLbTheta n / (n : ℝ)) := by ring
      exact (div_le_div_of_nonneg_right hsum_le (mul_pos hθp hαp).le).trans hrat_le
  have hlogc_ratio :
      Tendsto (fun n : ℕ ↦ Real.log (ccpLbC m n) / (ccpLbTheta n * |α n|)) atTop (𝓝 (-1)) := by
    have hcomb := (hT1_ratio.neg.add hT2_ratio).add hT3_ratio
    have hcomb' : Tendsto (fun n : ℕ ↦
        -(ccpLbEps m n * ((n : ℝ) + (m : ℝ)) * ccpHarmonic n m 1 / (ccpLbTheta n * |α n|)) +
          ((ccpLbEps m n - ccpLbDelta m n) *
              (((n : ℝ) + (m : ℝ)) * ccpHarmonic n m 1 - (n : ℝ))) / (ccpLbTheta n * |α n|) +
          (∑ k ∈ Finset.range n, ((k : ℝ) * ccpLbDelta m n / ((n + m - k : ℕ) : ℝ) -
            Real.log (1 + (k : ℝ) * ccpLbDelta m n / ((n + m - k : ℕ) : ℝ)))) /
              (ccpLbTheta n * |α n|)) atTop (𝓝 (-1)) := by
      simpa only [add_zero] using hcomb
    refine hcomb'.congr' (eventually_ge_atTop 2 |>.mono fun n hn ↦ ?_)
    dsimp only; rw [ccpLbC_log_formula hm hn]; ring
  have hlogc_zero : Tendsto (fun n : ℕ ↦ Real.log (ccpLbC m n)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n : ℕ ↦
        (Real.log (ccpLbC m n) / (ccpLbTheta n * |α n|)) * (ccpLbTheta n * |α n|))
        atTop (𝓝 0) := by
      have h := hlogc_ratio.mul hθ_α_zero
      rwa [mul_zero] at h
    refine hlim.congr' (hθ_pos.and hα_pos |>.mono fun n ⟨hθp, hαp⟩ ↦ ?_)
    exact div_mul_cancel₀ _ (mul_pos hθp hαp).ne'
  have hc_tend_one : Tendsto (ccpLbC m) atTop (𝓝 1) := by
    have hlim : Tendsto (fun n : ℕ ↦ Real.exp (Real.log (ccpLbC m n))) atTop (𝓝 1) := by
      have h := Real.continuous_exp.continuousAt.tendsto.comp hlogc_zero
      rwa [Function.comp_def, Real.exp_zero] at h
    refine hlim.congr' (eventually_ge_atTop 2 |>.mono fun n hn ↦ ?_)
    exact Real.exp_log (ccpLbC_mem hm hn).1
  refine ⟨hc_tend_one, ?_⟩
  have hneg : Tendsto (fun n : ℕ ↦ -(Real.log (ccpLbC m n) / (ccpLbTheta n * |α n|)))
      atTop (𝓝 1) := by
    simpa only [neg_neg] using hlogc_ratio.neg
  have hlb : Tendsto (fun n : ℕ ↦
      -(Real.log (ccpLbC m n) / (ccpLbTheta n * |α n|)) -
        (Real.log (ccpLbC m n) / (ccpLbTheta n * |α n|)) * (Real.log (ccpLbC m n) / 2))
      atTop (𝓝 1) := by
    have h := hneg.sub (hlogc_ratio.mul (hlogc_zero.div_const 2))
    simpa only [zero_div, mul_zero, sub_zero] using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlb hneg ?_ ?_
  · filter_upwards [eventually_ge_atTop 2, hθ_pos, hα_pos] with n hn hθp hαp
    obtain ⟨hc_pos, hc_le, _, _, _⟩ := ccpLbC_mem hm hn
    have hlog_le : Real.log (ccpLbC m n) ≤ 0 := Real.log_nonpos hc_pos.le hc_le
    have hneg_nn : 0 ≤ -Real.log (ccpLbC m n) := by linarith
    have hb := (exp_neg_sub_linear_bounds hneg_nn).2
    rw [neg_neg, Real.exp_log hc_pos] at hb
    have h1c_ge : -Real.log (ccpLbC m n) - (Real.log (ccpLbC m n)) ^ 2 / 2 ≤ 1 - ccpLbC m n := by
      linarith
    have heq : -(Real.log (ccpLbC m n) / (ccpLbTheta n * |α n|)) -
          (Real.log (ccpLbC m n) / (ccpLbTheta n * |α n|)) * (Real.log (ccpLbC m n) / 2) =
        (-Real.log (ccpLbC m n) - (Real.log (ccpLbC m n)) ^ 2 / 2) / (ccpLbTheta n * |α n|) := by
      ring
    rw [heq]; exact div_le_div_of_nonneg_right h1c_ge (mul_pos hθp hαp).le
  · filter_upwards [eventually_ge_atTop 2, hθ_pos, hα_pos] with n hn hθp hαp
    obtain ⟨hc_pos, _, _, _, _⟩ := ccpLbC_mem hm hn
    have h1c_le : 1 - ccpLbC m n ≤ -Real.log (ccpLbC m n) := by
      linarith [Real.add_one_le_exp (Real.log (ccpLbC m n)), Real.exp_log hc_pos]
    exact (div_le_div_of_nonneg_right h1c_le (mul_pos hθp hαp).le).trans_eq (by ring)

private lemma eventually_lower_kolmogorovSmirnovDist_ccp {m : ℕ} (hm : 1 ≤ m)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (1 - ε) * |memAlpha (ccpBaseLaw n) (ccpResetRate n m)| ≤
        kolmogorovSmirnovDist
          (normalizedCompletionLaw (ccpBaseLaw n) (ccpResetRate n m)) (expMeasure 1) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hp_div_α := tendsto_memSuccessProb_div_abs_memAlpha_ccpBaseLaw hm
  have hp_zero := tendsto_memSuccessProb_ccp_zero hm
  have hα_pos := eventually_abs_memAlpha_ccp_pos hm
  have hθ_atTop := tendsto_ccpLbTheta_atTop
  have hθ_pos : ∀ᶠ n : ℕ in atTop, 0 < ccpLbTheta n := hθ_atTop.eventually_gt_atTop 0
  have hθ_div_n := tendsto_ccpLbTheta_div_nat_zero
  have hθ_α_zero := tendsto_ccpLbTheta_alpha_zero hm
  obtain ⟨hc_tend_one, hc1_ratio⟩ := ccpLbC_asymptotics hm
  let p : ℕ → ℝ := fun n ↦ memSuccessProb (ccpBaseLaw n) (ccpResetRate n m)
  let q : ℕ → ℝ := fun n ↦ ccpResetRate n m
  let s : ℕ → ℝ := fun n ↦ ccpSurvivalProb n m
  let α : ℕ → ℝ := fun n ↦ memAlpha (ccpBaseLaw n) (ccpResetRate n m)
  let μ : ℕ → ℝ := fun n ↦ memMean (ccpBaseLaw n) (ccpResetRate n m)
  have hθp_zero : Tendsto (fun n : ℕ ↦ ccpLbTheta n * p n) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n : ℕ ↦ (p n / |α n|) * (ccpLbTheta n * |α n|)) atTop (𝓝 0) := by
      have h := hp_div_α.mul hθ_α_zero
      rwa [mul_zero] at h
    refine hlim.congr' (hα_pos.mono fun n hαp ↦ ?_)
    have hαp' : |α n| ≠ 0 := hαp.ne'
    dsimp only; field_simp [hαp']
  have hθq_zero : Tendsto (fun n : ℕ ↦ ccpLbTheta n * q n) atTop (𝓝 0) := by
    refine squeeze_zero' (eventually_ge_atTop 2 |>.mono fun n hn ↦
        mul_nonneg (Real.sqrt_nonneg _) (ccpResetRate_mem_Ioo (by omega) hm).1.le)
      (eventually_ge_atTop 2 |>.mono fun n hn ↦ ?_)
      (by simpa only [mul_zero] using hθ_div_n.const_mul (m : ℝ))
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hθ_nn : 0 ≤ ccpLbTheta n := Real.sqrt_nonneg _
    have hq_le : q n ≤ (m : ℝ) / (n : ℝ) := by
      dsimp [q]; rw [ccpResetRate_apply]
      exact div_le_div_of_nonneg_left hm_pos.le hn_pos (by linarith)
    calc ccpLbTheta n * q n ≤ ccpLbTheta n * ((m : ℝ) / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hq_le hθ_nn
      _ = (m : ℝ) * (ccpLbTheta n / (n : ℝ)) := by ring
  have hAB_bounds : ∀ᶠ n : ℕ in atTop,
      0 < ccpLbC m n + ccpLbTheta n + ccpLbB m n ∧
        ccpLbTheta n ≤ ccpLbC m n + ccpLbTheta n + ccpLbB m n ∧
        0 ≤ ccpLbA m n ∧ ccpLbA m n ≤ 2 * ccpLbTheta n * p n ∧
        |ccpLbB m n| ≤ 6 * ccpLbTheta n * p n := by
    filter_upwards [eventually_ge_atTop 2, hθ_pos,
      hp_zero.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      hθq_zero.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1)),
      hθp_zero.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 24)),
      hc_tend_one.eventually (le_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))]
      with n hn hθp hph hθq hθp_sm hc_half
    let _ := isProbabilityMeasure_ccpBaseLaw n
    obtain ⟨hc_pos, hc_le, heps_pos, hw_mem, hc_prod⟩ := ccpLbC_mem hm hn
    clear hc_prod
    have hn1 : 1 ≤ n := by omega
    have hq_mem : q n ∈ Set.Ioo (0 : ℝ) 1 := ccpResetRate_mem_Ioo hn1 hm
    have hs_mem : s n ∈ Set.Ioo (0 : ℝ) 1 := ccpSurvivalProb_mem_Ioo hn1 hm
    have hp_pos : 0 < p n := memSuccessProb_pos (ccpBaseLaw_singleton_zero hn1) hq_mem
    have h1p_ge : 1 / 2 ≤ 1 - p n := by linarith only [hph]
    have h1p_pos : 0 < 1 - p n := by linarith only [h1p_ge]
    have hδ_nn : 0 ≤ ccpLbDelta m n := by dsimp [ccpLbDelta]; linarith only [hw_mem.2]
    have hδ_le : ccpLbDelta m n ≤ ccpLbEps m n := by
      dsimp [ccpLbDelta, ccpLbW]; linarith only [Real.add_one_le_exp (-ccpLbEps m n)]
    have heps_eq : ccpLbEps m n = ccpLbTheta n * q n * p n / (1 - p n) := by
      have hp_def : memSuccessProb (ccpBaseLaw n) (ccpResetRate n m) = p n := rfl
      have hq_def : ccpResetRate n m = q n := rfl
      dsimp [ccpLbEps]; rw [memMean_apply, hp_def, hq_def]
      field_simp [hq_mem.1.ne', hp_pos.ne', h1p_pos.ne']
    have hA_nn : 0 ≤ ccpLbA m n := by
      dsimp [ccpLbA]
      exact mul_nonneg (mul_nonneg hc_pos.le (div_nonneg hs_mem.1.le hq_mem.1.le)) hδ_nn
    have hA_le : ccpLbA m n ≤ 2 * ccpLbTheta n * p n := by
      have hsθp : s n * ccpLbTheta n * p n / (1 - p n) ≤ 2 * ccpLbTheta n * p n := by
        rw [div_le_iff₀ h1p_pos]
        have hs_le1 : s n * (ccpLbTheta n * p n) ≤ 1 * (ccpLbTheta n * p n) :=
          mul_le_mul_of_nonneg_right hs_mem.2.le (mul_pos hθp hp_pos).le
        have h2 : 1 * (ccpLbTheta n * p n) ≤ 2 * ccpLbTheta n * p n * (1 - p n) := by
          nlinarith only [h1p_ge, mul_pos hθp hp_pos]
        linarith only [hs_le1, h2]
      calc ccpLbA m n = ccpLbC m n * ((s n / q n) * ccpLbDelta m n) := by
            dsimp [ccpLbA, s, q]; ring
        _ ≤ 1 * ((s n / q n) * ccpLbEps m n) :=
            mul_le_mul hc_le (mul_le_mul_of_nonneg_left hδ_le (div_nonneg hs_mem.1.le hq_mem.1.le))
              (mul_nonneg (div_nonneg hs_mem.1.le hq_mem.1.le) hδ_nn) zero_le_one
        _ = s n * ccpLbTheta n * p n / (1 - p n) := by
            rw [one_mul, heps_eq]; field_simp [hq_mem.1.ne', h1p_pos.ne']
        _ ≤ 2 * ccpLbTheta n * p n := hsθp
    have hB_le : |ccpLbB m n| ≤ 6 * ccpLbTheta n * p n := by
      have hdiff_bounds := exp_neg_sub_linear_bounds heps_pos.le
      have hed_nn : 0 ≤ ccpLbEps m n - ccpLbDelta m n := by
        dsimp [ccpLbDelta, ccpLbW]; linarith only [hdiff_bounds.1]
      have hed_le : ccpLbEps m n - ccpLbDelta m n ≤ ccpLbEps m n ^ 2 / 2 := by
        dsimp [ccpLbDelta, ccpLbW]; linarith only [hdiff_bounds.2]
      have hB_eq : ccpLbB m n = ccpLbTheta n * p n / (1 - p n) -
          (ccpLbEps m n - ccpLbDelta m n) / (q n * p n) - ccpLbC m n * ccpLbDelta m n := by
        have hq_def : ccpResetRate n m = q n := rfl
        have hp_def : memSuccessProb (ccpBaseLaw n) (ccpResetRate n m) = p n := rfl
        dsimp [ccpLbB]; rw [hq_def, hp_def]
        rw [show ccpLbDelta m n / (q n * p n) - ccpLbTheta n =
          (ccpLbEps m n / (q n * p n) - ccpLbTheta n) -
            (ccpLbEps m n - ccpLbDelta m n) / (q n * p n) by ring, heps_eq]
        field_simp [hq_mem.1.ne', hp_pos.ne', h1p_pos.ne']; ring
      have ht1 : |ccpLbTheta n * p n / (1 - p n)| ≤ 2 * ccpLbTheta n * p n := by
        rw [abs_of_nonneg (div_nonneg (mul_pos hθp hp_pos).le h1p_pos.le), div_le_iff₀ h1p_pos]
        nlinarith only [h1p_ge, mul_pos hθp hp_pos]
      have ht2 : |(ccpLbEps m n - ccpLbDelta m n) / (q n * p n)| ≤ 2 * ccpLbTheta n * p n := by
        rw [abs_of_nonneg (div_nonneg hed_nn (mul_pos hq_mem.1 hp_pos).le)]
        calc (ccpLbEps m n - ccpLbDelta m n) / (q n * p n)
            ≤ (ccpLbEps m n ^ 2 / 2) / (q n * p n) :=
              div_le_div_of_nonneg_right hed_le (mul_pos hq_mem.1 hp_pos).le
          _ = (ccpLbTheta n * q n / (2 * (1 - p n) ^ 2)) * (ccpLbTheta n * p n) := by
              rw [heps_eq]; field_simp [hq_mem.1.ne', hp_pos.ne', h1p_pos.ne']
          _ ≤ 2 * (ccpLbTheta n * p n) := by
              refine mul_le_mul_of_nonneg_right ?_ (mul_pos hθp hp_pos).le
              rw [div_le_iff₀ (by positivity)]
              have h1p_sq : (1 : ℝ) / 4 ≤ (1 - p n) ^ 2 := by nlinarith only [h1p_ge]
              nlinarith only [hθq, h1p_sq]
          _ = 2 * ccpLbTheta n * p n := by ring
      have ht3 : |ccpLbC m n * ccpLbDelta m n| ≤ 2 * ccpLbTheta n * p n := by
        rw [abs_of_nonneg (mul_nonneg hc_pos.le hδ_nn)]
        calc ccpLbC m n * ccpLbDelta m n ≤ 1 * ccpLbEps m n :=
              mul_le_mul hc_le hδ_le hδ_nn zero_le_one
          _ = (q n / (1 - p n)) * (ccpLbTheta n * p n) := by rw [one_mul, heps_eq]; ring
          _ ≤ 2 * (ccpLbTheta n * p n) := by
              refine mul_le_mul_of_nonneg_right ?_ (mul_pos hθp hp_pos).le
              rw [div_le_iff₀ h1p_pos]; linarith only [hq_mem.2, h1p_ge]
          _ = 2 * ccpLbTheta n * p n := by ring
      rw [hB_eq]
      calc |ccpLbTheta n * p n / (1 - p n) - (ccpLbEps m n - ccpLbDelta m n) / (q n * p n) -
              ccpLbC m n * ccpLbDelta m n|
          ≤ |ccpLbTheta n * p n / (1 - p n) - (ccpLbEps m n - ccpLbDelta m n) / (q n * p n)| +
              |ccpLbC m n * ccpLbDelta m n| := abs_sub _ _
        _ ≤ |ccpLbTheta n * p n / (1 - p n)| +
              |(ccpLbEps m n - ccpLbDelta m n) / (q n * p n)| +
              |ccpLbC m n * ccpLbDelta m n| := by
            linarith only [abs_sub (ccpLbTheta n * p n / (1 - p n))
              ((ccpLbEps m n - ccpLbDelta m n) / (q n * p n))]
        _ ≤ 6 * ccpLbTheta n * p n := by linarith only [ht1, ht2, ht3]
    have hB_sm : |ccpLbB m n| ≤ 1 / 4 := hB_le.trans (by linarith only [hθp_sm])
    have hcB_pos : 0 < ccpLbC m n + ccpLbB m n := by
      linarith only [(abs_le.mp hB_sm).1, hc_half]
    exact ⟨by linarith only [hcB_pos, hθp], by linarith only [hcB_pos], hA_nn, hA_le, hB_le⟩
  have hB_zero : Tendsto (ccpLbB m) atTop (𝓝 0) :=
    squeeze_zero_norm' (hAB_bounds.mono fun _ h ↦ h.2.2.2.2)
      (by simpa only [mul_zero, mul_assoc] using hθp_zero.const_mul 6)
  have hGT_eq : ∀ {n : ℕ}, 2 ≤ n →
      1 / (1 + ccpLbTheta n) -
        ∫ x, Real.exp (-ccpLbTheta n * x) ∂(normalizedCompletionLaw (ccpBaseLaw n) (q n)) =
      ((1 - ccpLbC m n) * ccpLbTheta n) /
          ((ccpLbC m n + ccpLbTheta n + ccpLbB m n) * (1 + ccpLbTheta n)) -
        (ccpLbA m n * (1 + ccpLbTheta n) - ccpLbB m n) /
          ((ccpLbC m n + ccpLbTheta n + ccpLbB m n) * (1 + ccpLbTheta n)) := by
    intro n hn
    let _ := isProbabilityMeasure_ccpBaseLaw n
    have hn1 : 1 ≤ n := by omega
    have hq_mem : q n ∈ Set.Ioo (0 : ℝ) 1 := ccpResetRate_mem_Ioo hn1 hm
    obtain ⟨hc_pos, _, _, hw_mem, hc_prod⟩ := ccpLbC_mem hm hn
    clear hc_prod
    have hw_Icc : ccpLbW m n ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hw_mem.1], hw_mem.2.le⟩
    have hp_pos : 0 < p n := memSuccessProb_pos (ccpBaseLaw_singleton_zero hn1) hq_mem
    have hG_eq :
        ∫ x, Real.exp (-ccpLbTheta n * x) ∂(normalizedCompletionLaw (ccpBaseLaw n) (q n)) =
          (ccpLbC m n + ccpLbA m n) / (ccpLbC m n + ccpLbTheta n + ccpLbB m n) := by
      rw [integral_exp_neg_normalizedCompletionLaw_eq_pgf]
      rw [show Real.exp (-ccpLbTheta n / memMean (ccpBaseLaw n) (q n)) = ccpLbW m n by
        dsimp [ccpLbW, ccpLbEps]; rw [neg_div]]
      rw [pgf_memorylessCompletionLaw (ccpBaseLaw_singleton_zero hn1) hq_mem hw_Icc]
      have hpgf_u : pgf id (ccpBaseLaw n) (ccpLbW m n * (1 - q n)) = ccpLbC m n * p n := by
        rw [one_sub_ccpResetRate (by omega)]; dsimp [ccpLbC, p]
        exact (div_mul_cancel₀ _ hp_pos.ne').symm
      have h1u_eq : 1 - ccpLbW m n * (1 - q n) = q n + s n * ccpLbDelta m n := by
        rw [one_sub_ccpResetRate (by omega)]; dsimp [s, ccpLbDelta]
        have hsq : s n + q n = 1 := by
          dsimp [s, q]; rw [ccpSurvivalProb_apply, ccpResetRate_apply]
          have hnm : (n : ℝ) + (m : ℝ) ≠ 0 := by positivity
          field_simp
        linarith
      have hq_def : ccpResetRate n m = q n := rfl
      have hp_def : memSuccessProb (ccpBaseLaw n) (ccpResetRate n m) = p n := rfl
      have hs_def : ccpSurvivalProb n m = s n := rfl
      have hden_eq : 1 - ccpLbW m n + q n * ccpLbW m n * (ccpLbC m n * p n) =
          (q n * p n) * (ccpLbC m n + ccpLbTheta n + ccpLbB m n) := by
        dsimp [ccpLbB, ccpLbDelta]; rw [hq_def, hp_def]
        field_simp [hq_mem.1.ne', hp_pos.ne']; ring
      have hnum_eq : ccpLbC m n * p n * (q n + s n * ccpLbDelta m n) =
          (q n * p n) * (ccpLbC m n + ccpLbA m n) := by
        dsimp [ccpLbA]; rw [hs_def, hq_def]
        field_simp [hq_mem.1.ne']
      rw [hpgf_u, h1u_eq, hden_eq, hnum_eq]
      exact mul_div_mul_left _ _ (mul_pos hq_mem.1 hp_pos).ne'
    have hden_ne : ccpLbC m n + ccpLbTheta n + ccpLbB m n ≠ 0 := by
      have hq_def : ccpResetRate n m = q n := rfl
      have hp_def : memSuccessProb (ccpBaseLaw n) (ccpResetRate n m) = p n := rfl
      have heq : ccpLbC m n + ccpLbTheta n + ccpLbB m n =
          (ccpLbDelta m n + q n * ccpLbW m n * ccpLbC m n * p n) / (q n * p n) := by
        dsimp [ccpLbB, ccpLbDelta]; rw [hq_def, hp_def]
        field_simp [hq_mem.1.ne', hp_pos.ne']; ring
      rw [heq]
      have hδ_pos : 0 < ccpLbDelta m n := by dsimp [ccpLbDelta]; linarith only [hw_mem.2]
      exact (div_pos (add_pos hδ_pos (mul_pos (mul_pos (mul_pos hq_mem.1 hw_mem.1)
        hc_pos) hp_pos)) (mul_pos hq_mem.1 hp_pos)).ne'
    have h1θ_ne : 1 + ccpLbTheta n ≠ 0 := by dsimp [ccpLbTheta]; positivity
    rw [hG_eq]; field_simp; ring
  have hden_prod : Tendsto (fun n : ℕ ↦
      ccpLbTheta n ^ 2 / ((ccpLbC m n + ccpLbTheta n + ccpLbB m n) * (1 + ccpLbTheta n)))
      atTop (𝓝 1) := by
    have hr1 : Tendsto (fun n : ℕ ↦ (ccpLbC m n + ccpLbB m n) / ccpLbTheta n + 1)
        atTop (𝓝 1) := by
      have h := ((hc_tend_one.add hB_zero).div_atTop hθ_atTop).add
        (tendsto_const_nhds (x := (1 : ℝ)))
      rwa [zero_add] at h
    have hr2 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ccpLbTheta n + 1) atTop (𝓝 1) := by
      have h := ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hθ_atTop).add
        (tendsto_const_nhds (x := (1 : ℝ)))
      rwa [zero_add] at h
    have hinv := (hr1.mul hr2).inv₀ (by norm_num : (1 : ℝ) * 1 ≠ 0)
    rw [mul_one, inv_one] at hinv
    refine hinv.congr' (hθ_pos.mono fun n hθp ↦ ?_)
    have h1θ_ne : 1 + ccpLbTheta n ≠ 0 := by dsimp [ccpLbTheta]; positivity
    dsimp only; field_simp [hθp.ne', h1θ_ne]; ring
  have hrem_zero : Tendsto (fun n : ℕ ↦
      ((ccpLbA m n * (1 + ccpLbTheta n) - ccpLbB m n) /
        ((ccpLbC m n + ccpLbTheta n + ccpLbB m n) * (1 + ccpLbTheta n))) / |α n|)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa only [mul_zero] using hp_div_α.const_mul 8)
    filter_upwards [eventually_ge_atTop 2, hθ_pos, hα_pos, hAB_bounds]
      with n hn hθp hαp ⟨hD_pos, hD_ge, hA_nn, hA_le, hB_le⟩
    have h1θ_pos : 0 < 1 + ccpLbTheta n := by linarith
    have h1θ_ge : 1 ≤ 1 + ccpLbTheta n := by linarith
    have hterm1 : |ccpLbA m n * (1 + ccpLbTheta n)| /
        ((ccpLbC m n + ccpLbTheta n + ccpLbB m n) * (1 + ccpLbTheta n)) ≤ 2 * p n := by
      rw [abs_of_nonneg (mul_nonneg hA_nn h1θ_pos.le),
        show ccpLbA m n * (1 + ccpLbTheta n) /
            ((ccpLbC m n + ccpLbTheta n + ccpLbB m n) * (1 + ccpLbTheta n)) =
          ccpLbA m n / (ccpLbC m n + ccpLbTheta n + ccpLbB m n) by
          field_simp [h1θ_pos.ne', hD_pos.ne']]
      calc ccpLbA m n / (ccpLbC m n + ccpLbTheta n + ccpLbB m n)
          ≤ (2 * ccpLbTheta n * p n) / ccpLbTheta n :=
            div_le_div₀ (hA_nn.trans hA_le) hA_le hθp hD_ge
        _ = 2 * p n := by field_simp [hθp.ne']
    have hterm2 : |ccpLbB m n| /
        ((ccpLbC m n + ccpLbTheta n + ccpLbB m n) * (1 + ccpLbTheta n)) ≤ 6 * p n := by
      have hden_ge : ccpLbTheta n * 1 ≤
          (ccpLbC m n + ccpLbTheta n + ccpLbB m n) * (1 + ccpLbTheta n) :=
        mul_le_mul hD_ge h1θ_ge zero_le_one hD_pos.le
      calc |ccpLbB m n| / ((ccpLbC m n + ccpLbTheta n + ccpLbB m n) * (1 + ccpLbTheta n))
          ≤ (6 * ccpLbTheta n * p n) / (ccpLbTheta n * 1) :=
            div_le_div₀ ((abs_nonneg _).trans hB_le) hB_le (mul_pos hθp one_pos) hden_ge
        _ = 6 * p n := by field_simp [hθp.ne']
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hαp, abs_div,
      abs_of_pos (mul_pos hD_pos h1θ_pos)]
    have hnum : |ccpLbA m n * (1 + ccpLbTheta n) - ccpLbB m n| /
        ((ccpLbC m n + ccpLbTheta n + ccpLbB m n) * (1 + ccpLbTheta n)) ≤ 8 * p n := by
      have htri : |ccpLbA m n * (1 + ccpLbTheta n) - ccpLbB m n| ≤
          |ccpLbA m n * (1 + ccpLbTheta n)| + |ccpLbB m n| := abs_sub _ _
      calc |ccpLbA m n * (1 + ccpLbTheta n) - ccpLbB m n| /
            ((ccpLbC m n + ccpLbTheta n + ccpLbB m n) * (1 + ccpLbTheta n))
          ≤ (|ccpLbA m n * (1 + ccpLbTheta n)| + |ccpLbB m n|) /
              ((ccpLbC m n + ccpLbTheta n + ccpLbB m n) * (1 + ccpLbTheta n)) :=
            div_le_div_of_nonneg_right htri (mul_pos hD_pos h1θ_pos).le
        _ = |ccpLbA m n * (1 + ccpLbTheta n)| /
              ((ccpLbC m n + ccpLbTheta n + ccpLbB m n) * (1 + ccpLbTheta n)) +
            |ccpLbB m n| /
              ((ccpLbC m n + ccpLbTheta n + ccpLbB m n) * (1 + ccpLbTheta n)) := add_div _ _ _
        _ ≤ 8 * p n := by linarith only [hterm1, hterm2]
    exact (div_le_div_of_nonneg_right hnum hαp.le).trans_eq (mul_div_assoc _ _ _)
  have hmain_ratio : Tendsto (fun n : ℕ ↦
      (1 / (1 + ccpLbTheta n) -
        ∫ x, Real.exp (-ccpLbTheta n * x) ∂(normalizedCompletionLaw (ccpBaseLaw n) (q n))) /
        |α n|) atTop (𝓝 1) := by
    have hfirst : Tendsto (fun n : ℕ ↦
        (((1 - ccpLbC m n) * ccpLbTheta n) /
          ((ccpLbC m n + ccpLbTheta n + ccpLbB m n) * (1 + ccpLbTheta n))) / |α n|)
        atTop (𝓝 1) := by
      have h := hc1_ratio.mul hden_prod
      rw [mul_one] at h
      refine h.congr' (hθ_pos.and hα_pos |>.mono fun n ⟨hθp, hαp⟩ ↦ ?_)
      dsimp only
      rw [div_mul_div_comm, show ccpLbTheta n ^ 2 = ccpLbTheta n * ccpLbTheta n by ring,
        show (1 - ccpLbC m n) * (ccpLbTheta n * ccpLbTheta n) =
          ((1 - ccpLbC m n) * ccpLbTheta n) * ccpLbTheta n by ring,
        show ccpLbTheta n * |α n| *
            ((ccpLbC m n + ccpLbTheta n + ccpLbB m n) * (1 + ccpLbTheta n)) =
          ((ccpLbC m n + ccpLbTheta n + ccpLbB m n) * (1 + ccpLbTheta n) * |α n|) *
            ccpLbTheta n by ring,
        mul_div_mul_right _ _ hθp.ne', div_mul_eq_div_div]
    have hdiff : Tendsto (fun n : ℕ ↦
        (((1 - ccpLbC m n) * ccpLbTheta n) /
          ((ccpLbC m n + ccpLbTheta n + ccpLbB m n) * (1 + ccpLbTheta n))) / |α n| -
        ((ccpLbA m n * (1 + ccpLbTheta n) - ccpLbB m n) /
          ((ccpLbC m n + ccpLbTheta n + ccpLbB m n) * (1 + ccpLbTheta n))) / |α n|)
        atTop (𝓝 1) := by
      have h := hfirst.sub hrem_zero
      rwa [sub_zero] at h
    refine hdiff.congr' (eventually_ge_atTop 2 |>.mono fun n hn ↦ ?_)
    dsimp only; rw [hGT_eq hn]; exact (sub_div _ _ _).symm
  filter_upwards [eventually_ge_atTop 2, hθ_pos, hα_pos,
    hmain_ratio.eventually (le_mem_nhds (by linarith : 1 - ε < 1))] with n hn hθp hαp hge
  let _ := isProbabilityMeasure_ccpBaseLaw n
  have hn1 : 1 ≤ n := by omega
  have hks := abs_integral_exp_neg_normalizedCompletionLaw_sub_le_kolmogorovSmirnovDist
    (ccpBaseLaw_singleton_zero hn1) (ccpResetRate_mem_Ioo hn1 hm) hθp
  have h1 := (le_div_iff₀ hαp).mp hge
  have h2 : (1 - ε) * |α n| ≤
      |∫ x, Real.exp (-ccpLbTheta n * x) ∂(normalizedCompletionLaw (ccpBaseLaw n) (q n)) -
        1 / (1 + ccpLbTheta n)| := by
    calc (1 - ε) * |α n| ≤ 1 / (1 + ccpLbTheta n) -
          ∫ x, Real.exp (-ccpLbTheta n * x) ∂(normalizedCompletionLaw (ccpBaseLaw n) (q n)) := h1
      _ ≤ _ := by rw [abs_sub_comm]; exact le_abs_self _
  exact h2.trans hks

/-- **Theorem 6.4 (Sharp Two-Sided CCP Kolmogorov Bound)**: for fixed `m ≥ 1` and any `ε > 0`,
eventually as `n → ∞`,
`(1 - ε) * |α_n| ≤ d_K(W_n, Exp(1)) ≤ (2 + ε) * |α_n|`. -/
theorem eventually_two_sided_kolmogorovSmirnovDist_ccpCompletionLaw {m : ℕ} (hm : 1 ≤ m)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (1 - ε) * |memAlpha (ccpBaseLaw n) (ccpResetRate n m)| ≤
        kolmogorovSmirnovDist
          (normalizedCompletionLaw (ccpBaseLaw n) (ccpResetRate n m)) (expMeasure 1) ∧
      kolmogorovSmirnovDist
          (normalizedCompletionLaw (ccpBaseLaw n) (ccpResetRate n m)) (expMeasure 1) ≤
        (2 + ε) * |memAlpha (ccpBaseLaw n) (ccpResetRate n m)| := by
  let p : ℕ → ℝ := fun n ↦ memSuccessProb (ccpBaseLaw n) (ccpResetRate n m)
  let q : ℕ → ℝ := fun n ↦ ccpResetRate n m
  let α : ℕ → ℝ := fun n ↦ memAlpha (ccpBaseLaw n) (ccpResetRate n m)
  let μ : ℕ → ℝ := fun n ↦ memMean (ccpBaseLaw n) (ccpResetRate n m)
  have hp_div_α := tendsto_memSuccessProb_div_abs_memAlpha_ccpBaseLaw hm
  have hp_zero := tendsto_memSuccessProb_ccp_zero hm
  have hα_pos := eventually_abs_memAlpha_ccp_pos hm
  obtain ⟨C_m, hCm_pos, hρ_bdd⟩ := eventually_failedSecondMomentRatio_ccpBaseLaw_le hm
  have hub_ev : ∀ᶠ n : ℕ in atTop,
      kolmogorovSmirnovDist (normalizedCompletionLaw (ccpBaseLaw n) (q n)) (expMeasure 1) ≤
        (2 + ε) * |α n| := by
    have hcoeff : ∀ᶠ n : ℕ in atTop, (C_m + 4) * (p n / |α n|) ≤ ε := by
      have hlim : Tendsto (fun n ↦ (C_m + 4) * (p n / |α n|)) atTop (𝓝 0) := by
        simpa only [mul_zero] using hp_div_α.const_mul (C_m + 4)
      exact hlim.eventually (ge_mem_nhds hε)
    filter_upwards [eventually_ge_atTop 1,
      hp_zero.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      hρ_bdd, hα_pos, hcoeff] with n hn hph hρ hαp hce
    let _ := isProbabilityMeasure_ccpBaseLaw n
    have hq_mem := ccpResetRate_mem_Ioo hn hm
    have hbr := kolmogorovSmirnovDist_normalizedCompletionLaw_le_failedSecondMomentRatio
      (ccpBaseLaw_singleton_zero hn) hq_mem hph
    have hbμ := succAttemptMean_div_memMean (ccpBaseLaw_singleton_zero hn) hq_mem
    have hp_pos : 0 < p n := memSuccessProb_pos (ccpBaseLaw_singleton_zero hn) hq_mem
    have hfrac : (1 - q n) * p n / (1 - p n) ≤ 2 * p n := by
      rw [div_le_iff₀ (by linarith)]; nlinarith [hq_mem.1, hp_pos, hph]
    have hbμ_le : (∫ b : ℕ, (b : ℝ) ∂(succAttemptLaw (ccpBaseLaw n) (q n))) / μ n ≤
        2 * p n + |α n| := by
      change (∫ b : ℕ, (b : ℝ) ∂(succAttemptLaw (ccpBaseLaw n) (q n))) /
          memMean (ccpBaseLaw n) (q n) ≤ _
      rw [hbμ]; linarith [neg_le_abs (α n)]
    have hmul : (C_m + 4) * p n ≤ ε * |α n| := by
      have := mul_le_mul_of_nonneg_right hce hαp.le
      rwa [mul_assoc, div_mul_cancel₀ _ hαp.ne'] at this
    have hρp : failedSecondMomentRatio (ccpBaseLaw n) (q n) * p n ≤ C_m * p n :=
      mul_le_mul_of_nonneg_right hρ hp_pos.le
    linarith
  exact (eventually_lower_kolmogorovSmirnovDist_ccp hm hε).and hub_ev

end Papers.arxiv_2609_16566
