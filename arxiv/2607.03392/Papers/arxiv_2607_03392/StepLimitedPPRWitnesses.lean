module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergely Flamich, Öykü Sıla Güner, Yanxiao
   Liu, Deniz Gündüz, "Scalable Differentially Private Data Compression via Diffusion and
   Stochastic Codes", arXiv:2607.03392, https://arxiv.org/abs/2607.03392. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_03392.StepLimitedPPR

import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Probability.ProductMeasure

/-!
# Counterexample to Uniform Fixed-`λ` Codelength and Non-Vacuity Witnesses (`arXiv:2607.03392`)

Proves unconditionally under standard Lean axioms:
1. The Case-1 counterexample (`exists_localDP_no_uniform_zeta_codelength`) showing that no single
   input-independent zeta-code parameter `s > 1` can simultaneously achieve the per-input
   codelength bound `ℓ_α(x) + log₂(ℓ_α(x) + 1) + 2` across all inputs `x` (documenting the
   subtlety in Theorem 3.1 Part 2, `thm:approximate_ppr_properties`, `main.tex:1049-1057`, paired
   with the sharp fixed-`λ` repairs `stepLimitedPPR_expected_codelength_uniform` and
   `stepLimitedPPR_expected_codelength_marginal`).
2. Concrete non-degenerate joint-hypothesis non-vacuity witnesses for Theorem 3.1
   (`theorem_approximate_ppr_properties_nonvacuous`) and for the RGB DP-DiPP Laplace certificate
   (`dpDiPP_rgb_step_isLocalDP_nonvacuous`).

## Main definitions

- `Papers.arxiv_2607_03392.bernMeasure`: Bernoulli probability measure on `Bool` with parameter
  `p ∈ [0, 1]`.

## Main results

- `exists_localDP_no_uniform_zeta_codelength`: public standard-Lean-axioms counterexample to a
  uniform fixed-`λ` reading of Theorem 3.1 Part 2 (`main.tex:1049-1057`).
- `theorem_approximate_ppr_properties_nonvacuous`: joint non-vacuity witness for
  `theorem_approximate_ppr_properties` on a non-constant `Bool → Measure Bool` mechanism.
- `dpDiPP_rgb_step_isLocalDP_nonvacuous`: joint non-vacuity witness for
  `dpDiPP_rgb_step_isLocalDP` on a 3-channel RGB diffusion-Laplace step.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2607_03392

/-! ### Section 1: Elementary Bernoulli Measure API on `Bool` -/

/-- Bernoulli measure on `Bool` assigning mass `p` to `true` and `1 - p` to `false`. -/
@[expose] def bernMeasure (p : ℝ) : Measure Bool :=
  ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false

/-- For `p ∈ [0, 1]`, `bernMeasure p` is a probability measure. -/
theorem isProbabilityMeasure_bernMeasure {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (bernMeasure p) := by
  refine ⟨?_⟩
  simp only [bernMeasure, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_add hp0 (by linarith)]
  simp

private lemma bernMeasure_singleton_true {p : ℝ} :
    bernMeasure p {true} = ENNReal.ofReal p := by
  simp [bernMeasure, Measure.dirac_apply' _ (measurableSet_singleton true)]

private lemma bernMeasure_singleton_false {p : ℝ} :
    bernMeasure p {false} = ENNReal.ofReal (1 - p) := by
  simp [bernMeasure, Measure.dirac_apply' _ (measurableSet_singleton false)]

private lemma measure_bool_apply (m : Measure Bool) (S : Set Bool)
    [Decidable (true ∈ S)] [Decidable (false ∈ S)] :
    m S = (if true ∈ S then m {true} else 0) + (if false ∈ S then m {false} else 0) := by
  have hEq : S = (if true ∈ S then ({true} : Set Bool) else ∅) ∪
      (if false ∈ S then ({false} : Set Bool) else ∅) := by
    ext b; cases b
    · by_cases h : false ∈ S <;> simp [h]
    · by_cases h : true ∈ S <;> simp [h]
  have hdisj : Disjoint (if true ∈ S then ({true} : Set Bool) else ∅)
      (if false ∈ S then ({false} : Set Bool) else ∅) := by
    split_ifs <;> simp
  conv_lhs => rw [hEq]
  rw [measure_union hdisj MeasurableSet.of_discrete]
  congr 1 <;> split_ifs <;> simp

private lemma measure_bool_le_of_atoms {μ ν : Measure Bool} {C : ℝ≥0∞}
    (ht : μ {true} ≤ C * ν {true}) (hf : μ {false} ≤ C * ν {false})
    (S : Set Bool) : μ S ≤ C * ν S := by
  classical
  rw [measure_bool_apply μ S, measure_bool_apply ν S, mul_add]
  refine add_le_add ?_ ?_
  · split_ifs <;> simp [ht]
  · split_ifs <;> simp [hf]

private lemma bernMeasure_eq_withDensity {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 < q) (hq1 : q < 1) :
    bernMeasure p = (bernMeasure q).withDensity
      (fun b : Bool ↦
        if b then ENNReal.ofReal (p / q) else ENNReal.ofReal ((1 - p) / (1 - q))) := by
  refine Measure.ext fun S _ ↦ ?_
  classical
  rw [measure_bool_apply (bernMeasure p) S, measure_bool_apply ((bernMeasure q).withDensity _) S]
  have ht_val : (bernMeasure q).withDensity
      (fun b : Bool ↦ if b then ENNReal.ofReal (p / q) else ENNReal.ofReal ((1 - p) / (1 - q)))
      {true} = ENNReal.ofReal p := by
    rw [withDensity_apply _ (measurableSet_singleton true), lintegral_singleton,
      bernMeasure_singleton_true, ite_eq_left rfl, ← ENNReal.ofReal_mul (div_nonneg hp0 hq0.le),
      div_mul_cancel₀ _ hq0.ne']
  have hf_val : (bernMeasure q).withDensity
      (fun b : Bool ↦ if b then ENNReal.ofReal (p / q) else ENNReal.ofReal ((1 - p) / (1 - q)))
      {false} = ENNReal.ofReal (1 - p) := by
    rw [withDensity_apply _ (measurableSet_singleton false), lintegral_singleton,
      bernMeasure_singleton_false, ite_eq_right (by decide : false ≠ true),
      ← ENNReal.ofReal_mul (div_nonneg (by linarith) (by linarith)),
      div_mul_cancel₀ _ (sub_pos.mpr hq1).ne']
  rw [bernMeasure_singleton_true, bernMeasure_singleton_false, ht_val, hf_val]

private lemma klDiv_bernMeasure_eq {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 < q) (hq1 : q < 1) :
    InformationTheory.klDiv (bernMeasure p) (bernMeasure q) ≠ ∞ ∧
      (InformationTheory.klDiv (bernMeasure p) (bernMeasure q)).toReal =
        p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q)) := by
  have : IsProbabilityMeasure (bernMeasure p) := isProbabilityMeasure_bernMeasure hp0.le hp1.le
  have : IsProbabilityMeasure (bernMeasure q) := isProbabilityMeasure_bernMeasure hq0.le hq1.le
  let f : Bool → ℝ≥0∞ :=
    fun b ↦ if b then ENNReal.ofReal (p / q) else ENNReal.ofReal ((1 - p) / (1 - q))
  have hwd : bernMeasure p = (bernMeasure q).withDensity f :=
    bernMeasure_eq_withDensity hp0.le hp1.le hq0 hq1
  have hac : bernMeasure p ≪ bernMeasure q := by
    rw [hwd]
    exact withDensity_absolutelyContinuous _ _
  have hint : Integrable (llr (bernMeasure p) (bernMeasure q)) (bernMeasure p) :=
    Integrable.of_finite
  refine ⟨InformationTheory.klDiv_ne_top_iff.mpr ⟨hac, hint⟩, ?_⟩
  have hrn_ae : (bernMeasure p).rnDeriv (bernMeasure q) =ᵐ[bernMeasure q] f := by
    rw [hwd]
    exact Measure.rnDeriv_withDensity (bernMeasure q) (measurable_of_finite f)
  have hrn_all (b : Bool) : (bernMeasure p).rnDeriv (bernMeasure q) b = f b := by
    have hnot0 : bernMeasure q {b} ≠ 0 := by
      cases b
      · rw [bernMeasure_singleton_false]; exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
      · rw [bernMeasure_singleton_true]; exact (ENNReal.ofReal_pos.mpr hq0).ne'
    by_contra hne
    have hsub : {b} ⊆ {x : Bool | (bernMeasure p).rnDeriv (bernMeasure q) x ≠ f x} := by
      intro x hx
      rw [Set.mem_singleton_iff.mp hx]
      exact hne
    have h0 : bernMeasure q {x : Bool | (bernMeasure p).rnDeriv (bernMeasure q) x ≠ f x} = 0 :=
      ae_iff.mp hrn_ae
    exact hnot0 (le_antisymm ((measure_mono hsub).trans h0.le) zero_le)
  have hllr_t : llr (bernMeasure p) (bernMeasure q) true = Real.log (p / q) := by
    simp only [llr, hrn_all true, f, ite_true, ENNReal.toReal_ofReal (div_pos hp0 hq0).le]
  have hllr_f : llr (bernMeasure p) (bernMeasure q) false = Real.log ((1 - p) / (1 - q)) := by
    simp only [llr, hrn_all false, f, Bool.false_eq_true, ite_false,
      ENNReal.toReal_ofReal (div_pos (sub_pos.mpr hp1) (sub_pos.mpr hq1)).le]
  rw [InformationTheory.toReal_klDiv_of_measure_eq hac (by rw [measure_univ, measure_univ])]
  have hadd : ∫ b, llr (bernMeasure p) (bernMeasure q) b ∂bernMeasure p =
      (∫ b, llr (bernMeasure p) (bernMeasure q) b ∂(ENNReal.ofReal p • Measure.dirac true)) +
      (∫ b, llr (bernMeasure p) (bernMeasure q) b
        ∂(ENNReal.ofReal (1 - p) • Measure.dirac false)) := by
    have : IsFiniteMeasure (ENNReal.ofReal p • Measure.dirac true) := ⟨by simp⟩
    have : IsFiniteMeasure (ENNReal.ofReal (1 - p) • Measure.dirac false) := ⟨by simp⟩
    unfold bernMeasure
    exact integral_add_measure Integrable.of_finite Integrable.of_finite
  rw [hadd, integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    smul_eq_mul, smul_eq_mul, ENNReal.toReal_ofReal hp0.le, ENNReal.toReal_ofReal (by linarith),
    hllr_t, hllr_f]

/-! ### Section 2: Counterexample to a Uniform Fixed-`λ` Reading of Theorem 3.1 Part 2 -/

/-- **Counterexample to a uniform fixed-`λ` reading of Theorem 3.1 Part 2** (`main.tex:1049-1057`):
there exist a genuine non-constant `ε`-LDP mechanism `P : Bool → Measure Bool`, a full-support
proposal `Q : Measure Bool`, `α > 1`, and step budget `n > 0` satisfying all hypotheses of
Theorem 3.1 (`thm:approximate_ppr_properties`) such that NO single input-independent zeta-code
parameter `s > 1` achieves `E[|zetaCode s (K_n^α(x))|] ≤ ℓ_α(x) + log₂(ℓ_α(x) + 1) + 2` for
every input `x : Bool`.

This proves why an input-independent zeta code preserving Part 1's `2 α ε`-LDP and
`x`-independent decoding must tune `s` to a uniform upper bound `L ≥ sup_x ℓ_α(x)` (see
`stepLimitedPPR_expected_codelength_uniform`) or to the marginal expectation `E_X[ℓ_α(X)]` (see
`stepLimitedPPR_expected_codelength_marginal`), rather than to the input-dependent `ℓ_α(x)`. -/
theorem exists_localDP_no_uniform_zeta_codelength :
    ∃ (ε α : ℝ) (n : ℕ) (Q : Measure Bool) (_ : IsProbabilityMeasure Q)
      (P : Bool → Measure Bool),
      0 < ε ∧ 1 < α ∧ 0 < n ∧
      (∀ x : Bool, IsProbabilityMeasure (P x)) ∧
      P false ≠ P true ∧
      IsLocalDP P ε ∧
      (∀ x : Bool, InformationTheory.klDiv (P x) Q ≠ ∞) ∧
      ∀ s : ℝ, 1 < s →
        ¬ (∀ x : Bool,
            ∫ ω, ((zetaCode s (stepLimitedPPRIndex n α ((P x).rnDeriv Q)
              (fun k (p : PPRSpace Bool) ↦ p.1 k)
              (fun k p ↦ p.2.1 k) (fun k p ↦ p.2.2 k) ω)).length : ℝ)
              ∂pprMeasure Q ≤
              pprLogBound α (P x) Q + Real.logb 2 (pprLogBound α (P x) Q + 1) + 2) := by
  obtain ⟨B, hB⟩ : ∃ B : ℕ, B = 10000 := ⟨10000, rfl⟩
  have hB_gt1 : 1 < B := by omega
  have hB_real : (B : ℝ) = 10000 := by exact_mod_cast hB
  let q : ℝ := ((2 : ℝ) ^ B)⁻¹
  have h2B_pos : (0 : ℝ) < (2 : ℝ) ^ B := by positivity
  have h2B_gt2 : (2 : ℝ) < (2 : ℝ) ^ B := by
    have h1 : (2 : ℝ) ^ (1 : ℕ) < (2 : ℝ) ^ B := pow_lt_pow_right₀ one_lt_two hB_gt1
    simpa only [pow_one] using h1
  have hq_pos : 0 < q := inv_pos.mpr h2B_pos
  have hq_lt_half : q < 1 / 2 := by
    rw [one_div]
    exact inv_strictAnti₀ zero_lt_two h2B_gt2
  have hq_lt_one : q < 1 := by linarith
  let Q : Measure Bool := bernMeasure q
  let P : Bool → Measure Bool := fun x ↦ if x then bernMeasure (1 / 2) else Q
  have hQ_prob : IsProbabilityMeasure Q := isProbabilityMeasure_bernMeasure hq_pos.le hq_lt_one.le
  have hP_prob (x : Bool) : IsProbabilityMeasure (P x) := by
    cases x
    · exact hQ_prob
    · exact isProbabilityMeasure_bernMeasure (by norm_num) (by norm_num)
  let ε : ℝ := (B : ℝ) * Real.log 2
  have hε_pos : 0 < ε := mul_pos (by linarith [hB_real]) (Real.log_pos one_lt_two)
  have hexp_ε : Real.exp ε = (2 : ℝ) ^ B := by
    simp only [ε]
    rw [mul_comm, Real.exp_mul, Real.exp_log zero_lt_two, Real.rpow_natCast]
  have hldp : IsLocalDP P ε := by
    intro x x' S _
    refine measure_bool_le_of_atoms ?_ ?_ S
    · cases x <;> cases x' <;>
        simp only [P, ite_true, Bool.false_eq_true, ite_false, Q, bernMeasure_singleton_true,
          hexp_ε]
      · exact le_mul_of_one_le_left zero_le
          (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith))
      · rw [← ENNReal.ofReal_mul h2B_pos.le]
        exact ENNReal.ofReal_le_ofReal (by nlinarith [h2B_gt2, hq_lt_half])
      · rw [← ENNReal.ofReal_mul h2B_pos.le, mul_inv_cancel₀ h2B_pos.ne']
        exact ENNReal.ofReal_le_ofReal (by norm_num)
      · exact le_mul_of_one_le_left zero_le
          (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith))
    · cases x <;> cases x' <;>
        simp only [P, ite_true, Bool.false_eq_true, ite_false, Q, bernMeasure_singleton_false,
          hexp_ε]
      · exact le_mul_of_one_le_left zero_le
          (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith))
      · rw [← ENNReal.ofReal_mul h2B_pos.le]
        exact ENNReal.ofReal_le_ofReal (by nlinarith [h2B_gt2, hq_pos])
      · rw [← ENNReal.ofReal_mul h2B_pos.le]
        exact ENNReal.ofReal_le_ofReal (by nlinarith [h2B_gt2, hq_lt_half])
      · exact le_mul_of_one_le_left zero_le
          (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith))
  have hne : P false ≠ P true := by
    intro heq
    have h1 : P false {true} = P true {true} := congrArg (fun m ↦ m {true}) heq
    simp only [P, Bool.false_eq_true, ite_false, ite_true, Q, bernMeasure_singleton_true] at h1
    have h2 : q = 1 / 2 := (ENNReal.ofReal_eq_ofReal_iff hq_pos.le (by norm_num)).mp h1
    linarith
  have hkl_false : InformationTheory.klDiv (P false) Q ≠ ∞ := by
    simp only [P, Bool.false_eq_true, ite_false, InformationTheory.klDiv_self]
    exact ENNReal.zero_ne_top
  have hkl_true_pair := klDiv_bernMeasure_eq (p := 1 / 2) (q := q) (by norm_num) (by norm_num)
    hq_pos hq_lt_one
  have hkl_all (x : Bool) : InformationTheory.klDiv (P x) Q ≠ ∞ := by
    cases x
    · exact hkl_false
    · exact hkl_true_pair.1
  have hklBits_false : klDivBits (P false) Q = 0 := by
    simp only [P, Bool.false_eq_true, ite_false, klDivBits_self]
  have hklBits_true_le : klDivBits (P true) Q ≤ (B : ℝ) / 2 := by
    refine klDivBits_le_of_toReal_le ?_
    simp only [P, ite_true, Q]
    rw [hkl_true_pair.2]
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hterm1 : Real.log ((1 / 2 : ℝ) / q) ≤ (B : ℝ) * Real.log 2 := by
      have hratio : (1 / 2 : ℝ) / q ≤ (2 : ℝ) ^ B := by
        simp only [q, div_inv_eq_mul]; linarith [h2B_pos]
      calc
        Real.log ((1 / 2 : ℝ) / q) ≤ Real.log ((2 : ℝ) ^ B) :=
          Real.log_le_log (div_pos (by norm_num) hq_pos) hratio
        _ = (B : ℝ) * Real.log 2 := Real.log_pow 2 B
    have hterm2 : Real.log ((1 - 1 / 2 : ℝ) / (1 - q)) ≤ 0 :=
      Real.log_nonpos (div_nonneg (by norm_num) (by linarith))
        ((div_le_one (by linarith)).mpr (by linarith))
    nlinarith
  let α : ℝ := 4
  have hα : 1 < α := by norm_num [α]
  have hpprC_lt : pprLogConst α < 2 := by
    rw [pprLogConst_eq_of_three_le (by norm_num [α])]
    have hlog4 : Real.logb 2 (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow]
      simp
    calc
      Real.logb 2 (3.56 : ℝ) < Real.logb 2 (4 : ℝ) :=
        Real.logb_lt_logb one_lt_two (by norm_num) (by norm_num)
      _ = 2 := hlog4
  have hℓ_false_lt : pprLogBound α (P false) Q < 2 := by
    linarith [pprLogBound_sub_klDivBits α (P false) Q, hklBits_false, hpprC_lt]
  have hℓ_true_le : pprLogBound α (P true) Q ≤ (B : ℝ) / 2 + 2 := by
    linarith [pprLogBound_sub_klDivBits α (P true) Q, hklBits_true_le, hpprC_lt]
  let n : ℕ := 2 ^ (1000 * B)
  have hn : 0 < n := by positivity
  refine ⟨ε, α, n, Q, hQ_prob, P, hε_pos, hα, hn, hP_prob, hne, hldp, hkl_all, ?_⟩
  intro s hs hall
  let K_n : Bool → PPRSpace Bool → ℕ := fun x ↦
    stepLimitedPPRIndex n α ((P x).rnDeriv Q)
      (fun k p ↦ p.1 k) (fun k p ↦ p.2.1 k) (fun k p ↦ p.2.2 k)
  have hKn_meas (x : Bool) : Measurable (K_n x) :=
    measurable_stepLimitedPPRIndex n (Measure.measurable_rnDeriv (P x) Q)
      (fun k ↦ (measurable_pi_apply k).comp measurable_fst)
      (fun k ↦ (measurable_pi_apply k).comp (measurable_fst.comp measurable_snd))
      (fun k ↦ (measurable_pi_apply k).comp (measurable_snd.comp measurable_snd))
  have hlen_int (x : Bool) :
      Integrable (fun ω ↦ ((zetaCode s (K_n x ω)).length : ℝ)) (pprMeasure Q) := by
    refine Integrable.mono' (integrable_const ((zetaCode s n).length : ℝ))
      ((measurable_from_top (f := fun k : ℕ ↦ ((zetaCode s k).length : ℝ))).comp
        (hKn_meas x)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    simp only [length_zetaCode]
    exact Nat.cast_le.mpr (zetaCodeLen_mono hs
      (stepLimitedPPRIndex_lt hn α ((P x).rnDeriv Q) _ _ _ ω).le)
  -- Step 1: bound `x = false` forces `s > 65 / 64`.
  have hs_lb : (65 : ℝ) / 64 < s := by
    have hfalse_le := hall false
    have hconst_le : Real.logb 2 (1 / (s - 1)) ≤
        ∫ ω, ((zetaCode s (K_n false ω)).length : ℝ) ∂pprMeasure Q := by
      have hpt (ω : PPRSpace Bool) :
          Real.logb 2 (1 / (s - 1)) ≤ ((zetaCode s (K_n false ω)).length : ℝ) := by
        have h1 := length_zetaCode_ge hs (K_n false ω)
        have h2 : 0 ≤ s * Real.logb 2 ((K_n false ω : ℝ) + 1) :=
          mul_nonneg (by linarith) (Real.logb_nonneg one_lt_two
            (by linarith [Nat.cast_nonneg (α := ℝ) (K_n false ω)]))
        have h3 : Real.logb 2 (1 / (s - 1)) ≤ Real.logb 2 (zetaSum s) :=
          Real.logb_le_logb_of_le one_lt_two (div_pos one_pos (sub_pos.mpr hs)) (zetaSum_ge hs)
        linarith
      have hint_m := integral_mono (integrable_const _) (hlen_int false) hpt
      simpa only [integral_const, probReal_univ, one_smul] using hint_m
    have hrhs_lt6 :
        pprLogBound α (P false) Q + Real.logb 2 (pprLogBound α (P false) Q + 1) + 2 < 6 := by
      have hlog3 : Real.logb 2 (pprLogBound α (P false) Q + 1) < 2 := by
        have hlog4 : Real.logb 2 (4 : ℝ) = 2 := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow]
          simp
        calc
          Real.logb 2 (pprLogBound α (P false) Q + 1) < Real.logb 2 (4 : ℝ) :=
            Real.logb_lt_logb one_lt_two (by linarith [pprLogBound_pos hα (P false) Q])
              (by linarith)
          _ = 2 := hlog4
      linarith
    have hlog_lt6 : Real.logb 2 (1 / (s - 1)) < 6 :=
      lt_of_le_of_lt (hconst_le.trans hfalse_le) hrhs_lt6
    have hinv_lt64 : 1 / (s - 1) < (64 : ℝ) := by
      have h6 : (6 : ℝ) = Real.logb 2 (64 : ℝ) := by
        rw [show (64 : ℝ) = (2 : ℝ) ^ (6 : ℕ) by norm_num, Real.logb_pow]
        simp
      rw [h6] at hlog_lt6
      exact (Real.logb_lt_logb_iff one_lt_two (div_pos one_pos (sub_pos.mpr hs))
        (by norm_num)).mp hlog_lt6
    have hs1_pos : 0 < s - 1 := sub_pos.mpr hs
    have hmul := (div_lt_iff₀ hs1_pos).mp hinv_lt64
    linarith
  -- Step 2: TV approximation + union bound gives `P(K_n(true) ≥ 2^(B - 10)) ≥ 498 / 1000`.
  have hbudget : (2 : ℝ) ^ (pprLogBound α (P true) Q / (1 / 1000 : ℝ)) ≤ (n : ℝ) := by
    have hexp_le : pprLogBound α (P true) Q / (1 / 1000 : ℝ) ≤ ((1000 * B : ℕ) : ℝ) := by
      simp only [Nat.cast_mul, Nat.cast_ofNat]
      linarith [hB_real]
    calc
      (2 : ℝ) ^ (pprLogBound α (P true) Q / (1 / 1000 : ℝ))
        ≤ (2 : ℝ) ^ (((1000 * B : ℕ) : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two hexp_le
      _ = (n : ℝ) := by
          simp only [n, Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
  have htv : halfTvDist ((pprMeasure Q).map (fun ω ↦ ω.1 (K_n true ω))) (P true) ≤ 1 / 1000 :=
    stepLimitedPPR_halfTvDist_le_beta (hkl_all true) hα (by norm_num) hbudget
      (isPPRProcess_canonical Q)
  have hout_meas : Measurable (fun ω : PPRSpace Bool ↦ ω.1 (K_n true ω)) := by
    intro S _
    have hpre : (fun ω : PPRSpace Bool ↦ ω.1 (K_n true ω)) ⁻¹' S =
        ⋃ k : ℕ, (K_n true ⁻¹' {k}) ∩ {ω : PPRSpace Bool | ω.1 k ∈ S} := by
      ext ω; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff,
        Set.mem_singleton_iff, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ ⟨_, rfl, h⟩, fun ⟨k, hk, h⟩ ↦ hk ▸ h⟩
    rw [hpre]
    exact MeasurableSet.iUnion fun k ↦
      (hKn_meas true (measurableSet_singleton k)).inter
        (((measurable_pi_apply k).comp measurable_fst) MeasurableSet.of_discrete)
  have : IsProbabilityMeasure ((pprMeasure Q).map (fun ω ↦ ω.1 (K_n true ω))) :=
    (Measure.isProbabilityMeasure_map_iff hout_meas.aemeasurable).mpr inferInstance
  have habs := (abs_measureReal_sub_le_halfTvDist (μ := (pprMeasure Q).map
    (fun ω ↦ ω.1 (K_n true ω))) (ν := P true) (measurableSet_singleton true)).trans htv
  have hPtrue_real : (P true).real {true} = 1 / 2 := by
    simp [P, measureReal_def, bernMeasure_singleton_true]
  have hmap_true_real :
      ((pprMeasure Q).map (fun ω ↦ ω.1 (K_n true ω))).real {true} =
        (pprMeasure Q).real {ω : PPRSpace Bool | ω.1 (K_n true ω) = true} := by
    rw [map_measureReal_apply hout_meas (measurableSet_singleton true)]
    rfl
  rw [hPtrue_real, hmap_true_real] at habs
  have hprob_true_ge : (499 : ℝ) / 1000 ≤
      (pprMeasure Q).real {ω : PPRSpace Bool | ω.1 (K_n true ω) = true} := by
    have := (abs_le.mp habs).1
    linarith
  let m : ℕ := 2 ^ (B - 10)
  let E_early : Set (PPRSpace Bool) := ⋃ k ∈ Finset.range m, {ω : PPRSpace Bool | ω.1 k = true}
  have hE_early_le : (pprMeasure Q).real E_early ≤ 1 / 1024 := by
    have hcoord (k : ℕ) :
        (pprMeasure Q) {ω : PPRSpace Bool | ω.1 k = true} = ENNReal.ofReal q := by
      have : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
        ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos
      have hmp : MeasurePreserving (fun ω : PPRSpace Bool ↦ ω.1 k) (pprMeasure Q) Q :=
        (measurePreserving_eval_infinitePi (μ := fun _ : ℕ ↦ Q) k).comp
          MeasureTheory.measurePreserving_fst
      have h1 := hmp.measure_preimage (measurableSet_singleton true).nullMeasurableSet
      exact h1.trans (by simp [Q, bernMeasure_singleton_true])
    have hle_enn : (pprMeasure Q) E_early ≤ ENNReal.ofReal (1 / 1024 : ℝ) := by
      calc
        (pprMeasure Q) E_early
          ≤ ∑ k ∈ Finset.range m, (pprMeasure Q) {ω : PPRSpace Bool | ω.1 k = true} :=
            measure_biUnion_finset_le _ _
        _ = ∑ _ ∈ Finset.range m, ENNReal.ofReal q := Finset.sum_congr rfl fun k _ ↦ hcoord k
        _ = (m : ℝ≥0∞) * ENNReal.ofReal q := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ = ENNReal.ofReal ((m : ℝ) * q) := by
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg m)]
        _ = ENNReal.ofReal (1 / 1024 : ℝ) := by
            congr 1
            simp only [m, q, Nat.cast_pow, Nat.cast_ofNat]
            have hBsplit : (B - 10) + 10 = B := by omega
            rw [show ((2 : ℝ) ^ B)⁻¹ = ((2 : ℝ) ^ (B - 10) * (2 : ℝ) ^ (10 : ℕ))⁻¹ by
                rw [← pow_add, hBsplit],
              mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
            norm_num
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn
    rwa [ENNReal.toReal_ofReal (by norm_num)] at hto
  have hsub_ev : {ω : PPRSpace Bool | ω.1 (K_n true ω) = true} ⊆
      {ω : PPRSpace Bool | m ≤ K_n true ω} ∪ E_early := by
    intro ω hω
    by_cases hm : m ≤ K_n true ω
    · exact Or.inl hm
    · refine Or.inr (Set.mem_iUnion₂.mpr ⟨K_n true ω, Finset.mem_range.mpr (not_le.mp hm), hω⟩)
  have hprob_ge_m :
      (498 : ℝ) / 1000 ≤ (pprMeasure Q).real {ω : PPRSpace Bool | m ≤ K_n true ω} := by
    have h1 : (pprMeasure Q).real {ω : PPRSpace Bool | ω.1 (K_n true ω) = true} ≤
        (pprMeasure Q).real {ω : PPRSpace Bool | m ≤ K_n true ω} +
          (pprMeasure Q).real E_early :=
      (measureReal_mono hsub_ev).trans (measureReal_union_le _ _)
    linarith
  -- Step 3: lower-bound `E[|zetaCode s (K_n true)|]` and contradict `hall true`.
  have hlogm_ge : ((B - 10 : ℕ) : ℝ) ≤ Real.logb 2 ((m : ℝ) + 1) := by
    have hm_val : ((B - 10 : ℕ) : ℝ) = Real.logb 2 (m : ℝ) := by
      simp only [m, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast,
        Real.logb_rpow zero_lt_two one_lt_two.ne']
    rw [hm_val]
    exact Real.logb_le_logb_of_le one_lt_two (by positivity) (by linarith)
  have hint_lb : (s * ((B - 10 : ℕ) : ℝ)) * (498 / 1000 : ℝ) ≤
      ∫ ω, ((zetaCode s (K_n true ω)).length : ℝ) ∂pprMeasure Q := by
    have hc_pos : 0 ≤ s * ((B - 10 : ℕ) : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg _)
    have hmeas_m : MeasurableSet {ω : PPRSpace Bool | m ≤ K_n true ω} :=
      measurableSet_le measurable_const (hKn_meas true)
    have hpt (ω : PPRSpace Bool) :
        Set.indicator {ω : PPRSpace Bool | m ≤ K_n true ω}
          (fun _ ↦ s * ((B - 10 : ℕ) : ℝ)) ω ≤ ((zetaCode s (K_n true ω)).length : ℝ) := by
      by_cases hω : m ≤ K_n true ω
      · rw [Set.indicator_of_mem hω]
        have h1 := length_zetaCode_ge hs (K_n true ω)
        have h2 : 0 ≤ Real.logb 2 (zetaSum s) := Real.logb_nonneg one_lt_two (one_le_zetaSum hs)
        have h3 : Real.logb 2 ((m : ℝ) + 1) ≤ Real.logb 2 ((K_n true ω : ℝ) + 1) :=
          Real.logb_le_logb_of_le one_lt_two (by positivity)
            (by have : (m : ℝ) ≤ (K_n true ω : ℝ) := Nat.cast_le.mpr hω; linarith)
        have h4 : s * ((B - 10 : ℕ) : ℝ) ≤ s * Real.logb 2 ((K_n true ω : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left (hlogm_ge.trans h3) (by linarith)
        linarith
      · rw [Set.indicator_of_notMem hω]
        exact Nat.cast_nonneg _
    have hint_ind : Integrable (Set.indicator {ω : PPRSpace Bool | m ≤ K_n true ω}
        (fun _ ↦ s * ((B - 10 : ℕ) : ℝ))) (pprMeasure Q) :=
      (integrable_const _).indicator hmeas_m
    have hint_val : ∫ ω, Set.indicator {ω : PPRSpace Bool | m ≤ K_n true ω}
        (fun _ ↦ s * ((B - 10 : ℕ) : ℝ)) ω ∂pprMeasure Q =
        (s * ((B - 10 : ℕ) : ℝ)) * (pprMeasure Q).real {ω : PPRSpace Bool | m ≤ K_n true ω} := by
      rw [integral_indicator_const _ hmeas_m, smul_eq_mul, mul_comm]
    calc
      (s * ((B - 10 : ℕ) : ℝ)) * (498 / 1000 : ℝ)
        ≤ (s * ((B - 10 : ℕ) : ℝ)) *
            (pprMeasure Q).real {ω : PPRSpace Bool | m ≤ K_n true ω} :=
          mul_le_mul_of_nonneg_left hprob_ge_m hc_pos
      _ = ∫ ω, Set.indicator {ω : PPRSpace Bool | m ≤ K_n true ω}
            (fun _ ↦ s * ((B - 10 : ℕ) : ℝ)) ω ∂pprMeasure Q := hint_val.symm
      _ ≤ ∫ ω, ((zetaCode s (K_n true ω)).length : ℝ) ∂pprMeasure Q :=
          integral_mono hint_ind (hlen_int true) hpt
  have htrue_ub :
      pprLogBound α (P true) Q + Real.logb 2 (pprLogBound α (P true) Q + 1) + 2 < 5017 := by
    have hℓ_le : pprLogBound α (P true) Q ≤ 5002 := by linarith [hB_real]
    have hlog_lt13 : Real.logb 2 (pprLogBound α (P true) Q + 1) < 13 := by
      have h13 : (13 : ℝ) = Real.logb 2 (8192 : ℝ) := by
        rw [show (8192 : ℝ) = (2 : ℝ) ^ (13 : ℕ) by norm_num, Real.logb_pow]
        simp
      rw [h13]
      refine Real.logb_lt_logb one_lt_two ?_ ?_
      · linarith [pprLogBound_pos hα (P true) Q]
      · linarith
    linarith
  have hB10 : ((B - 10 : ℕ) : ℝ) = 9990 := by rw [hB]; norm_num
  have htrue_le := hall true
  have hbig : (5017 : ℝ) < (s * ((B - 10 : ℕ) : ℝ)) * (498 / 1000 : ℝ) := by
    rw [hB10]
    nlinarith
  linarith

/-! ### Section 3: Non-Degenerate Joint-Hypothesis Non-Vacuity Witnesses -/

/-- **Joint non-vacuity witness for `theorem_approximate_ppr_properties`**:
all hypotheses of Theorem 3.1 (non-constant `ε`-LDP mechanism `P : Bool → Measure Bool`,
full-support proposal `Q`, finite KL divergence, `α > 1`, `n > 0`, uniform upper bound `L > 0`,
and valid PPR process) are jointly inhabited, yielding non-vacuous privacy, codelength, and
total-variation conclusions. -/
theorem theorem_approximate_ppr_properties_nonvacuous :
    ∃ (ε α L : ℝ) (n : ℕ) (Q : Measure Bool) (_ : IsProbabilityMeasure Q)
      (P : Bool → Measure Bool),
      0 < ε ∧ 1 < α ∧ 0 < L ∧ 0 < n ∧
      (∀ x : Bool, IsProbabilityMeasure (P x)) ∧
      P false ≠ P true ∧
      IsLocalDP P ε ∧
      (∀ x : Bool, InformationTheory.klDiv (P x) Q ≠ ∞) ∧
      (∀ x : Bool, pprLogBound α (P x) Q ≤ L) ∧
      let K_n : Bool → PPRSpace Bool → ℕ := fun x ↦
        stepLimitedPPRIndex n α ((P x).rnDeriv Q)
          (fun k p ↦ p.1 k) (fun k p ↦ p.2.1 k) (fun k p ↦ p.2.2 k)
      let _ : MeasurableSpace (List Bool) := ⊤
      IsLocalDP (fun x ↦ (pprMeasure Q).map (fun ω ↦ zetaCode (1 + 1 / L) (K_n x ω)))
          (2 * α * ε) ∧
        (∀ x : Bool, ∫ ω, ((zetaCode (1 + 1 / L) (K_n x ω)).length : ℝ) ∂pprMeasure Q ≤
          L + Real.logb 2 (L + 1) + 2) ∧
        (∀ x : Bool, halfTvDist ((pprMeasure Q).map (fun ω ↦ ω.1 (K_n x ω))) (P x) ≤
          pprLogBound α (P x) Q / Real.logb 2 ((n : ℝ) + 1)) := by
  let Q : Measure Bool := bernMeasure (1 / 4)
  let P : Bool → Measure Bool := fun x ↦ if x then bernMeasure (1 / 2) else Q
  have hQ_prob : IsProbabilityMeasure Q :=
    isProbabilityMeasure_bernMeasure (by norm_num) (by norm_num)
  have hP_prob (x : Bool) : IsProbabilityMeasure (P x) := by
    cases x
    · exact hQ_prob
    · exact isProbabilityMeasure_bernMeasure (by norm_num) (by norm_num)
  let ε : ℝ := Real.log 2
  have hε : 0 < ε := Real.log_pos one_lt_two
  have hexp_ε : Real.exp ε = 2 := Real.exp_log zero_lt_two
  have hldp : IsLocalDP P ε := by
    intro x x' S _
    refine measure_bool_le_of_atoms ?_ ?_ S
    · cases x <;> cases x' <;>
        simp only [P, ite_true, Bool.false_eq_true, ite_false, Q, bernMeasure_singleton_true,
          hexp_ε]
      · exact le_mul_of_one_le_left zero_le
          (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num))
      · rw [← ENNReal.ofReal_mul (by norm_num)]
        exact ENNReal.ofReal_le_ofReal (by norm_num)
      · rw [← ENNReal.ofReal_mul (by norm_num)]
        exact ENNReal.ofReal_le_ofReal (by norm_num)
      · exact le_mul_of_one_le_left zero_le
          (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num))
    · cases x <;> cases x' <;>
        simp only [P, ite_true, Bool.false_eq_true, ite_false, Q, bernMeasure_singleton_false,
          hexp_ε]
      · exact le_mul_of_one_le_left zero_le
          (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num))
      · rw [← ENNReal.ofReal_mul (by norm_num)]
        exact ENNReal.ofReal_le_ofReal (by norm_num)
      · rw [← ENNReal.ofReal_mul (by norm_num)]
        exact ENNReal.ofReal_le_ofReal (by norm_num)
      · exact le_mul_of_one_le_left zero_le
          (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num))
  have hne : P false ≠ P true := by
    intro heq
    have h1 : P false {true} = P true {true} := congrArg (fun m ↦ m {true}) heq
    simp only [P, Bool.false_eq_true, ite_false, ite_true, Q, bernMeasure_singleton_true] at h1
    have h2 : (1 / 4 : ℝ) = 1 / 2 :=
      (ENNReal.ofReal_eq_ofReal_iff (by norm_num) (by norm_num)).mp h1
    norm_num at h2
  have hkl_true := klDiv_bernMeasure_eq (p := 1 / 2) (q := 1 / 4) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hkl (x : Bool) : InformationTheory.klDiv (P x) Q ≠ ∞ := by
    cases x
    · simp only [P, Bool.false_eq_true, ite_false, InformationTheory.klDiv_self]
      exact ENNReal.zero_ne_top
    · exact hkl_true.1
  have hpprC_lt : pprLogConst 2 < 4 := by
    rw [pprLogConst_eq_of_le_three (by norm_num)]
    have h2 : Real.logb 2 (3.56 : ℝ) < 2 := by
      have hlog4 : Real.logb 2 (4 : ℝ) = 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow]
        simp
      calc
        Real.logb 2 (3.56 : ℝ) < Real.logb 2 (4 : ℝ) :=
          Real.logb_lt_logb one_lt_two (by norm_num) (by norm_num)
        _ = 2 := hlog4
    linarith
  have hL_bound (x : Bool) : pprLogBound 2 (P x) Q ≤ 5 := by
    cases x
    · have h0 : pprLogBound 2 (P false) Q = pprLogConst 2 := by
        simp only [P, Bool.false_eq_true, ite_false, pprLogBound_self]
      linarith
    · have hkl_le1 : klDivBits (P true) Q ≤ 1 := by
        refine klDivBits_le_of_toReal_le ?_
        simp only [P, ite_true, Q]
        rw [hkl_true.2, one_mul]
        have h2 : Real.log ((1 / 2 : ℝ) / (1 / 4 : ℝ)) = Real.log 2 := by norm_num
        have h3 : Real.log ((1 - 1 / 2 : ℝ) / (1 - 1 / 4 : ℝ)) ≤ 0 :=
          Real.log_nonpos (by norm_num) (by norm_num)
        rw [h2]; linarith
      linarith [pprLogBound_sub_klDivBits 2 (P true) Q]
  have hthm := theorem_approximate_ppr_properties (α := 2) (n := 16) hldp hkl (by norm_num)
    (by norm_num) (isPPRProcess_canonical Q)
  refine ⟨ε, 2, 5, 16, Q, hQ_prob, P, hε, by norm_num, by norm_num, by norm_num, hP_prob, hne,
    hldp, hkl, hL_bound, ?_⟩
  exact ⟨hthm.1.2.1 (zetaCode (1 + 1 / 5)),
    fun x ↦ (hthm.2.1.2.2 5 (by norm_num) hL_bound x).2,
    hthm.2.2.1⟩

/-- **Joint non-vacuity witness for `dpDiPP_rgb_step_isLocalDP`**:
a concrete 3-channel RGB diffusion-Laplace denoising step (`γ_s = 4/5, σ_s = 3/5`,
`γ_t = 3/5, σ_t = 4/5`, `Δ_ch = 2`, `α = 2`, `n = 16`, two distinct RGB pixels `±(1, 1, 1)`)
satisfies all hypotheses of `dpDiPP_rgb_step_isLocalDP` and yields an explicit pure LDP
certificate for the step-limited PPR bitstream. -/
theorem dpDiPP_rgb_step_isLocalDP_nonvacuous :
    let γ_s : ℝ := 4 / 5
    let σ_s : ℝ := 3 / 5
    let γ_t : ℝ := 3 / 5
    let σ_t : ℝ := 4 / 5
    let b := momentMatchedLaplaceScale (posteriorStd γ_s σ_s γ_t σ_t)
    let x_t : Fin 3 → ℝ := fun _ ↦ 0
    let μ_p : Fin 3 → ℝ := fun _ ↦ 0
    let pixel : Bool → Fin 3 → ℝ := fun x _ ↦ if x then 1 else -1
    let P : Bool → Measure (Fin 3 → ℝ) := fun x ↦ Measure.pi fun c : Fin 3 ↦
      TauCeti.Probability.laplaceMeasure (posteriorMean γ_s σ_s γ_t σ_t (x_t c) (pixel x c)) b
    let Q : Measure (Fin 3 → ℝ) := Measure.pi fun c : Fin 3 ↦
      TauCeti.Probability.laplaceMeasure (μ_p c) b
    let _ : MeasurableSpace (List Bool) := ⊤
    IsProbabilityMeasure Q ∧ 0 < b ∧ pixel false ≠ pixel true ∧
      IsLocalDP
        (fun x : Bool ↦ (pprMeasure Q).map (fun ω ↦
          zetaCode 2 (stepLimitedPPRIndex 16 2 ((P x).rnDeriv Q)
            (fun k p ↦ p.1 k) (fun k p ↦ p.2.1 k) (fun k p ↦ p.2.2 k) ω)))
        (6 * 2 * Real.sqrt (2 * (snr γ_s σ_s - snr γ_t σ_t)) * 2) := by
  intro γ_s σ_s γ_t σ_t b x_t μ_p pixel P Q
  have hsnr : snr γ_t σ_t < snr γ_s σ_s :=
    (snr_lt_iff (by norm_num [σ_t]) (by norm_num [σ_s])).mpr (by norm_num [γ_s, σ_s, γ_t, σ_t])
  have hb : 0 < b := div_pos (posteriorStd_pos (by norm_num) (by norm_num) (by norm_num) hsnr)
    (Real.sqrt_pos.mpr zero_lt_two)
  have hQ_prob : IsProbabilityMeasure Q :=
    @Measure.pi.instIsProbabilityMeasure (Fin 3) (fun _ ↦ ℝ) _ _
      (fun c ↦ TauCeti.Probability.laplaceMeasure (μ_p c) b)
      (fun c ↦ TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb (μ_p c))
  have hΔ : ∀ c : Fin 3, ∀ x x' : Bool, |pixel x c - pixel x' c| ≤ 2 := by
    intro c x x'
    cases x <;> cases x' <;> norm_num [pixel]
  have hne : pixel false ≠ pixel true := by
    intro heq
    have h0 := congrFun heq 0
    norm_num [pixel] at h0
  refine ⟨hQ_prob, hb, hne, ?_⟩
  exact dpDiPP_rgb_step_isLocalDP (γ_s := γ_s) (σ_s := σ_s) (γ_t := γ_t) (σ_t := σ_t)
    (Δ_ch := 2) (α := 2) (by norm_num) (by norm_num) (by norm_num) hsnr (by norm_num)
    (by norm_num) x_t μ_p pixel hΔ (zetaCode 2) (isPPRProcess_canonical Q)

end Papers.arxiv_2607_03392
