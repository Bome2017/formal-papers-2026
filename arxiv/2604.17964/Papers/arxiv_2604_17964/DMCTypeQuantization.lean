module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesc Molina, Albert Guillen i Fabregas,
   "Mismatch Capacity under Stochastic Decoding", arXiv:2604.17964 (v1),
   https://arxiv.org/abs/2604.17964. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_17964.DMCCCAchievability

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Empirical Type Quantization and Uniform Metric Envelopes

Formalizes explicit round-down empirical type quantization with simultaneous pointwise dominance
and `L¹` approximation error, together with uniform metric envelopes, `LM`-rate lower bounds,
type-class integrand bounds, and the `LM`-rate log-normalizer splitting identity used in Section 4.C
Observation 1 of Molina and Guillén i Fàbregas, *Mismatch Capacity under Stochastic Decoding*
(`arXiv:2604.17964v1`).

## Main declarations

- `Papers.arxiv_2604_17964.exists_empiricalType_quantization`.
- `Papers.arxiv_2604_17964.negMulLog_le_of_le_exp_neg_one`.
- `Papers.arxiv_2604_17964.exists_metric_envelope`,
  `Papers.arxiv_2604_17964.w_le_of_envelope`,
  `Papers.arxiv_2604_17964.le_w_of_envelope`.
- `Papers.arxiv_2604_17964.lmRate_ge_neg_envelope`,
  `Papers.arxiv_2604_17964.lmIntegrand_abs_le_of_typeClass`,
  `Papers.arxiv_2604_17964.lmRate_split_eq`.

## Source correspondence

In `TIT_vsub.tex`:
- Section 4.C Observation 1 (`k_n = o(\log n)` constant-composition scaling, line 673):
  quantization and uniform type-class integrand/envelope bounds supporting
  `isStochAchievableRate_of_cc_o_log_n_lm`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_17964

open scoped BigOperators ENNReal NNReal Topology
open Filter InformationTheory MeasureTheory ProbabilityTheory Set TauCeti.Probability

/-! ### Explicit round-down empirical type quantization with pointwise dominance -/

section TypeQuantization

variable {α : Type*}

private lemma pmfOfProbMeasure_empiricalMeasureOfFintype_apply [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [DecidableEq α] {m' : ℕ} (x : Fin (m' + 1) → α) (a : α) :
    (pmfOfProbMeasure (empiricalMeasureOfFintype x) a).toReal =
      ((Finset.univ.filter fun i : Fin (m' + 1) ↦ x i = a).card : ℝ) /
        ((m' + 1 : ℕ) : ℝ) := by
  rw [pmfOfProbMeasure_apply, empiricalMeasureOfFintype_apply (measurableSet_singleton a),
    Fintype.card_fin, Finset.card_filter]
  have hsum : (∑ i : Fin (m' + 1), ({a} : Set α).indicator (1 : α → ℝ≥0∞) (x i)) =
      ((∑ i : Fin (m' + 1), if x i = a then 1 else 0 : ℕ) : ℝ≥0∞) := by
    push_cast
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : x i = a <;> simp [h]
  rw [hsum, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, inv_mul_eq_div]

/-- For every `P : PMF α` on a finite nonempty discrete space and blocklength `m' + 1`, there is
an empirical type `ν ∈ empiricalTypes α m'` satisfying both multiplicative dominance
`ν(a) ≤ (1 + |α|² / (m' + 1)) P(a)` and `‖ν - P‖₁ ≤ 2 |α| / (m' + 1)`. -/
theorem exists_empiricalType_quantization [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (P : PMF α) (m' : ℕ) :
    ∃ ν ∈ empiricalTypes α m',
      (∀ a : α, (pmfOfProbMeasure ν a).toReal ≤
        (1 + (Fintype.card α : ℝ) ^ 2 / ((m' + 1 : ℕ) : ℝ)) * (P a).toReal) ∧
      (∑ a : α, |(pmfOfProbMeasure ν a).toReal - (P a).toReal|) ≤
        2 * (Fintype.card α : ℝ) / ((m' + 1 : ℕ) : ℝ) := by
  classical
  let m₁ : ℕ := m' + 1
  have hm₁_pos : (0 : ℝ) < (m₁ : ℝ) := by exact_mod_cast Nat.succ_pos m'
  obtain ⟨a₀, _, ha₀⟩ := Finset.exists_max_image Finset.univ (fun a : α ↦ (P a).toReal)
    Finset.univ_nonempty
  have ha₀_lb : (Fintype.card α : ℝ)⁻¹ ≤ (P a₀).toReal := by
    have h1 : (1 : ℝ) ≤ ∑ _a : α, (P a₀).toReal := by
      rw [← P.sum_toReal_eq_one]
      exact Finset.sum_le_sum fun a _ ↦ ha₀ a (Finset.mem_univ a)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
    exact (inv_le_iff_one_le_mul₀' (Nat.cast_pos.mpr Fintype.card_pos)).mpr h1
  let c_other : α → ℕ := fun a ↦ Nat.floor ((m₁ : ℝ) * (P a).toReal)
  let s_other : ℕ := ∑ b ∈ Finset.univ.erase a₀, c_other b
  have hc_le : ∀ a : α, (c_other a : ℝ) ≤ (m₁ : ℝ) * (P a).toReal := fun a ↦
    Nat.floor_le (mul_nonneg hm₁_pos.le ENNReal.toReal_nonneg)
  have hs_le_real : (s_other : ℝ) ≤ (m₁ : ℝ) * (1 - (P a₀).toReal) := by
    have hsum_er : (∑ b ∈ Finset.univ.erase a₀, (P b).toReal) = 1 - (P a₀).toReal := by
      have h := Finset.add_sum_erase Finset.univ (fun a : α ↦ (P a).toReal) (Finset.mem_univ a₀)
      rw [P.sum_toReal_eq_one] at h; linarith
    calc (s_other : ℝ)
        = ∑ b ∈ Finset.univ.erase a₀, (c_other b : ℝ) := by push_cast [s_other]; rfl
      _ ≤ ∑ b ∈ Finset.univ.erase a₀, (m₁ : ℝ) * (P b).toReal :=
          Finset.sum_le_sum fun b _ ↦ hc_le b
      _ = (m₁ : ℝ) * ∑ b ∈ Finset.univ.erase a₀, (P b).toReal := (Finset.mul_sum _ _ _).symm
      _ = (m₁ : ℝ) * (1 - (P a₀).toReal) := by rw [hsum_er]
  have hs_le_m1 : s_other ≤ m₁ := by
    have h1 : (s_other : ℝ) ≤ (m₁ : ℝ) :=
      hs_le_real.trans (mul_le_of_le_one_right hm₁_pos.le
        (by linarith [@ENNReal.toReal_nonneg (P a₀)]))
    exact_mod_cast h1
  let c : α → ℕ := fun a ↦ if a = a₀ then m₁ - s_other else c_other a
  have hsum_c : ∑ a : α, c a = m₁ := by
    rw [← Finset.add_sum_erase Finset.univ c (Finset.mem_univ a₀)]
    have h1 : c a₀ = m₁ - s_other := by simp [c]
    have h2 : ∑ b ∈ Finset.univ.erase a₀, c b = s_other :=
      Finset.sum_congr rfl fun b hb ↦ by simp [c, (Finset.mem_erase.mp hb).1]
    rw [h1, h2]
    exact Nat.sub_add_cancel hs_le_m1
  let e : (Σ a : α, Fin (c a)) ≃ Fin (m' + 1) :=
    Fintype.equivFinOfCardEq (by simp only [Fintype.card_sigma, Fintype.card_fin, hsum_c, m₁])
  let x : Fin (m' + 1) → α := fun i ↦ (e.symm i).1
  let ν : ProbabilityMeasure α := empiricalMeasureOfFintype x
  have hcard : ∀ a : α, (Finset.univ.filter fun i : Fin (m' + 1) ↦ x i = a).card = c a :=
    fun a ↦ by
      symm
      rw [← Fintype.card_fin (c a), ← Finset.card_univ]
      refine Finset.card_bij (fun j _ ↦ e ⟨a, j⟩) ?_ ?_ ?_
      · intro j _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [x]⟩
      · intro j₁ _ j₂ _ heq
        have hsig := e.injective heq
        exact eq_of_heq (Sigma.ext_iff.mp hsig).2
      · intro i hi
        have hxi : x i = a := (Finset.mem_filter.mp hi).2
        rcases he : e.symm i with ⟨a', j'⟩
        have ha' : a' = a := by simpa [x, he] using hxi
        subst ha'
        refine ⟨j', Finset.mem_univ _, ?_⟩
        rw [← he, e.apply_symm_apply]
  have hν_eval : ∀ a : α, (pmfOfProbMeasure ν a).toReal = (c a : ℝ) / (m₁ : ℝ) := fun a ↦ by
    rw [pmfOfProbMeasure_empiricalMeasureOfFintype_apply x a, hcard a]
  have hc_a0_ge : (P a₀).toReal ≤ (c a₀ : ℝ) / (m₁ : ℝ) := by
    have hsub_cast : (c a₀ : ℝ) = (m₁ : ℝ) - (s_other : ℝ) := by
      simp only [c, ↓reduceIte]; rw [Nat.cast_sub hs_le_m1]
    rw [le_div_iff₀ hm₁_pos, hsub_cast]
    linarith [hs_le_real]
  have hdiff_sum : (c a₀ : ℝ) / (m₁ : ℝ) - (P a₀).toReal =
      ∑ b ∈ Finset.univ.erase a₀, ((P b).toReal - (c b : ℝ) / (m₁ : ℝ)) := by
    have hc_sum : ∑ a : α, (c a : ℝ) / (m₁ : ℝ) = 1 := by
      rw [← Finset.sum_div, show ∑ a : α, (c a : ℝ) = (m₁ : ℝ) by exact_mod_cast hsum_c,
        div_self hm₁_pos.ne']
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a₀)] at hc_sum
    have hP_sum := Finset.add_sum_erase Finset.univ (fun a : α ↦ (P a).toReal)
      (Finset.mem_univ a₀)
    rw [P.sum_toReal_eq_one] at hP_sum
    rw [Finset.sum_sub_distrib]
    linarith
  have hc_other_le : ∀ b ∈ Finset.univ.erase a₀, (c b : ℝ) / (m₁ : ℝ) ≤ (P b).toReal :=
    fun b hb ↦ by
      simp only [c, (Finset.mem_erase.mp hb).1, ↓reduceIte]
      exact (div_le_iff₀ hm₁_pos).mpr (by simpa [mul_comm] using hc_le b)
  have hc_other_gap : ∀ b ∈ Finset.univ.erase a₀,
      (P b).toReal - (c b : ℝ) / (m₁ : ℝ) ≤ 1 / (m₁ : ℝ) := fun b hb ↦ by
    simp only [c, (Finset.mem_erase.mp hb).1, ↓reduceIte]
    have hlt := Nat.lt_floor_add_one ((m₁ : ℝ) * (P b).toReal)
    have h1 : (P b).toReal - (c_other b : ℝ) / (m₁ : ℝ) < 1 / (m₁ : ℝ) := by
      rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hm₁_pos]; linarith
    exact h1.le
  have ha0_gap : (c a₀ : ℝ) / (m₁ : ℝ) - (P a₀).toReal ≤ (Fintype.card α : ℝ) / (m₁ : ℝ) := by
    rw [hdiff_sum]
    calc ∑ b ∈ Finset.univ.erase a₀, ((P b).toReal - (c b : ℝ) / (m₁ : ℝ))
        ≤ ∑ _b ∈ Finset.univ.erase a₀, 1 / (m₁ : ℝ) :=
          Finset.sum_le_sum fun b hb ↦ hc_other_gap b hb
      _ = ((Finset.univ.erase a₀).card : ℝ) / (m₁ : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
      _ ≤ (Fintype.card α : ℝ) / (m₁ : ℝ) :=
          div_le_div_of_nonneg_right
            (by exact_mod_cast (Finset.card_le_univ (Finset.univ.erase a₀))) hm₁_pos.le
  refine ⟨ν, empiricalMeasureOfFintype_mem_empiricalTypes m' x, ?_, ?_⟩
  · intro a
    rw [hν_eval a]
    by_cases ha : a = a₀
    · rw [ha]
      have hcard_mul : (Fintype.card α : ℝ) / (m₁ : ℝ) ≤
          ((Fintype.card α : ℝ) ^ 2 / (m₁ : ℝ)) * (P a₀).toReal := by
        calc (Fintype.card α : ℝ) / (m₁ : ℝ)
            = ((Fintype.card α : ℝ) ^ 2 / (m₁ : ℝ)) * (Fintype.card α : ℝ)⁻¹ := by
              have hcard0 : (Fintype.card α : ℝ) ≠ 0 :=
                (Nat.cast_pos.mpr Fintype.card_pos).ne'
              field_simp [hcard0]
          _ ≤ ((Fintype.card α : ℝ) ^ 2 / (m₁ : ℝ)) * (P a₀).toReal :=
              mul_le_mul_of_nonneg_left ha₀_lb (by positivity)
      dsimp only [m₁] at hcard_mul ha0_gap ⊢
      linarith
    · have hle := hc_other_le a (Finset.mem_erase.mpr ⟨ha, Finset.mem_univ a⟩)
      have h1 : (1 : ℝ) ≤ 1 + (Fintype.card α : ℝ) ^ 2 / (m₁ : ℝ) := by
        linarith [show (0 : ℝ) ≤ (Fintype.card α : ℝ) ^ 2 / (m₁ : ℝ) by positivity]
      exact hle.trans (le_mul_of_one_le_left ENNReal.toReal_nonneg h1)
  · simp_rw [hν_eval]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a₀),
      abs_of_nonneg (sub_nonneg.mpr hc_a0_ge)]
    have hsum_abs : (∑ b ∈ Finset.univ.erase a₀, |(c b : ℝ) / (m₁ : ℝ) - (P b).toReal|) =
        ∑ b ∈ Finset.univ.erase a₀, ((P b).toReal - (c b : ℝ) / (m₁ : ℝ)) :=
      Finset.sum_congr rfl fun b hb ↦ by
        rw [abs_of_nonpos (sub_nonpos.mpr (hc_other_le b hb)), neg_sub]
    rw [hsum_abs, ← hdiff_sum]
    dsimp only [m₁] at ha0_gap ⊢
    rw [mul_div_assoc]
    linarith

end TypeQuantization

/-! ### Uniform metric envelopes, `negMulLog` monotonicity, and type-class LM bounds -/

section MetricEnvelopes

variable {X Y : Type*}

private lemma monotoneOn_negMulLog_Icc_exp_neg_one :
    MonotoneOn Real.negMulLog (Set.Icc 0 (Real.exp (-1))) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.exp (-1)))
    Real.continuous_negMulLog.continuousOn ?_ ?_
  · rw [interior_Icc]
    exact fun x hx ↦ (Real.hasDerivAt_negMulLog hx.1.ne').differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro x hx
    rw [(Real.hasDerivAt_negMulLog hx.1.ne').deriv]
    have hlog : Real.log x ≤ -1 := by
      calc Real.log x ≤ Real.log (Real.exp (-1)) := Real.log_le_log hx.1 hx.2.le
        _ = -1 := Real.log_exp (-1)
    linarith

/-- Monotonicity of `Real.negMulLog` on `[0, exp (-1)]`. -/
theorem negMulLog_le_of_le_exp_neg_one {p δ : ℝ} (hp : 0 ≤ p) (hpδ : p ≤ δ)
    (hδ : δ ≤ Real.exp (-1)) : Real.negMulLog p ≤ Real.negMulLog δ :=
  monotoneOn_negMulLog_Icc_exp_neg_one ⟨hp, hpδ.trans hδ⟩ ⟨hp.trans hpδ, hδ⟩ hpδ

/-- Positive lower and finite upper envelopes `(m_q, M_q)` for a metric `q` positive on
the support of `W`, normalized so `0 < m_q ≤ 1 ≤ M_q`. -/
theorem exists_metric_envelope [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    (W : DiscreteChannel X Y) (q : StochasticMetric X Y)
    (hq_pos : ∀ x y, W x y ≠ 0 → 0 < q x y) :
    ∃ (m_q M_q : ℝ), 0 < m_q ∧ m_q ≤ 1 ∧ 1 ≤ M_q ∧
      (∀ x y, (q x y : ℝ) ≤ M_q) ∧ (∀ x y, W x y ≠ 0 → m_q ≤ (q x y : ℝ)) := by
  let _ : Fintype X := Fintype.ofFinite X
  let _ : Fintype Y := Fintype.ofFinite Y
  let x₀ : X := Classical.arbitrary X
  obtain ⟨y₀, hy₀⟩ := (W x₀).support_nonempty
  have hq0_pos : 0 < q x₀ y₀ := hq_pos x₀ y₀ hy₀
  let q_max : ℝ≥0 := Finset.univ.sup' Finset.univ_nonempty fun p : X × Y ↦ q p.1 p.2
  have hq_max_pos : 0 < q_max :=
    hq0_pos.trans_le (Finset.le_sup' (fun p : X × Y ↦ q p.1 p.2) (Finset.mem_univ (x₀, y₀)))
  let q_eff : X × Y → ℝ≥0 := fun p ↦ if W p.1 p.2 = 0 then q_max else q p.1 p.2
  let q_min : ℝ≥0 := Finset.univ.inf' Finset.univ_nonempty q_eff
  have hq_min_pos : 0 < q_min :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun p _ ↦ by
      dsimp only [q_eff]
      split_ifs with h
      · exact hq_max_pos
      · exact hq_pos p.1 p.2 h
  refine ⟨min (q_min : ℝ) 1, max (q_max : ℝ) 1, lt_min (NNReal.coe_pos.mpr hq_min_pos) zero_lt_one,
    min_le_right _ _, le_max_right _ _, fun x y ↦ ?_, fun x y hw ↦ ?_⟩
  · have hle : q x y ≤ q_max := Finset.le_sup' (fun p : X × Y ↦ q p.1 p.2) (Finset.mem_univ (x, y))
    exact (NNReal.coe_le_coe.mpr hle).trans (le_max_left _ _)
  · refine (min_le_left _ _).trans ?_
    have hle : q_min ≤ q_eff (x, y) :=
      Finset.inf'_le q_eff (Finset.mem_univ (x, y))
    have heff : q_eff (x, y) = q x y := by simp [q_eff, hw]
    exact NNReal.coe_le_coe.mpr (hle.trans_eq heff)

private lemma prodMetric_le_pow_M_q {M_q : ℝ} (_hMq : 1 ≤ M_q)
    (q : StochasticMetric X Y) (hqM : ∀ x y, (q x y : ℝ) ≤ M_q)
    (k : ℕ) (a : Fin k → X) (b : Fin k → Y) :
    (prodMetric k q a b : ℝ) ≤ M_q ^ k := by
  rw [prodMetric_apply, NNReal.coe_prod]
  calc ∏ i : Fin k, (q (a i) (b i) : ℝ)
      ≤ ∏ _i : Fin k, M_q := by
        gcongr with i _
        exact hqM (a i) (b i)
    _ = M_q ^ k := by simp

private lemma pow_m_q_le_prodMetric {m_q : ℝ} (hmq0 : 0 < m_q)
    (W : DiscreteChannel X Y) (q : StochasticMetric X Y)
    (hqm : ∀ x y, W x y ≠ 0 → m_q ≤ (q x y : ℝ))
    {k : ℕ} {a : Fin k → X} {b : Fin k → Y} (hw : dmcExtend k W a b ≠ 0) :
    m_q ^ k ≤ (prodMetric k q a b : ℝ) := by
  rw [dmcExtend_apply, PMF.pi_apply, Finset.prod_ne_zero_iff] at hw
  rw [prodMetric_apply, NNReal.coe_prod]
  calc m_q ^ k
      = ∏ _i : Fin k, m_q := by simp
    _ ≤ ∏ i : Fin k, (q (a i) (b i) : ℝ) := by
        gcongr with i hi
        exact hqm (a i) (b i) (hw i hi)

/-- Upper envelope on the tilted metric weight `(q^k(a, b))^s exp(a_fn a)`. -/
theorem w_le_of_envelope {M_q C_a : ℝ} (hMq : 1 ≤ M_q)
    (q : StochasticMetric X Y) (hqM : ∀ x y, (q x y : ℝ) ≤ M_q)
    (k : ℕ) {s : ℝ} (hs : s ∈ Set.Ioc (0 : ℝ) 1) (a_fn : (Fin k → X) → ℝ)
    (ha_fn : ∀ x, |a_fn x| ≤ C_a * (k : ℝ)) (a : Fin k → X) (b : Fin k → Y) :
    (prodMetric k q a b : ℝ) ^ s * Real.exp (a_fn a) ≤
      M_q ^ k * Real.exp (C_a * (k : ℝ)) := by
  have h1 : (prodMetric k q a b : ℝ) ^ s ≤ M_q ^ k :=
    (Real.rpow_le_rpow (NNReal.coe_nonneg _) (prodMetric_le_pow_M_q hMq q hqM k a b) hs.1.le).trans
      ((Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hMq) hs.2).trans_eq (Real.rpow_one _))
  have h2 : Real.exp (a_fn a) ≤ Real.exp (C_a * (k : ℝ)) :=
    Real.exp_le_exp.mpr (le_trans (le_abs_self _) (ha_fn a))
  exact mul_le_mul h1 h2 (Real.exp_pos _).le (pow_nonneg (zero_le_one.trans hMq) k)

/-- Lower envelope on the tilted metric weight `(q^k(a, b))^s exp(a_fn a)` on the support
of `dmcExtend k W`. -/
theorem le_w_of_envelope {m_q C_a : ℝ} (hmq0 : 0 < m_q)
    (hmq1 : m_q ≤ 1) (W : DiscreteChannel X Y) (q : StochasticMetric X Y)
    (hqm : ∀ x y, W x y ≠ 0 → m_q ≤ (q x y : ℝ))
    (k : ℕ) {s : ℝ} (hs : s ∈ Set.Ioc (0 : ℝ) 1) (a_fn : (Fin k → X) → ℝ)
    (ha_fn : ∀ x, |a_fn x| ≤ C_a * (k : ℝ)) {a : Fin k → X} {b : Fin k → Y}
    (hw : dmcExtend k W a b ≠ 0) :
    m_q ^ k * Real.exp (-(C_a * (k : ℝ))) ≤
      (prodMetric k q a b : ℝ) ^ s * Real.exp (a_fn a) := by
  have hm_pow_le1 : m_q ^ k ≤ 1 := pow_le_one₀ hmq0.le hmq1
  have hm_pow_pos : 0 < m_q ^ k := pow_pos hmq0 k
  have h1 : m_q ^ k ≤ (prodMetric k q a b : ℝ) ^ s :=
    (Real.rpow_one (m_q ^ k)).symm.le.trans
      ((Real.rpow_le_rpow_of_exponent_ge hm_pow_pos hm_pow_le1 hs.2).trans
        (Real.rpow_le_rpow hm_pow_pos.le (pow_m_q_le_prodMetric hmq0 W q hqm hw) hs.1.le))
  have h2 : Real.exp (-(C_a * (k : ℝ))) ≤ Real.exp (a_fn a) :=
    Real.exp_le_exp.mpr (abs_le.mp (ha_fn a)).1
  exact mul_le_mul h1 h2 (Real.exp_pos _).le (Real.rpow_nonneg (NNReal.coe_nonneg _) s)

/-- Uniform lower bound on `lmRate W q k P s a_fn` in terms of the metric envelope and cost
bound `C_a`. -/
theorem lmRate_ge_neg_envelope [Fintype X] [Fintype Y] {m_q M_q C_a : ℝ} (hmq0 : 0 < m_q)
    (hmq1 : m_q ≤ 1) (hMq : 1 ≤ M_q) (_hCa : 0 ≤ C_a) (W : DiscreteChannel X Y)
    (q : StochasticMetric X Y) (hqM : ∀ x y, (q x y : ℝ) ≤ M_q)
    (hqm : ∀ x y, W x y ≠ 0 → m_q ≤ (q x y : ℝ))
    {k : ℕ} (hk : 1 ≤ k) (P : PMF (Fin k → X)) {s : ℝ} (hs : s ∈ Set.Ioc (0 : ℝ) 1)
    (a_fn : (Fin k → X) → ℝ) (ha_fn : ∀ x, |a_fn x| ≤ C_a * (k : ℝ)) :
    -(Real.log M_q - Real.log m_q + 2 * C_a) ≤ lmRate W q k P s a_fn := by
  let L_hi : ℝ := Real.log M_q + C_a
  let L_lo : ℝ := -Real.log m_q + C_a
  have hL_eq : L_lo + L_hi = Real.log M_q - Real.log m_q + 2 * C_a := by
    dsimp only [L_lo, L_hi]; ring
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rw [← hL_eq, lmRate_def]
  have hsum1 : ∑ a : Fin k → X, ∑ b : Fin k → Y,
      (P a).toReal * (dmcExtend k W a b).toReal * (-(k : ℝ) * (L_lo + L_hi)) =
      -(k : ℝ) * (L_lo + L_hi) := by
    have hrow : ∀ a : Fin k → X, (∑ b : Fin k → Y,
        (P a).toReal * (dmcExtend k W a b).toReal * (-(k : ℝ) * (L_lo + L_hi))) =
        (P a).toReal * (-(k : ℝ) * (L_lo + L_hi)) := fun a ↦ by
      simp_rw [mul_assoc, ← Finset.mul_sum, ← mul_assoc, ← Finset.sum_mul,
        (dmcExtend k W a).sum_toReal_eq_one, one_mul, mul_assoc]
    simp_rw [hrow, ← Finset.sum_mul, P.sum_toReal_eq_one, one_mul]
  have hpt : ∀ (a : Fin k → X) (b : Fin k → Y),
      (P a).toReal * (dmcExtend k W a b).toReal * (-(k : ℝ) * (L_lo + L_hi)) ≤
        (P a).toReal * (dmcExtend k W a b).toReal *
          lmIntegrand P (dmcExtend k W) (prodMetric k q) s a_fn a b := fun a b ↦ by
    by_cases hjoint : P a * dmcExtend k W a b = 0
    · have htr0 : (P a).toReal * (dmcExtend k W a b).toReal = 0 := by
        rw [← ENNReal.toReal_mul, hjoint, ENNReal.toReal_zero]
      rw [htr0, zero_mul, zero_mul]
    · refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      have hw := right_ne_zero_of_mul hjoint
      let w : (Fin k → X) → (Fin k → Y) → ℝ := fun a' b' ↦
        (prodMetric k q a' b' : ℝ) ^ s * Real.exp (a_fn a')
      have hw_nn : ∀ a' b', 0 ≤ w a' b' := fun a' b' ↦
        mul_nonneg (Real.rpow_nonneg (NNReal.coe_nonneg _) s) (Real.exp_pos _).le
      have hlo_w : m_q ^ k * Real.exp (-(C_a * (k : ℝ))) ≤ w a b :=
        le_w_of_envelope hmq0 hmq1 W q hqm k hs a_fn ha_fn hw
      have hhi_D : ∑ a' : Fin k → X, (P a').toReal * w a' b ≤
          M_q ^ k * Real.exp (C_a * (k : ℝ)) := by
        calc ∑ a' : Fin k → X, (P a').toReal * w a' b
            ≤ ∑ a' : Fin k → X, (P a').toReal * (M_q ^ k * Real.exp (C_a * (k : ℝ))) :=
              Finset.sum_le_sum fun a' _ ↦ mul_le_mul_of_nonneg_left
                (w_le_of_envelope hMq q hqM k hs a_fn ha_fn a' b) ENNReal.toReal_nonneg
          _ = M_q ^ k * Real.exp (C_a * (k : ℝ)) := by
              rw [← Finset.sum_mul, P.sum_toReal_eq_one, one_mul]
      have hD_pos : 0 < ∑ a' : Fin k → X, (P a').toReal * w a' b :=
        lt_of_lt_of_le (mul_pos (ENNReal.toReal_pos (left_ne_zero_of_mul hjoint)
            (P.apply_ne_top a)) (lt_of_lt_of_le (mul_pos (pow_pos hmq0 k) (Real.exp_pos _)) hlo_w))
          (Finset.single_le_sum (f := fun a' ↦ (P a').toReal * w a' b)
            (fun a' _ ↦ mul_nonneg ENNReal.toReal_nonneg (hw_nn a' b)) (Finset.mem_univ a))
      have hnum_pos : 0 < m_q ^ k * Real.exp (-(C_a * (k : ℝ))) :=
        mul_pos (pow_pos hmq0 k) (Real.exp_pos _)
      have hden_pos : 0 < M_q ^ k * Real.exp (C_a * (k : ℝ)) :=
        mul_pos (pow_pos (zero_lt_one.trans_le hMq) k) (Real.exp_pos _)
      have hrat : (m_q ^ k * Real.exp (-(C_a * (k : ℝ)))) / (M_q ^ k * Real.exp (C_a * (k : ℝ))) ≤
          w a b / ∑ a' : Fin k → X, (P a').toReal * w a' b :=
        div_le_div₀ (hw_nn a b) hlo_w hD_pos hhi_D
      have hlog := Real.log_le_log (div_pos hnum_pos hden_pos) hrat
      have hlog_lhs : Real.log ((m_q ^ k * Real.exp (-(C_a * (k : ℝ)))) /
            (M_q ^ k * Real.exp (C_a * (k : ℝ)))) = -(k : ℝ) * (L_lo + L_hi) := by
        rw [Real.log_div hnum_pos.ne' hden_pos.ne',
          Real.log_mul (pow_pos hmq0 k).ne' (Real.exp_pos _).ne',
          Real.log_mul (pow_pos (zero_lt_one.trans_le hMq) k).ne' (Real.exp_pos _).ne',
          Real.log_pow, Real.log_pow, Real.log_exp, Real.log_exp]
        dsimp only [L_lo, L_hi]; ring
      rw [lmIntegrand_def, ite_eq_right_iff.mpr fun h ↦ absurd h hjoint]
      exact hlog_lhs ▸ hlog
  have htot := hsum1.symm.trans_le (Finset.sum_le_sum fun a _ ↦
    Finset.sum_le_sum fun b _ ↦ hpt a b)
  calc -(L_lo + L_hi) = (k : ℝ)⁻¹ * (-(k : ℝ) * (L_lo + L_hi)) := by field_simp [hk_pos.ne']
    _ ≤ (k : ℝ)⁻¹ * ∑ a : Fin k → X, ∑ b : Fin k → Y,
          (P a).toReal * (dmcExtend k W a b).toReal *
            lmIntegrand P (dmcExtend k W) (prodMetric k q) s a_fn a b :=
        mul_le_mul_of_nonneg_left htot (inv_nonneg.mpr hk_pos.le)

/-- Explicit uniform bound on `|(1/k) lmIntegrand| ≤ (log M_q - log m_q + 2 C_a) + log (m' + 1)`
for any empirical type `ν ∈ empiricalTypes (Fin k → X) m'`. -/
theorem lmIntegrand_abs_le_of_typeClass [Fintype X] {m_q M_q C_a : ℝ}
    (hmq0 : 0 < m_q) (hmq1 : m_q ≤ 1) (hMq : 1 ≤ M_q) (_hCa : 0 ≤ C_a)
    (W : DiscreteChannel X Y) (q : StochasticMetric X Y)
    (hqM : ∀ x y, (q x y : ℝ) ≤ M_q) (hqm : ∀ x y, W x y ≠ 0 → m_q ≤ (q x y : ℝ))
    {k m' : ℕ} (hk : 1 ≤ k) [MeasurableSpace (Fin k → X)] [MeasurableSingletonClass (Fin k → X)]
    {ν : ProbabilityMeasure (Fin k → X)} (hν : ν ∈ empiricalTypes (Fin k → X) m')
    {s : ℝ} (hs : s ∈ Set.Ioc (0 : ℝ) 1) (a_fn : (Fin k → X) → ℝ)
    (ha_fn : ∀ x, |a_fn x| ≤ C_a * (k : ℝ)) (a : Fin k → X) (b : Fin k → Y)
    (hjoint : pmfOfProbMeasure ν a * dmcExtend k W a b ≠ 0) :
    |(k : ℝ)⁻¹ * lmIntegrand (pmfOfProbMeasure ν) (dmcExtend k W) (prodMetric k q) s a_fn a b| ≤
      (Real.log M_q - Real.log m_q + 2 * C_a) + Real.log ((m' + 1 : ℕ) : ℝ) := by
  classical
  let ν_pmf := pmfOfProbMeasure ν
  have hνa := left_ne_zero_of_mul hjoint
  have hwb := right_ne_zero_of_mul hjoint
  obtain ⟨x_emp, hx_emp⟩ := mem_empiricalTypes_iff.mp hν
  have hνa_ge : ((m' + 1 : ℕ) : ℝ)⁻¹ ≤ (ν_pmf a).toReal := by
    have hto : (ν_pmf a).toReal =
        ((Finset.univ.filter fun i : Fin (m' + 1) ↦ x_emp i = a).card : ℝ) /
          ((m' + 1 : ℕ) : ℝ) := by
      dsimp only [ν_pmf]
      rw [← hx_emp]; exact pmfOfProbMeasure_empiricalMeasureOfFintype_apply x_emp a
    have hpos_card : 1 ≤ (Finset.univ.filter fun i : Fin (m' + 1) ↦ x_emp i = a).card := by
      by_contra h0
      have hcard0 : (Finset.univ.filter fun i : Fin (m' + 1) ↦ x_emp i = a).card = 0 := by omega
      have hν0 : (ν_pmf a).toReal = 0 := by rw [hto, hcard0]; simp
      have ha0 : ν_pmf a = 0 := ((ENNReal.toReal_eq_zero_iff _).mp hν0).resolve_right
        (ν_pmf.apply_ne_top a)
      exact hνa ha0
    rw [hto, inv_eq_one_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hpos_card) (by positivity)
  let w : (Fin k → X) → (Fin k → Y) → ℝ := fun a' b' ↦
    (prodMetric k q a' b' : ℝ) ^ s * Real.exp (a_fn a')
  have hw_nn : ∀ a' b', 0 ≤ w a' b' := fun a' b' ↦
    mul_nonneg (Real.rpow_nonneg (NNReal.coe_nonneg _) s) (Real.exp_pos _).le
  have hlo_w : m_q ^ k * Real.exp (-(C_a * (k : ℝ))) ≤ w a b :=
    le_w_of_envelope hmq0 hmq1 W q hqm k hs a_fn ha_fn hwb
  have hnum_pos : 0 < m_q ^ k * Real.exp (-(C_a * (k : ℝ))) :=
    mul_pos (pow_pos hmq0 k) (Real.exp_pos _)
  have hw_pos : 0 < w a b := lt_of_lt_of_le hnum_pos hlo_w
  have hD_lo : ((m' + 1 : ℕ) : ℝ)⁻¹ * w a b ≤ ∑ a' : Fin k → X, (ν_pmf a').toReal * w a' b :=
    (mul_le_mul_of_nonneg_right hνa_ge (hw_nn a b)).trans
      (Finset.single_le_sum (f := fun a' ↦ (ν_pmf a').toReal * w a' b)
        (fun a' _ ↦ mul_nonneg ENNReal.toReal_nonneg (hw_nn a' b)) (Finset.mem_univ a))
  have hD_hi : ∑ a' : Fin k → X, (ν_pmf a').toReal * w a' b ≤
      M_q ^ k * Real.exp (C_a * (k : ℝ)) := by
    calc ∑ a' : Fin k → X, (ν_pmf a').toReal * w a' b
        ≤ ∑ a' : Fin k → X, (ν_pmf a').toReal * (M_q ^ k * Real.exp (C_a * (k : ℝ))) :=
          Finset.sum_le_sum fun a' _ ↦ mul_le_mul_of_nonneg_left
            (w_le_of_envelope hMq q hqM k hs a_fn ha_fn a' b) ENNReal.toReal_nonneg
      _ = M_q ^ k * Real.exp (C_a * (k : ℝ)) := by
          rw [← Finset.sum_mul, ν_pmf.sum_toReal_eq_one, one_mul]
  have hD_pos : 0 < ∑ a' : Fin k → X, (ν_pmf a').toReal * w a' b :=
    lt_of_lt_of_le (mul_pos (by positivity) hw_pos) hD_lo
  have hhi_rat : w a b / (∑ a' : Fin k → X, (ν_pmf a').toReal * w a' b) ≤ ((m' + 1 : ℕ) : ℝ) := by
    rw [div_le_iff₀ hD_pos]
    calc w a b = ((m' + 1 : ℕ) : ℝ) * (((m' + 1 : ℕ) : ℝ)⁻¹ * w a b) := by
          have hm0 : ((m' + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp [hm0]
      _ ≤ ((m' + 1 : ℕ) : ℝ) * ∑ a' : Fin k → X, (ν_pmf a').toReal * w a' b :=
          mul_le_mul_of_nonneg_left hD_lo (by positivity)
  have hden_pos : 0 < M_q ^ k * Real.exp (C_a * (k : ℝ)) :=
    mul_pos (pow_pos (zero_lt_one.trans_le hMq) k) (Real.exp_pos _)
  have hlo_rat : (m_q ^ k * Real.exp (-(C_a * (k : ℝ)))) / (M_q ^ k * Real.exp (C_a * (k : ℝ))) ≤
      w a b / ∑ a' : Fin k → X, (ν_pmf a').toReal * w a' b :=
    div_le_div₀ (hw_nn a b) hlo_w hD_pos hD_hi
  have hlog_hi : Real.log (w a b / ∑ a' : Fin k → X, (ν_pmf a').toReal * w a' b) ≤
      Real.log ((m' + 1 : ℕ) : ℝ) :=
    Real.log_le_log (div_pos hw_pos hD_pos) hhi_rat
  have hlog_lo : -(k : ℝ) * (Real.log M_q - Real.log m_q + 2 * C_a) ≤
      Real.log (w a b / ∑ a' : Fin k → X, (ν_pmf a').toReal * w a' b) := by
    have hlog := Real.log_le_log (div_pos hnum_pos hden_pos) hlo_rat
    have hlhs : Real.log ((m_q ^ k * Real.exp (-(C_a * (k : ℝ)))) /
          (M_q ^ k * Real.exp (C_a * (k : ℝ)))) =
        -(k : ℝ) * (Real.log M_q - Real.log m_q + 2 * C_a) := by
      rw [Real.log_div hnum_pos.ne' hden_pos.ne',
        Real.log_mul (pow_pos hmq0 k).ne' (Real.exp_pos _).ne',
        Real.log_mul (pow_pos (zero_lt_one.trans_le hMq) k).ne' (Real.exp_pos _).ne',
        Real.log_pow, Real.log_pow, Real.log_exp, Real.log_exp]
      ring
    exact hlhs ▸ hlog
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have h1_le_k : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_inv_le : (k : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1_le_k
  have hlog_m1_nn : 0 ≤ Real.log ((m' + 1 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.succ_pos m')
  have hpos_sum : 0 ≤ Real.log M_q - Real.log m_q + 2 * C_a := by
    have hm_le : Real.log m_q ≤ 0 := Real.log_nonpos hmq0.le hmq1
    have hM_ge : 0 ≤ Real.log M_q := Real.log_nonneg hMq
    linarith
  rw [lmIntegrand_def, ite_eq_right_iff.mpr fun h ↦ absurd h hjoint, abs_le]
  constructor
  · have hmul1 := mul_le_mul_of_nonneg_left hlog_lo (inv_nonneg.mpr hk_pos.le)
    have heq : (k : ℝ)⁻¹ * (-(k : ℝ) * (Real.log M_q - Real.log m_q + 2 * C_a)) =
        -(Real.log M_q - Real.log m_q + 2 * C_a) := by field_simp [hk_pos.ne']
    linarith
  · have hmul2 := mul_le_mul_of_nonneg_left hlog_hi (inv_nonneg.mpr hk_pos.le)
    have hlog_le : (k : ℝ)⁻¹ * Real.log ((m' + 1 : ℕ) : ℝ) ≤ Real.log ((m' + 1 : ℕ) : ℝ) := by
      simpa using mul_le_mul_of_nonneg_right hk_inv_le hlog_m1_nn
    linarith

/-- Splitting `(k : ℝ) * lmRate W q k P s a_fn` into the linear input expectation of
`log w(a, b)` plus the output expectation of `-log D(b)`. -/
theorem lmRate_split_eq [Fintype X] [Fintype Y] {m_q : ℝ} (hmq0 : 0 < m_q)
    (W : DiscreteChannel X Y) (q : StochasticMetric X Y)
    (hqm : ∀ x y, W x y ≠ 0 → m_q ≤ (q x y : ℝ))
    {k : ℕ} (hk : 1 ≤ k) (P : PMF (Fin k → X)) {s : ℝ} (_hs : s ∈ Set.Ioc (0 : ℝ) 1)
    (a_fn : (Fin k → X) → ℝ) :
    let w : (Fin k → X) → (Fin k → Y) → ℝ := fun a b ↦
      (prodMetric k q a b : ℝ) ^ s * Real.exp (a_fn a)
    let PY : (Fin k → Y) → ℝ := fun b ↦ ∑ a : Fin k → X, (P a).toReal * (dmcExtend k W a b).toReal
    let D : (Fin k → Y) → ℝ := fun b ↦ ∑ a' : Fin k → X, (P a').toReal * w a' b
    (k : ℝ) * lmRate W q k P s a_fn =
      (∑ a : Fin k → X, (P a).toReal * ∑ b : Fin k → Y, (dmcExtend k W a b).toReal *
          if dmcExtend k W a b = 0 then 0 else Real.log (w a b)) +
        ∑ b : Fin k → Y, if PY b = 0 then 0 else PY b * (-Real.log (D b)) := by
  intro w PY D
  have hk_ne : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk).ne'
  rw [lmRate_def, mul_inv_cancel_left₀ hk_ne]
  have hterm : ∀ (a : Fin k → X) (b : Fin k → Y),
      (P a).toReal * (dmcExtend k W a b).toReal *
        lmIntegrand P (dmcExtend k W) (prodMetric k q) s a_fn a b =
      (P a).toReal * ((dmcExtend k W a b).toReal *
          if dmcExtend k W a b = 0 then 0 else Real.log (w a b)) +
        (if PY b = 0 then 0 else ((P a).toReal * (dmcExtend k W a b).toReal) *
          (-Real.log (D b))) := fun a b ↦ by
    by_cases hjoint : P a * dmcExtend k W a b = 0
    · have htr0 : (P a).toReal * (dmcExtend k W a b).toReal = 0 := by
        rw [← ENNReal.toReal_mul, hjoint, ENNReal.toReal_zero]
      rw [lmIntegrand_of_mul_eq_zero _ _ _ _ _ hjoint, mul_zero]
      rcases mul_eq_zero.mp hjoint with hp0 | hw0
      · simp only [hp0, ENNReal.toReal_zero, zero_mul, zero_add]
        split_ifs <;> simp
      · simp only [hw0, ENNReal.toReal_zero, mul_zero]
        split_ifs <;> simp
    · have hpa := left_ne_zero_of_mul hjoint
      have hwb := right_ne_zero_of_mul hjoint
      have hpa_pos := ENNReal.toReal_pos hpa (P.apply_ne_top a)
      have hwb_pos := ENNReal.toReal_pos hwb ((dmcExtend k W a).apply_ne_top b)
      have hpy_pos : 0 < PY b :=
        lt_of_lt_of_le (mul_pos hpa_pos hwb_pos)
          (Finset.single_le_sum (f := fun a' ↦ (P a').toReal * (dmcExtend k W a' b).toReal)
            (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
            (Finset.mem_univ a))
      have hw_pos : 0 < w a b := by
        have hq_pos' : 0 < (prodMetric k q a b : ℝ) :=
          lt_of_lt_of_le (pow_pos hmq0 k) (pow_m_q_le_prodMetric hmq0 W q hqm hwb)
        exact mul_pos (Real.rpow_pos_of_pos hq_pos' s) (Real.exp_pos _)
      have hD_pos : 0 < D b :=
        lt_of_lt_of_le (mul_pos hpa_pos hw_pos)
          (Finset.single_le_sum (f := fun a' ↦ (P a').toReal * w a' b)
            (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg
              (mul_nonneg (Real.rpow_nonneg (NNReal.coe_nonneg _) s) (Real.exp_pos _).le))
            (Finset.mem_univ a))
      rw [lmIntegrand_def, ite_eq_right_iff.mpr fun h ↦ absurd h hjoint,
        ite_eq_right_iff.mpr fun h ↦ absurd h hwb,
        ite_eq_right_iff.mpr fun h ↦ absurd h hpy_pos.ne']
      change (P a).toReal * (dmcExtend k W a b).toReal * Real.log (w a b / D b) = _
      rw [Real.log_div hw_pos.ne' hD_pos.ne']
      ring
  simp_rw [hterm, Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hpy : PY b = 0
    · simp [hpy]
    · simp only [hpy, ↓reduceIte, ← Finset.sum_mul]; rfl

end MetricEnvelopes

end Papers.arxiv_2604_17964
