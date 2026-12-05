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

public import Papers.arxiv_2604_17964.DMCRates
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Mismatch Capacity Gap Counterexample (Section 4.C Observation 5)

Constructs a self-contained counterexample under standard Lean axioms showing that the
unrestricted mismatch capacity gap upper bound in Section 4.C Observation 5 fails when the
infimum is taken over all `k`-letter input distributions `P_{X^k}`.

On the noiseless binary channel `W(y | x) = 1_{y = x}` with constant unit metric `q(x, y) = 1`:
- the single-letter information capacity is `1` bit (`channelCapacity = log 2` nats),
- the stochastic mismatch capacity is `0`, so the capacity gap is `η = log 2 > 0`, yet
- any deterministic (Dirac) input `P = PMF.pure x₀` makes `metricJointPMF P W^k q^k` coincide
  with `channelJointPMF P W^k`, giving `⨅ P, k⁻¹ * D(P W^k || \widetilde{P}_{X^k Y^k}) = 0`
  for every `k ≥ 1` and `lim_{k → ∞} ⨅ P, k⁻¹ * D(...) = 0`.

## Main declarations

- `Papers.arxiv_2604_17964.obs5_mismatch_gap_inf_all_false`.

## Source correspondence

In `TIT_vsub.tex`:
- Section 4.C Observation 5 (lines 695–702): `obs5_mismatch_gap_inf_all_false` (complementing
  the repaired capacity-achieving-input bound `sub_div_klDiv_le_supExpectedMismatchRate` in
  `Papers.arxiv_2604_17964.DMCRates`).

## Formalization Notes

- Section 4.C Observation 5 (`TIT_vsub.tex`, lines 695–702) asserts
  `0 ≤ η ≤ lim_{k → ∞} inf_{P_{X^k}} k⁻¹ D(P_{X^k} W^k || \widetilde{P}_{X^k Y^k})` and
  `0 ≤ η ≤ inf_{P_{X^k}} k⁻¹ D(P_{X^k} W^k || \widetilde{P}_{X^k Y^k})` over arbitrary `k`-letter
  input distributions `P_{X^k}`. Under that unrestricted infimum, any Dirac input `δ_{x^k}`
  yields `\widetilde{P}_{X^k Y^k} = P_{X^k} W^k` and zero relative entropy, so the right-hand
  side vanishes for every `k ≥ 1` and in the limit `k → ∞`, even when `η > 0`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2604_17964

/-! ### Elementary codebook and rate helpers -/

section Helpers

private lemma log_two_pos : 0 < Real.log 2 :=
  Real.log_pos (by norm_num)

private noncomputable def equivFinPowTwo (n : ℕ) : Fin (2 ^ n) ≃ (Fin n → Bool) :=
  (Fintype.equivFinOfCardEq (by simp)).symm

private lemma codeRate_pow_two {n : ℕ} (hn : 1 ≤ n) :
    codeRate n (2 ^ n) = Real.log 2 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn)
  rw [codeRate_def, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, ← mul_assoc,
    inv_mul_cancel₀ hn0, one_mul]

private lemma liminf_codeRate_pow_two :
    Filter.liminf (fun n ↦ (codeRate n (2 ^ n) : EReal)) atTop = (Real.log 2 : EReal) := by
  have hev : ∀ᶠ n in atTop, (codeRate n (2 ^ n) : EReal) = (Real.log 2 : EReal) :=
    Filter.Eventually.mono (eventually_ge_atTop 1) fun n hn ↦ congrArg _ (codeRate_pow_two hn)
  rw [Filter.liminf_congr hev, Filter.liminf_const]

end Helpers

/-! ### Section 4.C Observation 5 (`0 ≤ η ≤ inf_{all P} D`) counterexample -/

section Obs5MismatchGap

private lemma noiselessBool_channelCapacity :
    channelCapacity (fun n ↦ dmcExtend n (fun x : Bool ↦ PMF.pure x)) = (Real.log 2 : EReal) := by
  let W : DiscreteChannel Bool Bool := fun x ↦ PMF.pure x
  let Wseq : ChannelSeq Bool Bool := fun n ↦ dmcExtend n W
  refine le_antisymm ?_ ?_
  · rw [channelCapacity_def]
    refine sSup_le ?_
    rintro _ ⟨R, hR, rfl⟩
    rw [Set.mem_ofPred_eq, isDetAchievableRate_def] at hR
    rcases hR with ⟨hR0, M, hM, C, dec, hR_lim, herr⟩
    have hev_err : ∀ᶠ n in atTop,
        detErrorProb (Wseq n) (hM n) (C n).encoder (dec n) < 1 / 2 :=
      (tendsto_order.1 herr).2 (1 / 2) (by norm_num)
    have hcard_le : ∀ n,
        (1 - detErrorProb (Wseq n) (hM n) (C n).encoder (dec n)) * (M n : ℝ) ≤
          (2 ^ n : ℝ) := fun n ↦ by
      rw [detErrorProb_def]
      have hsub : 1 - (1 - ((M n : ℝ≥0∞)⁻¹ * ∑ m : Fin (M n), ∑' y : Fin n → Bool,
          if dec n y = m then Wseq n ((C n).encoder m) y else 0).toReal) =
          ((M n : ℝ≥0∞)⁻¹ * ∑ m : Fin (M n), ∑' y : Fin n → Bool,
            if dec n y = m then Wseq n ((C n).encoder m) y else 0).toReal := by ring
      rw [hsub]
      have hrow : ∀ m : Fin (M n),
          (∑' y : Fin n → Bool, if dec n y = m then Wseq n ((C n).encoder m) y else 0) =
            if dec n ((C n).encoder m) = m then (1 : ℝ≥0∞) else 0 := fun m ↦ by
        have hdmc : Wseq n ((C n).encoder m) = PMF.pure ((C n).encoder m) := by
          ext y
          dsimp only [Wseq]
          rw [dmcExtend_apply, PMF.pi_apply]
          by_cases hy : y = (C n).encoder m
          · subst hy; simp [W]
          · rw [PMF.pure_apply]
            simp only [hy, ↓reduceIte]
            obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
            exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [W, PMF.pure_apply, hi])
        rw [hdmc, tsum_fintype, Finset.sum_eq_single ((C n).encoder m)]
        · simp
        · intro y _ hy; simp [PMF.pure_apply, hy]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      simp_rw [hrow]
      have hsum_top : (M n : ℝ≥0∞)⁻¹ * ∑ m : Fin (M n),
          (if dec n ((C n).encoder m) = m then (1 : ℝ≥0∞) else 0) ≠ ⊤ := by
        refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
        calc _ ≤ (M n : ℝ≥0∞)⁻¹ * ∑ _m : Fin (M n), (1 : ℝ≥0∞) := by
              gcongr; split_ifs <;> simp
          _ = 1 := by
              simp [ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (hM n).ne')
                (ENNReal.natCast_ne_top _)]
      rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, mul_right_comm,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (hM n).ne'), one_mul]
      let good := Finset.univ.filter fun m : Fin (M n) ↦ dec n ((C n).encoder m) = m
      have hinj : ∀ a ∈ good, ∀ b ∈ good, (C n).encoder a = (C n).encoder b → a = b :=
        fun a ha b hb hab ↦ by
          have ha' := (Finset.mem_filter.mp ha).2
          have hb' := (Finset.mem_filter.mp hb).2
          rw [← ha', ← hb', hab]
      have hcard_good : good.card ≤ 2 ^ n := by
        calc good.card = (good.image (C n).encoder).card :=
              (Finset.card_image_of_injOn hinj).symm
          _ ≤ Fintype.card (Fin n → Bool) := Finset.card_le_univ _
          _ = 2 ^ n := by simp
      have hsum_eq : (∑ m : Fin (M n),
          (if dec n ((C n).encoder m) = m then (1 : ℝ≥0∞) else 0)).toReal =
          (good.card : ℝ) := by
        have heq : ∑ m : Fin (M n), (if dec n ((C n).encoder m) = m then (1 : ℝ≥0∞) else 0) =
            (good.card : ℝ≥0∞) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [heq, ENNReal.toReal_natCast]
      rw [hsum_eq]
      exact_mod_cast hcard_good
    have hev_rate : ∀ᶠ n in atTop,
        (codeRate n (M n) : EReal) ≤
          ((Real.log 2 + (n : ℝ)⁻¹ * Real.log 2 : ℝ) : EReal) := by
      refine (hev_err.and (eventually_ge_atTop 1)).mono fun n ⟨herr_lt, hn1⟩ ↦ ?_
      have hM_le : (M n : ℝ) ≤ 2 ^ (n + 1) := by
        have h1 : (1 / 2 : ℝ) * (M n : ℝ) ≤ (2 ^ n : ℝ) := by
          have hsub : 1 / 2 ≤ 1 - detErrorProb (Wseq n) (hM n) (C n).encoder (dec n) := by
            linarith
          exact (mul_le_mul_of_nonneg_right hsub (Nat.cast_nonneg _)).trans (hcard_le n)
        have h2 : (M n : ℝ) ≤ 2 * (2 ^ n : ℝ) := by linarith
        simpa [pow_succ, mul_comm] using h2
      have hlog_le : Real.log (M n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * Real.log 2 := by
        calc Real.log (M n : ℝ) ≤ Real.log ((2 : ℝ) ^ (n + 1)) :=
              Real.log_le_log (Nat.cast_pos.mpr (hM n)) hM_le
          _ = ((n + 1 : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 (n + 1)
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      have hrate : codeRate n (M n) ≤ Real.log 2 + (n : ℝ)⁻¹ * Real.log 2 := by
        rw [codeRate_def]
        calc (n : ℝ)⁻¹ * Real.log (M n : ℝ)
            ≤ (n : ℝ)⁻¹ * (((n + 1 : ℕ) : ℝ) * Real.log 2) :=
              mul_le_mul_of_nonneg_left hlog_le (inv_nonneg.mpr hn_pos.le)
          _ = Real.log 2 + (n : ℝ)⁻¹ * Real.log 2 := by
              rw [Nat.cast_add, Nat.cast_one]
              field_simp [hn_pos.ne']
      exact EReal.coe_le_coe_iff.mpr hrate
    have hlim_le : Filter.liminf (fun n ↦ (codeRate n (M n) : EReal)) atTop ≤
        (Real.log 2 : EReal) := by
      have htend : Tendsto (fun n : ℕ ↦ ((Real.log 2 + (n : ℝ)⁻¹ * Real.log 2 : ℝ) : EReal))
          atTop (𝓝 (Real.log 2 : EReal)) := by
        have hreal : Tendsto (fun n : ℕ ↦ Real.log 2 + (n : ℝ)⁻¹ * Real.log 2)
            atTop (𝓝 (Real.log 2)) := by
          have h0 : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log 2) atTop (𝓝 0) := by
            simpa using
              (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const (Real.log 2)
          simpa using tendsto_const_nhds.add h0
        exact (continuous_coe_real_ereal.tendsto _).comp hreal
      exact (Filter.liminf_le_liminf hev_rate).trans_eq htend.liminf_eq
    exact hR_lim.trans hlim_le
  · rw [channelCapacity_def]
    refine le_sSup ⟨Real.log 2, ?_, rfl⟩
    rw [Set.mem_ofPred_eq, isDetAchievableRate_def]
    let M : ℕ → ℕ := fun n ↦ 2 ^ n
    have hM : ∀ n, 0 < M n := fun n ↦ pow_pos (by norm_num) n
    let C : ∀ n, StochasticCode Bool n (M n) := fun n ↦ ⟨equivFinPowTwo n⟩
    let dec : ∀ n, (Fin n → Bool) → Fin (M n) := fun n ↦ (equivFinPowTwo n).symm
    refine ⟨log_two_pos.le, M, hM, C, dec, liminf_codeRate_pow_two.ge, ?_⟩
    have herr0 : ∀ n, detErrorProb (Wseq n) (hM n) (C n).encoder (dec n) = 0 := fun n ↦ by
      rw [detErrorProb_def]
      have hterm : ∀ m : Fin (M n), (∑' y : Fin n → Bool,
          if dec n y = m then Wseq n ((C n).encoder m) y else 0) = 1 := fun m ↦ by
        rw [tsum_fintype, Finset.sum_eq_single ((C n).encoder m)]
        · have hdmc : Wseq n ((C n).encoder m) ((C n).encoder m) = 1 := by
            simp [Wseq, dmcExtend_apply, PMF.pi_apply, W]
          simp [C, dec, hdmc]
        · intro y _ hy
          have hdmc : Wseq n ((C n).encoder m) y = 0 := by
            dsimp only [Wseq]
            rw [dmcExtend_apply, PMF.pi_apply]
            obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
            exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [W, PMF.pure_apply, hi])
          simp [hdmc]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one]
      rw [ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (hM n).ne') (ENNReal.natCast_ne_top _),
        ENNReal.toReal_one, sub_self]
    change Tendsto (fun n ↦ detErrorProb (Wseq n) (hM n) (C n).encoder (dec n)) atTop (𝓝 0)
    simp_rw [herr0]
    exact tendsto_const_nhds

private lemma mismatchCapacity_const_one_metric (W : ChannelSeq Bool Bool) :
    mismatchCapacity W (fun _ _ _ ↦ 1) = 0 := by
  let q : MetricSeq Bool Bool := fun _ _ _ ↦ 1
  have hprob : ∀ (n M : ℕ) (hM : 0 < M) (enc : Fin M → (Fin n → Bool)),
      stochErrorProb (W n) (q n) hM enc = 1 - (M : ℝ)⁻¹ := fun n M hM enc ↦ by
    rw [stochErrorProb_def, stochCorrectProb_def]
    have hdec : ∀ m y, stochDecoderProb (q n) enc m y = (M : ℝ≥0∞)⁻¹ := fun m y ↦ by
      rw [stochDecoderProb_def, stochDecoderDenom_def]
      simp [q, Finset.sum_const, nsmul_eq_mul, one_div]
    simp_rw [hdec, ENNReal.tsum_mul_right, (W n _).tsum_coe, one_mul, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
      ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hM.ne') (ENNReal.natCast_ne_top _),
      one_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  refine le_antisymm ?_ ?_
  · rw [mismatchCapacity_def]
    refine sSup_le ?_
    rintro _ ⟨R, hR, rfl⟩
    rw [Set.mem_ofPred_eq, isStochAchievableRate_def] at hR
    rcases hR with ⟨hR0, M, hM, C, hR_lim, herr⟩
    by_contra hlt
    have hR_pos : 0 < R := not_le.mp fun h ↦ hlt (EReal.coe_le_coe_iff.mpr h)
    have hev_err : ∀ᶠ n in atTop,
        stochErrorProb (W n) (q n) (hM n) (C n).encoder < 1 / 2 :=
      (tendsto_order.1 herr).2 (1 / 2) (by norm_num)
    have hM1 : ∀ᶠ n in atTop, M n = 1 := hev_err.mono fun n hn ↦ by
      rw [hprob n (M n) (hM n) (C n).encoder] at hn
      have hinv : (1 / 2 : ℝ) < (M n : ℝ)⁻¹ := by linarith
      have hlt2 : (M n : ℝ) < 2 := by
        have hmul := mul_lt_mul_of_pos_right hinv (Nat.cast_pos.mpr (hM n))
        rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (hM n).ne')] at hmul
        linarith
      have hM_lt2 : M n < 2 := by exact_mod_cast hlt2
      have hM_pos := hM n
      omega
    have hrate0 : ∀ᶠ n in atTop, (codeRate n (M n) : EReal) = 0 := hM1.mono fun n hn ↦ by
      simp [codeRate_def, hn]
    have hlim0 : Filter.liminf (fun n ↦ (codeRate n (M n) : EReal)) atTop = 0 := by
      rw [Filter.liminf_congr hrate0, Filter.liminf_const]
    have hR0' : (R : EReal) ≤ 0 := hR_lim.trans_eq hlim0
    exact not_lt_of_ge (EReal.coe_le_coe_iff.mp hR0') hR_pos
  · rw [mismatchCapacity_def]
    refine le_sSup ⟨0, ?_, rfl⟩
    rw [Set.mem_ofPred_eq, isStochAchievableRate_def]
    refine ⟨le_rfl, fun _ ↦ 1, fun _ ↦ Nat.one_pos, fun n ↦ ⟨fun _ _ ↦ false⟩, ?_, ?_⟩
    · have h0 : ∀ n, (codeRate n 1 : EReal) = 0 := fun n ↦ by simp [codeRate_def]
      simp_rw [h0, Filter.liminf_const]; exact le_rfl
    · have herr0 : ∀ n,
          stochErrorProb (W n) (q n) Nat.one_pos (fun _ _ ↦ false) = 0 := fun n ↦ by
        rw [hprob n 1 Nat.one_pos]; norm_num
      change Tendsto (fun n ↦ stochErrorProb (W n) (q n) Nat.one_pos (fun _ _ ↦ false))
        atTop (𝓝 0)
      simp_rw [herr0]
      exact tendsto_const_nhds

/-- **Erratum 2 (Section 4.C Observation 5)**: on the noiseless binary channel with constant unit
metric, the mismatch capacity gap is `η = log 2 > 0`, whereas
`⨅ P, (1 / k) D(P W^k || \widetilde{P}) = 0` for every `k ≥ 1` (and hence also in the limit
`k → ∞`), refuting both `η ≤ ⨅ P, (1 / k) D(...)` and `η ≤ lim_{k → ∞} ⨅ P, (1 / k) D(...)`. -/
theorem obs5_mismatch_gap_inf_all_false :
    let W : DiscreteChannel Bool Bool := fun x ↦ PMF.pure x
    let q : StochasticMetric Bool Bool := fun _ _ ↦ 1
    let Wseq : ChannelSeq Bool Bool := fun n ↦ dmcExtend n W
    let qseq : MetricSeq Bool Bool := fun n ↦ prodMetric n q
    infoCapacity W = 1 ∧
      channelCapacity Wseq = (Real.log 2 : EReal) ∧
      mismatchCapacity Wseq qseq = 0 ∧
      (∀ k : ℕ, 1 ≤ k →
        ⨅ P : PMF (Fin k → Bool),
          (k : ℝ)⁻¹ * (klDiv (channelJointPMF P (dmcExtend k W)).toMeasure
            (metricJointPMF P (dmcExtend k W) (prodMetric k q)).toMeasure).toReal = 0) ∧
      Tendsto (fun k : ℕ ↦ ⨅ P : PMF (Fin k → Bool),
        (k : ℝ)⁻¹ * (klDiv (channelJointPMF P (dmcExtend k W)).toMeasure
          (metricJointPMF P (dmcExtend k W) (prodMetric k q)).toMeasure).toReal)
        atTop (𝓝 0) ∧
      let η : ℝ := infoCapacity W * Real.log 2 - (mismatchCapacity Wseq qseq).toReal
      0 < η ∧
        (∀ k : ℕ, 1 ≤ k →
          ¬ (η ≤ ⨅ P : PMF (Fin k → Bool),
            (k : ℝ)⁻¹ * (klDiv (channelJointPMF P (dmcExtend k W)).toMeasure
              (metricJointPMF P (dmcExtend k W)
                (prodMetric k q)).toMeasure).toReal)) ∧
        (∀ L : ℝ,
          Tendsto (fun k : ℕ ↦ ⨅ P : PMF (Fin k → Bool),
            (k : ℝ)⁻¹ * (klDiv (channelJointPMF P (dmcExtend k W)).toMeasure
              (metricJointPMF P (dmcExtend k W) (prodMetric k q)).toMeasure).toReal)
            atTop (𝓝 L) →
          ¬ (η ≤ L)) := by
  intro W q Wseq qseq
  have hW_bsc : W = binarySymmetricChannel 0 (le_refl 0) zero_le_one := by
    funext x
    ext y
    by_cases hy : y = x <;> simp [W, PMF.pure_apply, hy]
  have hinfo : infoCapacity W = 1 := by
    rw [hW_bsc, infoCapacity_binarySymmetricChannel, Real.qaryEntropyBase_zero, sub_zero]
  have hcap : channelCapacity Wseq = (Real.log 2 : EReal) := noiselessBool_channelCapacity
  have hqseq : qseq = fun _ _ _ ↦ 1 := by
    funext n x y
    simp [qseq, prodMetric_apply, q]
  have hmcap : mismatchCapacity Wseq qseq = 0 := by
    rw [hqseq]
    exact mismatchCapacity_const_one_metric Wseq
  have hinf : ∀ k : ℕ, 1 ≤ k →
      ⨅ P : PMF (Fin k → Bool),
        (k : ℝ)⁻¹ * (klDiv (channelJointPMF P (dmcExtend k W)).toMeasure
          (metricJointPMF P (dmcExtend k W) (prodMetric k q)).toMeasure).toReal = 0 :=
    fun k _ ↦ by
      refine le_antisymm ?_ ?_
      · have hbdd : BddBelow (Set.range fun P : PMF (Fin k → Bool) ↦
            (k : ℝ)⁻¹ * (klDiv (channelJointPMF P (dmcExtend k W)).toMeasure
              (metricJointPMF P (dmcExtend k W) (prodMetric k q)).toMeasure).toReal) :=
          ⟨0, fun _ ⟨_, hP⟩ ↦ hP ▸ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) k))
            ENNReal.toReal_nonneg⟩
        have h0 : (k : ℝ)⁻¹ *
            (klDiv (channelJointPMF (PMF.pure (fun _ : Fin k ↦ false)) (dmcExtend k W)).toMeasure
              (metricJointPMF (PMF.pure (fun _ : Fin k ↦ false)) (dmcExtend k W)
                (prodMetric k q)).toMeasure).toReal = 0 := by
          rw [metricJointPMF_pure, klDiv_self, ENNReal.toReal_zero, mul_zero]
        exact h0 ▸ ciInf_le hbdd (PMF.pure (fun _ : Fin k ↦ false))
      · exact le_ciInf fun P ↦
          mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) k)) ENNReal.toReal_nonneg
  have htend : Tendsto (fun k : ℕ ↦ ⨅ P : PMF (Fin k → Bool),
      (k : ℝ)⁻¹ * (klDiv (channelJointPMF P (dmcExtend k W)).toMeasure
        (metricJointPMF P (dmcExtend k W) (prodMetric k q)).toMeasure).toReal)
      atTop (𝓝 0) :=
    tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun k hk ↦ (hinf k hk).symm)
  refine ⟨hinfo, hcap, hmcap, hinf, htend, ?_⟩
  intro η
  have hη : η = Real.log 2 := by
    simp [η, hinfo, hmcap]
  refine ⟨hη ▸ log_two_pos, fun k hk hle ↦ ?_, fun L hL hle ↦ ?_⟩
  · rw [hη, hinf k hk] at hle
    exact not_lt_of_ge hle log_two_pos
  · have hL0 : L = 0 := tendsto_nhds_unique hL htend
    rw [hη, hL0] at hle
    exact not_lt_of_ge hle log_two_pos

end Obs5MismatchGap

end Papers.arxiv_2604_17964
