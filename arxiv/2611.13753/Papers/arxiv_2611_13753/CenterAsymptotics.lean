module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aimin Guo, "Gaussian limits for non-cyclic
   and elementary abelian Sylow subgroups of the multiplicative group", arXiv:2611.13753 (v1),
   https://arxiv.org/abs/2611.13753v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2611_13753.Defs
public import Papers.arxiv_2611_13753.CovarianceIntegrals
public import Papers.arxiv_2611_13753.ModelMeans
public import Papers.arxiv_2611_13753.PNTPartialSum

import PaperLib.NumberTheory.EulerProduct.MeisselMertens

/-!
# Leading Center Asymptotics

Establishes the leading asymptotics of the Poisson centers `centerW`, `centerC`, and `centerB r`
(`r ≥ 2`) normalized by `log_2 x / log_3 x`:
- `centerW x / (log_2 x / log_3 x) → 1`;
- `centerC x / (log_2 x / log_3 x) → 2 log 2`;
- `centerB r x / (log_2 x / log_3 x) → 1 / (r(r - 1))`.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory ArithmeticFunction
open scoped BigOperators Topology

namespace ProbabilityTheory

section LeadingCenterAsymptotics

private lemma tendsto_tsum_prime_div_sub_one_scale {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_nn : ∀ a, 0 ≤ a → 0 ≤ f a) (hf_le1 : ∀ a, 0 ≤ a → f a ≤ 1)
    (hf_sq : ∀ a, 0 ≤ a → f a ≤ a ^ 2)
    {L_lip : ℝ} (hL_lip : 0 < L_lip)
    (hf_lip : ∀ s a, 0 ≤ s → 0 ≤ a → |f s - f a| ≤ L_lip * |s - a|)
    (hf_int : IntegrableOn (fun a : ℝ ↦ f a / a ^ 2) (Set.Ioi 0)) :
    Tendsto (fun x : ℝ ↦ (Real.iterLog 3 x / Real.iterLog 2 x) *
      ∑' q : ℕ, if q.Prime ∧ 5 ≤ q then f (Real.iterLog 2 x / ((q : ℝ) - 1)) else 0)
      atTop (𝓝 (∫ a in Set.Ioi (0 : ℝ), f a / a ^ 2)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hlim_int := tendsto_intervalIntegral_inv_Ioi_of_integrableOn hf_int
  rw [Metric.tendsto_nhds] at hlim_int
  have hf0 : ∀ᶠ p : ℝ × ℝ in (𝓝[>] 0) ×ˢ atTop,
      dist (∫ a in (1 / p.2)..(1 / p.1), f a / a ^ 2)
        (∫ a in Set.Ioi (0 : ℝ), f a / a ^ 2) < ε / 5 := hlim_int (ε / 5) (by positivity)
  have hf1 : ∀ᶠ p : ℝ × ℝ in (𝓝[>] 0) ×ˢ atTop, p.1 ∈ Set.Ioi (0 : ℝ) :=
    tendsto_fst.eventually eventually_mem_nhdsWithin
  have hf2 : ∀ᶠ p : ℝ × ℝ in (𝓝[>] 0) ×ˢ atTop, p.1 < min 1 (ε / 15) :=
    tendsto_fst.eventually (nhdsWithin_le_nhds (Iio_mem_nhds (by positivity)))
  have hf3 : ∀ᶠ p : ℝ × ℝ in (𝓝[>] 0) ×ˢ atTop, max 4 (160 / ε) < p.2 :=
    tendsto_snd.eventually (eventually_gt_atTop (max 4 (160 / ε)))
  obtain ⟨⟨α, β⟩, h1, hα_pos, hα_sm, hβ_big⟩ :=
    Filter.Eventually.exists (hf0.and (hf1.and (hf2.and hf3)))
  have hα_pos' : 0 < α := hα_pos
  have hα_lt1 : α < 1 := hα_sm.trans_le (min_le_left _ _)
  have hα_eps : α < ε / 15 := hα_sm.trans_le (min_le_right _ _)
  have hβ_gt4 : 4 < β := (le_max_left _ _).trans_lt hβ_big
  have hαβ : α < β := hα_lt1.trans (by linarith)
  have hPNT_int := tendsto_sum_primes_Ioc_div_log_eq_integral hα_pos' hαβ hf_cont.continuousOn
  have h_lip_bd : Tendsto (fun x : ℝ ↦
      (2 * L_lip / (α ^ 2 * Real.iterLog 2 x)) * (2 * β)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ (1 : ℝ) / Real.iterLog 2 x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_iterLog_atTop 2)
    have h := h1.const_mul (4 * L_lip * β / α ^ 2)
    rw [mul_zero] at h
    refine h.congr' (Eventually.of_forall fun x ↦ by ring)
  have hQ_small_lim := tendsto_primeCounting_scale_mul_iterLog hα_pos'
  have hQ_mid_lim := tendsto_primeCounting_scale_mul_iterLog (by linarith : 0 < β)
  filter_upwards [
    (Real.tendsto_iterLog_atTop 2).eventually_ge_atTop (max β (Real.exp 1 / β)),
    (Real.tendsto_iterLog_atTop 2).eventually_ge_atTop (5 / α),
    (Real.tendsto_iterLog_atTop 3).eventually_ge_atTop 1,
    (Metric.tendsto_nhds.mp hPNT_int) (ε / 5) (by positivity),
    (tendsto_order.mp h_lip_bd).2 (ε / 5) (by positivity),
    (tendsto_order.mp hQ_small_lim).2 (2 * α) (by linarith),
    (tendsto_order.mp hQ_mid_lim).2 (2 * β) (by linarith)]
    with x hl2_geβ hl2_ge5α hl3_ge1 hPNT_err hLip_err hS_bd hM_bd
  let L2 := Real.iterLog 2 x
  let L3 := Real.iterLog 3 x
  have hl2_geβ' : β ≤ L2 := (le_max_left _ _).trans hl2_geβ
  have hl2_pos : 0 < L2 := lt_of_lt_of_le (by positivity) hl2_geβ'
  have hl3_pos : 0 < L3 := lt_of_lt_of_le one_pos hl3_ge1
  have h5_le_αL2 : 5 ≤ α * L2 := (div_le_iff₀' hα_pos').mp hl2_ge5α
  let term : ℕ → ℝ := fun q ↦ if q.Prime ∧ 5 ≤ q then f (L2 / ((q : ℝ) - 1)) else 0
  have hsumm : Summable term := by
    refine Summable.of_nonneg_of_le (fun q ↦ by
      dsimp [term]; split_ifs with hq
      · exact hf_nn _ (div_nonneg hl2_pos.le
          (sub_nonneg.mpr (Nat.one_le_cast.mpr (by have := hq.2; omega))))
      · rfl) (fun q ↦ ?_) ((EulerProduct.summable_prime_gt_one_div_sq 4).mul_left (4 * L2 ^ 2))
    dsimp [term]
    by_cases hq : q.Prime ∧ 5 ≤ q
    · simp only [hq]
      have hq5 : (5 : ℝ) ≤ q := by exact_mod_cast hq.2
      have hqgt4 : (4 : ℝ) < q := by linarith
      simp only [hqgt4, and_self, ite_true]
      have ha : 0 ≤ L2 / ((q : ℝ) - 1) := div_nonneg hl2_pos.le (by linarith)
      calc f (L2 / ((q : ℝ) - 1)) ≤ (L2 / ((q : ℝ) - 1)) ^ 2 := hf_sq _ ha
        _ ≤ (2 * L2 / (q : ℝ)) ^ 2 :=
            pow_le_pow_left₀ ha
              (by rw [div_le_div_iff₀ (by linarith) (by positivity)]; nlinarith) 2
        _ = 4 * L2 ^ 2 * (1 / (q : ℝ) ^ 2) := by ring
    · simp only [hq, ↓reduceIte]; positivity
  let Q_lo := (Nat.primesLE ⌊α * L2⌋₊).filter (fun q : ℕ ↦ 5 ≤ q ∧ (q : ℝ) < α * L2)
  let Q_band := (Nat.primesLE ⌊β * L2⌋₊).filter (fun q : ℕ ↦ α * L2 ≤ (q : ℝ))
  have hQ_disj : Disjoint Q_lo Q_band := by
    rw [Finset.disjoint_left]
    intro q h1 h2; linarith [(Finset.mem_filter.mp h1).2.2, (Finset.mem_filter.mp h2).2]
  have htsum_split : (∑' q : ℕ, term q) =
      (∑ q ∈ Q_lo, term q) + (∑ q ∈ Q_band, term q) +
        ∑' q : ℕ, if q.Prime ∧ β * L2 < (q : ℝ) then term q else 0 := by
    have hsplit1 := (hsumm.sum_add_tsum_compl (s := Q_lo ∪ Q_band)).symm
    have heq_compl : (fun q : ℕ ↦ if q ∈ Q_lo ∪ Q_band then 0 else term q) =
        fun q : ℕ ↦ if q.Prime ∧ β * L2 < (q : ℝ) then term q else 0 := by
      funext q
      by_cases hm : q ∈ Q_lo ∪ Q_band
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hm h]
        rcases Finset.mem_union.mp hm with h1 | h2
        · have hlt : (q : ℝ) < β * L2 := (Finset.mem_filter.mp h1).2.2.trans
            (mul_lt_mul_of_pos_right hαβ hl2_pos)
          simp [hlt.not_gt]
        · have hle : (q : ℝ) ≤ β * L2 := (Nat.le_floor_iff (by positivity)).mp
            (Nat.mem_primesLE.mp (Finset.mem_filter.mp h2).1).1
          simp [hle.not_gt]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm]
        by_cases hqp5 : q.Prime ∧ 5 ≤ q
        · have hgt : β * L2 < (q : ℝ) := by
            by_contra hle
            have hq_le : (q : ℝ) ≤ β * L2 := not_lt.mp hle
            rcases lt_or_ge (q : ℝ) (α * L2) with hlt_α | hge_α
            · exact hm (Finset.mem_union_left _ (Finset.mem_filter.mpr
                ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor hlt_α.le, hqp5.1⟩, hqp5.2, hlt_α⟩))
            · exact hm (Finset.mem_union_right _ (Finset.mem_filter.mpr
                ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor hq_le, hqp5.1⟩, hge_α⟩))
          simp [hqp5, hgt]
        · simp [term, hqp5]
    rw [hsplit1, Finset.sum_union hQ_disj]
    congr 1
    rw [tsum_subtype ((↑(Q_lo ∪ Q_band) : Set ℕ)ᶜ) term]
    refine tsum_congr fun q ↦ ?_
    rw [← congr_fun heq_compl q, Set.indicator_apply]
    by_cases hm : q ∈ Q_lo ∪ Q_band
    · simp only [Set.mem_compl_iff, Finset.mem_coe, hm, not_true_eq_false, ↓reduceIte]
    · simp only [Set.mem_compl_iff, Finset.mem_coe, hm, not_false_eq_true, ↓reduceIte]
  have hlo_bd : (L3 / L2) * |∑ q ∈ Q_lo, term q| < ε / 5 := by
    have hcard : (Q_lo.card : ℝ) ≤ Nat.primeCounting ⌊α * L2⌋₊ := by
      rw [← Nat.primesLE_card_eq_primeCounting]
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    have hsum : |∑ q ∈ Q_lo, term q| ≤ (Q_lo.card : ℝ) := by
      rw [abs_of_nonneg (Finset.sum_nonneg fun q _ ↦ by
        dsimp [term]; split_ifs with hq
        · exact hf_nn _ (div_nonneg hl2_pos.le
            (sub_nonneg.mpr (by exact_mod_cast (by have := hq.2; omega : 1 ≤ q))))
        · rfl)]
      calc ∑ q ∈ Q_lo, term q ≤ ∑ _q ∈ Q_lo, (1 : ℝ) := Finset.sum_le_sum fun q hq ↦ by
            have hq5 := (Finset.mem_filter.mp hq).2.1
            have hqp := Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hq).1
            dsimp [term]; simp only [hqp, hq5, and_self, ↓reduceIte]
            exact hf_le1 _ (div_nonneg hl2_pos.le
              (sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ q))))
        _ = (Q_lo.card : ℝ) := by simp
    calc (L3 / L2) * |∑ q ∈ Q_lo, term q|
        ≤ (L3 / L2) * (Q_lo.card : ℝ) :=
          mul_le_mul_of_nonneg_left hsum (div_nonneg hl3_pos.le hl2_pos.le)
      _ ≤ (L3 / L2) * (Nat.primeCounting ⌊α * L2⌋₊ : ℝ) :=
          mul_le_mul_of_nonneg_left hcard (div_nonneg hl3_pos.le hl2_pos.le)
      _ < 2 * α := hS_bd
      _ < ε / 5 := by linarith
  have hhi_bd :
      (L3 / L2) * |∑' q : ℕ, if q.Prime ∧ β * L2 < (q : ℝ) then term q else 0| < ε / 5 := by
    have hpt : ∀ q : ℕ, (if q.Prime ∧ β * L2 < (q : ℝ) then term q else 0) ≤
        4 * L2 ^ 2 * (if q.Prime ∧ β * L2 < (q : ℝ) then 1 / (q : ℝ) ^ 2 else 0) := fun q ↦ by
      split_ifs with hq
      · have hqgt5 : (5 : ℝ) < q := lt_of_le_of_lt (by nlinarith) hq.2
        have hq5 : 5 ≤ q := by
          have : (5 : ℝ) ≤ q := hqgt5.le; exact_mod_cast this
        dsimp [term]; simp only [hq.1, hq5, and_self, ↓reduceIte]
        have ha : 0 ≤ L2 / ((q : ℝ) - 1) := div_nonneg hl2_pos.le (by linarith)
        calc f (L2 / ((q : ℝ) - 1)) ≤ (L2 / ((q : ℝ) - 1)) ^ 2 := hf_sq _ ha
          _ ≤ (2 * L2 / (q : ℝ)) ^ 2 :=
              pow_le_pow_left₀ ha
                (by rw [div_le_div_iff₀ (by linarith) (by positivity)]; nlinarith) 2
          _ = 4 * L2 ^ 2 * (1 / (q : ℝ) ^ 2) := by ring
      · positivity
    have hsumm_hi : Summable fun q : ℕ ↦ if q.Prime ∧ β * L2 < (q : ℝ) then term q else 0 :=
      Summable.of_norm_bounded hsumm.norm fun q ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs]
        split_ifs <;> simp
    have hnn_hi : 0 ≤ ∑' q : ℕ, if q.Prime ∧ β * L2 < (q : ℝ) then term q else 0 :=
      tsum_nonneg fun q ↦ by
        split_ifs with hq
        · dsimp [term]; split_ifs with hq5
          · exact hf_nn _ (div_nonneg hl2_pos.le
              (sub_nonneg.mpr (by exact_mod_cast (by have := hq5.2; omega : 1 ≤ q))))
          · rfl
        · rfl
    have htsum_hi := (Summable.tsum_le_tsum hpt hsumm_hi
      ((EulerProduct.summable_prime_gt_one_div_sq (β * L2)).mul_left _)).trans_eq
      tsum_mul_left
    have hgt_e : Real.exp 1 < β * L2 := by
      have := (le_max_right β (Real.exp 1 / β)).trans hl2_geβ
      have h1 : Real.exp 1 ≤ β * L2 := (div_le_iff₀' (by linarith)).mp this
      rcases lt_or_eq_of_le h1 with hlt | heq
      · exact hlt
      · exfalso; have : 16 < β * L2 := by nlinarith
        linarith [Real.exp_one_lt_d9]
    have htail_tsum := EulerProduct.tsum_prime_gt_one_div_sq_le hgt_e
    have hlog4 : Real.log 4 ≤ 2 := by
      calc Real.log 4 = Real.log (2 ^ 2) := by norm_num
        _ = 2 * Real.log 2 := Real.log_pow 2 2
        _ ≤ 2 * 1 := mul_le_mul_of_nonneg_left Real.log_two_le_one zero_le_two
        _ = 2 := by ring
    have hlogβL2 : L3 ≤ Real.log (β * L2) := by
      change Real.log L2 ≤ Real.log (β * L2)
      exact Real.log_le_log hl2_pos (by nlinarith)
    have hβ_eps : 32 / β < ε / 5 := by
      have hβ160 : 160 / ε < β := (le_max_right _ _).trans_lt hβ_big
      rw [div_lt_iff₀ (by linarith : 0 < β)]
      have := (div_lt_iff₀ hε).mp hβ160
      linarith
    calc (L3 / L2) * |∑' q : ℕ, if q.Prime ∧ β * L2 < (q : ℝ) then term q else 0|
        = (L3 / L2) * ∑' q : ℕ, if q.Prime ∧ β * L2 < (q : ℝ) then term q else 0 := by
          rw [abs_of_nonneg hnn_hi]
      _ ≤ (L3 / L2) * (4 * L2 ^ 2 *
            ∑' q : ℕ, if q.Prime ∧ β * L2 < (q : ℝ) then 1 / (q : ℝ) ^ 2 else 0) :=
          mul_le_mul_of_nonneg_left htsum_hi (div_nonneg hl3_pos.le hl2_pos.le)
      _ ≤ (L3 / L2) * (4 * L2 ^ 2 * (4 * Real.log 4 / (β * L2 * Real.log (β * L2)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htail_tsum (by positivity))
            (div_nonneg hl3_pos.le hl2_pos.le)
      _ ≤ (L3 / L2) * (4 * L2 ^ 2 * (8 / (β * L2 * L3))) := by
          gcongr; linarith
      _ = 32 / β := by
          field_simp [hl2_pos.ne', hl3_pos.ne', (by linarith : β ≠ 0)]
          norm_num
      _ < ε / 5 := hβ_eps
  have hband_lip : (L3 / L2) * |∑ q ∈ Q_band, (term q - f (L2 / (q : ℝ)))| < ε / 5 := by
    have herr_q : ∀ q ∈ Q_band, |term q - f (L2 / (q : ℝ))| ≤ 2 * L_lip / (α ^ 2 * L2) := by
      intro q hq
      have hq' := Finset.mem_filter.mp hq
      have hqp := Nat.prime_of_mem_primesLE hq'.1
      have hq_lo : α * L2 ≤ (q : ℝ) := hq'.2
      have hq5 : 5 ≤ q := by exact_mod_cast h5_le_αL2.trans hq_lo
      have hq5R : (5 : ℝ) ≤ q := by exact_mod_cast hq5
      dsimp [term]; simp only [hqp, hq5, and_self, ↓reduceIte]
      have h1 : 0 ≤ L2 / ((q : ℝ) - 1) := div_nonneg hl2_pos.le (by linarith)
      have h2 : 0 ≤ L2 / (q : ℝ) := div_nonneg hl2_pos.le (by positivity)
      refine (hf_lip _ _ h1 h2).trans ?_
      have hq_sub1_pos : 0 < (q : ℝ) - 1 := by linarith
      have heq : L2 / ((q : ℝ) - 1) - L2 / (q : ℝ) = L2 / ((q : ℝ) * ((q : ℝ) - 1)) := by
        field_simp [hq_sub1_pos.ne']
        ring
      rw [heq, abs_of_nonneg (div_nonneg hl2_pos.le (mul_pos (by positivity) hq_sub1_pos).le)]
      have hdiv1 : L2 / ((q : ℝ) * ((q : ℝ) - 1)) ≤ 2 * L2 / (q : ℝ) ^ 2 := by
        rw [div_le_div_iff₀ (mul_pos (by positivity) hq_sub1_pos) (by positivity)]
        nlinarith
      have hdiv2 : 2 * L2 / (q : ℝ) ^ 2 ≤ 2 * L2 / (α * L2) ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_left₀ (by positivity) hq_lo 2)
      calc L_lip * (L2 / ((q : ℝ) * ((q : ℝ) - 1)))
          ≤ L_lip * (2 * L2 / (q : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hdiv1 hL_lip.le
        _ ≤ L_lip * (2 * L2 / (α * L2) ^ 2) := mul_le_mul_of_nonneg_left hdiv2 hL_lip.le
        _ = 2 * L_lip / (α ^ 2 * L2) := by field_simp [hl2_pos.ne', hα_pos'.ne']
    have hcard_le : (Q_band.card : ℝ) ≤ Nat.primeCounting ⌊β * L2⌋₊ := by
      rw [← Nat.primesLE_card_eq_primeCounting]
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    calc (L3 / L2) * |∑ q ∈ Q_band, (term q - f (L2 / (q : ℝ)))|
        ≤ (L3 / L2) * ∑ q ∈ Q_band, |term q - f (L2 / (q : ℝ))| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
            (div_nonneg hl3_pos.le hl2_pos.le)
      _ ≤ (L3 / L2) * ∑ _q ∈ Q_band, (2 * L_lip / (α ^ 2 * L2)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum herr_q) (div_nonneg hl3_pos.le hl2_pos.le)
      _ = (2 * L_lip / (α ^ 2 * L2)) * ((L3 / L2) * (Q_band.card : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (2 * L_lip / (α ^ 2 * L2)) * ((L3 / L2) * (Nat.primeCounting ⌊β * L2⌋₊ : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hcard_le (div_nonneg hl3_pos.le hl2_pos.le)) (by positivity)
      _ ≤ (2 * L_lip / (α ^ 2 * L2)) * (2 * β) :=
          mul_le_mul_of_nonneg_left hM_bd.le (by positivity)
      _ < ε / 5 := hLip_err
  rw [Real.dist_eq]; rw [Real.dist_eq] at h1 hPNT_err
  have hdiff : (L3 / L2) * (∑' q : ℕ, term q) - ∫ a in Set.Ioi (0 : ℝ), f a / a ^ 2 =
      ((L3 / L2) * ∑ q ∈ Q_lo, term q) +
      ((L3 / L2) * ∑' q : ℕ, if q.Prime ∧ β * L2 < (q : ℝ) then term q else 0) +
      ((L3 / L2) * ∑ q ∈ Q_band, (term q - f (L2 / (q : ℝ)))) +
      ((L3 / L2) * ∑ q ∈ Q_band, f (L2 / (q : ℝ)) - ∫ a in (1 / β)..(1 / α), f a / a ^ 2) +
      ((∫ a in (1 / β)..(1 / α), f a / a ^ 2) - ∫ a in Set.Ioi (0 : ℝ), f a / a ^ 2) := by
    rw [htsum_split, mul_add, mul_add, Finset.sum_sub_distrib]; ring
  rw [hdiff]
  have ha1 : |(L3 / L2) * ∑ q ∈ Q_lo, term q| < ε / 5 := by
    rwa [abs_mul, abs_of_nonneg (div_nonneg hl3_pos.le hl2_pos.le)]
  have ha2 :
      |(L3 / L2) * ∑' q : ℕ, if q.Prime ∧ β * L2 < (q : ℝ) then term q else 0| < ε / 5 := by
    rwa [abs_mul, abs_of_nonneg (div_nonneg hl3_pos.le hl2_pos.le)]
  have ha3 : |(L3 / L2) * ∑ q ∈ Q_band, (term q - f (L2 / (q : ℝ)))| < ε / 5 := by
    rwa [abs_mul, abs_of_nonneg (div_nonneg hl3_pos.le hl2_pos.le)]
  let A₁ := (L3 / L2) * ∑ q ∈ Q_lo, term q
  let A₂ := (L3 / L2) * ∑' q : ℕ, if q.Prime ∧ β * L2 < (q : ℝ) then term q else 0
  let A₃ := (L3 / L2) * ∑ q ∈ Q_band, (term q - f (L2 / (q : ℝ)))
  let A₄ := (L3 / L2) * ∑ q ∈ Q_band, f (L2 / (q : ℝ)) - ∫ a in (1 / β)..(1 / α), f a / a ^ 2
  let A₅ := (∫ a in (1 / β)..(1 / α), f a / a ^ 2) - ∫ a in Set.Ioi (0 : ℝ), f a / a ^ 2
  change |A₁ + A₂ + A₃ + A₄ + A₅| < ε
  have ht1 := abs_add_le (A₁ + A₂ + A₃ + A₄) A₅
  have ht2 := abs_add_le (A₁ + A₂ + A₃) A₄
  have ht3 := abs_add_le (A₁ + A₂) A₃
  have ht4 := abs_add_le A₁ A₂
  linarith

/-- Leading asymptotic for the non-cyclic center:
`centerW x / (log_2 x / log_3 x) → 1`. -/
theorem tendsto_centerW_div_scale :
    Tendsto (fun x : ℝ ↦ centerW x / (Real.iterLog 2 x / Real.iterLog 3 x)) atTop (𝓝 1) := by
  have h := tendsto_tsum_prime_div_sub_one_scale (continuous_poissonTailProb 2)
    (fun _ ha ↦ poissonTailProb_nonneg ha) (fun _ ha ↦ poissonTailProb_le_one ha)
    (fun _ ha ↦ poissonTailProb_le_sq le_rfl ha) (L_lip := 1) one_pos
    (fun s a hs ha ↦ by simpa using abs_poissonTailProb_sub_le (k := 2) (by omega) hs ha)
    integrableOn_poissonTailProb_two_div_sq
  rw [integral_poissonTailProb_two_div_sq] at h
  refine h.congr' (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [centerW_def]
  simp_rw [poissonTailProb_two, neg_div]
  rw [div_div_eq_mul_div, mul_comm, mul_div_assoc]

/-- Leading asymptotic for the common-prime center:
`centerC x / (log_2 x / log_3 x) → 2 log 2`. -/
theorem tendsto_centerC_div_scale :
    Tendsto (fun x : ℝ ↦ centerC x / (Real.iterLog 2 x / Real.iterLog 3 x))
      atTop (𝓝 (2 * Real.log 2)) := by
  have h := tendsto_tsum_prime_div_sub_one_scale continuous_poissonTwoSidedProb
    (fun a _ ↦ poissonTwoSidedProb_nonneg a) (fun _ ha ↦ poissonTwoSidedProb_le_one ha)
    (fun _ ha ↦ poissonTwoSidedProb_le_sq ha) (L_lip := 2) two_pos
    (fun s a hs ha ↦ by
      have h2 := abs_one_sub_exp_mul_sub_sq_le hs hs ha
      simp only [← poissonTwoSidedProb_def, ← sq] at h2
      linarith)
    integrableOn_poissonTwoSidedProb_div_sq
  rw [integral_poissonTwoSidedProb_div_sq] at h
  refine h.congr' (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [centerC_def]
  simp_rw [poissonTwoSidedProb_def, neg_div]
  rw [div_div_eq_mul_div, mul_comm, mul_div_assoc]

/-- Leading asymptotic for the elementary-abelian center ($r \ge 2$):
`centerB r x / (log_2 x / log_3 x) → 1 / (r(r - 1))`. -/
theorem tendsto_centerB_div_scale {r : ℕ} (hr : 2 ≤ r) :
    Tendsto (fun x : ℝ ↦ centerB r x / (Real.iterLog 2 x / Real.iterLog 3 x))
      atTop (𝓝 (1 / ((r : ℝ) * ((r : ℝ) - 1)))) := by
  have h := tendsto_tsum_prime_div_sub_one_scale (continuous_poissonExactProb r)
    (fun _ ha ↦ poissonExactProb_nonneg ha) (fun _ ha ↦ poissonExactProb_le_one ha)
    (fun _ ha ↦ poissonExactProb_le_sq hr ha) (L_lip := 2) two_pos
    (fun _ _ hs ha ↦ abs_poissonExactProb_sub_le r hs ha)
    (integrableOn_poissonExactProb_div_sq hr)
  rw [integral_poissonExactProb_div_sq hr] at h
  refine h.congr' (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [centerB_def, div_div_eq_mul_div]
  have hts : (∑' q : ℕ, if q.Prime ∧ 5 ≤ q then
        poissonExactProb r (Real.iterLog 2 x / ((q : ℝ) - 1)) else 0) =
      (r.factorial : ℝ)⁻¹ * ∑' q : ℕ, if q.Prime ∧ 5 ≤ q then
        (Real.iterLog 2 x / ((q : ℝ) - 1)) ^ r *
          Real.exp (-Real.iterLog 2 x / ((q : ℝ) - 1)) else 0 := by
    rw [← tsum_mul_left]
    refine tsum_congr fun q ↦ ?_
    split_ifs <;> simp [poissonExactProb_def, div_eq_inv_mul, mul_comm, mul_assoc]
  rw [hts]
  ring

end LeadingCenterAsymptotics

end ProbabilityTheory

end
