module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: TaeHo Yoon, Nicolas Loizou, "Dual-Anchor
   Acceleration Is Near-Optimal for Stochastic Monotone Root-Finding", arXiv:2609.36033,
   https://arxiv.org/abs/2609.36033. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_36033.OuterCoupling

import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Probability.Independence.CondExp
import TauCeti.Probability.Independence.Sup

/-!
# Replacement-Iterate L² Bound for Stochastic Dual-OHM

This module proves the algebraic bracket summation identity and the inductive replacement-iterate
`L²` bound `replacement_iterates_bound` (`eq:app-replacement-iterates`) for `sDualOHM` under
`IsGenRandomOperatorCond`, following Appendix A.2 of Yoon and Loizou, *Dual-Anchor Acceleration Is
Near-Optimal for Stochastic Monotone Root-Finding* (`arXiv:2609.36033`).

## Main declarations

- `Papers.arxiv_2609_36033.replacement_iterates_bound`: inductive `L²` difference bound between
  the original `sDualOHM` trajectory and its single-coordinate coupled copy `copyMap`.

## Source correspondence

- `eq:app-replacement-iterates` (`sections/appendix.tex`): `replacement_iterates_bound`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2609_36033

/-! ### Replacement-Iterate Bound and Fixed-Point Covariance Cancellation -/

section IndependentCopy


private lemma bracket_sum_identity {N s j : ℕ} (hsj : s + 1 < j) (hjN : j < N) :
    2 * aCoeff N s +
        (∑ t ∈ Finset.Ico (s + 1) (j - 1),
          aCoeff N t * (1 + aCoeff N s * ((N : ℝ) - t) * ((N : ℝ) - t - 1))) +
        (((N : ℝ) - j) / ((N : ℝ) - j + 1)) *
          (1 + aCoeff N s * ((N : ℝ) - ((j - 1 : ℕ) : ℝ)) *
            ((N : ℝ) - ((j - 1 : ℕ) : ℝ) - 1)) =
      1 + aCoeff N s * ((N : ℝ) - j) * ((N : ℝ) - j - 1) := by
  have hj1 : 1 ≤ j := by omega
  have hsN : s + 1 < N := lt_trans hsj hjN
  have hjN' : (j : ℝ) < N := by exact_mod_cast hjN
  have hsN' : (s : ℝ) + 1 < N := by exact_mod_cast hsN
  have hj_cast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by rw [Nat.cast_sub hj1, Nat.cast_one]
  have h_sum1 :
      ∑ t ∈ Finset.Ico (s + 1) (j - 1), aCoeff N t =
        1 / ((N : ℝ) - j + 1) - 1 / ((N : ℝ) - s - 1) := by
    have hsplit : ∑ t ∈ Finset.Ico (s + 1) (j - 1), aCoeff N t =
        (∑ t ∈ Finset.range (j - 1), aCoeff N t) - ∑ t ∈ Finset.range (s + 1), aCoeff N t := by
      have h_add := Finset.sum_Ico_consecutive (aCoeff N) (Nat.zero_le (s + 1))
        (by omega : s + 1 ≤ j - 1)
      simp only [Nat.Ico_zero_eq_range] at h_add
      linarith
    rw [hsplit, sum_aCoeff_range (by omega), sum_aCoeff_range hsN, hj_cast, Nat.cast_add,
      Nat.cast_one]
    have h1 : (N : ℝ) - ((j : ℝ) - 1) = (N : ℝ) - j + 1 := by ring
    have h2 : (N : ℝ) - ((s : ℝ) + 1) = (N : ℝ) - s - 1 := by ring
    rw [h1, h2]
    ring
  have h_sum2 :
      ∑ t ∈ Finset.Ico (s + 1) (j - 1),
          aCoeff N t * (aCoeff N s * ((N : ℝ) - t) * ((N : ℝ) - t - 1)) =
        aCoeff N s * ((j : ℝ) - s - 2) := by
    have hterm : ∀ t ∈ Finset.Ico (s + 1) (j - 1),
        aCoeff N t * (aCoeff N s * ((N : ℝ) - t) * ((N : ℝ) - t - 1)) = aCoeff N s := by
      intro t ht
      rw [Finset.mem_Ico] at ht
      have htN : t + 1 < N := by omega
      have ht' : (t : ℝ) + 1 < N := by exact_mod_cast htN
      rw [aCoeff_def]
      have h1 : (N : ℝ) - t ≠ 0 := by linarith
      have h2 : (N : ℝ) - t - 1 ≠ 0 := by linarith
      field_simp [h1, h2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_comm]
    have hcard : ((j - 1 - (s + 1) : ℕ) : ℝ) = (j : ℝ) - s - 2 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub hj1, Nat.cast_add, Nat.cast_one]
      ring
    rw [hcard]
  have h_dist :
      ∑ t ∈ Finset.Ico (s + 1) (j - 1),
          aCoeff N t * (1 + aCoeff N s * ((N : ℝ) - t) * ((N : ℝ) - t - 1)) =
        (∑ t ∈ Finset.Ico (s + 1) (j - 1), aCoeff N t) +
          ∑ t ∈ Finset.Ico (s + 1) (j - 1),
            aCoeff N t * (aCoeff N s * ((N : ℝ) - t) * ((N : ℝ) - t - 1)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ by ring
  rw [h_dist, h_sum1, h_sum2, hj_cast, aCoeff_def]
  have h1 : (N : ℝ) - s ≠ 0 := by linarith
  have h2 : (N : ℝ) - s - 1 ≠ 0 := by linarith
  have h3 : (N : ℝ) - j + 1 ≠ 0 := by linarith
  field_simp [h1, h2, h3]
  ring

/-- Inductive $L^2$ difference bound between `sDualOHM` and its single-coordinate coupled copy
`copyMap T k`. -/
theorem replacement_iterates_bound {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ → MeasurableSpace Ω} {M N : ℕ}
    {T : ℕ → Ω → H → H} {T_det : H → H} {x₀ xstar : H} {ρ σSq : ℕ → ℝ} {D : ℝ}
    (hN : 2 ≤ N) (hfix : T_det xstar = xstar) (hD : ‖x₀ - xstar‖ ≤ D)
    (hcond : IsGenRandomOperatorCond P m M T T_det xstar ρ σSq)
    (hMN : N - 1 ≤ M) {k : ℕ} (hk : k + 1 < N) :
    ∀ {j : ℕ}, k + 1 ≤ j → j < N →
      ∫ p : Ω × Ω,
          ‖sDualOHM N T x₀ j p.1 - sDualOHM N (copyMap T k) x₀ j p‖ ^ 2 ∂(P.prod P) ≤
        (∫ ω, ‖T k ω (sDualOHM N T x₀ k ω) - meanMap P T k (sDualOHM N T x₀ k ω)‖ ^ 2 ∂P) *
            (1 + aCoeff N k * ((N : ℝ) - j) * ((N : ℝ) - j - 1)) +
          (1 / 2 : ℝ) * ∑ t ∈ Finset.Ico (k + 1) j,
            ρ t * (2 * (Real.exp (∑ s ∈ Finset.range (N - 1), ρ s) *
              (D ^ 2 + ∑ s ∈ Finset.range (N - 1), σSq s)) + σSq t) *
              (1 + aCoeff N t * ((N : ℝ) - j) * ((N : ℝ) - j - 1)) := by
  let x := sDualOHM N T x₀
  let xk := sDualOHM N (copyMap T k) x₀
  let S := meanMap P T
  let νSq : ℝ := ∫ ω, ‖T k ω (x k ω) - S k (x k ω)‖ ^ 2 ∂P
  let Msq : ℝ := Real.exp (∑ s ∈ Finset.range (N - 1), ρ s) *
    (D ^ 2 + ∑ s ∈ Finset.range (N - 1), σSq s)
  have hcond_k := isGenRandomOperatorCond_copyMap hcond k
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
      intro hkj hjN
      by_cases hj_base : j = k + 1
      · subst hj_base
        have hkM : k < M := lt_of_lt_of_le (by omega) hMN
        have h_step := replacement_step_k_plus_one hN hfix hcond hk hkM (x₀ := x₀)
        simpa only [Finset.Ico_self, Finset.sum_empty, mul_zero, add_zero, νSq,
          Nat.cast_add, Nat.cast_one] using h_step
      · have hk1j : k + 2 ≤ j := by omega
        have h_step_le : ∀ t, t ∈ Finset.Ico (k + 1) j →
            ∫ p : Ω × Ω, ‖T t p.1 (x t p.1) - T t p.1 (xk t p)‖ ^ 2 ∂(P.prod P) ≤
              (∫ p : Ω × Ω, ‖x t p.1 - xk t p‖ ^ 2 ∂(P.prod P)) +
                ρ t * (2 * Msq + σSq t) := by
          intro t ht
          rw [Finset.mem_Ico] at ht
          have ht_gt : k < t := ht.1
          have ht_lt : t < j := ht.2
          have htN : t < N := lt_trans ht_lt hjN
          have htM : t < M := lt_of_lt_of_le (by omega) hMN
          have h_xt_meas : Measurable[⨆ i < t, (m i).comap Prod.fst] (fun p : Ω × Ω ↦ x t p.1) := by
            have h1 := measurable_sDualOHM (N := N) (T := T) (x₀ := x₀) (m := m) (k := t)
              fun i hi ↦ hcond.jointly_meas i (lt_trans hi htM)
            have h_comap : @Measurable (Ω × Ω) Ω (⨆ i < t, (m i).comap Prod.fst)
                (⨆ i < t, m i) Prod.fst := by
              rw [show (⨆ i < t, (m i).comap Prod.fst) = (⨆ i < t, m i).comap Prod.fst by
                simp only [MeasurableSpace.comap_iSup]]
              exact comap_measurable Prod.fst
            exact h1.comp h_comap
          have h_xkt_meas : Measurable[(⨆ i < t, (m i).comap Prod.fst) ⊔ (m k).comap Prod.snd]
              (fun p : Ω × Ω ↦ xk t p) := by
            have h_m_le : ∀ i < t, copySigma m k i ≤
                (⨆ r < t, (m r).comap Prod.fst) ⊔ (m k).comap Prod.snd := fun i hi ↦ by
              by_cases hik : i = k
              · subst hik; simp only [copySigma_self]; exact le_sup_right
              · simp only [copySigma_of_ne m hik]
                exact (le_iSup₂ (f := fun (r : ℕ) (_ : r < t) ↦ (m r).comap Prod.fst) i hi).trans
                  le_sup_left
            exact (measurable_sDualOHM fun i hi ↦ hcond_k.jointly_meas i
              (lt_trans hi htM)).mono (iSup₂_le h_m_le) le_rfl
          have h_past_meas : Measurable[(⨆ i < t, (m i).comap Prod.fst) ⊔ (m k).comap Prod.snd]
              (fun p : Ω × Ω ↦ (x t p.1, xk t p)) :=
            (h_xt_meas.mono le_sup_left le_rfl).prodMk h_xkt_meas
          have h_past_le : (⨆ i < t, (m i).comap Prod.fst) ⊔ (m k).comap Prod.snd ≤
              (inferInstance : MeasurableSpace (Ω × Ω)) :=
            sup_le (iSup₂_le fun i hi ↦
              (MeasurableSpace.comap_mono (hcond.hm_le i (lt_trans hi htM))).trans
                measurable_fst.comap_le)
              ((MeasurableSpace.comap_mono (hcond.hm_le k (lt_trans ht_gt htM))).trans
                measurable_snd.comap_le)
          have h_mt_le : (m t).comap Prod.fst ≤ (inferInstance : MeasurableSpace (Ω × Ω)) :=
            (MeasurableSpace.comap_mono (hcond.hm_le t htM)).trans measurable_fst.comap_le
          have h_ind := indep_both_of_gt hcond.hm_le hcond.indep ht_gt htM
          have h_xt_lp : MemLp (fun p : Ω × Ω ↦ x t p.1) 2 (P.prod P) :=
            (memLp_sDualOHM hN hfix hcond htN htM.le).comp_measurePreserving measurePreserving_fst
          have h_xkt_lp : MemLp (fun p : Ω × Ω ↦ xk t p) 2 (P.prod P) :=
            memLp_sDualOHM hN hfix hcond_k htN htM.le
          let mH : MeasurableSpace H := inferInstance
          let mHH : MeasurableSpace (H × H) := mH.prod mH
          let f_stab : (H × H) × (Ω × Ω) → H := fun q ↦ T t q.2.1 q.1.1 - T t q.2.1 q.1.2
          have hf_meas : @Measurable ((H × H) × (Ω × Ω)) H
              (mHH.prod ((m t).comap Prod.fst)) inferInstance f_stab := by
            let : MeasurableSpace ((H × H) × (Ω × Ω)) := mHH.prod ((m t).comap Prod.fst)
            let : MeasurableSpace (Ω × Ω) := (m t).comap Prod.fst
            let : MeasurableSpace Ω := m t
            have h1 : @Measurable ((H × H) × (Ω × Ω)) H
                (mHH.prod ((m t).comap Prod.fst)) inferInstance
                (fun q ↦ T t q.2.1 q.1.1) :=
              (hcond.jointly_meas t htM).comp
                (((comap_measurable Prod.fst).comp measurable_snd).prodMk
                  (measurable_fst.comp measurable_fst))
            have h2 : @Measurable ((H × H) × (Ω × Ω)) H
                (mHH.prod ((m t).comap Prod.fst)) inferInstance
                (fun q ↦ T t q.2.1 q.1.2) :=
              (hcond.jointly_meas t htM).comp
                (((comap_measurable Prod.fst).comp measurable_snd).prodMk
                  (measurable_snd.comp measurable_fst))
            exact h1.sub h2
          have hf_lp : ∀ uv : H × H,
              MemLp (fun p : Ω × Ω ↦ f_stab (uv, p)) 2 (P.prod P) := fun uv ↦
            ((hcond.memLp_map t htM uv.1).sub
              (hcond.memLp_map t htM uv.2)).comp_measurePreserving measurePreserving_fst
          have hf_bd : ∀ uv : H × H,
              ∫ p : Ω × Ω, ‖f_stab (uv, p)‖ ^ 2 ∂(P.prod P) ≤
                ‖uv.1 - uv.2‖ ^ 2 + ρ t * (‖uv.1 - xstar‖ ^ 2 + ‖uv.2 - xstar‖ ^ 2 + σSq t) := by
            intro uv
            have h_mp := (measurePreserving_fst (μ := P) (ν := P)).map_eq
            have hm_eq : ∫ p : Ω × Ω, ‖T t p.1 uv.1 - T t p.1 uv.2‖ ^ 2 ∂(P.prod P) =
                ∫ ω, ‖T t ω uv.1 - T t ω uv.2‖ ^ 2 ∂P := by
              have h_ae : AEMeasurable (Prod.fst : Ω × Ω → Ω) (P.prod P) :=
                measurable_fst.aemeasurable
              have h_sm : AEStronglyMeasurable (fun ω ↦ ‖T t ω uv.1 - T t ω uv.2‖ ^ 2)
                  (Measure.map Prod.fst (P.prod P)) := by
                rw [h_mp]
                exact ((hcond.memLp_map t htM uv.1).sub
                  (hcond.memLp_map t htM uv.2)).aestronglyMeasurable.norm.pow 2
              rw [← integral_map h_ae h_sm, h_mp]
            rw [hm_eq]
            exact hcond.stab_le t htM uv.1 uv.2
          have h_X_amp : Measurable (fun p : Ω × Ω ↦ (x t p.1, xk t p)) :=
            h_past_meas.mono h_past_le le_rfl
          have h_comp_meas : Measurable (fun p : Ω × Ω ↦ T t p.1 (x t p.1) - T t p.1 (xk t p)) := by
            have h_pair : @Measurable (Ω × Ω) ((H × H) × (Ω × Ω)) inferInstance
                (mHH.prod ((m t).comap Prod.fst)) (fun p ↦ ((x t p.1, xk t p), p)) :=
              h_X_amp.prodMk (measurable_id.mono h_mt_le le_rfl)
            exact hf_meas.comp h_pair
          have hg_meas : @Measurable ((H × H) × (Ω × Ω)) ℝ≥0∞
              (mHH.prod ((m t).comap Prod.fst)) inferInstance (fun q ↦ ‖f_stab q‖ₑ ^ (2 : ℕ)) :=
            (measurable_eNorm.comp hf_meas).pow_const 2
          have h_lint_eq := lintegral_comp_of_indep h_past_le h_mt_le h_ind h_past_meas hg_meas
          have h_rhs_lp1 := h_xt_lp.sub h_xkt_lp
          have h_rhs_lp2 := h_xt_lp.sub (memLp_const xstar)
          have h_rhs_lp3 := h_xkt_lp.sub (memLp_const xstar)
          have h_int1 :=
            (memLp_two_iff_integrable_sq_norm h_rhs_lp1.aestronglyMeasurable).mp h_rhs_lp1
          have h_int2 :=
            (memLp_two_iff_integrable_sq_norm h_rhs_lp2.aestronglyMeasurable).mp h_rhs_lp2
          have h_int3 :=
            (memLp_two_iff_integrable_sq_norm h_rhs_lp3.aestronglyMeasurable).mp h_rhs_lp3
          have h_rhs_int : Integrable (fun p : Ω × Ω ↦
              ‖x t p.1 - xk t p‖ ^ 2 +
                ρ t * (‖x t p.1 - xstar‖ ^ 2 + ‖xk t p - xstar‖ ^ 2 + σSq t)) (P.prod P) :=
            h_int1.add ((h_int2.add h_int3 |>.add (integrable_const (σSq t))).const_mul (ρ t))
          have h_lint_le :
              ∫⁻ p : Ω × Ω, ‖f_stab ((x t p.1, xk t p), p)‖ₑ ^ (2 : ℕ) ∂(P.prod P) ≤
                ∫⁻ p : Ω × Ω, ENNReal.ofReal (‖x t p.1 - xk t p‖ ^ 2 +
                  ρ t * (‖x t p.1 - xstar‖ ^ 2 + ‖xk t p - xstar‖ ^ 2 + σSq t)) ∂(P.prod P) := by
            rw [h_lint_eq]
            refine lintegral_mono fun p ↦ ?_
            rw [lintegral_enorm_sq_eq_ofReal_integral (hf_lp (x t p.1, xk t p))]
            exact ENNReal.ofReal_le_ofReal (hf_bd (x t p.1, xk t p))
          have h_lint_lt :
              ∫⁻ p : Ω × Ω, ‖f_stab ((x t p.1, xk t p), p)‖ₑ ^ (2 : ℕ) ∂(P.prod P) < ⊤ := by
            refine lt_of_le_of_lt h_lint_le ?_
            have h_nn : ∀ p : Ω × Ω, 0 ≤ ‖x t p.1 - xk t p‖ ^ 2 +
                ρ t * (‖x t p.1 - xstar‖ ^ 2 + ‖xk t p - xstar‖ ^ 2 + σSq t) := fun p ↦ by
              have hρ := hcond.rho_nonneg t htM
              have hσ := hcond.sigmaSq_nonneg t htM
              positivity
            rw [← ofReal_integral_eq_lintegral_ofReal h_rhs_int (Eventually.of_forall h_nn)]
            exact ENNReal.ofReal_lt_top
          have h_comp_lp : MemLp (fun p : Ω × Ω ↦ f_stab ((x t p.1, xk t p), p)) 2 (P.prod P) :=
            memLp_two_of_lintegral_enorm_sq_lt_top h_comp_meas.aestronglyMeasurable h_lint_lt
          have h_comp_sq_int : Integrable (fun p : Ω × Ω ↦ ‖f_stab ((x t p.1, xk t p), p)‖ ^ 2)
              (P.prod P) :=
            (memLp_two_iff_integrable_sq_norm h_comp_lp.aestronglyMeasurable).mp h_comp_lp
          have h_sq_meas : @Measurable ((H × H) × (Ω × Ω)) ℝ
              (mHH.prod ((m t).comap Prod.fst)) inferInstance (fun q ↦ ‖f_stab q‖ ^ 2) :=
            (measurable_norm.comp hf_meas).pow_const 2
          have h_int_eq := integral_comp_of_indep h_past_le h_mt_le h_ind h_past_meas
            h_sq_meas.stronglyMeasurable h_comp_sq_int
          have h_mono :
              ∫ p : Ω × Ω, (∫ p' : Ω × Ω, ‖f_stab ((x t p.1, xk t p), p')‖ ^ 2 ∂(P.prod P))
                  ∂(P.prod P) ≤
                ∫ p : Ω × Ω, (‖x t p.1 - xk t p‖ ^ 2 +
                  ρ t * (‖x t p.1 - xstar‖ ^ 2 + ‖xk t p - xstar‖ ^ 2 + σSq t)) ∂(P.prod P) :=
            integral_mono h_int_eq.1 h_rhs_int fun p ↦ hf_bd (x t p.1, xk t p)
          have h_xt_bd : ∫ p : Ω × Ω, ‖x t p.1 - xstar‖ ^ 2 ∂(P.prod P) ≤ Msq := by
            have h_mp := (measurePreserving_fst (μ := P) (ν := P)).map_eq
            have hm_eq : ∫ p : Ω × Ω, ‖x t p.1 - xstar‖ ^ 2 ∂(P.prod P) =
                ∫ ω, ‖x t ω - xstar‖ ^ 2 ∂P := by
              have h_ae : AEMeasurable (Prod.fst : Ω × Ω → Ω) (P.prod P) :=
                measurable_fst.aemeasurable
              have h_sm : AEStronglyMeasurable (fun ω ↦ ‖x t ω - xstar‖ ^ 2)
                  (Measure.map Prod.fst (P.prod P)) := by
                rw [h_mp]
                exact ((memLp_sDualOHM hN hfix hcond htN htM.le).sub
                  (memLp_const xstar)).aestronglyMeasurable.norm.pow 2
              rw [← integral_map h_ae h_sm, h_mp]
            rw [hm_eq]
            exact iterate_moment_bound_exp hN hfix hD hcond htN (by omega) hMN
          have h_xkt_bd : ∫ p : Ω × Ω, ‖xk t p - xstar‖ ^ 2 ∂(P.prod P) ≤ Msq :=
            iterate_moment_bound_exp hN hfix hD hcond_k htN (by omega) hMN
          have h_rhs_split :
              ∫ p : Ω × Ω, (‖x t p.1 - xk t p‖ ^ 2 +
                  ρ t * (‖x t p.1 - xstar‖ ^ 2 + ‖xk t p - xstar‖ ^ 2 + σSq t)) ∂(P.prod P) =
                (∫ p : Ω × Ω, ‖x t p.1 - xk t p‖ ^ 2 ∂(P.prod P)) +
                  ρ t * ((∫ p : Ω × Ω, ‖x t p.1 - xstar‖ ^ 2 ∂(P.prod P)) +
                    (∫ p : Ω × Ω, ‖xk t p - xstar‖ ^ 2 ∂(P.prod P)) + σSq t) := by
            have h_i12 : Integrable (fun p : Ω × Ω ↦ ‖x t p.1 - xstar‖ ^ 2 + ‖xk t p - xstar‖ ^ 2)
                (P.prod P) := h_int2.add h_int3
            have ha1 := integral_add h_int1 ((h_i12.add (integrable_const (σSq t))).const_mul (ρ t))
            have ha2 := integral_add h_i12 (integrable_const (σSq t))
            have ha3 := integral_add h_int2 h_int3
            have hc : ∫ _ : Ω × Ω, σSq t ∂(P.prod P) = σSq t := by
              rw [integral_const, probReal_univ, one_smul]
            have hm3 :
                ∫ p : Ω × Ω,
                    ρ t * (‖x t p.1 - xstar‖ ^ 2 + ‖xk t p - xstar‖ ^ 2 + σSq t) ∂(P.prod P) =
                  ρ t * ∫ p : Ω × Ω,
                    (‖x t p.1 - xstar‖ ^ 2 + ‖xk t p - xstar‖ ^ 2 + σSq t) ∂(P.prod P) :=
              integral_const_mul _ _
            have ha1' :
                ∫ p : Ω × Ω,
                    ‖x t p.1 - xk t p‖ ^ 2 +
                      ρ t * (‖x t p.1 - xstar‖ ^ 2 + ‖xk t p - xstar‖ ^ 2 + σSq t) ∂(P.prod P) =
                  (∫ p : Ω × Ω, ‖x t p.1 - xk t p‖ ^ 2 ∂(P.prod P)) +
                    ∫ p : Ω × Ω,
                      ρ t * (‖x t p.1 - xstar‖ ^ 2 + ‖xk t p - xstar‖ ^ 2 + σSq t) ∂(P.prod P) :=
              ha1
            have ha2' :
                ∫ p : Ω × Ω,
                    ‖x t p.1 - xstar‖ ^ 2 + ‖xk t p - xstar‖ ^ 2 + σSq t ∂(P.prod P) =
                  (∫ p : Ω × Ω, ‖x t p.1 - xstar‖ ^ 2 + ‖xk t p - xstar‖ ^ 2 ∂(P.prod P)) +
                    ∫ _ : Ω × Ω, σSq t ∂(P.prod P) :=
              ha2
            have ha3' :
                ∫ p : Ω × Ω, ‖x t p.1 - xstar‖ ^ 2 + ‖xk t p - xstar‖ ^ 2 ∂(P.prod P) =
                  (∫ p : Ω × Ω, ‖x t p.1 - xstar‖ ^ 2 ∂(P.prod P)) +
                    ∫ p : Ω × Ω, ‖xk t p - xstar‖ ^ 2 ∂(P.prod P) :=
              ha3
            rw [ha1', hm3, ha2', ha3', hc]
          have h_comb := h_int_eq.2.symm ▸ h_mono
          have hρ_nn : 0 ≤ ρ t := hcond.rho_nonneg t htM
          calc
            ∫ p : Ω × Ω, ‖T t p.1 (x t p.1) - T t p.1 (xk t p)‖ ^ 2 ∂(P.prod P)
                ≤ (∫ p : Ω × Ω, ‖x t p.1 - xk t p‖ ^ 2 ∂(P.prod P)) +
                    ρ t * ((∫ p : Ω × Ω, ‖x t p.1 - xstar‖ ^ 2 ∂(P.prod P)) +
                      (∫ p : Ω × Ω, ‖xk t p - xstar‖ ^ 2 ∂(P.prod P)) + σSq t) :=
                  h_comb.trans_eq h_rhs_split
            _ ≤ (∫ p : Ω × Ω, ‖x t p.1 - xk t p‖ ^ 2 ∂(P.prod P)) + ρ t * (2 * Msq + σSq t) := by
                  gcongr
                  linarith
        have hj1 : 1 ≤ j := by omega
        have h_unroll_diff : ∀ p : Ω × Ω,
            x j p.1 - xk j p =
              (0 : ℝ) • (0 : H) +
                (aCoeff N k • (T k p.1 (x k p.1) - T k p.2 (x k p.1)) +
                  ∑ t ∈ Finset.Ico (k + 1) (j - 1),
                    aCoeff N t • (T t p.1 (x t p.1) - T t p.1 (xk t p))) +
                (((N : ℝ) - j) / ((N : ℝ) - j + 1)) •
                  (T (j - 1) p.1 (x (j - 1) p.1) - T (j - 1) p.1 (xk (j - 1) p)) := by
          intro p
          have h1 := dualOHM_unroll (T := fun i ↦ T i p.1) (x₀ := x₀) hj1 hjN
          have h2 := dualOHM_unroll (T := fun i ↦ copyMap T k i p) (x₀ := x₀) hj1 hjN
          change x j p.1 - xk j p = _
          dsimp only [x, xk]
          rw [sDualOHM_def, sDualOHM_def, h1, h2]
          have hsplit : ∀ f : ℕ → H,
              ∑ t ∈ Finset.range (j - 1), f t =
                (∑ t ∈ Finset.range k, f t) + f k +
                  ∑ t ∈ Finset.Ico (k + 1) (j - 1), f t := fun f ↦ by
            have hk_lt_jm1 : k < j - 1 := by omega
            rw [← Nat.Ico_zero_eq_range,
              ← Finset.sum_Ico_consecutive f (Nat.zero_le k) hk_lt_jm1.le,
              Nat.Ico_zero_eq_range]
            have hico : Finset.Ico k (j - 1) = insert k (Finset.Ico (k + 1) (j - 1)) := by
              ext t
              simp only [Finset.mem_Ico, Finset.mem_insert]
              omega
            rw [hico, Finset.sum_insert (by simp)]
            abel
          rw [hsplit (fun t ↦ aCoeff N t • T t p.1 (dualOHM N (fun i ↦ T i p.1) x₀ t)),
            hsplit (fun t ↦ aCoeff N t • copyMap T k t p
              (dualOHM N (fun i ↦ copyMap T k i p) x₀ t))]
          have h_prefix_eq :
              ∑ t ∈ Finset.range k, aCoeff N t • copyMap T k t p
                  (dualOHM N (fun i ↦ copyMap T k i p) x₀ t) =
                ∑ t ∈ Finset.range k, aCoeff N t • T t p.1 (dualOHM N (fun i ↦ T i p.1) x₀ t) := by
            refine Finset.sum_congr rfl fun t ht ↦ ?_
            have htk : t < k := Finset.mem_range.mp ht
            have h_it := sDualOHM_copyMap_eq_of_le N T x₀ k htk.le p
            rw [sDualOHM_def, sDualOHM_def] at h_it
            rw [h_it, copyMap_of_ne T htk.ne]
          have h_k_eq :
              copyMap T k k p (dualOHM N (fun i ↦ copyMap T k i p) x₀ k) =
                T k p.2 (dualOHM N (fun i ↦ T i p.1) x₀ k) := by
            have h_it := sDualOHM_copyMap_eq_of_le N T x₀ k le_rfl p
            rw [sDualOHM_def, sDualOHM_def] at h_it
            rw [h_it, copyMap_self T k p]
          have h_suffix_eq :
              ∑ t ∈ Finset.Ico (k + 1) (j - 1), aCoeff N t • copyMap T k t p
                  (dualOHM N (fun i ↦ copyMap T k i p) x₀ t) =
                ∑ t ∈ Finset.Ico (k + 1) (j - 1), aCoeff N t • T t p.1
                  (dualOHM N (fun i ↦ copyMap T k i p) x₀ t) := by
            refine Finset.sum_congr rfl fun t ht ↦ ?_
            have htk : t ≠ k := by rw [Finset.mem_Ico] at ht; omega
            rw [copyMap_of_ne T htk]
          have h_last_eq :
              copyMap T k (j - 1) p (dualOHM N (fun i ↦ copyMap T k i p) x₀ (j - 1)) =
                T (j - 1) p.1 (dualOHM N (fun i ↦ copyMap T k i p) x₀ (j - 1)) := by
            have hjk : j - 1 ≠ k := by omega
            rw [copyMap_of_ne T hjk]
          rw [h_prefix_eq, h_k_eq, h_suffix_eq, h_last_eq]
          simp only [sDualOHM_def, zero_smul, zero_add, smul_sub, Finset.sum_sub_distrib]
          abel
        have h_w_sum : (1 / (N : ℝ) + ∑ t ∈ Finset.range k, aCoeff N t) +
            aCoeff N k + ∑ t ∈ Finset.Ico (k + 1) (j - 1), aCoeff N t +
            ((N : ℝ) - j) / ((N : ℝ) - j + 1) = 1 := by
          have hw := dualOHM_weights_sum_eq_one hj1 hjN
          have hsplit : ∑ t ∈ Finset.range (j - 1), aCoeff N t =
              (∑ t ∈ Finset.range k, aCoeff N t) + aCoeff N k +
                ∑ t ∈ Finset.Ico (k + 1) (j - 1), aCoeff N t := by
            have hk_lt_jm1 : k < j - 1 := by omega
            rw [← Nat.Ico_zero_eq_range,
              ← Finset.sum_Ico_consecutive (aCoeff N) (Nat.zero_le k) hk_lt_jm1.le,
              Nat.Ico_zero_eq_range]
            have hico : Finset.Ico k (j - 1) = insert k (Finset.Ico (k + 1) (j - 1)) := by
              ext t
              simp only [Finset.mem_Ico, Finset.mem_insert]
              omega
            rw [hico, Finset.sum_insert (by simp)]
            ring
          linarith
        let w₀ : ℝ := 1 / (N : ℝ) + ∑ t ∈ Finset.range k, aCoeff N t
        have hw₀ : 0 ≤ w₀ := by
          refine add_nonneg (by positivity) (Finset.sum_nonneg fun t ht ↦ ?_)
          exact (aCoeff_pos (by have := Finset.mem_range.mp ht; omega)).le
        let s_ico := Finset.Ico k (j - 1)
        have hs_ico : s_ico = insert k (Finset.Ico (k + 1) (j - 1)) := by
          ext t
          simp only [s_ico, Finset.mem_Ico, Finset.mem_insert]
          omega
        let y_diff : ℕ → Ω × Ω → H := fun t p ↦
          if t = k then T k p.1 (x k p.1) - T k p.2 (x k p.1)
          else T t p.1 (x t p.1) - T t p.1 (xk t p)
        have h_pt_convex : ∀ p : Ω × Ω,
            ‖x j p.1 - xk j p‖ ^ 2 ≤
              aCoeff N k * ‖T k p.1 (x k p.1) - T k p.2 (x k p.1)‖ ^ 2 +
                (∑ t ∈ Finset.Ico (k + 1) (j - 1),
                  aCoeff N t * ‖T t p.1 (x t p.1) - T t p.1 (xk t p)‖ ^ 2) +
                (((N : ℝ) - j) / ((N : ℝ) - j + 1)) *
                  ‖T (j - 1) p.1 (x (j - 1) p.1) - T (j - 1) p.1 (xk (j - 1) p)‖ ^ 2 := by
          intro p
          have h_vec_eq : x j p.1 - xk j p =
              w₀ • (0 : H) +
                (∑ t ∈ s_ico, aCoeff N t • y_diff t p) +
                (((N : ℝ) - j) / ((N : ℝ) - j + 1)) • y_diff (j - 1) p := by
            rw [h_unroll_diff p, hs_ico, Finset.sum_insert (by simp)]
            have hy_k : y_diff k p = T k p.1 (x k p.1) - T k p.2 (x k p.1) := by simp [y_diff]
            have hy_rest : ∑ t ∈ Finset.Ico (k + 1) (j - 1), aCoeff N t • y_diff t p =
                ∑ t ∈ Finset.Ico (k + 1) (j - 1),
                  aCoeff N t • (T t p.1 (x t p.1) - T t p.1 (xk t p)) := by
              refine Finset.sum_congr rfl fun t ht ↦ ?_
              have htk : t ≠ k := by rw [Finset.mem_Ico] at ht; omega
              simp [y_diff, htk]
            have hy_last : y_diff (j - 1) p =
                T (j - 1) p.1 (x (j - 1) p.1) - T (j - 1) p.1 (xk (j - 1) p) := by
              have hjk : j - 1 ≠ k := by omega
              simp [y_diff, hjk]
            rw [hy_k, hy_rest, hy_last]
            simp [smul_zero]
          have hw_s : ∀ t ∈ s_ico, 0 ≤ aCoeff N t := fun t ht ↦ by
            rw [Finset.mem_Ico] at ht
            exact (aCoeff_pos (by omega)).le
          have hw_last : 0 ≤ ((N : ℝ) - j) / ((N : ℝ) - j + 1) := by
            have hjN' : (j : ℝ) ≤ N := by exact_mod_cast hjN.le
            exact div_nonneg (by linarith) (by linarith)
          have hsum' : w₀ + ∑ t ∈ s_ico, aCoeff N t + ((N : ℝ) - j) / ((N : ℝ) - j + 1) = 1 := by
            rw [hs_ico, Finset.sum_insert (by simp)]
            linarith [h_w_sum]
          have hconv := norm_sq_convex_comb hw₀ hw_s hw_last hsum' (y₀ := (0 : H))
            (y := fun t ↦ y_diff t p) (y_last := y_diff (j - 1) p)
          rw [← h_vec_eq, hs_ico, Finset.sum_insert (by simp)] at hconv
          simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
            zero_add] at hconv
          have hy_k : y_diff k p = T k p.1 (x k p.1) - T k p.2 (x k p.1) := by simp [y_diff]
          have hy_rest : ∑ t ∈ Finset.Ico (k + 1) (j - 1), aCoeff N t * ‖y_diff t p‖ ^ 2 =
              ∑ t ∈ Finset.Ico (k + 1) (j - 1),
                aCoeff N t * ‖T t p.1 (x t p.1) - T t p.1 (xk t p)‖ ^ 2 := by
            refine Finset.sum_congr rfl fun t ht ↦ ?_
            have htk : t ≠ k := by rw [Finset.mem_Ico] at ht; omega
            simp [y_diff, htk]
          have hy_last : y_diff (j - 1) p =
              T (j - 1) p.1 (x (j - 1) p.1) - T (j - 1) p.1 (xk (j - 1) p) := by
            have hjk : j - 1 ≠ k := by omega
            simp [y_diff, hjk]
          rwa [hy_k, hy_rest, hy_last] at hconv
        have h_lhs_lp : MemLp (fun p : Ω × Ω ↦ x j p.1 - xk j p) 2 (P.prod P) :=
          ((memLp_sDualOHM hN hfix hcond hjN (by omega)).comp_measurePreserving
            measurePreserving_fst).sub (memLp_sDualOHM hN hfix hcond_k hjN (by omega))
        have h_lhs_int : Integrable (fun p : Ω × Ω ↦ ‖x j p.1 - xk j p‖ ^ 2) (P.prod P) :=
          (memLp_two_iff_integrable_sq_norm h_lhs_lp.aestronglyMeasurable).mp h_lhs_lp
        have hkM : k < M := lt_of_lt_of_le (by omega) hMN
        have h_k_lp :
            MemLp (fun p : Ω × Ω ↦ T k p.1 (x k p.1) - T k p.2 (x k p.1)) 2 (P.prod P) := by
          have hk_meas : Measurable[⨆ i < k, m i] (x k) :=
            measurable_sDualOHM fun i hi ↦ hcond.jointly_meas i (lt_trans hi hkM)
          have hk_lp : MemLp (x k) 2 P :=
            memLp_sDualOHM hN hfix hcond (lt_trans (Nat.lt_succ_self k) hk) hkM.le
          have hm_past_le : (⨆ i < k, m i) ≤ mΩ :=
            iSup₂_le fun i hi ↦ hcond.hm_le i (lt_trans hi hkM)
          have hind_k := indep_prefix_of_iIndep hcond.hm_le hcond.indep hkM
          let mH : MeasurableSpace H := inferInstance
          let f1 : H × Ω → H := fun q ↦ T k q.2 q.1 - xstar
          have hf1_meas : @Measurable (H × Ω) H (mH.prod (m k)) inferInstance f1 := by
            have hT_swap : @Measurable (H × Ω) H (mH.prod (m k)) inferInstance
                (fun q : H × Ω ↦ T k q.2 q.1) := by
              let : MeasurableSpace (H × Ω) := mH.prod (m k)
              let : MeasurableSpace Ω := m k
              exact (hcond.jointly_meas k hkM).comp (measurable_snd.prodMk measurable_fst)
            exact hT_swap.sub measurable_const
          have hf1_lp : ∀ u : H, MemLp (fun ω ↦ f1 (u, ω)) 2 P := fun u ↦
            (hcond.memLp_map k hkM u).sub (memLp_const xstar)
          have hf1_bd : ∀ u : H, ∫ ω, ‖f1 (u, ω)‖ ^ 2 ∂P ≤ (1 + ρ k) * ‖u - xstar‖ ^ 2 + σSq k :=
            fun u ↦ by
              have hb := hcond.bias_le k hkM u xstar
              rw [hfix, sub_self, norm_zero] at hb
              dsimp only [f1]
              nlinarith
          have h1_lp : MemLp (fun p : Ω × Ω ↦ T k p.1 (x k p.1)) 2 (P.prod P) := by
            have hl := (memLp_two_comp_of_indep hm_past_le (hcond.hm_le k hkM) hind_k hk_meas hk_lp
              hf1_meas hf1_lp (by linarith [hcond.rho_nonneg k hkM])
              (hcond.sigmaSq_nonneg k hkM) hf1_bd).1
            have hl' : MemLp (fun ω ↦ T k ω (x k ω)) 2 P := by
              have heq : (fun ω ↦ T k ω (x k ω)) = fun ω ↦ f1 (x k ω, ω) + xstar := by
                ext ω; simp [f1]
              rw [heq]
              exact hl.add (memLp_const xstar)
            exact hl'.comp_measurePreserving measurePreserving_fst
          have h2_lp : MemLp (fun p : Ω × Ω ↦ T k p.2 (x k p.1)) 2 (P.prod P) := by
            have hm1 : (⨆ i < k, m i).comap Prod.fst ≤ (inferInstance : MeasurableSpace (Ω × Ω)) :=
              (MeasurableSpace.comap_mono hm_past_le).trans measurable_fst.comap_le
            have hm2 : (m k).comap Prod.snd ≤ (inferInstance : MeasurableSpace (Ω × Ω)) :=
              (MeasurableSpace.comap_mono (hcond.hm_le k hkM)).trans measurable_snd.comap_le
            have hind_p :
                Indep ((⨆ i < k, m i).comap Prod.fst) ((m k).comap Prod.snd) (P.prod P) := by
              have h_prod : Indep (mΩ.comap (Prod.fst : Ω × Ω → Ω))
                  (mΩ.comap (Prod.snd : Ω × Ω → Ω)) (P.prod P) := by
                rw [← IndepFun_iff_Indep]
                exact indepFun_prod measurable_id measurable_id
              exact indep_of_indep_of_le h_prod (MeasurableSpace.comap_mono hm_past_le)
                (MeasurableSpace.comap_mono (hcond.hm_le k hkM))
            have hX_p : Measurable[(⨆ i < k, m i).comap Prod.fst] (fun p : Ω × Ω ↦ x k p.1) :=
              hk_meas.comp (comap_measurable Prod.fst)
            have hf_p : @Measurable (H × (Ω × Ω)) H (mH.prod ((m k).comap Prod.snd)) inferInstance
                (fun q ↦ T k q.2.2 q.1 - xstar) := by
              have hT_p : @Measurable (H × (Ω × Ω)) H (mH.prod ((m k).comap Prod.snd)) inferInstance
                  (fun q ↦ T k q.2.2 q.1) := by
                let : MeasurableSpace (H × (Ω × Ω)) := mH.prod ((m k).comap Prod.snd)
                let : MeasurableSpace (Ω × Ω) := (m k).comap Prod.snd
                let : MeasurableSpace Ω := m k
                exact (hcond.jointly_meas k hkM).comp
                  (((comap_measurable Prod.snd).comp measurable_snd).prodMk measurable_fst)
              exact hT_p.sub measurable_const
            have hf_p_lp : ∀ u : H, MemLp (fun p : Ω × Ω ↦ T k p.2 u - xstar) 2 (P.prod P) :=
              fun u ↦ (hf1_lp u).comp_measurePreserving measurePreserving_snd
            have hf_p_bd : ∀ u : H, ∫ p : Ω × Ω, ‖T k p.2 u - xstar‖ ^ 2 ∂(P.prod P) ≤
                (1 + ρ k) * ‖u - xstar‖ ^ 2 + σSq k := fun u ↦ by
              have h_mp := (measurePreserving_snd (μ := P) (ν := P)).map_eq
              have hm_eq : ∫ p : Ω × Ω, ‖T k p.2 u - xstar‖ ^ 2 ∂(P.prod P) =
                  ∫ ω, ‖T k ω u - xstar‖ ^ 2 ∂P := by
                have h_ae : AEMeasurable (Prod.snd : Ω × Ω → Ω) (P.prod P) :=
                  measurable_snd.aemeasurable
                have h_sm : AEStronglyMeasurable (fun ω ↦ ‖T k ω u - xstar‖ ^ 2)
                    (Measure.map Prod.snd (P.prod P)) := by
                  rw [h_mp]
                  exact ((hf1_lp u).aestronglyMeasurable.norm.pow 2)
                rw [← integral_map h_ae h_sm, h_mp]
              rw [hm_eq]
              exact hf1_bd u
            have hl := (memLp_two_comp_of_indep hm1 hm2 hind_p hX_p
              (hk_lp.comp_measurePreserving measurePreserving_fst) hf_p hf_p_lp
              (by linarith [hcond.rho_nonneg k hkM]) (hcond.sigmaSq_nonneg k hkM) hf_p_bd).1
            have heq : (fun p : Ω × Ω ↦ T k p.2 (x k p.1)) =
                fun p ↦ (T k p.2 (x k p.1) - xstar) + xstar := by
              ext p; abel
            rw [heq]
            exact hl.add (memLp_const xstar)
          exact h1_lp.sub h2_lp
        have h_k_int : Integrable (fun p : Ω × Ω ↦ ‖T k p.1 (x k p.1) - T k p.2 (x k p.1)‖ ^ 2)
            (P.prod P) :=
          (memLp_two_iff_integrable_sq_norm h_k_lp.aestronglyMeasurable).mp h_k_lp
        have h_k_eval : ∫ p : Ω × Ω, ‖T k p.1 (x k p.1) - T k p.2 (x k p.1)‖ ^ 2 ∂(P.prod P) =
            2 * νSq := by
          have hS_meas : Measurable (S k) := (stronglyMeasurable_meanMap hcond hkM).measurable
          have hk_meas : Measurable[⨆ i < k, m i] (x k) :=
            measurable_sDualOHM fun i hi ↦ hcond.jointly_meas i (lt_trans hi hkM)
          have hk_lp : MemLp (x k) 2 P :=
            memLp_sDualOHM hN hfix hcond (lt_trans (Nat.lt_succ_self k) hk) hkM.le
          have hm_past_le : (⨆ i < k, m i) ≤ mΩ :=
            iSup₂_le fun i hi ↦ hcond.hm_le i (lt_trans hi hkM)
          have hind_k := indep_prefix_of_iIndep hcond.hm_le hcond.indep hkM
          let mH : MeasurableSpace H := inferInstance
          let f_cen : H × Ω → H := fun q ↦ T k q.2 q.1 - S k q.1
          have hf_cen_meas : @Measurable (H × Ω) H (mH.prod (m k)) inferInstance f_cen := by
            have hT_swap : @Measurable (H × Ω) H (mH.prod (m k)) inferInstance
                (fun q : H × Ω ↦ T k q.2 q.1) := by
              let : MeasurableSpace (H × Ω) := mH.prod (m k)
              let : MeasurableSpace Ω := m k
              exact (hcond.jointly_meas k hkM).comp (measurable_snd.prodMk measurable_fst)
            exact hT_swap.sub (hS_meas.comp measurable_fst)
          have hf_cen_lp : ∀ u : H, MemLp (fun ω ↦ f_cen (u, ω)) 2 P := fun u ↦
            (hcond.memLp_map k hkM u).sub (memLp_const (S k u))
          have hcen_bd : ∀ u : H, ∫ ω, ‖f_cen (u, ω)‖ ^ 2 ∂P ≤ 2 * ρ k * ‖u - xstar‖ ^ 2 + σSq k :=
            fun u ↦ centered_variance_le hcond hkM u
          have h_cen_lp : MemLp (fun ω ↦ T k ω (x k ω) - S k (x k ω)) 2 P :=
            (memLp_two_comp_of_indep hm_past_le (hcond.hm_le k hkM) hind_k hk_meas hk_lp
              hf_cen_meas hf_cen_lp (by linarith [hcond.rho_nonneg k hkM])
              (hcond.sigmaSq_nonneg k hkM) hcen_bd).1
          have h_cen1_lp : MemLp (fun p : Ω × Ω ↦ T k p.1 (x k p.1) - S k (x k p.1)) 2 (P.prod P) :=
            h_cen_lp.comp_measurePreserving measurePreserving_fst
          have h_cen2_lp :
              MemLp (fun p : Ω × Ω ↦ T k p.2 (x k p.1) - S k (x k p.1)) 2 (P.prod P) := by
            have hm1 : (⨆ i < k, m i).comap Prod.fst ≤ (inferInstance : MeasurableSpace (Ω × Ω)) :=
              (MeasurableSpace.comap_mono hm_past_le).trans measurable_fst.comap_le
            have hm2 : (m k).comap Prod.snd ≤ (inferInstance : MeasurableSpace (Ω × Ω)) :=
              (MeasurableSpace.comap_mono (hcond.hm_le k hkM)).trans measurable_snd.comap_le
            have hind_p :
                Indep ((⨆ i < k, m i).comap Prod.fst) ((m k).comap Prod.snd) (P.prod P) := by
              have h_prod : Indep (mΩ.comap (Prod.fst : Ω × Ω → Ω))
                  (mΩ.comap (Prod.snd : Ω × Ω → Ω)) (P.prod P) := by
                rw [← IndepFun_iff_Indep]
                exact indepFun_prod measurable_id measurable_id
              exact indep_of_indep_of_le h_prod (MeasurableSpace.comap_mono hm_past_le)
                (MeasurableSpace.comap_mono (hcond.hm_le k hkM))
            have hX_p : Measurable[(⨆ i < k, m i).comap Prod.fst] (fun p : Ω × Ω ↦ x k p.1) :=
              hk_meas.comp (comap_measurable Prod.fst)
            have hf_p : @Measurable (H × (Ω × Ω)) H (mH.prod ((m k).comap Prod.snd)) inferInstance
                (fun q ↦ T k q.2.2 q.1 - S k q.1) := by
              have hT_p : @Measurable (H × (Ω × Ω)) H (mH.prod ((m k).comap Prod.snd)) inferInstance
                  (fun q ↦ T k q.2.2 q.1) := by
                let : MeasurableSpace (H × (Ω × Ω)) := mH.prod ((m k).comap Prod.snd)
                let : MeasurableSpace (Ω × Ω) := (m k).comap Prod.snd
                let : MeasurableSpace Ω := m k
                exact (hcond.jointly_meas k hkM).comp
                  (((comap_measurable Prod.snd).comp measurable_snd).prodMk measurable_fst)
              exact hT_p.sub (hS_meas.comp measurable_fst)
            have hf_p_lp : ∀ u : H, MemLp (fun p : Ω × Ω ↦ T k p.2 u - S k u) 2 (P.prod P) :=
              fun u ↦ (hf_cen_lp u).comp_measurePreserving measurePreserving_snd
            have hf_p_bd : ∀ u : H, ∫ p : Ω × Ω, ‖T k p.2 u - S k u‖ ^ 2 ∂(P.prod P) ≤
                2 * ρ k * ‖u - xstar‖ ^ 2 + σSq k := fun u ↦ by
              have h_mp := (measurePreserving_snd (μ := P) (ν := P)).map_eq
              have hm_eq : ∫ p : Ω × Ω, ‖T k p.2 u - S k u‖ ^ 2 ∂(P.prod P) =
                  ∫ ω, ‖T k ω u - S k u‖ ^ 2 ∂P := by
                have h_ae : AEMeasurable (Prod.snd : Ω × Ω → Ω) (P.prod P) :=
                  measurable_snd.aemeasurable
                have h_sm : AEStronglyMeasurable (fun ω ↦ ‖T k ω u - S k u‖ ^ 2)
                    (Measure.map Prod.snd (P.prod P)) := by
                  rw [h_mp]
                  exact ((hf_cen_lp u).aestronglyMeasurable.norm.pow 2)
                rw [← integral_map h_ae h_sm, h_mp]
              rw [hm_eq]
              exact hcen_bd u
            exact (memLp_two_comp_of_indep hm1 hm2 hind_p hX_p
              (hk_lp.comp_measurePreserving measurePreserving_fst) hf_p hf_p_lp
              (by linarith [hcond.rho_nonneg k hkM]) (hcond.sigmaSq_nonneg k hkM) hf_p_bd).1
          have h_cen1_sq := (memLp_two_iff_integrable_sq_norm h_cen1_lp.aestronglyMeasurable).mp
            h_cen1_lp
          have h_cen2_sq := (memLp_two_iff_integrable_sq_norm h_cen2_lp.aestronglyMeasurable).mp
            h_cen2_lp
          have h_cross_int := integrable_inner_of_memLp h_cen1_lp h_cen2_lp
          have h_cross_zero :
              ∫ p : Ω × Ω,
                ⟪T k p.1 (x k p.1) - S k (x k p.1), T k p.2 (x k p.1) - S k (x k p.1)⟫_ℝ
                  ∂(P.prod P) = 0 := by
            rw [integral_prod _ h_cross_int]
            refine integral_eq_zero_of_ae (Eventually.of_forall fun ω₁ ↦ ?_)
            have h_inner_int : Integrable (fun ω₂ ↦ T k ω₂ (x k ω₁) - S k (x k ω₁)) P :=
              ((hcond.memLp_map k hkM (x k ω₁)).sub (memLp_const (S k (x k ω₁)))).integrable
                one_le_two
            have h_inner_eq :
                ∫ ω₂, ⟪T k ω₁ (x k ω₁) - S k (x k ω₁), T k ω₂ (x k ω₁) - S k (x k ω₁)⟫_ℝ ∂P =
                  ⟪T k ω₁ (x k ω₁) - S k (x k ω₁),
                    ∫ ω₂, (T k ω₂ (x k ω₁) - S k (x k ω₁)) ∂P⟫_ℝ :=
              integral_inner h_inner_int _
            change (∫ ω₂,
              ⟪T k ω₁ (x k ω₁) - S k (x k ω₁), T k ω₂ (x k ω₁) - S k (x k ω₁)⟫_ℝ ∂P) = 0
            rw [h_inner_eq,
              integral_sub ((hcond.memLp_map k hkM (x k ω₁)).integrable one_le_two)
                (integrable_const _), ← meanMap_def, integral_const, probReal_univ, one_smul,
              sub_self, inner_zero_right]
          have h_cen1_eq :
              ∫ p : Ω × Ω, ‖T k p.1 (x k p.1) - S k (x k p.1)‖ ^ 2 ∂(P.prod P) = νSq := by
            have h_mp := (measurePreserving_fst (μ := P) (ν := P)).map_eq
            have h_ae : AEMeasurable (Prod.fst : Ω × Ω → Ω) (P.prod P) :=
              measurable_fst.aemeasurable
            have h_sm : AEStronglyMeasurable (fun ω ↦ ‖T k ω (x k ω) - S k (x k ω)‖ ^ 2)
                (Measure.map Prod.fst (P.prod P)) := by
              rw [h_mp]
              exact h_cen_lp.aestronglyMeasurable.norm.pow 2
            rw [← integral_map h_ae h_sm, h_mp]
          have h_cen2_eq :
              ∫ p : Ω × Ω, ‖T k p.2 (x k p.1) - S k (x k p.1)‖ ^ 2 ∂(P.prod P) = νSq := by
            have h_sq_prod :
                ∫ p : Ω × Ω, ‖T k p.2 (x k p.1) - S k (x k p.1)‖ ^ 2 ∂(P.prod P) =
                  ∫ ω₁, (∫ ω₂, ‖T k ω₂ (x k ω₁) - S k (x k ω₁)‖ ^ 2 ∂P) ∂P :=
              integral_prod _ h_cen2_sq
            have h_sq_meas : @Measurable (H × Ω) ℝ (mH.prod (m k)) inferInstance
                (fun q ↦ ‖f_cen q‖ ^ 2) :=
              (measurable_norm.comp hf_cen_meas).pow_const 2
            have h_sq_int : Integrable (fun ω ↦ ‖f_cen (x k ω, ω)‖ ^ 2) P :=
              (memLp_two_iff_integrable_sq_norm h_cen_lp.aestronglyMeasurable).mp h_cen_lp
            have h_ind := integral_comp_of_indep hm_past_le (hcond.hm_le k hkM) hind_k hk_meas
              h_sq_meas.stronglyMeasurable h_sq_int
            exact h_sq_prod.trans h_ind.2.symm
          have hexp : ∀ p : Ω × Ω, ‖T k p.1 (x k p.1) - T k p.2 (x k p.1)‖ ^ 2 =
              (‖T k p.1 (x k p.1) - S k (x k p.1)‖ ^ 2 -
                2 * ⟪T k p.1 (x k p.1) - S k (x k p.1), T k p.2 (x k p.1) - S k (x k p.1)⟫_ℝ) +
                ‖T k p.2 (x k p.1) - S k (x k p.1)‖ ^ 2 := fun p ↦ by
            rw [show T k p.1 (x k p.1) - T k p.2 (x k p.1) =
              (T k p.1 (x k p.1) - S k (x k p.1)) - (T k p.2 (x k p.1) - S k (x k p.1)) by abel,
              norm_sub_sq_real]
          simp_rw [hexp]
          have h_add_eq := integral_add (h_cen1_sq.sub (h_cross_int.const_mul 2)) h_cen2_sq
          have h_sub_eq := integral_sub h_cen1_sq (h_cross_int.const_mul 2)
          calc
            ∫ p : Ω × Ω,
                ((‖T k p.1 (x k p.1) - S k (x k p.1)‖ ^ 2 -
                  2 * ⟪T k p.1 (x k p.1) - S k (x k p.1), T k p.2 (x k p.1) - S k (x k p.1)⟫_ℝ) +
                  ‖T k p.2 (x k p.1) - S k (x k p.1)‖ ^ 2) ∂(P.prod P)
                = ∫ p : Ω × Ω,
                    (‖T k p.1 (x k p.1) - S k (x k p.1)‖ ^ 2 -
                      2 * ⟪T k p.1 (x k p.1) - S k (x k p.1), T k p.2 (x k p.1) - S k (x k p.1)⟫_ℝ)
                      ∂(P.prod P) +
                    ∫ p : Ω × Ω, ‖T k p.2 (x k p.1) - S k (x k p.1)‖ ^ 2 ∂(P.prod P) := h_add_eq
            _ = (∫ p : Ω × Ω, ‖T k p.1 (x k p.1) - S k (x k p.1)‖ ^ 2 ∂(P.prod P) -
                  ∫ p : Ω × Ω,
                    2 * ⟪T k p.1 (x k p.1) - S k (x k p.1), T k p.2 (x k p.1) - S k (x k p.1)⟫_ℝ
                      ∂(P.prod P)) +
                  ∫ p : Ω × Ω, ‖T k p.2 (x k p.1) - S k (x k p.1)‖ ^ 2 ∂(P.prod P) := by
                rw [h_sub_eq]
            _ = 2 * νSq := by rw [integral_const_mul, h_cross_zero, h_cen1_eq, h_cen2_eq]; ring
        have h_t_int : ∀ t ∈ Finset.Ico (k + 1) j,
            Integrable (fun p : Ω × Ω ↦ ‖T t p.1 (x t p.1) - T t p.1 (xk t p)‖ ^ 2)
              (P.prod P) := by
          intro t ht
          rw [Finset.mem_Ico] at ht
          have ht_gt : k < t := ht.1
          have ht_lt : t < j := ht.2
          have htN : t < N := lt_trans ht_lt hjN
          have htM : t < M := lt_of_lt_of_le (by omega) hMN
          have h_xt_meas : Measurable[⨆ i < t, (m i).comap Prod.fst] (fun p : Ω × Ω ↦ x t p.1) := by
            have h1 := measurable_sDualOHM (N := N) (T := T) (x₀ := x₀) (m := m) (k := t)
              fun i hi ↦ hcond.jointly_meas i (lt_trans hi htM)
            have h_comap : @Measurable (Ω × Ω) Ω (⨆ i < t, (m i).comap Prod.fst)
                (⨆ i < t, m i) Prod.fst := by
              rw [show (⨆ i < t, (m i).comap Prod.fst) = (⨆ i < t, m i).comap Prod.fst by
                simp only [MeasurableSpace.comap_iSup]]
              exact comap_measurable Prod.fst
            exact h1.comp h_comap
          have h_xkt_meas : Measurable[(⨆ i < t, (m i).comap Prod.fst) ⊔ (m k).comap Prod.snd]
              (fun p : Ω × Ω ↦ xk t p) := by
            have h_m_le : ∀ i < t, copySigma m k i ≤
                (⨆ r < t, (m r).comap Prod.fst) ⊔ (m k).comap Prod.snd := fun i hi ↦ by
              by_cases hik : i = k
              · subst hik; simp only [copySigma_self]; exact le_sup_right
              · simp only [copySigma_of_ne m hik]
                exact (le_iSup₂ (f := fun (r : ℕ) (_ : r < t) ↦ (m r).comap Prod.fst) i hi).trans
                  le_sup_left
            exact (measurable_sDualOHM fun i hi ↦ hcond_k.jointly_meas i
              (lt_trans hi htM)).mono (iSup₂_le h_m_le) le_rfl
          have h_past_meas : Measurable[(⨆ i < t, (m i).comap Prod.fst) ⊔ (m k).comap Prod.snd]
              (fun p : Ω × Ω ↦ (x t p.1, xk t p)) :=
            (h_xt_meas.mono le_sup_left le_rfl).prodMk h_xkt_meas
          have h_past_le : (⨆ i < t, (m i).comap Prod.fst) ⊔ (m k).comap Prod.snd ≤
              (inferInstance : MeasurableSpace (Ω × Ω)) :=
            sup_le (iSup₂_le fun i hi ↦
              (MeasurableSpace.comap_mono (hcond.hm_le i (lt_trans hi htM))).trans
                measurable_fst.comap_le)
              ((MeasurableSpace.comap_mono (hcond.hm_le k (lt_trans ht_gt htM))).trans
                measurable_snd.comap_le)
          have h_mt_le : (m t).comap Prod.fst ≤ (inferInstance : MeasurableSpace (Ω × Ω)) :=
            (MeasurableSpace.comap_mono (hcond.hm_le t htM)).trans measurable_fst.comap_le
          have h_ind := indep_both_of_gt hcond.hm_le hcond.indep ht_gt htM
          have h_xt_lp : MemLp (fun p : Ω × Ω ↦ x t p.1) 2 (P.prod P) :=
            (memLp_sDualOHM hN hfix hcond htN htM.le).comp_measurePreserving measurePreserving_fst
          have h_xkt_lp : MemLp (fun p : Ω × Ω ↦ xk t p) 2 (P.prod P) :=
            memLp_sDualOHM hN hfix hcond_k htN htM.le
          let mH : MeasurableSpace H := inferInstance
          let mHH : MeasurableSpace (H × H) := mH.prod mH
          let f_stab : (H × H) × (Ω × Ω) → H := fun q ↦ T t q.2.1 q.1.1 - T t q.2.1 q.1.2
          have hf_meas : @Measurable ((H × H) × (Ω × Ω)) H
              (mHH.prod ((m t).comap Prod.fst)) inferInstance f_stab := by
            let : MeasurableSpace ((H × H) × (Ω × Ω)) := mHH.prod ((m t).comap Prod.fst)
            let : MeasurableSpace (Ω × Ω) := (m t).comap Prod.fst
            let : MeasurableSpace Ω := m t
            have h1 : @Measurable ((H × H) × (Ω × Ω)) H
                (mHH.prod ((m t).comap Prod.fst)) inferInstance
                (fun q ↦ T t q.2.1 q.1.1) :=
              (hcond.jointly_meas t htM).comp
                (((comap_measurable Prod.fst).comp measurable_snd).prodMk
                  (measurable_fst.comp measurable_fst))
            have h2 : @Measurable ((H × H) × (Ω × Ω)) H
                (mHH.prod ((m t).comap Prod.fst)) inferInstance
                (fun q ↦ T t q.2.1 q.1.2) :=
              (hcond.jointly_meas t htM).comp
                (((comap_measurable Prod.fst).comp measurable_snd).prodMk
                  (measurable_snd.comp measurable_fst))
            exact h1.sub h2
          have hf_lp : ∀ uv : H × H,
              MemLp (fun p : Ω × Ω ↦ f_stab (uv, p)) 2 (P.prod P) := fun uv ↦
            ((hcond.memLp_map t htM uv.1).sub
              (hcond.memLp_map t htM uv.2)).comp_measurePreserving measurePreserving_fst
          have hf_bd : ∀ uv : H × H,
              ∫ p : Ω × Ω, ‖f_stab (uv, p)‖ ^ 2 ∂(P.prod P) ≤
                ‖uv.1 - uv.2‖ ^ 2 + ρ t * (‖uv.1 - xstar‖ ^ 2 + ‖uv.2 - xstar‖ ^ 2 + σSq t) := by
            intro uv
            have h_mp := (measurePreserving_fst (μ := P) (ν := P)).map_eq
            have hm_eq : ∫ p : Ω × Ω, ‖T t p.1 uv.1 - T t p.1 uv.2‖ ^ 2 ∂(P.prod P) =
                ∫ ω, ‖T t ω uv.1 - T t ω uv.2‖ ^ 2 ∂P := by
              have h_ae : AEMeasurable (Prod.fst : Ω × Ω → Ω) (P.prod P) :=
                measurable_fst.aemeasurable
              have h_sm : AEStronglyMeasurable (fun ω ↦ ‖T t ω uv.1 - T t ω uv.2‖ ^ 2)
                  (Measure.map Prod.fst (P.prod P)) := by
                rw [h_mp]
                exact ((hcond.memLp_map t htM uv.1).sub
                  (hcond.memLp_map t htM uv.2)).aestronglyMeasurable.norm.pow 2
              rw [← integral_map h_ae h_sm, h_mp]
            rw [hm_eq]
            exact hcond.stab_le t htM uv.1 uv.2
          have h_comp_meas : Measurable (fun p : Ω × Ω ↦ T t p.1 (x t p.1) - T t p.1 (xk t p)) := by
            have h_pair : @Measurable (Ω × Ω) ((H × H) × (Ω × Ω)) inferInstance
                (mHH.prod ((m t).comap Prod.fst)) (fun p ↦ ((x t p.1, xk t p), p)) :=
              (h_past_meas.mono h_past_le le_rfl).prodMk (measurable_id.mono h_mt_le le_rfl)
            exact hf_meas.comp h_pair
          have hg_meas : @Measurable ((H × H) × (Ω × Ω)) ℝ≥0∞
              (mHH.prod ((m t).comap Prod.fst)) inferInstance (fun q ↦ ‖f_stab q‖ₑ ^ (2 : ℕ)) :=
            (measurable_eNorm.comp hf_meas).pow_const 2
          have h_lint_eq := lintegral_comp_of_indep h_past_le h_mt_le h_ind h_past_meas hg_meas
          have h_rhs_int : Integrable (fun p : Ω × Ω ↦
              ‖x t p.1 - xk t p‖ ^ 2 +
                ρ t * (‖x t p.1 - xstar‖ ^ 2 + ‖xk t p - xstar‖ ^ 2 + σSq t)) (P.prod P) :=
            let lp1 := h_xt_lp.sub h_xkt_lp
            let lp2 := h_xt_lp.sub (memLp_const xstar)
            let lp3 := h_xkt_lp.sub (memLp_const xstar)
            ((memLp_two_iff_integrable_sq_norm lp1.aestronglyMeasurable).mp lp1).add
              ((((memLp_two_iff_integrable_sq_norm lp2.aestronglyMeasurable).mp lp2).add
                ((memLp_two_iff_integrable_sq_norm lp3.aestronglyMeasurable).mp lp3) |>.add
                (integrable_const (σSq t))).const_mul (ρ t))
          have h_lint_le :
              ∫⁻ p : Ω × Ω, ‖f_stab ((x t p.1, xk t p), p)‖ₑ ^ (2 : ℕ) ∂(P.prod P) ≤
                ∫⁻ p : Ω × Ω, ENNReal.ofReal (‖x t p.1 - xk t p‖ ^ 2 +
                  ρ t * (‖x t p.1 - xstar‖ ^ 2 + ‖xk t p - xstar‖ ^ 2 + σSq t)) ∂(P.prod P) := by
            rw [h_lint_eq]
            refine lintegral_mono fun p ↦ ?_
            rw [lintegral_enorm_sq_eq_ofReal_integral (hf_lp (x t p.1, xk t p))]
            exact ENNReal.ofReal_le_ofReal (hf_bd (x t p.1, xk t p))
          have h_lint_lt :
              ∫⁻ p : Ω × Ω, ‖f_stab ((x t p.1, xk t p), p)‖ₑ ^ (2 : ℕ) ∂(P.prod P) < ⊤ := by
            refine lt_of_le_of_lt h_lint_le ?_
            have h_nn : ∀ p : Ω × Ω, 0 ≤ ‖x t p.1 - xk t p‖ ^ 2 +
                ρ t * (‖x t p.1 - xstar‖ ^ 2 + ‖xk t p - xstar‖ ^ 2 + σSq t) := fun p ↦ by
              have hρ := hcond.rho_nonneg t htM
              have hσ := hcond.sigmaSq_nonneg t htM
              positivity
            rw [← ofReal_integral_eq_lintegral_ofReal h_rhs_int (Eventually.of_forall h_nn)]
            exact ENNReal.ofReal_lt_top
          have h_comp_lp : MemLp (fun p : Ω × Ω ↦ f_stab ((x t p.1, xk t p), p)) 2 (P.prod P) :=
            memLp_two_of_lintegral_enorm_sq_lt_top h_comp_meas.aestronglyMeasurable h_lint_lt
          exact (memLp_two_iff_integrable_sq_norm h_comp_lp.aestronglyMeasurable).mp h_comp_lp
        let w_last : ℝ := ((N : ℝ) - j) / ((N : ℝ) - j + 1)
        have h_sum_int : Integrable (fun p : Ω × Ω ↦
            ∑ t ∈ Finset.Ico (k + 1) (j - 1),
              aCoeff N t * ‖T t p.1 (x t p.1) - T t p.1 (xk t p)‖ ^ 2) (P.prod P) :=
          integrable_finsetSum (Finset.Ico (k + 1) (j - 1)) fun t ht ↦
            (h_t_int t (Finset.mem_Ico.mpr
              ⟨(Finset.mem_Ico.mp ht).1,
                lt_of_lt_of_le (Finset.mem_Ico.mp ht).2 (by omega)⟩)).const_mul _
        have h_last_int : Integrable (fun p : Ω × Ω ↦
            w_last * ‖T (j - 1) p.1 (x (j - 1) p.1) - T (j - 1) p.1 (xk (j - 1) p)‖ ^ 2)
            (P.prod P) :=
          (h_t_int (j - 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)).const_mul w_last
        have h_rhs_int : Integrable (fun p : Ω × Ω ↦
            aCoeff N k * ‖T k p.1 (x k p.1) - T k p.2 (x k p.1)‖ ^ 2 +
              (∑ t ∈ Finset.Ico (k + 1) (j - 1),
                aCoeff N t * ‖T t p.1 (x t p.1) - T t p.1 (xk t p)‖ ^ 2) +
              w_last * ‖T (j - 1) p.1 (x (j - 1) p.1) - T (j - 1) p.1 (xk (j - 1) p)‖ ^ 2)
            (P.prod P) :=
          ((h_k_int.const_mul _).add h_sum_int).add h_last_int
        have h_int_mono := integral_mono h_lhs_int h_rhs_int h_pt_convex
        have h_sum_eq :
            ∫ p : Ω × Ω, (∑ t ∈ Finset.Ico (k + 1) (j - 1),
                aCoeff N t * ‖T t p.1 (x t p.1) - T t p.1 (xk t p)‖ ^ 2) ∂(P.prod P) =
              ∑ t ∈ Finset.Ico (k + 1) (j - 1),
                aCoeff N t *
                ∫ p : Ω × Ω, ‖T t p.1 (x t p.1) - T t p.1 (xk t p)‖ ^ 2 ∂(P.prod P) := by
          have h_isum := integral_finsetSum (Finset.Ico (k + 1) (j - 1)) fun t ht ↦
            (h_t_int t (Finset.mem_Ico.mpr
              ⟨(Finset.mem_Ico.mp ht).1,
                lt_of_lt_of_le (Finset.mem_Ico.mp ht).2 (by omega)⟩)).const_mul (aCoeff N t)
          calc
            ∫ p : Ω × Ω, (∑ t ∈ Finset.Ico (k + 1) (j - 1),
                aCoeff N t * ‖T t p.1 (x t p.1) - T t p.1 (xk t p)‖ ^ 2) ∂(P.prod P)
                = ∑ t ∈ Finset.Ico (k + 1) (j - 1),
                    ∫ p : Ω × Ω, aCoeff N t * ‖T t p.1 (x t p.1) - T t p.1 (xk t p)‖ ^ 2
                      ∂(P.prod P) := h_isum
            _ = ∑ t ∈ Finset.Ico (k + 1) (j - 1),
                  aCoeff N t *
                    ∫ p : Ω × Ω, ‖T t p.1 (x t p.1) - T t p.1 (xk t p)‖ ^ 2 ∂(P.prod P) :=
                Finset.sum_congr rfl fun t _ ↦ integral_const_mul _ _
        have h_rhs_eval :
            ∫ p : Ω × Ω, (aCoeff N k * ‖T k p.1 (x k p.1) - T k p.2 (x k p.1)‖ ^ 2 +
                (∑ t ∈ Finset.Ico (k + 1) (j - 1),
                  aCoeff N t * ‖T t p.1 (x t p.1) - T t p.1 (xk t p)‖ ^ 2) +
                w_last * ‖T (j - 1) p.1 (x (j - 1) p.1) - T (j - 1) p.1 (xk (j - 1) p)‖ ^ 2)
                ∂(P.prod P) =
              2 * aCoeff N k * νSq +
                (∑ t ∈ Finset.Ico (k + 1) (j - 1),
                  aCoeff N t *
                    ∫ p : Ω × Ω, ‖T t p.1 (x t p.1) - T t p.1 (xk t p)‖ ^ 2 ∂(P.prod P)) +
                w_last * ∫ p : Ω × Ω,
                  ‖T (j - 1) p.1 (x (j - 1) p.1) -
                    T (j - 1) p.1 (xk (j - 1) p)‖ ^ 2 ∂(P.prod P) := by
          have ha1 := integral_add ((h_k_int.const_mul (aCoeff N k)).add h_sum_int) h_last_int
          have ha2 := integral_add (h_k_int.const_mul (aCoeff N k)) h_sum_int
          have hm1 : ∫ p : Ω × Ω, aCoeff N k * ‖T k p.1 (x k p.1) - T k p.2 (x k p.1)‖ ^ 2
              ∂(P.prod P) = 2 * aCoeff N k * νSq := by
            rw [integral_const_mul, h_k_eval]
            ring
          have hm2 : ∫ p : Ω × Ω,
              w_last * ‖T (j - 1) p.1 (x (j - 1) p.1) - T (j - 1) p.1 (xk (j - 1) p)‖ ^ 2
                ∂(P.prod P) =
              w_last * ∫ p : Ω × Ω,
                ‖T (j - 1) p.1 (x (j - 1) p.1) -
                  T (j - 1) p.1 (xk (j - 1) p)‖ ^ 2 ∂(P.prod P) :=
            integral_const_mul _ _
          simpa only [Pi.add_apply, ha2, hm1, h_sum_eq, hm2] using ha1
        let c : ℕ → ℝ := fun s ↦ ρ s * (2 * Msq + σSq s)
        have h_ih_all : ∀ t ∈ Finset.Ico (k + 1) j,
            ∫ p : Ω × Ω, ‖x t p.1 - xk t p‖ ^ 2 ∂(P.prod P) ≤
              νSq * (1 + aCoeff N k * ((N : ℝ) - t) * ((N : ℝ) - t - 1)) +
                (1 / 2 : ℝ) * ∑ s ∈ Finset.Ico (k + 1) t,
                  c s * (1 + aCoeff N s * ((N : ℝ) - t) * ((N : ℝ) - t - 1)) := by
          intro t ht
          rw [Finset.mem_Ico] at ht
          exact ih t ht.2 ht.1 (lt_trans ht.2 hjN)
        have h_rec :
            ∫ p : Ω × Ω, ‖x j p.1 - xk j p‖ ^ 2 ∂(P.prod P) ≤
              2 * aCoeff N k * νSq +
                (∑ t ∈ Finset.Ico (k + 1) (j - 1),
                  aCoeff N t *
                    (νSq * (1 + aCoeff N k * ((N : ℝ) - t) * ((N : ℝ) - t - 1)) +
                      (1 / 2 : ℝ) * ∑ s ∈ Finset.Ico (k + 1) t,
                        c s * (1 + aCoeff N s * ((N : ℝ) - t) * ((N : ℝ) - t - 1)) + c t)) +
                w_last *
                  (νSq * (1 + aCoeff N k * ((N : ℝ) - ((j - 1 : ℕ) : ℝ)) *
                      ((N : ℝ) - ((j - 1 : ℕ) : ℝ) - 1)) +
                    (1 / 2 : ℝ) * ∑ s ∈ Finset.Ico (k + 1) (j - 1),
                      c s * (1 + aCoeff N s * ((N : ℝ) - ((j - 1 : ℕ) : ℝ)) *
                        ((N : ℝ) - ((j - 1 : ℕ) : ℝ) - 1)) +
                    c (j - 1)) := by
          refine (h_int_mono.trans_eq h_rhs_eval).trans ?_
          have h_sum_le :
              ∑ t ∈ Finset.Ico (k + 1) (j - 1),
                  aCoeff N t * ∫ p : Ω × Ω, ‖T t p.1 (x t p.1) - T t p.1 (xk t p)‖ ^ 2
                    ∂(P.prod P) ≤
                ∑ t ∈ Finset.Ico (k + 1) (j - 1),
                  aCoeff N t *
                    (νSq * (1 + aCoeff N k * ((N : ℝ) - t) * ((N : ℝ) - t - 1)) +
                      (1 / 2 : ℝ) * ∑ s ∈ Finset.Ico (k + 1) t,
                        c s * (1 + aCoeff N s * ((N : ℝ) - t) * ((N : ℝ) - t - 1)) + c t) := by
            refine Finset.sum_le_sum fun t ht ↦ ?_
            have ht_ico : t ∈ Finset.Ico (k + 1) j :=
              Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp ht).1,
                lt_of_lt_of_le (Finset.mem_Ico.mp ht).2 (by omega)⟩
            have ha_nn : 0 ≤ aCoeff N t := (aCoeff_pos (by rw [Finset.mem_Ico] at ht; omega)).le
            have h1 := h_step_le t ht_ico
            have h2 := h_ih_all t ht_ico
            have h3 : ∫ p : Ω × Ω, ‖T t p.1 (x t p.1) - T t p.1 (xk t p)‖ ^ 2 ∂(P.prod P) ≤
                νSq * (1 + aCoeff N k * ((N : ℝ) - t) * ((N : ℝ) - t - 1)) +
                  (1 / 2 : ℝ) * ∑ s ∈ Finset.Ico (k + 1) t,
                    c s * (1 + aCoeff N s * ((N : ℝ) - t) * ((N : ℝ) - t - 1)) + c t := by
              linarith
            exact mul_le_mul_of_nonneg_left h3 ha_nn
          have h_last_le :
              ∫ p : Ω × Ω, ‖T (j - 1) p.1 (x (j - 1) p.1) - T (j - 1) p.1 (xk (j - 1) p)‖ ^ 2
                  ∂(P.prod P) ≤
                νSq * (1 + aCoeff N k * ((N : ℝ) - ((j - 1 : ℕ) : ℝ)) *
                    ((N : ℝ) - ((j - 1 : ℕ) : ℝ) - 1)) +
                  (1 / 2 : ℝ) * ∑ s ∈ Finset.Ico (k + 1) (j - 1),
                    c s * (1 + aCoeff N s * ((N : ℝ) - ((j - 1 : ℕ) : ℝ)) *
                      ((N : ℝ) - ((j - 1 : ℕ) : ℝ) - 1)) +
                  c (j - 1) := by
            have h1 := h_step_le (j - 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
            have h2 := h_ih_all (j - 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
            linarith
          have hw_nn : 0 ≤ w_last := by
            have hjN' : (j : ℝ) ≤ N := by exact_mod_cast hjN.le
            exact div_nonneg (by linarith) (by linarith)
          gcongr
        let br : ℕ → ℕ → ℝ := fun s t ↦ 1 + aCoeff N s * ((N : ℝ) - t) * ((N : ℝ) - t - 1)
        have h_swap :
            ∑ t ∈ Finset.Ico (k + 1) (j - 1),
                aCoeff N t * ((1 / 2 : ℝ) * ∑ s ∈ Finset.Ico (k + 1) t, c s * br s t) =
              (1 / 2 : ℝ) * ∑ s ∈ Finset.Ico (k + 1) (j - 1),
                c s * ∑ t ∈ Finset.Ico (s + 1) (j - 1), aCoeff N t * br s t := by
          have h_in : ∀ t ∈ Finset.Ico (k + 1) (j - 1),
              aCoeff N t * ((1 / 2 : ℝ) * ∑ s ∈ Finset.Ico (k + 1) t, c s * br s t) =
                (1 / 2 : ℝ) * ∑ s ∈ Finset.Ico (k + 1) t, c s * (aCoeff N t * br s t) := by
            intro t _
            calc
              aCoeff N t * ((1 / 2 : ℝ) * ∑ s ∈ Finset.Ico (k + 1) t, c s * br s t)
                  = (1 / 2 : ℝ) * (aCoeff N t * ∑ s ∈ Finset.Ico (k + 1) t, c s * br s t) := by ring
              _ = (1 / 2 : ℝ) * ∑ s ∈ Finset.Ico (k + 1) t, aCoeff N t * (c s * br s t) := by
                  rw [Finset.mul_sum]
              _ = (1 / 2 : ℝ) * ∑ s ∈ Finset.Ico (k + 1) t, c s * (aCoeff N t * br s t) := by
                  congr 1
                  refine Finset.sum_congr rfl fun s _ ↦ by ring
          rw [Finset.sum_congr rfl h_in, ← Finset.mul_sum]
          congr 1
          rw [← Finset.sum_Ico_Ico_comm' (k + 1) (j - 1) (fun s t ↦ c s * (aCoeff N t * br s t))]
          refine Finset.sum_congr rfl fun s _ ↦ (Finset.mul_sum _ _ _).symm
        have h_wlast_c :
            w_last * ((1 / 2 : ℝ) * ∑ s ∈ Finset.Ico (k + 1) (j - 1),
                c s * br s (j - 1)) =
              (1 / 2 : ℝ) * ∑ s ∈ Finset.Ico (k + 1) (j - 1), c s * (w_last * br s (j - 1)) := by
          calc
            w_last * ((1 / 2 : ℝ) * ∑ s ∈ Finset.Ico (k + 1) (j - 1), c s * br s (j - 1))
                = (1 / 2 : ℝ) *
                    (w_last * ∑ s ∈ Finset.Ico (k + 1) (j - 1), c s * br s (j - 1)) := by
                    ring
            _ = (1 / 2 : ℝ) * ∑ s ∈ Finset.Ico (k + 1) (j - 1), w_last * (c s * br s (j - 1)) := by
                    rw [Finset.mul_sum]
            _ = (1 / 2 : ℝ) * ∑ s ∈ Finset.Ico (k + 1) (j - 1), c s * (w_last * br s (j - 1)) := by
                    congr 1
                    refine Finset.sum_congr rfl fun s _ ↦ by ring
        have h_a_c :
            ∑ t ∈ Finset.Ico (k + 1) (j - 1), aCoeff N t * c t =
              (1 / 2 : ℝ) * ∑ s ∈ Finset.Ico (k + 1) (j - 1), c s * (2 * aCoeff N s) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ ↦ by ring
        have h_c_total :
            (∑ t ∈ Finset.Ico (k + 1) (j - 1),
                aCoeff N t * ((1 / 2 : ℝ) * ∑ s ∈ Finset.Ico (k + 1) t, c s * br s t + c t)) +
              w_last * ((1 / 2 : ℝ) * ∑ s ∈ Finset.Ico (k + 1) (j - 1),
                c s * br s (j - 1) + c (j - 1)) =
              (1 / 2 : ℝ) * ∑ s ∈ Finset.Ico (k + 1) (j - 1),
                  c s * (2 * aCoeff N s +
                    (∑ t ∈ Finset.Ico (s + 1) (j - 1), aCoeff N t * br s t) +
                    w_last * br s (j - 1)) +
                w_last * c (j - 1) := by
          have h_split1 :
              ∑ t ∈ Finset.Ico (k + 1) (j - 1),
                  aCoeff N t * ((1 / 2 : ℝ) * ∑ s ∈ Finset.Ico (k + 1) t, c s * br s t + c t) =
                (∑ t ∈ Finset.Ico (k + 1) (j - 1),
                  aCoeff N t * ((1 / 2 : ℝ) * ∑ s ∈ Finset.Ico (k + 1) t, c s * br s t)) +
                  ∑ t ∈ Finset.Ico (k + 1) (j - 1), aCoeff N t * c t := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun t _ ↦ by ring
          rw [h_split1, mul_add w_last, h_swap, h_a_c, h_wlast_c]
          have h_comb3 :
              (1 / 2 : ℝ) * (∑ s ∈ Finset.Ico (k + 1) (j - 1),
                  c s * ∑ t ∈ Finset.Ico (s + 1) (j - 1), aCoeff N t * br s t) +
                (1 / 2 : ℝ) * (∑ s ∈ Finset.Ico (k + 1) (j - 1), c s * (2 * aCoeff N s)) +
                (1 / 2 : ℝ) * (∑ s ∈ Finset.Ico (k + 1) (j - 1), c s * (w_last * br s (j - 1))) =
                (1 / 2 : ℝ) * ∑ s ∈ Finset.Ico (k + 1) (j - 1),
                  c s * (2 * aCoeff N s +
                    (∑ t ∈ Finset.Ico (s + 1) (j - 1), aCoeff N t * br s t) +
                    w_last * br s (j - 1)) := by
            rw [← mul_add, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            congr 1
            refine Finset.sum_congr rfl fun s _ ↦ by ring
          linarith
        have h_nu_part :
            2 * aCoeff N k * νSq +
                (∑ t ∈ Finset.Ico (k + 1) (j - 1), aCoeff N t * (νSq * br k t)) +
                w_last * (νSq * br k (j - 1)) =
              νSq * br k j := by
          have hbr_k :
              2 * aCoeff N k +
                  (∑ t ∈ Finset.Ico (k + 1) (j - 1), aCoeff N t * br k t) +
                  w_last * br k (j - 1) =
                br k j := by
            simpa only [br, w_last] using bracket_sum_identity hk1j hjN
          have hmul :
              ∑ t ∈ Finset.Ico (k + 1) (j - 1), aCoeff N t * (νSq * br k t) =
                νSq * ∑ t ∈ Finset.Ico (k + 1) (j - 1), aCoeff N t * br k t := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun t _ ↦ by ring
          rw [hmul, ← hbr_k]
          ring
        have h_c_part_simpl :
            (1 / 2 : ℝ) * ∑ s ∈ Finset.Ico (k + 1) (j - 1),
                c s * (2 * aCoeff N s +
                  (∑ t ∈ Finset.Ico (s + 1) (j - 1), aCoeff N t * br s t) +
                  w_last * br s (j - 1)) =
              (1 / 2 : ℝ) * ∑ s ∈ Finset.Ico (k + 1) (j - 1), c s * br s j := by
          congr 1
          refine Finset.sum_congr rfl fun s hs ↦ ?_
          rw [Finset.mem_Ico] at hs
          have hsj : s + 1 < j := by omega
          congr 1
          simpa only [br, w_last] using bracket_sum_identity hsj hjN
        have h_wlast_last : w_last * c (j - 1) = (1 / 2 : ℝ) * (c (j - 1) * br (j - 1) j) := by
          have hjm1 : j - 1 + 1 < N := by omega
          have h_alg : w_last = (1 / 2 : ℝ) * br (j - 1) j := by
            dsimp only [w_last, br]
            rw [aCoeff_def, Nat.cast_sub hj1, Nat.cast_one]
            have hjN' : (j : ℝ) < N := by exact_mod_cast hjN
            have h1 : (N : ℝ) - (j - 1) ≠ 0 := by linarith
            have h2 : (N : ℝ) - (j - 1) - 1 ≠ 0 := by linarith
            have h3 : (N : ℝ) - j + 1 ≠ 0 := by linarith
            field_simp [h1, h2, h3]
            ring
          rw [h_alg]
          ring
        have h_c_ico_split :
            ∑ s ∈ Finset.Ico (k + 1) j, c s * br s j =
              (∑ s ∈ Finset.Ico (k + 1) (j - 1), c s * br s j) + c (j - 1) * br (j - 1) j := by
          have heq : j = (j - 1) + 1 := (Nat.sub_add_cancel hj1).symm
          conv_lhs => rw [heq, Finset.sum_Ico_succ_top (by omega)]
          rw [← heq]
        have h_rec_split :
            2 * aCoeff N k * νSq +
                (∑ t ∈ Finset.Ico (k + 1) (j - 1),
                  aCoeff N t *
                    (νSq * br k t +
                      (1 / 2 : ℝ) * ∑ s ∈ Finset.Ico (k + 1) t, c s * br s t + c t)) +
                w_last *
                  (νSq * br k (j - 1) +
                    (1 / 2 : ℝ) * ∑ s ∈ Finset.Ico (k + 1) (j - 1), c s * br s (j - 1) +
                    c (j - 1)) =
              (2 * aCoeff N k * νSq +
                  (∑ t ∈ Finset.Ico (k + 1) (j - 1), aCoeff N t * (νSq * br k t)) +
                  w_last * (νSq * br k (j - 1))) +
                ((∑ t ∈ Finset.Ico (k + 1) (j - 1),
                    aCoeff N t * ((1 / 2 : ℝ) * ∑ s ∈ Finset.Ico (k + 1) t, c s * br s t + c t)) +
                  w_last * ((1 / 2 : ℝ) * ∑ s ∈ Finset.Ico (k + 1) (j - 1),
                    c s * br s (j - 1) + c (j - 1))) := by
          have h_sum_split :
              ∑ t ∈ Finset.Ico (k + 1) (j - 1),
                  aCoeff N t *
                    (νSq * br k t +
                      (1 / 2 : ℝ) * ∑ s ∈ Finset.Ico (k + 1) t, c s * br s t + c t) =
                (∑ t ∈ Finset.Ico (k + 1) (j - 1), aCoeff N t * (νSq * br k t)) +
                  ∑ t ∈ Finset.Ico (k + 1) (j - 1),
                    aCoeff N t *
                      ((1 / 2 : ℝ) * ∑ s ∈ Finset.Ico (k + 1) t, c s * br s t + c t) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun t _ ↦ by ring
          rw [h_sum_split]
          ring
        refine h_rec.trans_eq ?_
        change 2 * aCoeff N k * νSq +
            (∑ t ∈ Finset.Ico (k + 1) (j - 1),
              aCoeff N t *
                (νSq * br k t +
                  (1 / 2 : ℝ) * ∑ s ∈ Finset.Ico (k + 1) t, c s * br s t + c t)) +
            w_last *
              (νSq * br k (j - 1) +
                (1 / 2 : ℝ) * ∑ s ∈ Finset.Ico (k + 1) (j - 1), c s * br s (j - 1) +
                c (j - 1)) =
          νSq * br k j + (1 / 2 : ℝ) * ∑ s ∈ Finset.Ico (k + 1) j, c s * br s j
        rw [h_rec_split, h_nu_part, h_c_total, h_c_part_simpl, h_wlast_last, h_c_ico_split, mul_add]
        ring

end IndependentCopy

end Papers.arxiv_2609_36033

