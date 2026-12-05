module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Hofgard, Asaf Cohen, Mathieu
   Laurière, "Operator Learning for Families of Finite-State Mean-Field Games",
   arXiv:2602.13169 (v1), https://arxiv.org/abs/2602.13169v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_13169.FlowMapApprox
public import Papers.arxiv_2602_13169.ReLUGeneralization

import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Sample Complexity and Noisy Picard-Label Generalization for Flow Maps

Expected excess squared-$L^2(\rho)$ risk bounds for approximate ERMs learning `flowMapRaw`
(Algorithm 1 and Corollary 4.5), its unclamped bounded-output
specialization, and its noisy Picard-label extension (`arXiv:2602.13169v1`).
-/

@[expose] public section
noncomputable section

open Filter Function MeasureTheory Metric Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory RealInnerProductSpace Topology

namespace Papers.arxiv_2602_13169

open NeuralNetwork (relu)

/-! ## 1. Corollary 4.5: Sample Complexity and Noisy Picard-Label Generalization -/

private theorem extract_coord_net_raw {d m L : ℕ} (Ψ : ReLUNetwork d m L) (r : Fin m) :
    ∃ Ψ_r : ReLUNetwork d 1 L, Ψ_r.width = Ψ.width ∧ Ψ_r.weightNormProd ≤ Ψ.weightNormProd ∧
      ∀ x, Ψ_r.eval x 0 = Ψ.eval x r := by
  let Ψ_r : ReLUNetwork d 1 L :=
    { hiddenWidths := Ψ.hiddenWidths, weights := Ψ.weights, biases := Ψ.biases,
      outWeight := fun _ col ↦ Ψ.outWeight r col }
  have hhid : ∀ (j : Fin (L + 1)) (x : Fin d → ℝ), Ψ_r.evalHidden j x = Ψ.evalHidden j x := by
    intro j x; induction j using Fin.induction with
    | zero => rfl
    | succ s ih =>
      ext q; change relu ((∑ col, Ψ.weights s q col * Ψ_r.evalHidden s.castSucc x col) + _) = _
      rw [ih]; rfl
  have hout : Ψ_r.outRowNorm ≤ Ψ.outRowNorm := by
    rw [ReLUNetwork.outRowNorm_def, Ψ.outRowNorm_def]
    exact (fold_max_zero_le_iff _ _).mpr
      ⟨fold_max_zero_nonneg _ _, fun _ ↦ le_fold_max_zero (fun q ↦ ∑ c, |Ψ.outWeight q c|) r⟩
  refine ⟨Ψ_r, rfl, ?_, fun x ↦ ?_⟩
  · rw [ReLUNetwork.weightNormProd_def, Ψ.weightNormProd_def]
    exact mul_le_mul_of_nonneg_right hout
      (Finset.prod_nonneg fun _ _ ↦ le_trans zero_le_one (le_max_right _ 1))
  · rw [ReLUNetwork.eval_apply, ReLUNetwork.eval_apply, hhid (Fin.last L) x]

private theorem raw_generalization_core_le_max {d k : ℕ} {family : ParametricMFGFamily d k}
    [NeZero d] (hreg : IsParametricRegular family) (L_max : ℕ)
    {c₁ c₂ M_fac : ℝ} (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hM_fac : 1 ≤ M_fac) :
    ∃ B > 0, ∃ c_W > 0, ∃ C_tilde > 0,
      (∀ x ∈ flowMapDomainSet family, ∀ r : Fin d, |(family.flowMapRaw x).ofLp r| ≤ B) ∧
      ∀ {L : ℕ}, 2 * ⌈Real.log ((d + k + 1 : ℕ) : ℝ)⌉₊ + 2 ≤ L → L ≤ L_max →
      ∀ {n : ℕ}, 2 ≤ n →
      ∀ {K : ℝ}, c₁ * (n : ℝ) ^ (((d : ℝ) + (k : ℝ) + 2) / (2 * ((d : ℝ) + (k : ℝ)) + 8)) ≤ K →
        K ≤ c₂ * (n : ℝ) ^ (((d : ℝ) + (k : ℝ) + 2) / (2 * ((d : ℝ) + (k : ℝ)) + 8)) →
      ∀ {W : ℕ},
        c_W * (d : ℝ) * K ^ ((2 * ((d : ℝ) + (k : ℝ)) + 3) / (2 * ((d : ℝ) + (k : ℝ)) + 4)) ≤
          (W : ℝ) →
      ∀ (ρ : Measure (Fin (d + k + 1) → ℝ)) [IsProbabilityMeasure ρ],
        ρ (flowMapDomainSet family)ᶜ = 0 →
      ∀ {ε_opt : ℝ}, 0 ≤ ε_opt →
      ∀ {Ψ_hat : (Fin n → (Fin (d + k + 1) → ℝ)) → ReLUNetwork (d + k + 1) d L},
        AEStronglyMeasurable
          (fun p : (Fin n → (Fin (d + k + 1) → ℝ)) × (Fin (d + k + 1) → ℝ) ↦
            (Ψ_hat p.1).eval p.2)
          ((Measure.pi fun _ : Fin n ↦ ρ).prod ρ) →
        (∀ᵐ S ∂Measure.pi (fun _ : Fin n ↦ ρ),
          InNNClass (Ψ_hat S) W K ∧
            ∀ Ψ : ReLUNetwork (d + k + 1) d L, InNNClass Ψ W K →
              empiricalSqRisk
                  (fun x ↦ clampEuclidean B ((Ψ_hat S).evalEuclidean (WithLp.toLp 2 x)))
                  family.flowMapRaw S ≤
                M_fac * empiricalSqRisk (fun x ↦ Ψ.evalEuclidean (WithLp.toLp 2 x))
                  family.flowMapRaw S + ε_opt) →
        (∫ S, populationSqRisk
            (fun x ↦ clampEuclidean B ((Ψ_hat S).evalEuclidean (WithLp.toLp 2 x)))
            family.flowMapRaw ρ ∂Measure.pi (fun _ : Fin n ↦ ρ)) - ε_opt ≤
          C_tilde * (n : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) + (k : ℝ) + 4)) * Real.log (n : ℝ) := by
  by_cases hne : family.paramSet.Nonempty
  swap
  · refine ⟨1, zero_lt_one, 1, zero_lt_one, 1, zero_lt_one,
      fun x hx ↦ absurd ⟨_, hx.2.2⟩ hne, ?_⟩
    intro L _ _ n _ K _ _ W _ ρ _ hρ _ _ _ _ _
    have huniv : (flowMapDomainSet family)ᶜ = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun x hx ↦ hne ⟨_, hx.2.2⟩
    rw [huniv, measure_univ] at hρ
    exact absurd hρ one_ne_zero
  have hT_pos : 0 < family.horizon := hreg.2.1
  obtain ⟨κ₀, R, B_ext, Φ_ext, _, hR_pos, hB_pos, hball, hΦ_eq, hΦ_bdd, _, hΦ_cont⟩ :=
    exists_lipschitz_cube_extension hreg hne
  obtain ⟨c_app, hc_app, C_app, hC_app, happ⟩ := family.appx_flow_map_exact hreg
  let A_dec : ℝ := max (augMatrixNorm (decMat (d := d) (k := k) family.horizon R)
    (decShiftVec (d := d) (k := k) κ₀ R)) 1
  have hA_ge1 : 1 ≤ A_dec := le_max_right _ 1
  have hA_pos : 0 < A_dec := lt_of_lt_of_le zero_lt_one hA_ge1
  have hM_pos : 0 < M_fac := lt_of_lt_of_le zero_lt_one hM_fac
  let d' : ℕ := d + k + 1
  let β : ℝ := ((d : ℝ) + (k : ℝ) + 2) / (2 * ((d : ℝ) + (k : ℝ)) + 8)
  have hβ_pos : 0 < β := by dsimp [β]; positivity
  let C_app_part : ℝ := max (C_app ^ 2 * c₁ ^ (-(2 : ℝ) / ((d : ℝ) + (k : ℝ) + 2)))
    (((d : ℝ) + 1) * B_ext ^ 2 * (1 / c₁) ^ ((2 : ℝ) / ((d : ℝ) + (k : ℝ) + 2)))
  let C_gen_part : ℝ := ((d : ℝ) + 1) * 8 * B_ext * (2 : ℝ) ^ L_max * (c₂ * A_dec) *
    Real.sqrt (2 * Real.log (4 * ((d' : ℝ) + 1)))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C_tilde : ℝ := (M_fac * C_app_part + C_gen_part) / Real.log 2
  have hC_app_pos : 0 < C_app_part :=
    lt_of_lt_of_le (by positivity : 0 < C_app ^ 2 * c₁ ^ (-(2 : ℝ) / ((d : ℝ) + (k : ℝ) + 2)))
      (le_max_left _ _)
  have hC_gen_pos : 0 < C_gen_part := by
    have hd'1 : (1 : ℝ) ≤ (d' : ℝ) := by dsimp [d']; exact_mod_cast (by omega : 1 ≤ d + k + 1)
    have hsq : 0 < Real.sqrt (2 * Real.log (4 * ((d' : ℝ) + 1))) :=
      Real.sqrt_pos.mpr (mul_pos zero_lt_two (Real.log_pos (by linarith)))
    have hc₂_pos : 0 < c₂ := lt_of_lt_of_le hc₁ hc₁₂
    dsimp [C_gen_part]; positivity
  refine ⟨B_ext, hB_pos, c_app, hc_app, C_tilde,
    div_pos (add_pos (mul_pos hM_pos hC_app_pos) hC_gen_pos) hlog2_pos,
    fun x hx r ↦ by rw [← hΦ_eq x hx]; exact hΦ_bdd _ r, ?_⟩
  intro L hL hL_max n hn K hK_lo hK_hi W hW ρ _ hρ ε_opt hε_opt Ψ_hat hmeas herm
  cases L with
  | zero => omega
  | succ L' =>
    have hn_pos : 0 < n := by omega
    have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hK_pos : 0 < K := lt_of_lt_of_le (by positivity) hK_lo
    let enc := encodeRaw (d := d) (k := k) family.horizon κ₀ R
    let dec := decodeRaw (d := d) (k := k) family.horizon κ₀ R
    have henc_cont : Continuous enc := continuous_encodeRaw family.horizon κ₀ R
    have hdec_cont : Continuous dec := continuous_decodeRaw family.horizon κ₀ R
    have hdec_enc : ∀ x, dec (enc x) = x := decodeRaw_encodeRaw hT_pos.ne' hR_pos.ne' κ₀
    have henc_dec : ∀ z, enc (dec z) = z := encodeRaw_decodeRaw hT_pos.ne' hR_pos.ne' κ₀
    let ρ_cube : Measure (Fin d' → ℝ) := ρ.map enc
    have hρ_cube_prob : IsProbabilityMeasure ρ_cube :=
      (Measure.isProbabilityMeasure_map_iff henc_cont.measurable.aemeasurable).mpr inferInstance
    have hρ_cube_supp : ρ_cube (unitCube d')ᶜ = 0 := by
      rw [Measure.map_apply henc_cont.measurable (measurableSet_unitCube d').compl]
      refine measure_mono_null (t := (flowMapDomainSet family)ᶜ) ?_ hρ
      intro x hx hdom; exact hx (encodeRaw_mem_unitCube hT_pos hR_pos hball hdom)
    let μn := Measure.pi (fun _ : Fin n ↦ ρ); let μn_cube := Measure.pi (fun _ : Fin n ↦ ρ_cube)
    let encPi : (Fin n → Fin d' → ℝ) → (Fin n → Fin d' → ℝ) := fun S i ↦ enc (S i)
    let encEquiv : (Fin n → Fin d' → ℝ) ≃ᵐ (Fin n → Fin d' → ℝ) :=
      { toFun := encPi, invFun := fun Z i ↦ dec (Z i),
        left_inv := fun S ↦ funext fun i ↦ hdec_enc (S i),
        right_inv := fun Z ↦ funext fun i ↦ henc_dec (Z i),
        measurable_toFun :=
          Measurable.of_eval fun i ↦ henc_cont.measurable.comp (measurable_pi_apply i),
        measurable_invFun :=
          Measurable.of_eval fun i ↦ hdec_cont.measurable.comp (measurable_pi_apply i) }
    have hmp_pi : MeasurePreserving encPi μn μn_cube :=
      ⟨encEquiv.measurable, by
        have : ∀ _ : Fin n, SigmaFinite (ρ.map enc) := fun _ ↦ inferInstance
        exact Measure.pi_map_pi (fun _ ↦ henc_cont.measurable.aemeasurable)⟩
    have hdom_ae : ∀ᵐ x ∂ρ, x ∈ flowMapDomainSet family := ae_iff.mpr hρ
    have hdom_pi_ae : ∀ᵐ S ∂μn, ∀ i : Fin n, S i ∈ flowMapDomainSet family :=
      ae_all_iff.mpr fun i ↦
        (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ ρ) i).quasiMeasurePreserving.ae
          hdom_ae
    let Φ_raw_ext : (Fin d' → ℝ) → EuclideanSpace ℝ (Fin d) := fun x ↦ Φ_ext (enc x)
    have hΦ_raw_ext_cont : Continuous Φ_raw_ext := hΦ_cont.comp henc_cont
    have hΦ_raw_eq : ∀ x ∈ flowMapDomainSet family, Φ_raw_ext x = family.flowMapRaw x := hΦ_eq
    have hex_star : ∃ Ψ_star : ReLUNetwork d' d (L' + 1), InNNClass Ψ_star W K ∧
        populationSqRisk (fun x ↦ Ψ_star.evalEuclidean (WithLp.toLp 2 x)) Φ_raw_ext ρ ≤
          C_app_part * (n : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) + (k : ℝ) + 4)) := by
      have hdk2 : (d : ℝ) + (k : ℝ) + 2 ≠ 0 := by positivity
      have hdk4 : (d : ℝ) + (k : ℝ) + 4 ≠ 0 := by positivity
      by_cases hK1 : 1 ≤ K
      · obtain ⟨Ψ_star, hΨ_in, hΨ_err⟩ := happ hK1 hW hL
        have hpt : ∀ x ∈ flowMapDomainSet family,
            ‖Ψ_star.evalEuclidean (WithLp.toLp 2 x) - Φ_raw_ext x‖ ^ 2 ≤
              (C_app * K ^ (-(1 : ℝ) / ((d : ℝ) + (k : ℝ) + 2))) ^ 2 := fun x hx ↦ by
          rw [hΦ_raw_eq x hx, norm_sub_rev]
          have hnorm := hΨ_err (rawTime x) hx.1 ⟨rawMeasure x, hx.2.1⟩ (rawParam x) hx.2.2
          rw [← family.flowMapRaw_flowMapInput, flowMapInput_raw_eq hx.2.1] at hnorm
          exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
        have hint_star : Integrable
            (fun x ↦ ‖Ψ_star.evalEuclidean (WithLp.toLp 2 x) - Φ_raw_ext x‖ ^ 2) ρ :=
          Integrable.of_bound ((continuous_norm.comp
            ((Ψ_star.continuous_evalEuclidean.comp (PiLp.continuous_toLp 2 _)).sub
              hΦ_raw_ext_cont)).pow 2).aestronglyMeasurable
            ((C_app * K ^ (-(1 : ℝ) / ((d : ℝ) + (k : ℝ) + 2))) ^ 2)
            (hdom_ae.mono fun x hx ↦ (Real.norm_of_nonneg (sq_nonneg _)).trans_le (hpt x hx))
        have hK_pow : K ^ (-(2 : ℝ) / ((d : ℝ) + (k : ℝ) + 2)) ≤
            c₁ ^ (-(2 : ℝ) / ((d : ℝ) + (k : ℝ) + 2)) *
              (n : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) + (k : ℝ) + 4)) := by
          refine (Real.rpow_le_rpow_of_nonpos (by positivity) hK_lo
            (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))).trans_eq ?_
          rw [Real.mul_rpow hc₁.le (by positivity), ← Real.rpow_mul (Nat.cast_nonneg n)]
          congr 2; rw [show 2 * ((d : ℝ) + (k : ℝ)) + 8 = 2 * ((d : ℝ) + (k : ℝ) + 4) by ring]
          field_simp [hdk2, hdk4]
        have hsq_eq : (C_app * K ^ (-(1 : ℝ) / ((d : ℝ) + (k : ℝ) + 2))) ^ 2 =
            C_app ^ 2 * K ^ (-(2 : ℝ) / ((d : ℝ) + (k : ℝ) + 2)) := by
          rw [mul_pow, ← Real.rpow_natCast (K ^ _), ← Real.rpow_mul hK_pos.le]
          congr 2; push_cast; ring
        refine ⟨Ψ_star, hΨ_in, ?_⟩; rw [populationSqRisk_def]
        have hint_le_sq :
            ∫ x, ‖Ψ_star.evalEuclidean (WithLp.toLp 2 x) - Φ_raw_ext x‖ ^ 2 ∂ρ ≤
              (C_app * K ^ (-(1 : ℝ) / ((d : ℝ) + (k : ℝ) + 2))) ^ 2 :=
          (integral_mono_ae hint_star (integrable_const _) (hdom_ae.mono hpt)).trans_eq (by simp)
        have hpow_le : (C_app * K ^ (-(1 : ℝ) / ((d : ℝ) + (k : ℝ) + 2))) ^ 2 ≤
            C_app ^ 2 * c₁ ^ (-(2 : ℝ) / ((d : ℝ) + (k : ℝ) + 2)) *
              (n : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) + (k : ℝ) + 4)) := by
          rw [hsq_eq, mul_assoc]; exact mul_le_mul_of_nonneg_left hK_pow (sq_nonneg _)
        have hconst_le : C_app ^ 2 * c₁ ^ (-(2 : ℝ) / ((d : ℝ) + (k : ℝ) + 2)) *
            (n : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) + (k : ℝ) + 4)) ≤
            C_app_part * (n : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) + (k : ℝ) + 4)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        exact hint_le_sq.trans (hpow_le.trans hconst_le)
      · push Not at hK1
        have hpt : ∀ x, ‖(zeroNetwork d' d (L' + 1)).evalEuclidean (WithLp.toLp 2 x) -
            Φ_raw_ext x‖ ^ 2 ≤ (d : ℝ) * B_ext ^ 2 := fun x ↦ by
          rw [zeroNetwork_evalEuclidean, zero_sub, norm_neg, EuclideanSpace.norm_sq_eq]
          calc ∑ r : Fin d, ‖(Φ_raw_ext x).ofLp r‖ ^ 2
              ≤ ∑ _ : Fin d, B_ext ^ 2 := Finset.sum_le_sum fun r _ ↦ by
                rw [Real.norm_eq_abs, sq_le_sq, abs_abs, abs_of_nonneg hB_pos.le]
                exact hΦ_bdd (enc x) r
            _ = (d : ℝ) * B_ext ^ 2 := by simp
        have hint_zero : Integrable (fun x ↦
            ‖(zeroNetwork d' d (L' + 1)).evalEuclidean (WithLp.toLp 2 x) - Φ_raw_ext x‖ ^ 2) ρ :=
          Integrable.of_bound ((continuous_norm.comp
            (((zeroNetwork d' d (L' + 1)).continuous_evalEuclidean.comp
              (PiLp.continuous_toLp 2 _)).sub hΦ_raw_ext_cont)).pow 2).aestronglyMeasurable
            ((d : ℝ) * B_ext ^ 2)
            (ae_of_all ρ fun x ↦ (Real.norm_of_nonneg (sq_nonneg _)).trans_le (hpt x))
        have hn_low : 1 ≤ (1 / c₁) ^ ((2 : ℝ) / ((d : ℝ) + (k : ℝ) + 2)) *
            (n : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) + (k : ℝ) + 4)) := by
          have hpow := Real.rpow_le_rpow (by positivity)
            ((le_div_iff₀' hc₁).mpr (hK_lo.trans hK1.le))
            (by positivity : (0 : ℝ) ≤ (2 : ℝ) / ((d : ℝ) + (k : ℝ) + 2))
          rw [← Real.rpow_mul (Nat.cast_nonneg n), show β * ((2 : ℝ) / ((d : ℝ) + (k : ℝ) + 2)) =
            (1 : ℝ) / ((d : ℝ) + (k : ℝ) + 4) by
              dsimp only [β]
              rw [show 2 * ((d : ℝ) + (k : ℝ)) + 8 = 2 * ((d : ℝ) + (k : ℝ) + 4) by ring]
              field_simp [hdk2, hdk4]] at hpow
          have hmul := mul_le_mul_of_nonneg_right hpow
            (Real.rpow_nonneg (Nat.cast_nonneg n) (-(1 : ℝ) / ((d : ℝ) + (k : ℝ) + 4)))
          rwa [mul_comm ((n : ℝ) ^ _), ← Real.rpow_add (by positivity),
            show -(1 : ℝ) / ((d : ℝ) + (k : ℝ) + 4) +
              (1 : ℝ) / ((d : ℝ) + (k : ℝ) + 4) = 0 by ring, Real.rpow_zero] at hmul
        refine ⟨zeroNetwork d' d (L' + 1), zeroNetwork_inNNClass d' d (L' + 1) W hK_pos.le, ?_⟩
        rw [populationSqRisk_def]
        calc ∫ x, ‖(zeroNetwork d' d (L' + 1)).evalEuclidean (WithLp.toLp 2 x) -
              Φ_raw_ext x‖ ^ 2 ∂ρ
            ≤ (d : ℝ) * B_ext ^ 2 :=
              (integral_mono hint_zero (integrable_const _) hpt).trans_eq (by simp)
          _ ≤ ((d : ℝ) + 1) * B_ext ^ 2 :=
              mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg B_ext)
          _ ≤ (((d : ℝ) + 1) * B_ext ^ 2) *
                ((1 / c₁) ^ ((2 : ℝ) / ((d : ℝ) + (k : ℝ) + 2)) *
                  (n : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) + (k : ℝ) + 4))) :=
              le_mul_of_one_le_right (by positivity) hn_low
          _ = (((d : ℝ) + 1) * B_ext ^ 2 * (1 / c₁) ^ ((2 : ℝ) / ((d : ℝ) + (k : ℝ) + 2))) *
                (n : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) + (k : ℝ) + 4)) := by ring
          _ ≤ C_app_part * (n : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) + (k : ℝ) + 4)) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    obtain ⟨Ψ_star, hΨ_star_in, hΨ_star_risk⟩ := hex_star
    let f_star (x : Fin d' → ℝ) := Ψ_star.evalEuclidean (WithLp.toLp 2 x)
    let f_hat (S : Fin n → Fin d' → ℝ) (x : Fin d' → ℝ) :=
      clampEuclidean B_ext ((Ψ_hat S).evalEuclidean (WithLp.toLp 2 x))
    have hpop_eq_ext : ∀ S,
        populationSqRisk (f_hat S) family.flowMapRaw ρ = populationSqRisk (f_hat S) Φ_raw_ext ρ :=
      fun S ↦ integral_congr_ae (hdom_ae.mono fun x hx ↦ by dsimp only; rw [hΦ_raw_eq x hx])
    have hint_pop := integrable_populationSqRisk_clamped hB_pos.le hΦ_raw_ext_cont.measurable
      (ae_of_all ρ fun x r ↦ hΦ_bdd (enc x) r) hmeas
    let 𝒢_r (r : Fin d) :=
      clampedSqLossSet d' B_ext (fun z ↦ (Φ_ext z).ofLp r) W (L' + 1) (K * A_dec)
    have hf_star_int : Integrable (fun x ↦ ‖f_star x - Φ_raw_ext x‖ ^ 2) ρ := by
      refine Integrable.of_bound ((continuous_norm.comp
        ((Ψ_star.continuous_evalEuclidean.comp (PiLp.continuous_toLp 2 _)).sub
          hΦ_raw_ext_cont)).pow 2).aestronglyMeasurable ((d : ℝ) * (K * A_dec + B_ext) ^ 2) ?_
      filter_upwards [hdom_ae] with x hx
      have hcube := encodeRaw_mem_unitCube hT_pos hR_pos hball hx
      have hx_bd : ∀ i : Fin d', |x i| ≤ A_dec := fun i ↦ by
        have hxe : x i = (decMat (d := d) (k := k) family.horizon R).mulVec (enc x) i +
            decShiftVec (d := d) (k := k) κ₀ R i := (congrFun (hdec_enc x) i).symm
        rw [hxe, Matrix.mulVec, dotProduct]
        have hsum_le : ∑ s : Fin d', |decMat (d := d) (k := k) family.horizon R i s * enc x s| ≤
            ∑ s : Fin d', |decMat (d := d) (k := k) family.horizon R i s| :=
          Finset.sum_le_sum fun s _ ↦ by
            rw [abs_mul]
            exact mul_le_of_le_one_right (abs_nonneg _) (abs_le_one_of_mem_unitCube hcube s)
        calc |(∑ s : Fin d', decMat (d := d) (k := k) family.horizon R i s * enc x s) +
              decShiftVec (d := d) (k := k) κ₀ R i|
            ≤ |∑ s : Fin d', decMat (d := d) (k := k) family.horizon R i s * enc x s| +
                |decShiftVec (d := d) (k := k) κ₀ R i| := abs_add_le _ _
          _ ≤ (∑ s : Fin d', |decMat (d := d) (k := k) family.horizon R i s|) +
                |decShiftVec (d := d) (k := k) κ₀ R i| :=
              add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans hsum_le) le_rfl
          _ ≤ augMatrixNorm (decMat (d := d) (k := k) family.horizon R)
                (decShiftVec (d := d) (k := k) κ₀ R) := by
              rw [augMatrixNorm_def]
              exact le_fold_max_zero
                (fun r ↦ (∑ s, |decMat (d := d) (k := k) family.horizon R r s|) +
                  |decShiftVec (d := d) (k := k) κ₀ R r|) i
          _ ≤ A_dec := le_max_left _ 1
      rw [Real.norm_of_nonneg (sq_nonneg _), EuclideanSpace.norm_sq_eq]
      calc ∑ r : Fin d, ‖(f_star x - Φ_raw_ext x).ofLp r‖ ^ 2
          ≤ ∑ _ : Fin d, (K * A_dec + B_ext) ^ 2 := Finset.sum_le_sum fun r _ ↦ by
            rw [Real.norm_eq_abs, sq_le_sq, abs_abs,
              abs_of_nonneg (by positivity : 0 ≤ K * A_dec + B_ext), PiLp.sub_apply]
            rw [inNNClass_def] at hΨ_star_in
            have hΨ_eval : |(f_star x).ofLp r| ≤ K * A_dec :=
              (Ψ_star.abs_eval_le x r).trans (mul_le_mul hΨ_star_in.2
                (max_le ((fold_max_zero_le_iff _ _).mpr ⟨hA_pos.le, hx_bd⟩) hA_ge1)
                (by positivity) hK_pos.le)
            exact (abs_sub _ _).trans (add_le_add hΨ_eval (hΦ_bdd (enc x) r))
        _ = (d : ℝ) * (K * A_dec + B_ext) ^ 2 := by simp
    have hae_bound : ∀ᵐ S ∂μn, populationSqRisk (f_hat S) Φ_raw_ext ρ ≤
        M_fac * empiricalSqRisk f_star Φ_raw_ext S +
          (∑ r : Fin d, ProbabilityTheory.empiricalSupExcess ρ_cube ((-·) '' 𝒢_r r) (encPi S)) +
          ε_opt := by
      filter_upwards [hdom_pi_ae, herm] with S hS_dom hS_erm
      have hemp_eq : ∀ f, empiricalSqRisk f family.flowMapRaw S = empiricalSqRisk f Φ_raw_ext S :=
        fun f ↦ by
          simp only [empiricalSqRisk_def]; congr 1
          exact Finset.sum_congr rfl fun i _ ↦ by rw [hΦ_raw_eq (S i) (hS_dom i)]
      have hclamp_emp : empiricalSqRisk (f_hat S) Φ_raw_ext S ≤
          M_fac * empiricalSqRisk f_star Φ_raw_ext S + ε_opt := by
        have h2 := hS_erm.2 Ψ_star hΨ_star_in; rwa [hemp_eq, hemp_eq] at h2
      let Ψ_cube := (Ψ_hat S).precomposeAffine (decMat (d := d) (k := k) family.horizon R)
        (decShiftVec (d := d) (k := k) κ₀ R)
      have hΨ_cube_in : InNNClass Ψ_cube W (K * A_dec) := by
        have hS1 := hS_erm.1; rw [inNNClass_def] at hS1 ⊢
        exact ⟨by simpa [Ψ_cube] using hS1.1,
          ((Ψ_hat S).precomposeAffine_weightNormProd_le _ _).trans
            (mul_le_mul_of_nonneg_right hS1.2 hA_pos.le)⟩
      let g_r (r : Fin d) (z : Fin d' → ℝ) : ℝ :=
        (clampScalar B_ext (Ψ_cube.eval z r) - clampScalar B_ext ((Φ_ext z).ofLp r)) ^ 2
      have hmem_r : ∀ r : Fin d, g_r r ∈ 𝒢_r r := fun r ↦ by
        obtain ⟨Ψ_r, hWr, hKr, heval_r⟩ := extract_coord_net_raw Ψ_cube r
        rw [mem_clampedSqLossSet_iff]
        refine ⟨fun z ↦ Ψ_r.eval z 0,
          ⟨Ψ_r, ⟨hWr.trans_le hΨ_cube_in.1, hKr.trans hΨ_cube_in.2⟩, rfl⟩,
          funext fun z ↦ by dsimp only [g_r]; rw [heval_r z]⟩
      have hcomp_eval : ∀ x, Ψ_cube.eval (enc x) = (Ψ_hat S).eval x := fun x ↦ by
        dsimp only [Ψ_cube]; rw [ReLUNetwork.precomposeAffine_eval]
        change (Ψ_hat S).eval (dec (enc x)) = _; rw [hdec_enc x]
      have hpt_sum : ∀ x, ‖f_hat S x - Φ_raw_ext x‖ ^ 2 = ∑ r : Fin d, g_r r (enc x) := fun x ↦ by
        rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Real.norm_eq_abs, sq_abs]; dsimp only [f_hat, g_r, Φ_raw_ext]
        change (clampScalar B_ext ((Ψ_hat S).eval x r) - (Φ_ext (enc x)).ofLp r) ^ 2 = _
        rw [clampScalar_eq_self (hΦ_bdd (enc x) r), hcomp_eval x]
      have hpop_sum : populationSqRisk (f_hat S) Φ_raw_ext ρ =
          ∑ r : Fin d, ∫ z, g_r r z ∂ρ_cube := by
        rw [populationSqRisk_def]; simp_rw [hpt_sum]
        have hint_g : ∀ r : Fin d, Integrable (fun z ↦ g_r r z) ρ_cube := fun r ↦ by
          obtain ⟨hmG, hbdG⟩ := measurable_and_bdd_clampedSqLossSet (W := W) (L := L' + 1)
            (K := K * A_dec) hB_pos.le ((EuclideanSpace.proj r).continuous.comp hΦ_cont).measurable
          exact Integrable.of_bound (hmG (g_r r) (hmem_r r)).aestronglyMeasurable (4 * B_ext ^ 2)
            (ae_of_all ρ_cube fun z ↦ (Real.norm_eq_abs _).trans_le (hbdG (g_r r) (hmem_r r) z))
        have hmp_enc : MeasurePreserving enc ρ ρ_cube := ⟨henc_cont.measurable, rfl⟩
        have hint_comp : ∀ r : Fin d, Integrable (fun x ↦ g_r r (enc x)) ρ := fun r ↦
          hmp_enc.integrable_comp_of_integrable (hint_g r)
        rw [integral_finsetSum Finset.univ fun r _ ↦ hint_comp r]
        exact Finset.sum_congr rfl fun r _ ↦
          (integral_map henc_cont.measurable.aemeasurable (hint_g r).aestronglyMeasurable).symm
      have hemp_sum : empiricalSqRisk (f_hat S) Φ_raw_ext S =
          ∑ r : Fin d, ProbabilityTheory.empiricalExpectation (encPi S) (g_r r) := by
        rw [empiricalSqRisk_def]
        simp_rw [ProbabilityTheory.empiricalExpectation_def, Fintype.card_fin, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.mul_sum, hpt_sum (S i)]
      have hdiff_sum : populationSqRisk (f_hat S) Φ_raw_ext ρ -
          empiricalSqRisk (f_hat S) Φ_raw_ext S ≤
          ∑ r : Fin d, ProbabilityTheory.empiricalSupExcess ρ_cube ((-·) '' 𝒢_r r) (encPi S) := by
        rw [hpop_sum, hemp_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_le_sum fun r _ ↦ ?_
        obtain ⟨hmG, hbdG⟩ := measurable_and_bdd_clampedSqLossSet (W := W) (L := L' + 1)
          (K := K * A_dec) hB_pos.le ((EuclideanSpace.proj r).continuous.comp hΦ_cont).measurable
        have hbdd_sup : BddAbove
            ((fun h ↦ ProbabilityTheory.empiricalExpectation (encPi S) h - ∫ z, h z ∂ρ_cube) ''
              ((-·) '' 𝒢_r r)) := by
          refine ⟨8 * B_ext ^ 2, ?_⟩; rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
          have hint_u : Integrable (fun z ↦ (-u) z) ρ_cube :=
            Integrable.of_bound (hmG u hu).neg.aestronglyMeasurable (4 * B_ext ^ 2)
              (ae_of_all ρ_cube fun z ↦ (Real.norm_eq_abs _).trans_le
                ((abs_neg _).trans_le (hbdG u hu z)))
          have he1 : |ProbabilityTheory.empiricalExpectation (encPi S) (-u)| ≤ 4 * B_ext ^ 2 := by
            rw [ProbabilityTheory.empiricalExpectation_def, Fintype.card_fin, abs_mul,
              abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
            have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
            have hsum_abs : ∑ i : Fin n, |(-u) (encPi S i)| ≤ (n : ℝ) * (4 * B_ext ^ 2) := by
              calc ∑ i : Fin n, |(-u) (encPi S i)|
                  ≤ ∑ _ : Fin n, 4 * B_ext ^ 2 := Finset.sum_le_sum fun i _ ↦
                    (abs_neg _).trans_le (hbdG u hu (encPi S i))
                _ = (n : ℝ) * (4 * B_ext ^ 2) := by simp
            exact (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans hsum_abs)
              (by positivity)).trans_eq (by field_simp [hn0])
          have hi1 : |∫ z, (-u) z ∂ρ_cube| ≤ 4 * B_ext ^ 2 :=
            (by simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (-u) :
              |∫ z, (-u) z ∂ρ_cube| ≤ ∫ z, |(-u) z| ∂ρ_cube).trans
              ((integral_mono hint_u.abs (integrable_const _) fun z ↦
                (abs_neg _).trans_le (hbdG u hu z)).trans_eq (by simp))
          linarith [(le_abs_self _).trans he1, (neg_le_abs _).trans hi1]
        have hdiff_eq : (∫ z, g_r r z ∂ρ_cube) -
              ProbabilityTheory.empiricalExpectation (encPi S) (g_r r) =
            ProbabilityTheory.empiricalExpectation (encPi S) (-(g_r r)) -
              ∫ z, (-(g_r r)) z ∂ρ_cube := by
          change (∫ z, g_r r z ∂ρ_cube) - _ =
            ProbabilityTheory.empiricalExpectation (encPi S) (fun z ↦ -g_r r z) -
              ∫ z, -g_r r z ∂ρ_cube
          rw [ProbabilityTheory.empiricalExpectation_neg, integral_neg]; ring
        rw [hdiff_eq]
        exact ProbabilityTheory.le_empiricalSupExcess hbdd_sup ⟨g_r r, hmem_r r, rfl⟩
      linarith
    have hint_sup (r : Fin d) : Integrable
        (fun S ↦ ProbabilityTheory.empiricalSupExcess ρ_cube ((-·) '' 𝒢_r r) (encPi S)) μn :=
      hmp_pi.integrable_comp_of_integrable
        (integrable_empiricalSupExcess_neg_clampedSqLossSet (W := W) (L := L' + 1)
          (K := K * A_dec) hn_pos hB_pos.le
          ((EuclideanSpace.proj r).continuous.comp hΦ_cont).measurable ρ_cube)
    have hint_le : (∫ S, populationSqRisk (f_hat S) Φ_raw_ext ρ ∂μn) ≤
        M_fac * populationSqRisk f_star Φ_raw_ext ρ +
          (∑ r : Fin d, ∫ Z, ProbabilityTheory.empiricalSupExcess ρ_cube
            ((-·) '' 𝒢_r r) Z ∂μn_cube) + ε_opt := by
      let G_sum (S : Fin n → Fin d' → ℝ) : ℝ :=
        ∑ r : Fin d, ProbabilityTheory.empiricalSupExcess ρ_cube ((-·) '' 𝒢_r r) (encPi S)
      have hG_int : Integrable G_sum μn := integrable_finsetSum Finset.univ fun r _ ↦ hint_sup r
      have hM_emp : Integrable (fun S ↦ M_fac * empiricalSqRisk f_star Φ_raw_ext S) μn :=
        (integrable_empiricalSqRisk hf_star_int).const_mul M_fac
      have hMG_int : Integrable (fun S ↦ M_fac * empiricalSqRisk f_star Φ_raw_ext S + G_sum S) μn :=
        hM_emp.add hG_int
      have hrhs_int : Integrable
          (fun S ↦ (M_fac * empiricalSqRisk f_star Φ_raw_ext S + G_sum S) + ε_opt) μn :=
        hMG_int.add (integrable_const ε_opt)
      have h1 := integral_mono_ae hint_pop hrhs_int hae_bound
      rw [integral_add hMG_int (integrable_const ε_opt), integral_add hM_emp hG_int,
        integral_const_mul, integral_empiricalSqRisk_eq_populationSqRisk hn_pos hf_star_int,
        integral_const] at h1
      have h3 : (∫ S, G_sum S ∂μn) = ∑ r : Fin d,
          ∫ Z, ProbabilityTheory.empiricalSupExcess ρ_cube ((-·) '' 𝒢_r r) Z ∂μn_cube := by
        rw [integral_finsetSum Finset.univ fun r _ ↦ hint_sup r]
        exact Finset.sum_congr rfl fun r _ ↦
          hmp_pi.integral_comp encEquiv.measurableEmbedding
            (g := ProbabilityTheory.empiricalSupExcess ρ_cube ((-·) '' 𝒢_r r))
      rw [h3] at h1; simpa [μn] using h1
    set A_log : ℝ := 2 * Real.log (4 * ((d' : ℝ) + 1))
    have hA_nn : 0 ≤ A_log := mul_nonneg zero_le_two
      (Real.log_nonneg (by have hd0 : (0 : ℝ) ≤ (d' : ℝ) := Nat.cast_nonneg d'; linarith))
    have hK_sqrt : (K * A_dec) * Real.sqrt (A_log / (n : ℝ)) ≤
        (c₂ * A_dec) * Real.sqrt A_log * (n : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) + (k : ℝ) + 4)) := by
      rw [Real.sqrt_div hA_nn, div_eq_mul_inv, inv_sqrt_nat_eq_rpow]
      have hKA : K * A_dec ≤ (c₂ * A_dec) * (n : ℝ) ^ β :=
        (mul_le_mul_of_nonneg_right hK_hi hA_pos.le).trans_eq (by ring)
      refine (mul_le_mul_of_nonneg_right hKA (by positivity)).trans_eq ?_
      rw [show ((c₂ * A_dec) * (n : ℝ) ^ β) * (Real.sqrt A_log * (n : ℝ) ^ (-(1 : ℝ) / 2)) =
          (c₂ * A_dec) * Real.sqrt A_log * ((n : ℝ) ^ β * (n : ℝ) ^ (-(1 : ℝ) / 2)) by ring,
        ← Real.rpow_add (by positivity : (0 : ℝ) < (n : ℝ))]
      congr 2; dsimp only [β]; have hd4 : (d : ℝ) + (k : ℝ) + 4 ≠ 0 := by positivity
      rw [show 2 * ((d : ℝ) + (k : ℝ)) + 8 = 2 * ((d : ℝ) + (k : ℝ) + 4) by ring]
      field_simp [hd4]; ring
    have hgen_tot : (∑ r : Fin d, ∫ Z, ProbabilityTheory.empiricalSupExcess ρ_cube
          ((-·) '' 𝒢_r r) Z ∂μn_cube) ≤
        C_gen_part * (n : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) + (k : ℝ) + 4)) := by
      refine (Finset.sum_le_sum fun r _ ↦ integral_empiricalSupExcess_neg_clampedSqLossSet_le
        hn_pos hB_pos.le (mul_nonneg hK_pos.le hA_pos.le)
        ((EuclideanSpace.proj r).continuous.comp hΦ_cont).measurable hρ_cube_supp).trans ?_
      have hpowL : (2 : ℝ) ^ (L' + 1) ≤ (2 : ℝ) ^ L_max :=
        pow_le_pow_right₀ (by norm_num) hL_max
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      calc (d : ℝ) * (8 * B_ext * (2 : ℝ) ^ (L' + 1) * (K * A_dec) * Real.sqrt (A_log / (n : ℝ)))
          = (d : ℝ) * (8 * B_ext * (2 : ℝ) ^ (L' + 1) *
              ((K * A_dec) * Real.sqrt (A_log / (n : ℝ)))) := by ring
        _ ≤ ((d : ℝ) + 1) * (8 * B_ext * (2 : ℝ) ^ L_max *
              ((c₂ * A_dec) * Real.sqrt A_log *
                (n : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) + (k : ℝ) + 4)))) :=
            mul_le_mul (by linarith)
              (mul_le_mul (mul_le_mul_of_nonneg_left hpowL (by positivity)) hK_sqrt
                (by positivity) (by positivity))
              (by positivity) (by positivity)
        _ = C_gen_part * (n : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) + (k : ℝ) + 4)) := by
            dsimp [C_gen_part, A_log]; ring
    have h1_le_log : 1 ≤ Real.log (n : ℝ) / Real.log 2 :=
      (one_le_div hlog2_pos).mpr (Real.log_le_log (by norm_num) hn_ge2)
    have hM_star := mul_le_mul_of_nonneg_left hΨ_star_risk hM_pos.le
    rw [show (∫ S, populationSqRisk (f_hat S) family.flowMapRaw ρ ∂μn) =
        ∫ S, populationSqRisk (f_hat S) Φ_raw_ext ρ ∂μn by simp_rw [hpop_eq_ext]]
    calc (∫ S, populationSqRisk (f_hat S) Φ_raw_ext ρ ∂μn) - ε_opt
        ≤ (M_fac * C_app_part + C_gen_part) *
            (n : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) + (k : ℝ) + 4)) * 1 := by
          linarith [hint_le, hM_star, hgen_tot]
      _ ≤ (M_fac * C_app_part + C_gen_part) *
            (n : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) + (k : ℝ) + 4)) *
            (Real.log (n : ℝ) / Real.log 2) := mul_le_mul_of_nonneg_left h1_le_log (by positivity)
      _ = C_tilde * (n : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) + (k : ℝ) + 4)) * Real.log (n : ℝ) := by
          dsimp [C_tilde]; ring

private theorem ae_mem_flowMapDomainSet_pi {d k n : ℕ} {family : ParametricMFGFamily d k}
    {ρ : Measure (Fin (d + k + 1) → ℝ)} [IsProbabilityMeasure ρ]
    (hρ : ρ (flowMapDomainSet family)ᶜ = 0) :
    ∀ᵐ S ∂Measure.pi (fun _ : Fin n ↦ ρ), ∀ i : Fin n, S i ∈ flowMapDomainSet family :=
  ae_all_iff.mpr fun i ↦
    (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ ρ) i).quasiMeasurePreserving.ae
      (ae_iff.mpr hρ)

/-- **Sample complexity of learning the flow map**: under
`IsParametricRegular family`, balanced scaling `K = Θ(n ^ ((d + k + 2) / (2 * (d + k) + 8)))`,
sufficient width and depth, and **any** probability measure `ρ` supported on
`flowMapDomainSet family`, any `ε_opt`-approximate ERM `Ψ_hat` achieves clamped expected excess
squared-$L^2(\rho)$ risk `≤ C_tilde * n ^ (-1 / (d + k + 4)) * Real.log n + ε_opt`. -/
theorem ParametricMFGFamily.sample_complexity {d k L : ℕ} {family : ParametricMFGFamily d k}
    [NeZero d] (hreg : IsParametricRegular family)
    (hL : 2 * ⌈Real.log ((d + k + 1 : ℕ) : ℝ)⌉₊ + 2 ≤ L) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hc₁₂ : c₁ ≤ c₂) :
    ∃ B > 0, ∃ c_W > 0, ∃ C_tilde > 0,
      ∀ {n : ℕ}, 2 ≤ n →
      ∀ {K : ℝ}, c₁ * (n : ℝ) ^ (((d : ℝ) + (k : ℝ) + 2) / (2 * ((d : ℝ) + (k : ℝ)) + 8)) ≤ K →
        K ≤ c₂ * (n : ℝ) ^ (((d : ℝ) + (k : ℝ) + 2) / (2 * ((d : ℝ) + (k : ℝ)) + 8)) →
      ∀ {W : ℕ},
        c_W * (d : ℝ) * K ^ ((2 * ((d : ℝ) + (k : ℝ)) + 3) / (2 * ((d : ℝ) + (k : ℝ)) + 4)) ≤
          (W : ℝ) →
      ∀ (ρ : Measure (Fin (d + k + 1) → ℝ)) [IsProbabilityMeasure ρ],
        ρ (flowMapDomainSet family)ᶜ = 0 →
      ∀ {ε_opt : ℝ}, 0 ≤ ε_opt →
      ∀ {Ψ_hat : (Fin n → (Fin (d + k + 1) → ℝ)) → ReLUNetwork (d + k + 1) d L},
        AEStronglyMeasurable
          (fun p : (Fin n → (Fin (d + k + 1) → ℝ)) × (Fin (d + k + 1) → ℝ) ↦
            (Ψ_hat p.1).eval p.2)
          ((Measure.pi fun _ : Fin n ↦ ρ).prod ρ) →
        (∀ᵐ S ∂Measure.pi (fun _ : Fin n ↦ ρ),
          IsApproxERM W K ε_opt (fun i ↦ (S i, family.flowMapRaw (S i))) (Ψ_hat S)) →
        (∫ S, populationSqRisk
            (fun x ↦ clampEuclidean B ((Ψ_hat S).evalEuclidean (WithLp.toLp 2 x)))
            family.flowMapRaw ρ ∂Measure.pi (fun _ : Fin n ↦ ρ)) - ε_opt ≤
          C_tilde * (n : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) + (k : ℝ) + 4)) * Real.log (n : ℝ) := by
  obtain ⟨B, hB, c_W, hc_W, C_tilde, hC_tilde, hB_dom, hcore⟩ :=
    raw_generalization_core_le_max hreg L hc₁ hc₁₂ le_rfl
  refine ⟨B, hB, c_W, hc_W, C_tilde, hC_tilde, ?_⟩
  intro n hn K hK_lo hK_hi W hW ρ _ hρ ε_opt hε_opt Ψ_hat hmeas herm
  have hdom_pi := ae_mem_flowMapDomainSet_pi (n := n) hρ
  refine hcore hL le_rfl hn hK_lo hK_hi hW ρ hρ hε_opt hmeas ?_
  filter_upwards [hdom_pi, herm] with S hS_dom hS_erm
  rw [isApproxERM_def] at hS_erm; refine ⟨hS_erm.1, fun Ψ hΨ ↦ ?_⟩
  have h2 := hS_erm.2 Ψ hΨ; simp only [empiricalSqLoss_noiseless, one_mul] at h2 ⊢
  exact (empiricalSqRisk_clampEuclidean_le _ family.flowMapRaw S
    (fun i r ↦ hB_dom (S i) (hS_dom i) r)).trans h2

/-- **Bounded-depth uniform flow-map sample complexity**: provides constants
`(B, c_W, C_tilde)` independent of `L` uniformly over all depths
`2 * ⌈Real.log (d + k + 1)⌉₊ + 2 ≤ L ≤ c_L * (2 * ⌈Real.log (d + k + 1)⌉₊ + 3)`. -/
theorem ParametricMFGFamily.sample_complexity_boundedDepth {d k : ℕ}
    {family : ParametricMFGFamily d k} [NeZero d] (hreg : IsParametricRegular family)
    {c_L : ℕ} (_hc_L : 1 ≤ c_L) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) :
    ∃ B > 0, ∃ c_W > 0, ∃ C_tilde > 0,
      ∀ {L : ℕ}, 2 * ⌈Real.log ((d + k + 1 : ℕ) : ℝ)⌉₊ + 2 ≤ L →
        L ≤ c_L * (2 * ⌈Real.log ((d + k + 1 : ℕ) : ℝ)⌉₊ + 3) →
      ∀ {n : ℕ}, 2 ≤ n →
      ∀ {K : ℝ}, c₁ * (n : ℝ) ^ (((d : ℝ) + (k : ℝ) + 2) / (2 * ((d : ℝ) + (k : ℝ)) + 8)) ≤ K →
        K ≤ c₂ * (n : ℝ) ^ (((d : ℝ) + (k : ℝ) + 2) / (2 * ((d : ℝ) + (k : ℝ)) + 8)) →
      ∀ {W : ℕ},
        c_W * (d : ℝ) * K ^ ((2 * ((d : ℝ) + (k : ℝ)) + 3) / (2 * ((d : ℝ) + (k : ℝ)) + 4)) ≤
          (W : ℝ) →
      ∀ (ρ : Measure (Fin (d + k + 1) → ℝ)) [IsProbabilityMeasure ρ],
        ρ (flowMapDomainSet family)ᶜ = 0 →
      ∀ {ε_opt : ℝ}, 0 ≤ ε_opt →
      ∀ {Ψ_hat : (Fin n → (Fin (d + k + 1) → ℝ)) → ReLUNetwork (d + k + 1) d L},
        AEStronglyMeasurable
          (fun p : (Fin n → (Fin (d + k + 1) → ℝ)) × (Fin (d + k + 1) → ℝ) ↦
            (Ψ_hat p.1).eval p.2)
          ((Measure.pi fun _ : Fin n ↦ ρ).prod ρ) →
        (∀ᵐ S ∂Measure.pi (fun _ : Fin n ↦ ρ),
          IsApproxERM W K ε_opt (fun i ↦ (S i, family.flowMapRaw (S i))) (Ψ_hat S)) →
        (∫ S, populationSqRisk
            (fun x ↦ clampEuclidean B ((Ψ_hat S).evalEuclidean (WithLp.toLp 2 x)))
            family.flowMapRaw ρ ∂Measure.pi (fun _ : Fin n ↦ ρ)) - ε_opt ≤
          C_tilde * (n : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) + (k : ℝ) + 4)) * Real.log (n : ℝ) := by
  let L_max : ℕ := c_L * (2 * ⌈Real.log ((d + k + 1 : ℕ) : ℝ)⌉₊ + 3)
  obtain ⟨B, hB, c_W, hc_W, C_tilde, hC_tilde, hB_dom, hcore⟩ :=
    raw_generalization_core_le_max hreg L_max hc₁ hc₁₂ le_rfl
  refine ⟨B, hB, c_W, hc_W, C_tilde, hC_tilde, ?_⟩
  intro L hL hL_max n hn K hK_lo hK_hi W hW ρ _ hρ ε_opt hε_opt Ψ_hat hmeas herm
  have hdom_pi := ae_mem_flowMapDomainSet_pi (n := n) hρ
  refine hcore hL hL_max hn hK_lo hK_hi hW ρ hρ hε_opt hmeas ?_
  filter_upwards [hdom_pi, herm] with S hS_dom hS_erm
  rw [isApproxERM_def] at hS_erm; refine ⟨hS_erm.1, fun Ψ hΨ ↦ ?_⟩
  have h2 := hS_erm.2 Ψ hΨ; simp only [empiricalSqLoss_noiseless, one_mul] at h2 ⊢
  exact (empiricalSqRisk_clampEuclidean_le _ family.flowMapRaw S
    (fun i r ↦ hB_dom (S i) (hS_dom i) r)).trans h2

/-- **Canonical logarithmic-depth flow-map sample complexity**:
fixes `L = 2 * ⌈Real.log (d + k + 1)⌉₊ + 3` so `(B, c_W, C_tilde)` depend only on
`(family, c₁, c₂)` with no external depth parameter `L`. -/
theorem ParametricMFGFamily.sample_complexity_canonicalDepth {d k : ℕ}
    {family : ParametricMFGFamily d k} [NeZero d] (hreg : IsParametricRegular family)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) :
    ∃ B > 0, ∃ c_W > 0, ∃ C_tilde > 0,
      ∀ {n : ℕ}, 2 ≤ n →
      ∀ {K : ℝ}, c₁ * (n : ℝ) ^ (((d : ℝ) + (k : ℝ) + 2) / (2 * ((d : ℝ) + (k : ℝ)) + 8)) ≤ K →
        K ≤ c₂ * (n : ℝ) ^ (((d : ℝ) + (k : ℝ) + 2) / (2 * ((d : ℝ) + (k : ℝ)) + 8)) →
      ∀ {W : ℕ},
        c_W * (d : ℝ) * K ^ ((2 * ((d : ℝ) + (k : ℝ)) + 3) / (2 * ((d : ℝ) + (k : ℝ)) + 4)) ≤
          (W : ℝ) →
      ∀ (ρ : Measure (Fin (d + k + 1) → ℝ)) [IsProbabilityMeasure ρ],
        ρ (flowMapDomainSet family)ᶜ = 0 →
      ∀ {ε_opt : ℝ}, 0 ≤ ε_opt →
      ∀ {Ψ_hat : (Fin n → (Fin (d + k + 1) → ℝ)) →
          ReLUNetwork (d + k + 1) d (2 * ⌈Real.log ((d + k + 1 : ℕ) : ℝ)⌉₊ + 3)},
        AEStronglyMeasurable
          (fun p : (Fin n → (Fin (d + k + 1) → ℝ)) × (Fin (d + k + 1) → ℝ) ↦
            (Ψ_hat p.1).eval p.2)
          ((Measure.pi fun _ : Fin n ↦ ρ).prod ρ) →
        (∀ᵐ S ∂Measure.pi (fun _ : Fin n ↦ ρ),
          IsApproxERM W K ε_opt (fun i ↦ (S i, family.flowMapRaw (S i))) (Ψ_hat S)) →
        (∫ S, populationSqRisk
            (fun x ↦ clampEuclidean B ((Ψ_hat S).evalEuclidean (WithLp.toLp 2 x)))
            family.flowMapRaw ρ ∂Measure.pi (fun _ : Fin n ↦ ρ)) - ε_opt ≤
          C_tilde * (n : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) + (k : ℝ) + 4)) * Real.log (n : ℝ) :=
  family.sample_complexity hreg (by omega : 2 * ⌈Real.log ((d + k + 1 : ℕ) : ℝ)⌉₊ + 2 ≤
    2 * ⌈Real.log ((d + k + 1 : ℕ) : ℝ)⌉₊ + 3) hc₁ hc₁₂

/-- Unclamped specialization of `ParametricMFGFamily.sample_complexity` when `Ψ_hat S` takes values
in `[-B, B]^d` on `flowMapDomainSet family`. -/
theorem ParametricMFGFamily.sample_complexity_of_bdd {d k L : ℕ} {family : ParametricMFGFamily d k}
    [NeZero d] (hreg : IsParametricRegular family)
    (hL : 2 * ⌈Real.log ((d + k + 1 : ℕ) : ℝ)⌉₊ + 2 ≤ L) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hc₁₂ : c₁ ≤ c₂) :
    ∃ B > 0, ∃ c_W > 0, ∃ C_tilde > 0,
      ∀ {n : ℕ}, 2 ≤ n →
      ∀ {K : ℝ}, c₁ * (n : ℝ) ^ (((d : ℝ) + (k : ℝ) + 2) / (2 * ((d : ℝ) + (k : ℝ)) + 8)) ≤ K →
        K ≤ c₂ * (n : ℝ) ^ (((d : ℝ) + (k : ℝ) + 2) / (2 * ((d : ℝ) + (k : ℝ)) + 8)) →
      ∀ {W : ℕ},
        c_W * (d : ℝ) * K ^ ((2 * ((d : ℝ) + (k : ℝ)) + 3) / (2 * ((d : ℝ) + (k : ℝ)) + 4)) ≤
          (W : ℝ) →
      ∀ (ρ : Measure (Fin (d + k + 1) → ℝ)) [IsProbabilityMeasure ρ],
        ρ (flowMapDomainSet family)ᶜ = 0 →
      ∀ {ε_opt : ℝ}, 0 ≤ ε_opt →
      ∀ {Ψ_hat : (Fin n → (Fin (d + k + 1) → ℝ)) → ReLUNetwork (d + k + 1) d L},
        AEStronglyMeasurable
          (fun p : (Fin n → (Fin (d + k + 1) → ℝ)) × (Fin (d + k + 1) → ℝ) ↦
            (Ψ_hat p.1).eval p.2)
          ((Measure.pi fun _ : Fin n ↦ ρ).prod ρ) →
        (∀ᵐ S ∂Measure.pi (fun _ : Fin n ↦ ρ),
          IsApproxERM W K ε_opt (fun i ↦ (S i, family.flowMapRaw (S i))) (Ψ_hat S)) →
        (∀ᵐ S ∂Measure.pi (fun _ : Fin n ↦ ρ),
          ∀ x ∈ flowMapDomainSet family, ∀ r : Fin d, |(Ψ_hat S).eval x r| ≤ B) →
        (∫ S, populationSqRisk
            (fun x ↦ (Ψ_hat S).evalEuclidean (WithLp.toLp 2 x))
            family.flowMapRaw ρ ∂Measure.pi (fun _ : Fin n ↦ ρ)) - ε_opt ≤
          C_tilde * (n : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) + (k : ℝ) + 4)) * Real.log (n : ℝ) := by
  obtain ⟨B, hB, c_W, hc_W, C_tilde, hC_tilde, hmain⟩ :=
    family.sample_complexity hreg hL hc₁ hc₁₂
  refine ⟨B, hB, c_W, hc_W, C_tilde, hC_tilde, ?_⟩
  intro n hn K hK_lo hK_hi W hW ρ _ hρ ε_opt hε_opt Ψ_hat hmeas herm hΨ_bdd
  have hcongr : (fun S : Fin n → (Fin (d + k + 1) → ℝ) ↦
      populationSqRisk (fun x ↦ (Ψ_hat S).evalEuclidean (WithLp.toLp 2 x)) family.flowMapRaw ρ)
      =ᵐ[Measure.pi (fun _ : Fin n ↦ ρ)]
      fun S ↦ populationSqRisk
        (fun x ↦ clampEuclidean B ((Ψ_hat S).evalEuclidean (WithLp.toLp 2 x)))
        family.flowMapRaw ρ := by
    filter_upwards [hΨ_bdd] with S hS
    rw [populationSqRisk_def, populationSqRisk_def]
    refine integral_congr_ae ((ae_iff.mpr hρ).mono fun x hx ↦ ?_)
    have heq_x : clampEuclidean B ((Ψ_hat S).evalEuclidean (WithLp.toLp 2 x)) =
        (Ψ_hat S).evalEuclidean (WithLp.toLp 2 x) := by
      ext r; rw [ofLp_clampEuclidean_apply, ReLUNetwork.ofLp_evalEuclidean,
        clampScalar_eq_self (hS x hx r)]
    dsimp only; rw [heq_x]
  rw [integral_congr_ae hcongr]; exact hmain hn hK_lo hK_hi hW ρ hρ hε_opt hmeas herm

/-- **Noisy Picard-label generalization bound** (Algorithm 1 + Corollary 4.5): when training labels
`y S i` incur uniform error `‖y S i - family.flowMapRaw (S i)‖ ≤ δ_pic`, any `ε_opt`-approximate
ERM trained on `(S i, y S i)` achieves clamped expected squared-$L^2(\rho)$ risk at most
`C_tilde * n ^ (-1 / (d + k + 4)) * Real.log n + 2 * ε_opt + 6 * δ_pic ^ 2`. -/
theorem ParametricMFGFamily.sample_complexity_picard {d k L : ℕ} {family : ParametricMFGFamily d k}
    [NeZero d] (hreg : IsParametricRegular family)
    (hL : 2 * ⌈Real.log ((d + k + 1 : ℕ) : ℝ)⌉₊ + 2 ≤ L) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hc₁₂ : c₁ ≤ c₂) :
    ∃ B > 0, ∃ c_W > 0, ∃ C_tilde > 0,
      ∀ {n : ℕ}, 2 ≤ n →
      ∀ {K : ℝ}, c₁ * (n : ℝ) ^ (((d : ℝ) + (k : ℝ) + 2) / (2 * ((d : ℝ) + (k : ℝ)) + 8)) ≤ K →
        K ≤ c₂ * (n : ℝ) ^ (((d : ℝ) + (k : ℝ) + 2) / (2 * ((d : ℝ) + (k : ℝ)) + 8)) →
      ∀ {W : ℕ},
        c_W * (d : ℝ) * K ^ ((2 * ((d : ℝ) + (k : ℝ)) + 3) / (2 * ((d : ℝ) + (k : ℝ)) + 4)) ≤
          (W : ℝ) →
      ∀ (ρ : Measure (Fin (d + k + 1) → ℝ)) [IsProbabilityMeasure ρ],
        ρ (flowMapDomainSet family)ᶜ = 0 →
      ∀ {ε_opt δ_pic : ℝ}, 0 ≤ ε_opt → 0 ≤ δ_pic →
      ∀ {y : (Fin n → (Fin (d + k + 1) → ℝ)) → Fin n → EuclideanSpace ℝ (Fin d)},
        (∀ᵐ S ∂Measure.pi (fun _ : Fin n ↦ ρ),
          ∀ i : Fin n, ‖y S i - family.flowMapRaw (S i)‖ ≤ δ_pic) →
      ∀ {Ψ_hat : (Fin n → (Fin (d + k + 1) → ℝ)) → ReLUNetwork (d + k + 1) d L},
        AEStronglyMeasurable
          (fun p : (Fin n → (Fin (d + k + 1) → ℝ)) × (Fin (d + k + 1) → ℝ) ↦
            (Ψ_hat p.1).eval p.2)
          ((Measure.pi fun _ : Fin n ↦ ρ).prod ρ) →
        (∀ᵐ S ∂Measure.pi (fun _ : Fin n ↦ ρ),
          IsApproxERM W K ε_opt (fun i ↦ (S i, y S i)) (Ψ_hat S)) →
        (∫ S, populationSqRisk
            (fun x ↦ clampEuclidean B ((Ψ_hat S).evalEuclidean (WithLp.toLp 2 x)))
            family.flowMapRaw ρ ∂Measure.pi (fun _ : Fin n ↦ ρ)) ≤
          C_tilde * (n : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) + (k : ℝ) + 4)) * Real.log (n : ℝ) +
            2 * ε_opt + 6 * δ_pic ^ 2 := by
  obtain ⟨B, hB, c_W, hc_W, C_tilde, hC_tilde, hB_dom, hcore⟩ :=
    raw_generalization_core_le_max hreg L hc₁ hc₁₂ (M_fac := 4) (by norm_num)
  refine ⟨B, hB, c_W, hc_W, C_tilde, hC_tilde, ?_⟩
  intro n hn K hK_lo hK_hi W hW ρ _ hρ ε_opt δ_pic hε_opt hδ_pic y hy_err Ψ_hat hmeas herm
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hdom_pi := ae_mem_flowMapDomainSet_pi (n := n) hρ
  have havg_tri : ∀ (u v w : Fin n → EuclideanSpace ℝ (Fin d)),
      (∀ i, ‖v i - w i‖ ≤ δ_pic) →
      (n : ℝ)⁻¹ * ∑ i : Fin n, ‖u i - w i‖ ^ 2 ≤
        2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖u i - v i‖ ^ 2) + 2 * δ_pic ^ 2 := fun u v w hvw ↦ by
    have hsum : ∑ i : Fin n, ‖u i - w i‖ ^ 2 ≤
        2 * (∑ i : Fin n, ‖u i - v i‖ ^ 2) + (n : ℝ) * (2 * δ_pic ^ 2) := by
      calc ∑ i : Fin n, ‖u i - w i‖ ^ 2
          ≤ ∑ i : Fin n, (2 * ‖u i - v i‖ ^ 2 + 2 * δ_pic ^ 2) := Finset.sum_le_sum fun i _ ↦ by
            have htri : ‖u i - w i‖ ≤ ‖u i - v i‖ + ‖v i - w i‖ := by
              simpa [sub_add_sub_cancel] using norm_add_le (u i - v i) (v i - w i)
            have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
            have h2 := pow_le_pow_left₀ (norm_nonneg _) (hvw i) 2
            nlinarith [sq_nonneg (‖u i - v i‖ - ‖v i - w i‖)]
        _ = 2 * (∑ i : Fin n, ‖u i - v i‖ ^ 2) + (n : ℝ) * (2 * δ_pic ^ 2) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul]
    calc (n : ℝ)⁻¹ * ∑ i : Fin n, ‖u i - w i‖ ^ 2
        ≤ (n : ℝ)⁻¹ * (2 * (∑ i : Fin n, ‖u i - v i‖ ^ 2) + (n : ℝ) * (2 * δ_pic ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖u i - v i‖ ^ 2) + 2 * δ_pic ^ 2 := by
          field_simp [hn_pos.ne']
  have hmain := hcore hL le_rfl hn hK_lo hK_hi hW ρ hρ
    (by positivity : 0 ≤ 2 * ε_opt + 6 * δ_pic ^ 2) hmeas (Ψ_hat := Ψ_hat) ?_
  · linarith
  · filter_upwards [hdom_pi, hy_err, herm] with S hS_dom hS_y hS_erm
    rw [isApproxERM_def] at hS_erm; refine ⟨hS_erm.1, fun Ψ hΨ ↦ ?_⟩
    have hclamp_le := empiricalSqRisk_clampEuclidean_le
      (fun x ↦ (Ψ_hat S).evalEuclidean (WithLp.toLp 2 x)) family.flowMapRaw S
      (fun i r ↦ hB_dom (S i) (hS_dom i) r)
    have hstep1 : empiricalSqRisk (fun x ↦ (Ψ_hat S).evalEuclidean (WithLp.toLp 2 x))
        family.flowMapRaw S ≤
        2 * empiricalSqLoss (Ψ_hat S) (fun i ↦ (S i, y S i)) + 2 * δ_pic ^ 2 := by
      rw [empiricalSqRisk_def, empiricalSqLoss_def]
      exact havg_tri (fun i ↦ (Ψ_hat S).evalEuclidean (WithLp.toLp 2 (S i))) (y S)
        (fun i ↦ family.flowMapRaw (S i)) hS_y
    have hstep2 : empiricalSqLoss Ψ (fun i ↦ (S i, y S i)) ≤
        2 * empiricalSqRisk (fun x ↦ Ψ.evalEuclidean (WithLp.toLp 2 x)) family.flowMapRaw S +
          2 * δ_pic ^ 2 := by
      rw [empiricalSqLoss_def, empiricalSqRisk_def]
      exact havg_tri (fun i ↦ Ψ.evalEuclidean (WithLp.toLp 2 (S i)))
        (fun i ↦ family.flowMapRaw (S i)) (y S) (fun i ↦ by rw [norm_sub_rev]; exact hS_y i)
    have hstep_erm := hS_erm.2 Ψ hΨ; linarith

end Papers.arxiv_2602_13169
