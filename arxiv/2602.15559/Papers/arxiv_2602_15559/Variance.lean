module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Saco, "Fixed-Horizon
   Self-Normalized Inference for Adaptive Experiments via Martingale AIPW/DML with Logged
   Propensities", arXiv:2602.15559 (v1), https://arxiv.org/abs/2602.15559. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_15559.Martingale

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Probability.ConditionalExpectation
import TauCeti.Probability.Independence.Conditional

/-!
# Conditional Variance Decomposition and Variance Growth

Formalizes `prop:var_decomp` (`\eqref{eq:general_second_moment}`), `rem:oracle_from_decomp`,
`lem:var_growth_suff`, and `cor:var_growth_suff` from `arXiv:2602.15559v1` under standard Lean
axioms: `oracleResidual`, `nuisBiasAt`, `drScore_sub_oracleCate_eq`, `memLp_condOutcomeVar_comp`,
`memLp_oracleCate_comp`, `condExp_oracleResidual_sq_preTreatSigma_ae_eq`,
`condExp_drScore_sub_targetATE_sq_ae_eq`, `condVar_drScore_ae_eq`,
`condExp_oracle_drScore_sub_targetATE_sq_ae_eq`, `condExp_oracle_drScore_sq_le_ae`,
`condVar_oracle_drScore_le_ae`, `condExp_centeredScore_sq_pred_ge_ae`,
`predQuadVar_ge_of_hasNontrivialNoise`, and `hasVarGrowth_of_hasNontrivialNoise`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2602_15559

section Helpers

private lemma condExp_drop {Ω : Type*} {𝒢 mY mX : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] (hG : 𝒢 ≤ mΩ) (hmY : mY ≤ mΩ)
    (hmX : mX ≤ 𝒢) (hCI : CondIndep mX mY 𝒢 (hmX.trans hG) P) {f : Ω → ℝ}
    (hf_mY : Measurable[mY] f) (hf_int : Integrable f P) : P[f | 𝒢] =ᵐ[P] P[f | mX] := by
  have hdrop H (hH : MeasurableSet[mY] H) : P[H.indicator (fun _ ↦ (1 : ℝ)) | 𝒢] =ᵐ[P]
      P[H.indicator (fun _ ↦ (1 : ℝ)) | mX] := by
    have h := TauCeti.Probability.condExp_indicator_sup_eq_of_condIndep hG (hmX.trans hG) hmY
      hCI.symm hH
    rwa [sup_eq_left.mpr hmX] at h
  refine MemLp.induction_stronglyMeasurable hmY ENNReal.one_ne_top (fun g ↦ P[g | 𝒢] =ᵐ[P]
    P[g | mX]) ?_ ?_ ?_ ?_ (memLp_one_iff_integrable.mpr hf_int)
    hf_mY.stronglyMeasurable.aestronglyMeasurable
  · intro c s hs _; rw [show (s.indicator fun _ ↦ c) = c • s.indicator (fun _ ↦ (1 : ℝ)) by
      ext ω; by_cases hω : ω ∈ s <;> simp [hω]]
    refine (condExp_smul c _ 𝒢).trans (.trans ?_ (condExp_smul c _ mX).symm)
    filter_upwards [hdrop s hs] with ω hω; simp [hω]
  · intro u v _ hu_m hv_m _ _ hu hv
    have huI := memLp_one_iff_integrable.mp hu_m; have hvI := memLp_one_iff_integrable.mp hv_m
    exact (condExp_add huI hvI 𝒢).trans ((hu.add hv).trans (condExp_add huI hvI mX).symm)
  · refine IsSeqClosed.isClosed fun u x hu hx ↦ ?_
    have hL1 : Tendsto (fun n ↦ eLpNorm ((x : Ω → ℝ) - (u n : Ω → ℝ)) 1 P) atTop (𝓝 0) := by
      have ht :=
        (ENNReal.continuous_ofReal.tendsto 0).comp (tendsto_iff_norm_sub_tendsto_zero.mp hx)
      simp only [ENNReal.ofReal_zero] at ht; refine ht.congr fun n ↦ ?_
      rw [Function.comp_apply, norm_sub_rev]
      change ENNReal.ofReal ‖(x : Ω →₁[P] ℝ) - (u n : Ω →₁[P] ℝ)‖ = _
      rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
      exact eLpNorm_congr_ae (Lp.coeFn_sub (x : Ω →₁[P] ℝ) (u n : Ω →₁[P] ℝ))
    have hbd n : eLpNorm (P[(x : Ω → ℝ) | 𝒢] - P[(x : Ω → ℝ) | mX]) 1 P ≤
        eLpNorm ((x : Ω → ℝ) - (u n : Ω → ℝ)) 1 P +
          eLpNorm ((x : Ω → ℝ) - (u n : Ω → ℝ)) 1 P := by
      have hxI := memLp_one_iff_integrable.mp (Lp.memLp (x : Ω →₁[P] ℝ))
      have huI := memLp_one_iff_integrable.mp (Lp.memLp (u n : Ω →₁[P] ℝ))
      have hd : P[(x : Ω → ℝ) | 𝒢] - P[(x : Ω → ℝ) | mX] =ᵐ[P]
          P[(x : Ω → ℝ) - (u n : Ω → ℝ) | 𝒢] - P[(x : Ω → ℝ) - (u n : Ω → ℝ) | mX] := by
        filter_upwards [condExp_sub hxI huI 𝒢, condExp_sub hxI huI mX, hu n] with ω h1 h2 h3
        simp [Pi.sub_apply, h1, h2, h3]
      rw [eLpNorm_congr_ae hd]; exact (eLpNorm_sub_le le_rfl).trans (add_le_add
        (eLpNorm_condExp_le_eLpNorm _ le_rfl) (eLpNorm_condExp_le_eLpNorm _ le_rfl))
    filter_upwards [(eLpNorm_eq_zero_iff one_ne_zero).mp
      (le_antisymm (by simpa using ge_of_tendsto' (hL1.add hL1) hbd) bot_le)] with ω hω
    exact sub_eq_zero.mp hω
  · exact fun _ _ h _ hu ↦ (condExp_congr_ae h.symm).trans (hu.trans (condExp_congr_ae h))

private lemma memLp_sq_four {Ω : Type*} [MeasurableSpace Ω] {f : Ω → ℝ} {P : Measure Ω}
    (hf : MemLp f 4 P) : MemLp (fun ω ↦ f ω ^ 2) 2 P :=
  have : ENNReal.HolderTriple 4 4 2 := .of_toReal (by norm_num [Real.holderTriple_iff])
  by simpa only [sq] using hf.fun_mul hf

private lemma condExp_sub_sq_expand {Ω : Type*} {m_alg : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] (hm_le : m_alg ≤ mΩ)
    {Y M : Ω → ℝ} (hY2 : MemLp Y 2 P) (hM2 : MemLp M 2 P) (hM_sm : StronglyMeasurable[m_alg] M) :
    P[fun ω ↦ (Y ω - M ω) ^ 2 | m_alg] =ᵐ[P]
      fun ω ↦ P[fun ω' ↦ Y ω' ^ 2 | m_alg] ω - 2 * M ω * P[Y | m_alg] ω + M ω ^ 2 := by
  have h2MY : Integrable (fun ω ↦ (2 * M ω) * Y ω) P :=
    memLp_one_iff_integrable.mp ((hM2.const_mul 2).mul hY2)
  rw [show (fun ω ↦ (Y ω - M ω) ^ 2) = (fun ω ↦ Y ω ^ 2) - (fun ω ↦ (2 * M ω) * Y ω) +
    (fun ω ↦ M ω ^ 2) by ext ω; simp only [Pi.sub_apply, Pi.add_apply]; ring]
  filter_upwards [condExp_add (hY2.integrable_sq.sub h2MY) hM2.integrable_sq m_alg,
    condExp_sub hY2.integrable_sq h2MY m_alg, condExp_mul_of_stronglyMeasurable_left
      (hM_sm.const_mul 2) h2MY (hY2.integrable one_le_two)] with ω ha hs hm
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply] at ha hs hm
  rw [ha, hs, show P[fun ω ↦ 2 * M ω * Y ω | m_alg] ω = 2 * M ω * P[Y | m_alg] ω from hm,
    show P[fun ω ↦ M ω ^ 2 | m_alg] ω = M ω ^ 2 from
      congrFun (condExp_of_stronglyMeasurable hm_le (hM_sm.pow 2) hM2.integrable_sq) ω]

private lemma memLp_top_ind {Ω : Type*} [MeasurableSpace Ω] {A : Ω → Bool} (hA : Measurable A)
    (b : Bool) (P : Measure Ω) : MemLp ({ω' | A ω' = b}.indicator (fun _ ↦ (1 : ℝ))) ∞ P :=
  memLp_top_of_bound (measurable_const.indicator
    (hA (measurableSet_singleton b))).aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦ by
      simpa only [norm_one] using norm_indicator_le_norm_self (fun _ ↦ (1 : ℝ)) ω)

end Helpers

/-! ### Residual Algebra and Conditional Residual Second Moments -/

section ResidualAlgebra

variable {Ω 𝒳 : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace 𝒳]

/-- True arm residual `ε_{t,a} = Y_t(a) - m_a^\star(X_t)`. -/
noncomputable def oracleResidual (X : ℕ → Ω → 𝒳) (Ypot : ℕ → Bool → Ω → ℝ) (P : Measure Ω)
    (a : Bool) (t : ℕ) (ω : Ω) : ℝ := Ypot t a ω - oracleReg X Ypot P a (X t ω)

theorem oracleResidual_def (X : ℕ → Ω → 𝒳) (Ypot : ℕ → Bool → Ω → ℝ) (P : Measure Ω) (a : Bool) :
    oracleResidual X Ypot P a = fun t ω ↦ Ypot t a ω - oracleReg X Ypot P a (X t ω) := by rfl

@[simp, grind =] theorem oracleResidual_apply (X : ℕ → Ω → 𝒳) (Ypot : ℕ → Bool → Ω → ℝ)
    (P : Measure Ω) (a : Bool) (t : ℕ) (ω : Ω) :
    oracleResidual X Ypot P a t ω = Ypot t a ω - oracleReg X Ypot P a (X t ω) := by rfl

/-- Nuisance bias `b_a(X_t) = m_a(X_t) - m_a^\star(X_t)`. -/
noncomputable def nuisBiasAt (X : ℕ → Ω → 𝒳) (Ypot : ℕ → Bool → Ω → ℝ) (P : Measure Ω)
    (m : Ω → 𝒳 → ℝ) (a : Bool) (t : ℕ) (ω : Ω) : ℝ := m ω (X t ω) - oracleReg X Ypot P a (X t ω)

theorem nuisBiasAt_def (X : ℕ → Ω → 𝒳) (Ypot : ℕ → Bool → Ω → ℝ) (P : Measure Ω)
    (m : Ω → 𝒳 → ℝ) (a : Bool) :
    nuisBiasAt X Ypot P m a = fun t ω ↦ m ω (X t ω) - oracleReg X Ypot P a (X t ω) := by rfl

@[simp, grind =] theorem nuisBiasAt_apply (X : ℕ → Ω → 𝒳) (Ypot : ℕ → Bool → Ω → ℝ)
    (P : Measure Ω) (m : Ω → 𝒳 → ℝ) (a : Bool) (t : ℕ) (ω : Ω) :
    nuisBiasAt X Ypot P m a t ω = m ω (X t ω) - oracleReg X Ypot P a (X t ω) := by rfl

/-- Exact algebraic decomposition of `φ_t(m) - τ(X_t)` (`prop:var_decomp`). -/
theorem drScore_sub_oracleCate_eq {X : ℕ → Ω → 𝒳} {A : ℕ → Ω → Bool} {Y pi : ℕ → Ω → ℝ}
    {Ypot : ℕ → Bool → Ω → ℝ} {m0 m1 : Ω → 𝒳 → ℝ} {P : Measure Ω} {t : ℕ} {ω : Ω}
    (hY : Y t ω = realizedOutcome (A t) (Ypot t) ω) (hpi0 : pi t ω ≠ 0) (hpi1 : pi t ω ≠ 1) :
    drScore (A t) (X t) (Y t) m0 m1 (pi t) ω - oracleCate X Ypot P (X t ω) =
      trtIndReal (A t) ω / pi t ω * oracleResidual X Ypot P true t ω -
        (1 - trtIndReal (A t) ω) / (1 - pi t ω) * oracleResidual X Ypot P false t ω -
        (trtIndReal (A t) ω - pi t ω) / pi t ω * nuisBiasAt X Ypot P m1 true t ω -
        (trtIndReal (A t) ω - pi t ω) / (1 - pi t ω) * nuisBiasAt X Ypot P m0 false t ω := by
  have h1pi : 1 - pi t ω ≠ 0 := sub_ne_zero.mpr hpi1.symm
  rw [drScore_apply, hY, realizedOutcome_apply, oracleCate_apply, trtIndReal_apply,
    oracleResidual_apply, oracleResidual_apply, nuisBiasAt_apply, nuisBiasAt_apply]
  cases hA : A t ω <;> simp only [hA, Set.mem_ofPred_eq, Bool.false_eq_true, Bool.true_eq_false,
    not_false_eq_true, Set.indicator_of_mem, Set.indicator_of_notMem, zero_div, zero_mul,
    sub_zero] <;> field_simp [hpi0, h1pi] <;> ring

private lemma identArm {X : ℕ → Ω → 𝒳} {Ypot : ℕ → Bool → Ω → ℝ} {P : Measure Ω} {t : ℕ}
    (a : Bool) (h : IdentDistrib (fun ω ↦ (X t ω, Ypot t false ω, Ypot t true ω))
      (fun ω ↦ (X 1 ω, Ypot 1 false ω, Ypot 1 true ω)) P P) :
    IdentDistrib (fun ω ↦ (X t ω, Ypot t a ω)) (fun ω ↦ (X 1 ω, Ypot 1 a ω)) P P := by
  cases a <;> [exact h.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd));
    exact h.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))]

omit mΩ in
private lemma measurable_Ypot_arm {Ypot : ℕ → Bool → Ω → ℝ} {t : ℕ} (a : Bool) :
    Measurable[MeasurableSpace.comap (fun ω ↦ (Ypot t false ω, Ypot t true ω)) inferInstance]
      (Ypot t a) := by
  cases a <;> [exact measurable_fst.comp (comap_measurable _);
    exact measurable_snd.comp (comap_measurable _)]

private lemma memLp_oracleReg_two {X : ℕ → Ω → 𝒳} {Ypot : ℕ → Bool → Ω → ℝ} {P : Measure Ω}
    [IsFiniteMeasure P] {t : ℕ} (a : Bool)
    (h_ident : IdentDistrib (fun ω ↦ (X t ω, Ypot t false ω, Ypot t true ω))
      (fun ω ↦ (X 1 ω, Ypot 1 false ω, Ypot 1 true ω)) P P) (hMom : HasOutcomeMoments Ypot P) :
    MemLp (fun ω ↦ oracleReg X Ypot P a (X t ω)) 2 P :=
  (memLp_oracleReg_comp (by norm_num) a h_ident
    ((hasOutcomeMoments_iff ..).mp hMom a)).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)

/-- `condOutcomeVar X Ypot P a (X t ·)` is square integrable. -/
theorem memLp_condOutcomeVar_comp {X : ℕ → Ω → 𝒳} {Ypot : ℕ → Bool → Ω → ℝ} {P : Measure Ω}
    {t : ℕ} (a : Bool)
    (h_ident : IdentDistrib (fun ω ↦ (X t ω, Ypot t false ω, Ypot t true ω))
      (fun ω ↦ (X 1 ω, Ypot 1 false ω, Ypot 1 true ω)) P P) (hMom : HasOutcomeMoments Ypot P) :
    MemLp (fun ω ↦ condOutcomeVar X Ypot P a (X t ω)) 2 P := by
  have hY1 := (hasOutcomeMoments_iff ..).mp hMom a
  have hcov : MemLp (fun ω ↦ condOutcomeVar X Ypot P a (X 1 ω)) 2 P := by
    rw [← condOutcomeVar_comp_eq X Ypot P a]; exact (memLp_sq_four (hY1.sub (by
      rw [← oracleReg_comp_eq]; exact hY1.condExp (by norm_num)))).condExp one_le_two
  exact (((identArm a h_ident).comp measurable_fst).comp
    (stronglyMeasurable_condOutcomeVar X Ypot P a).measurable).symm.memLp_snd hcov

/-- `oracleCate X Ypot P (X t ·)` lies in `L⁴(P)` (hence `L²(P)`). -/
theorem memLp_oracleCate_comp {X : ℕ → Ω → 𝒳} {Ypot : ℕ → Bool → Ω → ℝ} {P : Measure Ω}
    {t : ℕ} (h_ident : IdentDistrib
      (fun ω ↦ (X t ω, Ypot t false ω, Ypot t true ω))
      (fun ω ↦ (X 1 ω, Ypot 1 false ω, Ypot 1 true ω)) P P) (hMom : HasOutcomeMoments Ypot P) :
    MemLp (fun ω ↦ oracleCate X Ypot P (X t ω)) 4 P :=
  ((memLp_oracleReg_comp (by norm_num) true h_ident ((hasOutcomeMoments_iff ..).mp hMom true)).sub
    (memLp_oracleReg_comp (by norm_num) false h_ident ((hasOutcomeMoments_iff ..).mp hMom
      false))).ae_eq (Eventually.of_forall fun _ ↦ by simp [oracleCate_apply])

/-- Conditional residual second moment given `𝒢_t`:
`E[(Y_t(a) - m_a^\star(X_t))^2 | 𝒢_t] = σ_a^2(X_t)` almost surely. -/
theorem condExp_oracleResidual_sq_preTreatSigma_ae_eq [StandardBorelSpace Ω] (ℱ : Filtration ℕ mΩ)
    {X : ℕ → Ω → 𝒳} {Ypot : ℕ → Bool → Ω → ℝ} {pi : ℕ → Ω → ℝ} {P : Measure Ω}
    [IsFiniteMeasure P] {Tset : Finset ℕ} {t : ℕ} (ht : t ∈ Tset) (a : Bool)
    (hX : ∀ s, Measurable (X s)) (hpit : Measurable (pi t)) (hYpott : ∀ b, Measurable (Ypot t b))
    (hIID : IsIIDArrivals ℱ X Ypot P Tset) (hExog : IsExogenousPropensity ℱ X Ypot pi P hX Tset)
    (hMom : HasOutcomeMoments Ypot P) : P[fun ω ↦ oracleResidual X Ypot P a t ω ^ 2 |
      preTreatSigma ℱ X pi t] =ᵐ[P] fun ω ↦ condOutcomeVar X Ypot P a (X t ω) := by
  obtain ⟨h_ident, _⟩ := (isIIDArrivals_iff ..).mp hIID t ht
  have hG_t := preTreatSigma_le ℱ (hX t) hpit; have hY1 := (hasOutcomeMoments_iff ..).mp hMom a
  have hmY_t := ((hYpott false).prodMk (hYpott true)).comap_le; have hpair := identArm a h_ident
  have hY2 : MemLp (Ypot t a) 2 P := ((hpair.comp measurable_snd).symm.memLp_snd hY1).mono_exponent
    (by norm_num : (2 : ℝ≥0∞) ≤ 4)
  have hm_sm_X :=
    (stronglyMeasurable_oracleReg X Ypot P a).comp_measurable (comap_measurable (X t))
  have hX_sq : P[fun ω ↦ oracleResidual X Ypot P a t ω ^ 2 |
      MeasurableSpace.comap (X t) inferInstance] =ᵐ[P]
      fun ω ↦ condOutcomeVar X Ypot P a (X t ω) := by
    have hres4 : MemLp (oracleResidual X Ypot P a t) 4 P := ((hpair.comp
      measurable_snd).symm.memLp_snd hY1).sub (memLp_oracleReg_comp (by norm_num) a h_ident hY1)
    refine (ae_eq_condExp_of_forall_setIntegral_eq (hX t).comap_le
      ((memLp_sq_four hres4).integrable one_le_two) (fun _ _ _ ↦
        ((memLp_condOutcomeVar_comp a h_ident hMom).integrable one_le_two).integrableOn) ?_
      ((stronglyMeasurable_condOutcomeVar X Ypot P a).comp_measurable
        (comap_measurable (X t))).aestronglyMeasurable).symm
    rintro _ ⟨B, hB, rfl⟩ _
    have h1_int : Integrable (fun ω ↦ (Ypot 1 a ω - oracleReg X Ypot P a (X 1 ω)) ^ 2) P :=
      (memLp_sq_four (hY1.sub (by
        rw [← oracleReg_comp_eq]; exact hY1.condExp (by norm_num)))).integrable one_le_two
    have hc1 s : (X s ⁻¹' B).indicator (fun ω ↦ condOutcomeVar X Ypot P a (X s ω)) =
        fun ω ↦ B.indicator (condOutcomeVar X Ypot P a) (X s ω) := by
      ext ω; by_cases hω : X s ω ∈ B <;> simp [hω]
    have hc2 s : (X s ⁻¹' B).indicator (fun ω ↦ oracleResidual X Ypot P a s ω ^ 2) = fun ω ↦
        (B ×ˢ Set.univ).indicator (fun z ↦ (z.2 - oracleReg X Ypot P a z.1) ^ 2)
          (X s ω, Ypot s a ω) := by
      ext ω; by_cases hω : X s ω ∈ B <;> simp [oracleResidual_apply, hω]
    have hL : ∫ ω in X t ⁻¹' B, condOutcomeVar X Ypot P a (X t ω) ∂P =
        ∫ ω in X 1 ⁻¹' B, condOutcomeVar X Ypot P a (X 1 ω) ∂P := by
      rw [← integral_indicator (hX t hB), ← integral_indicator (hX 1 hB), hc1 t, hc1 1]
      exact ((hpair.comp measurable_fst).comp
        ((stronglyMeasurable_condOutcomeVar X Ypot P a).measurable.indicator hB)).integral_eq
    have hM : ∫ ω in X 1 ⁻¹' B, condOutcomeVar X Ypot P a (X 1 ω) ∂P =
        ∫ ω in X 1 ⁻¹' B, oracleResidual X Ypot P a 1 ω ^ 2 ∂P := by
      simpa only [condOutcomeVar_comp_eq X Ypot P a, oracleResidual_apply] using
        setIntegral_condExp (hX 1).comap_le h1_int (⟨B, hB, rfl⟩ :
          MeasurableSet[MeasurableSpace.comap (X 1) inferInstance] (X 1 ⁻¹' B))
    rw [hL, hM, ← integral_indicator (hX 1 hB), ← integral_indicator (hX t hB), hc2 1, hc2 t]
    exact (hpair.comp (((measurable_snd.sub ((measurable_oracleReg X Ypot P a).comp
      measurable_fst)).pow_const 2).indicator (hB.prod MeasurableSet.univ))).integral_eq.symm
  have hm2 := memLp_oracleReg_two a h_ident hMom
  refine ((condExp_sub_sq_expand hG_t hY2 hm2
    (hm_sm_X.mono (comap_X_le_preTreatSigma ℱ X pi t))).trans (.trans ?_
    (condExp_sub_sq_expand (hX t).comap_le hY2 hm2 hm_sm_X).symm)).trans hX_sq
  filter_upwards [condExp_drop hG_t hmY_t (comap_X_le_preTreatSigma ℱ X pi t)
      ((isExogenousPropensity_iff ..).mp hExog t ht) ((measurable_Ypot_arm a).pow_const 2)
      hY2.integrable_sq, condExp_drop hG_t hmY_t (comap_X_le_preTreatSigma ℱ X pi t)
      ((isExogenousPropensity_iff ..).mp hExog t ht) (measurable_Ypot_arm a)
      (hY2.integrable one_le_two)] with ω h2 h1; simp only [h2, h1]

end ResidualAlgebra

/-! ### Conditional Variance Decomposition and Oracle Benchmark (`prop:var_decomp`) -/

section VarianceMain

variable {Ω 𝒳 : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace 𝒳] [StandardBorelSpace Ω]
  (ℱ : Filtration ℕ mΩ) {X : ℕ → Ω → 𝒳} {A : ℕ → Ω → Bool} {Y pi : ℕ → Ω → ℝ}
  {Ypot : ℕ → Bool → Ω → ℝ} {m0 m1 : ℕ → Ω → 𝒳 → ℝ} {P : Measure Ω} [IsFiniteMeasure P]
  {Tset : Finset ℕ} {t : ℕ} {ε : ℝ}

private lemma condExp_indb_mul_ae_eq (ht : t ∈ Tset) (b : Bool) (hX : ∀ s, Measurable (X s))
    (hAt : Measurable (A t)) (hpit : Measurable (pi t)) (hYpott : ∀ c, Measurable (Ypot t c))
    (hG : ∀ s, preTreatSigma ℱ X pi s ≤ mΩ) (hSeq : IsSeqRandomized ℱ X A Ypot pi P hG Tset)
    {Z : Ω → ℝ} (hZ_sm : StronglyMeasurable[MeasurableSpace.comap (X t) inferInstance ⊔
      MeasurableSpace.comap (fun ω ↦ (Ypot t false ω, Ypot t true ω)) inferInstance] Z)
    (hZ_2 : MemLp Z 2 P) : P[fun ω ↦ {ω' | A t ω' = b}.indicator (fun _ ↦ (1 : ℝ)) ω * Z ω |
      preTreatSigma ℱ X pi t] =ᵐ[P] fun ω ↦ P[{ω' | A t ω' = b}.indicator (fun _ ↦ (1 : ℝ)) |
      preTreatSigma ℱ X pi t] ω * P[Z | preTreatSigma ℱ X pi t] ω := by
  have hG_t := preTreatSigma_le ℱ (hX t) hpit
  have hmY_t := ((hYpott false).prodMk (hYpott true)).comap_le
  have hmXY_t := sup_le (hX t).comap_le hmY_t
  have hCI := isUnconfounded_iff.mp ((isSeqRandomized_iff ..).mp hSeq t ht)
  have hCI_XY : CondIndep (preTreatSigma ℱ X pi t) (MeasurableSpace.comap (A t) inferInstance)
      (MeasurableSpace.comap (X t) inferInstance ⊔ MeasurableSpace.comap
        (fun ω ↦ (Ypot t false ω, Ypot t true ω)) inferInstance) hG_t P := by
    refine (TauCeti.Probability.condIndep_of_indicator_condExp_eq (mΩ := mΩ) (μ := P)
      hmXY_t hG_t hAt.comap_le fun H hH ↦ ?_).symm
    rw [sup_comm (MeasurableSpace.comap (X t) inferInstance), sup_assoc,
      sup_eq_right.mpr (comap_X_le_preTreatSigma ℱ X pi t)]
    exact TauCeti.Probability.condExp_indicator_sup_eq_of_condIndep hmY_t hG_t hAt.comap_le
      hCI.symm hH
  have hmid := (condExp_mul_of_stronglyMeasurable_right (m := MeasurableSpace.comap (X t)
      inferInstance ⊔ MeasurableSpace.comap (fun ω ↦ (Ypot t false ω, Ypot t true ω))
      inferInstance ⊔ preTreatSigma ℱ X pi t) (mΩ := mΩ) (hZ_sm.mono le_sup_left)
    (((memLp_top_ind hAt b P).mul hZ_2).integrable one_le_two)
    ((integrable_const 1).indicator (hAt (measurableSet_singleton b)))).trans
    ((TauCeti.Probability.condExp_indicator_sup_eq_of_condIndep hmXY_t hG_t hAt.comap_le
      hCI_XY.symm ⟨{b}, measurableSet_singleton b, rfl⟩).mul .rfl)
  exact (condExp_condExp_of_le (le_sup_right : preTreatSigma ℱ X pi t ≤ _)
    (sup_le hmXY_t hG_t)).symm.trans ((condExp_congr_ae hmid).trans
      (condExp_mul_of_stronglyMeasurable_left stronglyMeasurable_condExp
        ((((memLp_top_ind hAt b P).condExp le_top : MemLp _ ∞ P).fun_mul hZ_2 :
          MemLp _ 2 P).integrable one_le_two) (hZ_2.integrable one_le_two)))

private lemma condExp_drScore_sub_oracleCate_sq_ae_eq (ht : t ∈ Tset) (hX : ∀ s, Measurable (X s))
    (hAt : Measurable (A t)) (hpit : Measurable (pi t)) (hYpot1 : ∀ a, Measurable (Ypot 1 a))
    (hYpott : ∀ a, Measurable (Ypot t a)) (hG : ∀ s, preTreatSigma ℱ X pi s ≤ mΩ)
    (hSUTVA : IsSUTVA A Y Ypot P Tset) (hIID : IsIIDArrivals ℱ X Ypot P Tset)
    (hLog : IsLoggingIntegrity ℱ X A pi P Tset)
    (hExog : IsExogenousPropensity ℱ X Ypot pi P hX Tset)
    (hSeq : IsSeqRandomized ℱ X A Ypot pi P hG Tset) (hMom : HasOutcomeMoments Ypot P)
    (hOverlap : HasOverlap pi P Tset ε) (hPred : IsPredictableNuis ℱ m0 m1 Tset)
    (hm0_mem2 : MemLp (fun ω ↦ m0 t ω (X t ω)) 2 P)
    (hm1_mem2 : MemLp (fun ω ↦ m1 t ω (X t ω)) 2 P) : MemLp (fun ω ↦ drScore (A t) (X t) (Y t)
      (m0 t) (m1 t) (pi t) ω - oracleCate X Ypot P (X t ω)) 2 P ∧ P[fun ω ↦ (drScore (A t) (X t)
        (Y t) (m0 t) (m1 t) (pi t) ω - oracleCate X Ypot P (X t ω)) ^ 2 | preTreatSigma ℱ X pi t]
      =ᵐ[P] fun ω ↦ condOutcomeVar X Ypot P true (X t ω) / pi t ω +
        condOutcomeVar X Ypot P false (X t ω) / (1 - pi t ω) + pi t ω * (1 - pi t ω) *
          (nuisBiasAt X Ypot P (m1 t) true t ω / pi t ω +
            nuisBiasAt X Ypot P (m0 t) false t ω / (1 - pi t ω)) ^ 2 := by
  obtain ⟨h_ident, _⟩ := (isIIDArrivals_iff ..).mp hIID t ht
  obtain ⟨_, hpi_open, hprop⟩ := (isLoggingIntegrity_iff ..).mp hLog t ht
  obtain ⟨hm0_sm, hm1_sm⟩ := (isPredictableNuis_iff ..).mp hPred t ht
  obtain ⟨hε, hoverlap⟩ := (hasOverlap_iff ..).mp hOverlap
  have hG_t := preTreatSigma_le ℱ (hX t) hpit
  have hpi_sm : StronglyMeasurable[preTreatSigma ℱ X pi t] (pi t) := ((comap_measurable
    (pi t)).mono (comap_pi_le_preTreatSigma ℱ X pi t) le_rfl).stronglyMeasurable
  have h1pi_sm : StronglyMeasurable[preTreatSigma ℱ X pi t] (fun ω ↦ 1 - pi t ω) :=
    stronglyMeasurable_const.sub hpi_sm
  have mkInv {f : Ω → ℝ} (hf : StronglyMeasurable[preTreatSigma ℱ X pi t] f)
      (hbd : ∀ᵐ ω ∂P, ε ≤ f ω) : MemLp (fun ω ↦ (f ω)⁻¹) ∞ P :=
    memLp_top_of_bound (measurable_inv.comp_aemeasurable
      (hf.mono hG_t).aemeasurable).aestronglyMeasurable ε⁻¹ (hbd.mono fun _ h ↦ by
        rw [Real.norm_of_nonneg (inv_nonneg.mpr (hε.trans_le h).le)]; exact inv_anti₀ hε h)
  have hpi_top : MemLp (pi t) ∞ P := memLp_top_of_bound (hpi_sm.mono hG_t).aestronglyMeasurable 1
    (hpi_open.mono fun _ h ↦ by rw [Real.norm_of_nonneg h.1.le]; exact h.2.le)
  have hpi_inv_top := mkInv hpi_sm ((hoverlap t ht).mono fun _ h ↦ h.1)
  have h1pi_inv_top := mkInv h1pi_sm ((hoverlap t ht).mono fun _ h ↦ by linarith [h.2])
  have hprop0 : P[{ω' | A t ω' = false}.indicator (fun _ ↦ (1 : ℝ)) |
      preTreatSigma ℱ X pi t] =ᵐ[P] fun ω ↦ 1 - pi t ω :=
    (condExp_indicator_false_ae_eq_one_sub_propensityScore hG_t hAt).trans (.sub .rfl hprop)
  have hm_sm a : StronglyMeasurable[preTreatSigma ℱ X pi t]
      (fun ω ↦ oracleReg X Ypot P a (X t ω)) := ((stronglyMeasurable_oracleReg X Ypot P
    a).comp_measurable (comap_measurable (X t))).mono (comap_X_le_preTreatSigma ℱ X pi t)
  let W : Ω → ℝ := fun ω ↦ nuisBiasAt X Ypot P (m1 t) true t ω / pi t ω +
    nuisBiasAt X Ypot P (m0 t) false t ω / (1 - pi t ω)
  have hW_sm : StronglyMeasurable[preTreatSigma ℱ X pi t] W :=
    (((stronglyMeasurable_nuis_comp_preTreatSigma ℱ X pi t hm1_sm).sub
      (hm_sm true)).measurable.div hpi_sm.measurable).stronglyMeasurable.add
    (((stronglyMeasurable_nuis_comp_preTreatSigma ℱ X pi t hm0_sm).sub
      (hm_sm false)).measurable.div h1pi_sm.measurable).stronglyMeasurable
  have hW_2 : MemLp W 2 P :=
    (((hm1_mem2.sub (memLp_oracleReg_two true h_ident hMom)).fun_mul hpi_inv_top :
      MemLp _ 2 P).ae_eq (.of_forall fun _ ↦ by simp [div_eq_mul_inv])).add
    (((hm0_mem2.sub (memLp_oracleReg_two false h_ident hMom)).fun_mul h1pi_inv_top :
      MemLp _ 2 P).ae_eq (.of_forall fun _ ↦ by simp [div_eq_mul_inv]))
  let ind (b : Bool) : Ω → ℝ := {ω' | A t ω' = b}.indicator (fun _ ↦ (1 : ℝ))
  let w (b : Bool) : Ω → ℝ := fun ω ↦ if b = true then pi t ω else 1 - pi t ω
  let E (b : Bool) : Ω → ℝ := fun ω ↦ ind b ω * (w b ω)⁻¹ * oracleResidual X Ypot P b t ω
  let B : Ω → ℝ := fun ω ↦ (ind true ω - pi t ω) * W ω
  have hres_4 a : MemLp (oracleResidual X Ypot P a t) 4 P :=
    (((identArm a h_ident).comp measurable_snd).symm.memLp_snd ((hasOutcomeMoments_iff ..).mp hMom
      a)).sub (memLp_oracleReg_comp (by norm_num) a h_ident ((hasOutcomeMoments_iff ..).mp hMom a))
  have hres_2 a := (hres_4 a).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)
  have hw_inv b : MemLp (fun ω ↦ (w b ω)⁻¹) ∞ P := by cases b <;> assumption
  have hE_2 b : MemLp (E b) 2 P :=
    ((memLp_top_ind hAt b P).fun_mul (hw_inv b) : MemLp _ ∞ P).fun_mul (hres_2 b)
  have hB_2 : MemLp B 2 P := ((memLp_top_ind hAt true P).sub hpi_top : MemLp _ ∞ P).fun_mul hW_2
  have hdiff_ae : (fun ω ↦ drScore (A t) (X t) (Y t) (m0 t) (m1 t) (pi t) ω -
      oracleCate X Ypot P (X t ω)) =ᵐ[P] fun ω ↦ E true ω - E false ω - B ω := by
    filter_upwards [(isSUTVA_iff ..).mp hSUTVA t ht, hpi_open] with ω hYω hpiω
    rw [drScore_sub_oracleCate_eq hYω hpiω.1.ne' hpiω.2.ne, one_sub_trtIndReal, trtIndReal_apply]
    simp only [E, B, W, ind, w, ↓reduceIte, Bool.false_eq_true, div_eq_mul_inv]; ring
  refine ⟨(((hE_2 true).sub (hE_2 false)).sub hB_2).ae_eq hdiff_ae.symm, ?_⟩
  have hsm_res b : StronglyMeasurable[MeasurableSpace.comap (X t) inferInstance ⊔
      MeasurableSpace.comap (fun ω ↦ (Ypot t false ω, Ypot t true ω)) inferInstance]
      (oracleResidual X Ypot P b t) := ((measurable_Ypot_arm b).stronglyMeasurable.mono
    le_sup_right).sub (((stronglyMeasurable_oracleReg X Ypot P b).comp_measurable
      (comap_measurable (X t))).mono le_sup_left)
  have hE_sq (b : Bool) : P[fun ω ↦ E b ω ^ 2 | preTreatSigma ℱ X pi t] =ᵐ[P]
      fun ω ↦ condOutcomeVar X Ypot P b (X t ω) / w b ω := by
    have hw_sm : StronglyMeasurable[preTreatSigma ℱ X pi t] (w b) := by cases b <;> assumption
    have hw_eq : P[ind b | preTreatSigma ℱ X pi t] =ᵐ[P] w b := by
      cases b <;> [exact hprop0; simpa only [ind, w, ↓reduceIte, propensityScore_def] using hprop]
    have hres_sq_2 := memLp_sq_four (hres_4 b)
    have hfull_int : Integrable (fun ω ↦ (w b ω)⁻¹ ^ 2 *
        (ind b ω * oracleResidual X Ypot P b t ω ^ 2)) P :=
      ((((hw_inv b).fun_mul (hw_inv b) : MemLp _ ∞ P).ae_eq (.of_forall fun _ ↦ by
        simp [sq])).fun_mul ((memLp_top_ind hAt b P).fun_mul hres_sq_2 : MemLp _ 2 P) :
        MemLp _ 2 P).integrable one_le_two
    have hfact := (condExp_indb_mul_ae_eq ℱ ht b hX hAt hpit hYpott hG hSeq
      ((hsm_res b).measurable.pow_const 2).stronglyMeasurable hres_sq_2).trans (hw_eq.mul
      (condExp_oracleResidual_sq_preTreatSigma_ae_eq ℱ ht b hX hpit hYpott hIID hExog hMom))
    rw [show (fun ω ↦ E b ω ^ 2) = fun ω ↦ (w b ω)⁻¹ ^ 2 * (ind b ω * oracleResidual X Ypot P b t
        ω ^ 2) by
      ext ω; have h : ind b ω ^ 2 = ind b ω := by by_cases hA : A t ω = b <;> simp [ind, hA]
      dsimp only [E]; rw [mul_pow, mul_pow, h]; ring]
    refine (condExp_mul_of_stronglyMeasurable_left ((measurable_inv.comp
      hw_sm.measurable).pow_const 2).stronglyMeasurable hfull_int
      (((memLp_top_ind hAt b P).mul hres_sq_2).integrable one_le_two)).trans ?_
    filter_upwards [hfact, hoverlap t ht] with ω hω hlap
    have hw_pos : 0 < w b ω := by cases b <;> simp only [w, Bool.false_eq_true, ↓reduceIte] <;>
      [linarith [hlap.2]; exact hε.trans_le hlap.1]
    simp only [Pi.mul_apply, Function.comp_apply] at hω ⊢
    rw [show P[fun ω ↦ ind b ω * oracleResidual X Ypot P b t ω ^ 2 | preTreatSigma ℱ X pi t] ω =
      w b ω * condOutcomeVar X Ypot P b (X t ω) from hω, div_eq_inv_mul]; field_simp [hw_pos.ne']
  have hpre_eps (b : Bool) {g : Ω → ℝ} (hg_sm : StronglyMeasurable[preTreatSigma ℱ X pi t] g)
      (hg_mem2 : MemLp g 2 P) : Integrable (fun ω ↦ g ω * (ind b ω * oracleResidual X Ypot P b t
      ω)) P ∧ P[fun ω ↦ g ω * (ind b ω * oracleResidual X Ypot P b t ω) | preTreatSigma ℱ X pi t]
      =ᵐ[P] 0 := by
    have hind_res_2 : MemLp (fun ω ↦ ind b ω * oracleResidual X Ypot P b t ω) 2 P :=
      (memLp_top_ind hAt b P).fun_mul (hres_2 b)
    have hfull_int : Integrable (fun ω ↦ g ω * (ind b ω * oracleResidual X Ypot P b t ω)) P :=
      memLp_one_iff_integrable.mp (hg_mem2.mul hind_res_2)
    refine ⟨hfull_int, (condExp_mul_of_stronglyMeasurable_left hg_sm hfull_int
      (hind_res_2.integrable one_le_two)).trans ?_⟩
    have hY1_int := ((hasOutcomeMoments_iff ..).mp hMom b).integrable (by norm_num)
    have hYt_int : Integrable (Ypot t b) P :=
      ((identArm b h_ident).comp measurable_snd).symm.integrable_snd hY1_int
    have hm_int := integrable_oracleReg_comp b h_ident
    have hres_G : P[oracleResidual X Ypot P b t | preTreatSigma ℱ X pi t] =ᵐ[P] 0 := by
      refine (condExp_sub hYt_int hm_int _).trans ?_
      filter_upwards [condExp_drop hG_t ((hYpott false).prodMk (hYpott true)).comap_le
          (comap_X_le_preTreatSigma ℱ X pi t) ((isExogenousPropensity_iff ..).mp hExog t ht)
          (measurable_Ypot_arm b) hYt_int, oracleReg_comp_ae_eq_condExp b h_ident hY1_int (hX 1)
          (hX t) (hYpot1 b) (hYpott b)] with ω hy hreg
      simp only [Pi.sub_apply, Pi.zero_apply] at hy hreg ⊢
      rw [hy, hreg, congrFun (condExp_of_stronglyMeasurable hG_t (hm_sm b) hm_int) ω, sub_self]
    filter_upwards [(condExp_indb_mul_ae_eq ℱ ht b hX hAt hpit hYpott hG hSeq (hsm_res b)
      (hres_2 b)).trans (.mul .rfl hres_G)] with ω hω
    simp only [Pi.mul_apply, Pi.zero_apply, mul_zero] at hω ⊢; rw [hω, mul_zero]
  have hBE1 : Integrable (fun ω ↦ 2 * B ω * E true ω) P ∧ P[fun ω ↦ 2 * B ω * E true ω |
      preTreatSigma ℱ X pi t] =ᵐ[P] 0 := by
    rw [show (fun ω ↦ 2 * B ω * E true ω) = fun ω ↦ (2 * (1 - pi t ω) * W ω * (pi t ω)⁻¹) *
        (ind true ω * oracleResidual X Ypot P true t ω) by
      ext ω; cases hAω : A t ω <;> simp [B, E, ind, w, hAω]; ring]
    exact hpre_eps true (((h1pi_sm.const_mul 2).mul hW_sm).mul (measurable_inv.comp
      hpi_sm.measurable).stronglyMeasurable) (((((memLp_const 1).sub hpi_top).const_mul 2).fun_mul
        hW_2 : MemLp _ 2 P).fun_mul hpi_inv_top)
  have hBE0 : Integrable (fun ω ↦ 2 * B ω * E false ω) P ∧ P[fun ω ↦ 2 * B ω * E false ω |
      preTreatSigma ℱ X pi t] =ᵐ[P] 0 := by
    rw [show (fun ω ↦ 2 * B ω * E false ω) = fun ω ↦ (-2 * pi t ω * W ω * (1 - pi t ω)⁻¹) *
        (ind false ω * oracleResidual X Ypot P false t ω) by
      ext ω; cases hAω : A t ω <;> simp [B, E, ind, w, hAω]; ring]
    exact hpre_eps false (((hpi_sm.const_mul (-2)).mul hW_sm).mul (measurable_inv.comp
      h1pi_sm.measurable).stronglyMeasurable) (((hpi_top.const_mul (-2)).fun_mul hW_2 :
        MemLp _ 2 P).fun_mul h1pi_inv_top)
  have hB_sq_ce : P[fun ω ↦ B ω ^ 2 | preTreatSigma ℱ X pi t] =ᵐ[P]
      fun ω ↦ pi t ω * (1 - pi t ω) * W ω ^ 2 := by
    have hpiW : Integrable (fun ω ↦ pi t ω ^ 2 * W ω ^ 2) P :=
      ((hpi_top.fun_mul hW_2 : MemLp _ 2 P).integrable_sq).congr (.of_forall fun _ ↦ by ring)
    have hq_int : Integrable (fun ω ↦ ((1 - 2 * pi t ω) * W ω ^ 2) * ind true ω) P :=
      (memLp_one_iff_integrable.mp ((((memLp_const 1).sub (hpi_top.const_mul 2) :
        MemLp _ ∞ P).fun_mul (memLp_top_ind hAt true P) : MemLp _ ∞ P).fun_mul
        (hW_2.fun_mul hW_2 : MemLp _ 1 P) : MemLp _ 1 P)).congr (.of_forall fun _ ↦ by
          simp only [Pi.sub_apply]; ring)
    rw [show (fun ω ↦ B ω ^ 2) = (fun ω ↦ pi t ω ^ 2 * W ω ^ 2) +
        (fun ω ↦ ((1 - 2 * pi t ω) * W ω ^ 2) * ind true ω) by
      ext ω; simp only [Pi.add_apply, B]; cases hAω : A t ω <;> simp [ind, hAω] <;> ring]
    have hpiW_ce : P[fun ω ↦ pi t ω ^ 2 * W ω ^ 2 | preTreatSigma ℱ X pi t] =
        fun ω ↦ pi t ω ^ 2 * W ω ^ 2 :=
      condExp_of_stronglyMeasurable hG_t ((hpi_sm.pow 2).mul (hW_sm.pow 2)) hpiW
    have hq : P[fun ω ↦ ((1 - 2 * pi t ω) * W ω ^ 2) * ind true ω | preTreatSigma ℱ X pi t] =ᵐ[P]
        fun ω ↦ (1 - 2 * pi t ω) * W ω ^ 2 * P[ind true | preTreatSigma ℱ X pi t] ω :=
      condExp_mul_of_stronglyMeasurable_left ((stronglyMeasurable_const.sub
        (hpi_sm.const_mul 2)).mul (hW_sm.pow 2)) hq_int
        ((integrable_const 1).indicator (hAt (measurableSet_singleton true)))
    filter_upwards [condExp_add hpiW hq_int _, hq, hprop] with ω hadd hqω hω
    simp only [Pi.add_apply] at hadd ⊢; rw [hadd, congrFun hpiW_ce ω, hqω]
    rw [propensityScore_def] at hω; rw [show ind true = {ω' | A t ω' = true}.indicator
      (fun _ ↦ (1 : ℝ)) from rfl, hω]; ring
  have hsq_ae : (fun ω ↦ (drScore (A t) (X t) (Y t) (m0 t) (m1 t) (pi t) ω -
      oracleCate X Ypot P (X t ω)) ^ 2) =ᵐ[P] ((fun ω ↦ E true ω ^ 2) + (fun ω ↦ E false ω ^ 2) +
      (fun ω ↦ B ω ^ 2)) + ((fun ω ↦ 2 * B ω * E false ω) - (fun ω ↦ 2 * B ω * E true ω)) := by
    filter_upwards [hdiff_ae] with ω hω
    have hE1E0 : E true ω * E false ω = 0 := by cases hAω : A t ω <;> simp [E, ind, hAω]
    simp only [Pi.add_apply, Pi.sub_apply]; rw [hω]; linear_combination -2 * hE1E0
  have hE1_sq := hE_sq true; have hE0_sq := hE_sq false
  simp only [↓reduceIte, Bool.false_eq_true, w] at hE1_sq hE0_sq
  filter_upwards [condExp_congr_ae hsq_ae, condExp_add (((hE_2 true).integrable_sq.add
      (hE_2 false).integrable_sq).add hB_2.integrable_sq) (hBE0.1.sub hBE1.1) _, condExp_add
      ((hE_2 true).integrable_sq.add (hE_2 false).integrable_sq) hB_2.integrable_sq _,
    condExp_add (hE_2 true).integrable_sq (hE_2 false).integrable_sq _,
    condExp_sub hBE0.1 hBE1.1 _, hE1_sq, hE0_sq, hB_sq_ce, hBE0.2, hBE1.2] with
    ω hsq ha1 ha2 ha3 hsb h1 h0 hb hc0 hc1
  simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at hsq ha1 ha2 ha3 hsb h1 h0 hb hc0 hc1 ⊢
  rw [hsq, ha1, ha2, ha3, hsb, h1, h0, hb, hc0, hc1]; ring

/-- **Conditional second-moment decomposition** (`prop:var_decomp`,
`\eqref{eq:general_second_moment}`). -/
theorem condExp_drScore_sub_targetATE_sq_ae_eq (ht : t ∈ Tset) (hX : ∀ s, Measurable (X s))
    (hAt : Measurable (A t)) (hpit : Measurable (pi t)) (hYpot1 : ∀ a, Measurable (Ypot 1 a))
    (hYpott : ∀ a, Measurable (Ypot t a)) (hG : ∀ s, preTreatSigma ℱ X pi s ≤ mΩ)
    (hSUTVA : IsSUTVA A Y Ypot P Tset) (hIID : IsIIDArrivals ℱ X Ypot P Tset)
    (hLog : IsLoggingIntegrity ℱ X A pi P Tset)
    (hExog : IsExogenousPropensity ℱ X Ypot pi P hX Tset)
    (hSeq : IsSeqRandomized ℱ X A Ypot pi P hG Tset) (hMom : HasOutcomeMoments Ypot P)
    (hOverlap : HasOverlap pi P Tset ε) (hPred : IsPredictableNuis ℱ m0 m1 Tset)
    (hm0_mem2 : MemLp (fun ω ↦ m0 t ω (X t ω)) 2 P)
    (hm1_mem2 : MemLp (fun ω ↦ m1 t ω (X t ω)) 2 P) : P[fun ω ↦ (drScore (A t) (X t) (Y t) (m0 t)
      (m1 t) (pi t) ω - targetATE Ypot P) ^ 2 | preTreatSigma ℱ X pi t] =ᵐ[P] fun ω ↦
        (oracleCate X Ypot P (X t ω) - targetATE Ypot P) ^ 2 +
        condOutcomeVar X Ypot P true (X t ω) / pi t ω +
        condOutcomeVar X Ypot P false (X t ω) / (1 - pi t ω) + pi t ω * (1 - pi t ω) *
          (nuisBiasAt X Ypot P (m1 t) true t ω / pi t ω +
            nuisBiasAt X Ypot P (m0 t) false t ω / (1 - pi t ω)) ^ 2 := by
  obtain ⟨h_ident, _⟩ := (isIIDArrivals_iff ..).mp hIID t ht
  have hG_t := preTreatSigma_le ℱ (hX t) hpit
  obtain ⟨hdiff_2, hdiff_ce⟩ := condExp_drScore_sub_oracleCate_sq_ae_eq ℱ ht hX hAt hpit hYpot1
    hYpott hG hSUTVA hIID hLog hExog hSeq hMom hOverlap hPred hm0_mem2 hm1_mem2
  have hτ_2 := (memLp_oracleCate_comp h_ident hMom).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)
  have hφ_2 : MemLp (drScore (A t) (X t) (Y t) (m0 t) (m1 t) (pi t)) 2 P :=
    (hdiff_2.add hτ_2).ae_eq (.of_forall fun _ ↦ by simp)
  have hce := condExp_drScore_preTreatSigma_ae_eq ℱ ht hX hAt hpit hYpot1 hYpott hG hSUTVA hIID
    hLog hExog hSeq hMom hPred (hm0_mem2.integrable one_le_two) (hm1_mem2.integrable one_le_two)
  filter_upwards [condExp_sub_sq_expand hG_t hφ_2 (memLp_const _) stronglyMeasurable_const,
    condExp_sub_sq_expand hG_t hφ_2 hτ_2 (((stronglyMeasurable_oracleCate X Ypot P).comp_measurable
      (comap_measurable (X t))).mono (comap_X_le_preTreatSigma ℱ X pi t)),
    hdiff_ce, hce] with ω hθ hτ hd hφ
  rw [hτ, hφ] at hd; rw [hθ, hφ]; linarith

/-- **Conditional variance decomposition** (`prop:var_decomp`). -/
theorem condVar_drScore_ae_eq (ht : t ∈ Tset) (hX : ∀ s, Measurable (X s))
    (hAt : Measurable (A t)) (hpit : Measurable (pi t)) (hYpot1 : ∀ a, Measurable (Ypot 1 a))
    (hYpott : ∀ a, Measurable (Ypot t a)) (hG : ∀ s, preTreatSigma ℱ X pi s ≤ mΩ)
    (hSUTVA : IsSUTVA A Y Ypot P Tset) (hIID : IsIIDArrivals ℱ X Ypot P Tset)
    (hLog : IsLoggingIntegrity ℱ X A pi P Tset)
    (hExog : IsExogenousPropensity ℱ X Ypot pi P hX Tset)
    (hSeq : IsSeqRandomized ℱ X A Ypot pi P hG Tset) (hMom : HasOutcomeMoments Ypot P)
    (hOverlap : HasOverlap pi P Tset ε) (hPred : IsPredictableNuis ℱ m0 m1 Tset)
    (hm0_mem2 : MemLp (fun ω ↦ m0 t ω (X t ω)) 2 P)
    (hm1_mem2 : MemLp (fun ω ↦ m1 t ω (X t ω)) 2 P) : Var[drScore (A t) (X t) (Y t) (m0 t) (m1 t)
      (pi t); P | preTreatSigma ℱ X pi t] =ᵐ[P] fun ω ↦ condOutcomeVar X Ypot P true (X t ω) /
        pi t ω + condOutcomeVar X Ypot P false (X t ω) / (1 - pi t ω) + pi t ω * (1 - pi t ω) *
          (nuisBiasAt X Ypot P (m1 t) true t ω / pi t ω +
            nuisBiasAt X Ypot P (m0 t) false t ω / (1 - pi t ω)) ^ 2 := by
  have hce := condExp_drScore_preTreatSigma_ae_eq ℱ ht hX hAt hpit hYpot1 hYpott hG hSUTVA hIID
    hLog hExog hSeq hMom hPred (hm0_mem2.integrable one_le_two) (hm1_mem2.integrable one_le_two)
  rw [condVar]; refine (condExp_congr_ae ?_).trans (condExp_drScore_sub_oracleCate_sq_ae_eq ℱ ht
    hX hAt hpit hYpot1 hYpott hG hSUTVA hIID hLog hExog hSeq hMom hOverlap hPred hm0_mem2
    hm1_mem2).2
  filter_upwards [hce] with ω hω; simp only [Pi.pow_apply, Pi.sub_apply, hω]

omit [StandardBorelSpace Ω] [IsFiniteMeasure P] in
private lemma isPredictableNuis_oracle : IsPredictableNuis ℱ (fun _ _ ↦ oracleReg X Ypot P false)
    (fun _ _ ↦ oracleReg X Ypot P true) Tset := by
  rw [isPredictableNuis_iff]; intro _ _
  exact ⟨(stronglyMeasurable_oracleReg X Ypot P false).comp_measurable measurable_snd,
    (stronglyMeasurable_oracleReg X Ypot P true).comp_measurable measurable_snd⟩

omit [StandardBorelSpace Ω] [IsFiniteMeasure P] in
private lemma bias_aug_nonneg {m0t m1t : Ω → 𝒳 → ℝ} {ω : Ω} (hpiω : 0 < pi t ω ∧ pi t ω < 1) :
    0 ≤ pi t ω * (1 - pi t ω) * (nuisBiasAt X Ypot P m1t true t ω / pi t ω +
      nuisBiasAt X Ypot P m0t false t ω / (1 - pi t ω)) ^ 2 :=
  mul_nonneg (mul_nonneg hpiω.1.le (sub_nonneg.mpr hpiω.2.le)) (sq_nonneg _)

/-- **Oracle conditional second moment** (`rem:oracle_from_decomp`). -/
theorem condExp_oracle_drScore_sub_targetATE_sq_ae_eq (ht : t ∈ Tset) (hX : ∀ s, Measurable (X s))
    (hAt : Measurable (A t)) (hpit : Measurable (pi t)) (hYpot1 : ∀ a, Measurable (Ypot 1 a))
    (hYpott : ∀ a, Measurable (Ypot t a)) (hG : ∀ s, preTreatSigma ℱ X pi s ≤ mΩ)
    (hSUTVA : IsSUTVA A Y Ypot P Tset) (hIID : IsIIDArrivals ℱ X Ypot P Tset)
    (hLog : IsLoggingIntegrity ℱ X A pi P Tset)
    (hExog : IsExogenousPropensity ℱ X Ypot pi P hX Tset)
    (hSeq : IsSeqRandomized ℱ X A Ypot pi P hG Tset) (hMom : HasOutcomeMoments Ypot P)
    (hOverlap : HasOverlap pi P Tset ε) : P[fun ω ↦ (drScore (A t) (X t) (Y t)
      (fun _ ↦ oracleReg X Ypot P false) (fun _ ↦ oracleReg X Ypot P true) (pi t) ω -
      targetATE Ypot P) ^ 2 | preTreatSigma ℱ X pi t] =ᵐ[P] fun ω ↦ (oracleCate X Ypot P (X t ω) -
        targetATE Ypot P) ^ 2 + condOutcomeVar X Ypot P true (X t ω) / pi t ω +
      condOutcomeVar X Ypot P false (X t ω) / (1 - pi t ω) := by
  obtain ⟨h_ident, _⟩ := (isIIDArrivals_iff ..).mp hIID t ht
  refine (condExp_drScore_sub_targetATE_sq_ae_eq ℱ ht hX hAt hpit hYpot1 hYpott hG hSUTVA hIID
    hLog hExog hSeq hMom hOverlap (isPredictableNuis_oracle ℱ)
    (memLp_oracleReg_two false h_ident hMom) (memLp_oracleReg_two true h_ident hMom)).trans ?_
  filter_upwards with ω; simp [nuisBiasAt_apply]

/-- **Oracle conditional second-moment optimality** (`rem:oracle_from_decomp`). -/
theorem condExp_oracle_drScore_sq_le_ae (ht : t ∈ Tset) (hX : ∀ s, Measurable (X s))
    (hAt : Measurable (A t)) (hpit : Measurable (pi t)) (hYpot1 : ∀ a, Measurable (Ypot 1 a))
    (hYpott : ∀ a, Measurable (Ypot t a)) (hG : ∀ s, preTreatSigma ℱ X pi s ≤ mΩ)
    (hSUTVA : IsSUTVA A Y Ypot P Tset) (hIID : IsIIDArrivals ℱ X Ypot P Tset)
    (hLog : IsLoggingIntegrity ℱ X A pi P Tset)
    (hExog : IsExogenousPropensity ℱ X Ypot pi P hX Tset)
    (hSeq : IsSeqRandomized ℱ X A Ypot pi P hG Tset) (hMom : HasOutcomeMoments Ypot P)
    (hOverlap : HasOverlap pi P Tset ε) (hPred : IsPredictableNuis ℱ m0 m1 Tset)
    (hm0_mem2 : MemLp (fun ω ↦ m0 t ω (X t ω)) 2 P)
    (hm1_mem2 : MemLp (fun ω ↦ m1 t ω (X t ω)) 2 P) : P[fun ω ↦ (drScore (A t) (X t) (Y t)
      (fun _ ↦ oracleReg X Ypot P false) (fun _ ↦ oracleReg X Ypot P true) (pi t) ω -
      targetATE Ypot P) ^ 2 | preTreatSigma ℱ X pi t] ≤ᵐ[P] P[fun ω ↦ (drScore (A t) (X t) (Y t)
        (m0 t) (m1 t) (pi t) ω - targetATE Ypot P) ^ 2 | preTreatSigma ℱ X pi t] := by
  obtain ⟨_, hpi_open, _⟩ := (isLoggingIntegrity_iff ..).mp hLog t ht
  filter_upwards [condExp_oracle_drScore_sub_targetATE_sq_ae_eq ℱ ht hX hAt hpit hYpot1 hYpott hG
      hSUTVA hIID hLog hExog hSeq hMom hOverlap, condExp_drScore_sub_targetATE_sq_ae_eq ℱ ht hX
      hAt hpit hYpot1 hYpott hG hSUTVA hIID hLog hExog hSeq hMom hOverlap hPred hm0_mem2 hm1_mem2,
    hpi_open] with ω h1 h2 hpiω
  rw [h1, h2]; linarith [bias_aug_nonneg (X := X) (Ypot := Ypot) (P := P) (m0t := m0 t)
    (m1t := m1 t) hpiω]

/-- **Oracle conditional variance optimality** (`rem:oracle_from_decomp`). -/
theorem condVar_oracle_drScore_le_ae (ht : t ∈ Tset) (hX : ∀ s, Measurable (X s))
    (hAt : Measurable (A t)) (hpit : Measurable (pi t)) (hYpot1 : ∀ a, Measurable (Ypot 1 a))
    (hYpott : ∀ a, Measurable (Ypot t a)) (hG : ∀ s, preTreatSigma ℱ X pi s ≤ mΩ)
    (hSUTVA : IsSUTVA A Y Ypot P Tset) (hIID : IsIIDArrivals ℱ X Ypot P Tset)
    (hLog : IsLoggingIntegrity ℱ X A pi P Tset)
    (hExog : IsExogenousPropensity ℱ X Ypot pi P hX Tset)
    (hSeq : IsSeqRandomized ℱ X A Ypot pi P hG Tset) (hMom : HasOutcomeMoments Ypot P)
    (hOverlap : HasOverlap pi P Tset ε) (hPred : IsPredictableNuis ℱ m0 m1 Tset)
    (hm0_mem2 : MemLp (fun ω ↦ m0 t ω (X t ω)) 2 P)
    (hm1_mem2 : MemLp (fun ω ↦ m1 t ω (X t ω)) 2 P) : Var[drScore (A t) (X t) (Y t)
      (fun _ ↦ oracleReg X Ypot P false) (fun _ ↦ oracleReg X Ypot P true) (pi t); P |
      preTreatSigma ℱ X pi t] ≤ᵐ[P] Var[drScore (A t) (X t) (Y t) (m0 t) (m1 t) (pi t); P |
      preTreatSigma ℱ X pi t] := by
  obtain ⟨h_ident, _⟩ := (isIIDArrivals_iff ..).mp hIID t ht
  obtain ⟨_, hpi_open, _⟩ := (isLoggingIntegrity_iff ..).mp hLog t ht
  filter_upwards [condVar_drScore_ae_eq ℱ ht hX hAt hpit hYpot1 hYpott hG hSUTVA hIID hLog hExog
      hSeq hMom hOverlap (isPredictableNuis_oracle ℱ) (memLp_oracleReg_two false h_ident hMom)
      (memLp_oracleReg_two true h_ident hMom), condVar_drScore_ae_eq ℱ ht hX hAt hpit hYpot1
      hYpott hG hSUTVA hIID hLog hExog hSeq hMom hOverlap hPred hm0_mem2 hm1_mem2, hpi_open] with
    ω h1 h2 hpiω
  simp only [nuisBiasAt_apply, sub_self, zero_div, add_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero] at h1
  rw [h1, h2]; linarith [bias_aug_nonneg (X := X) (Ypot := Ypot) (P := P) (m0t := m0 t)
    (m1t := m1 t) hpiω]

end VarianceMain

/-! ### Sufficient Condition for Variance Growth (`lem:var_growth_suff`, `cor:var_growth_suff`) -/

section VarianceGrowth

variable {Ω 𝒳 : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace 𝒳] [StandardBorelSpace Ω]
  (ℱ : Filtration ℕ mΩ) {X : ℕ → Ω → 𝒳} {A : ℕ → Ω → Bool} {Y pi : ℕ → Ω → ℝ}
  {Ypot : ℕ → Bool → Ω → ℝ} {m0 m1 : ℕ → Ω → 𝒳 → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
  {Tset : Finset ℕ} {ε sigmaSqLow : ℝ}

/-- **Single-step predictable second-moment lower bound** (`lem:var_growth_suff`). -/
theorem condExp_centeredScore_sq_pred_ge_ae {t : ℕ} (ht : t ∈ Tset) (hX : ∀ s, Measurable (X s))
    (hAt : Measurable (A t)) (hpit : Measurable (pi t)) (hYpot1 : ∀ a, Measurable (Ypot 1 a))
    (hYpott : ∀ a, Measurable (Ypot t a)) (hG : ∀ s, preTreatSigma ℱ X pi s ≤ mΩ)
    (hSUTVA : IsSUTVA A Y Ypot P Tset) (hIID : IsIIDArrivals ℱ X Ypot P Tset)
    (hLog : IsLoggingIntegrity ℱ X A pi P Tset)
    (hExog : IsExogenousPropensity ℱ X Ypot pi P hX Tset)
    (hSeq : IsSeqRandomized ℱ X A Ypot pi P hG Tset) (hMom : HasOutcomeMoments Ypot P)
    (hOverlap : HasOverlap pi P Tset ε) (hPred : IsPredictableNuis ℱ m0 m1 Tset)
    (hm0_mem2 : MemLp (fun ω ↦ m0 t ω (X t ω)) 2 P)
    (hm1_mem2 : MemLp (fun ω ↦ m1 t ω (X t ω)) 2 P)
    (hNoise : HasNontrivialNoise X Ypot P sigmaSqLow) : 0 < 1 - ε ∧ ∀ᵐ ω ∂P, sigmaSqLow /
      (1 - ε) ≤ (P[fun ω' ↦ centeredScore (scoredOutcome A X Y m0 m1 pi) (targetATE Ypot P) t ω'
        ^ 2 | ℱ (t - 1)]) ω := by
  obtain ⟨h_ident, h_indep⟩ := (isIIDArrivals_iff ..).mp hIID t ht
  obtain ⟨_, hpi_open, _⟩ := (isLoggingIntegrity_iff ..).mp hLog t ht
  obtain ⟨_, hoverlap⟩ := (hasOverlap_iff ..).mp hOverlap
  obtain ⟨_, hnoise⟩ := (hasNontrivialNoise_iff ..).mp hNoise
  obtain ⟨_, hω₀⟩ := (hoverlap t ht).exists
  have h1mε_pos : 0 < 1 - ε := by linarith [hω₀.1, hω₀.2]
  refine ⟨h1mε_pos, ?_⟩
  have hcov_nn a : ∀ᵐ ω ∂P, 0 ≤ condOutcomeVar X Ypot P a (X t ω) := by
    filter_upwards [condExp_oracleResidual_sq_preTreatSigma_ae_eq ℱ ht a hX hpit hYpott hIID
      hExog hMom, condExp_nonneg (m := preTreatSigma ℱ X pi t)
      (Eventually.of_forall fun ω' ↦ sq_nonneg (oracleResidual X Ypot P a t ω'))] with ω hω hnn
    rw [Pi.zero_apply] at hnn; linarith
  have hG_lb : ∀ᵐ ω ∂P, (condOutcomeVar X Ypot P true (X t ω) + condOutcomeVar X Ypot P false
      (X t ω)) / (1 - ε) ≤ (P[fun ω' ↦ centeredScore (scoredOutcome A X Y m0 m1 pi)
        (targetATE Ypot P) t ω' ^ 2 | preTreatSigma ℱ X pi t]) ω := by
    filter_upwards [condExp_drScore_sub_targetATE_sq_ae_eq ℱ ht hX hAt hpit hYpot1 hYpott hG
      hSUTVA hIID hLog hExog hSeq hMom hOverlap hPred hm0_mem2 hm1_mem2, hoverlap t ht, hpi_open,
      hcov_nn true, hcov_nn false] with ω hs hlap hpiω hnn1 hnn0
    simp only [centeredScore_apply, scoredOutcome_apply, hs]
    have haug := bias_aug_nonneg (X := X) (Ypot := Ypot) (P := P) (m0t := m0 t) (m1t := m1 t) hpiω
    have h1 := div_le_div_of_nonneg_left hnn1 hpiω.1 hlap.2
    have h0 := div_le_div_of_nonneg_left hnn0 (sub_pos.mpr hpiω.2)
      (show 1 - pi t ω ≤ 1 - ε by linarith [hlap.1])
    linarith [sq_nonneg (oracleCate X Ypot P (X t ω) - targetATE Ypot P), add_div
      (condOutcomeVar X Ypot P true (X t ω)) (condOutcomeVar X Ypot P false (X t ω)) (1 - ε)]
  have hX_le : MeasurableSpace.comap (X t) inferInstance ≤
      MeasurableSpace.comap (fun ω ↦ (X t ω, Ypot t false ω, Ypot t true ω)) inferInstance := by
    rw [show X t = Prod.fst ∘ (fun ω ↦ (X t ω, Ypot t false ω, Ypot t true ω)) from rfl,
      ← MeasurableSpace.comap_comp]; exact MeasurableSpace.comap_mono measurable_fst.comap_le
  have heq_int : ∫ ω, (condOutcomeVar X Ypot P true (X t ω) + condOutcomeVar X Ypot P false
      (X t ω)) / (1 - ε) ∂P = (∫ ω, (condOutcomeVar X Ypot P true (X 1 ω) +
        condOutcomeVar X Ypot P false (X 1 ω)) ∂P) / (1 - ε) := by
    rw [integral_div]; congr 1; exact ((h_ident.comp measurable_fst).comp
      ((stronglyMeasurable_condOutcomeVar X Ypot P true).measurable.add
        (stronglyMeasurable_condOutcomeVar X Ypot P false).measurable)).integral_eq
  have hS_int : Integrable (fun ω ↦ (condOutcomeVar X Ypot P true (X t ω) +
      condOutcomeVar X Ypot P false (X t ω)) / (1 - ε)) P :=
    (((memLp_condOutcomeVar_comp true h_ident hMom).integrable one_le_two).add
      ((memLp_condOutcomeVar_comp false h_ident hMom).integrable one_le_two)).div_const _
  have hS_sm : StronglyMeasurable[MeasurableSpace.comap (X t) inferInstance] (fun ω ↦
      (condOutcomeVar X Ypot P true (X t ω) + condOutcomeVar X Ypot P false (X t ω)) / (1 - ε)) :=
    ((((stronglyMeasurable_condOutcomeVar X Ypot P true).add
      (stronglyMeasurable_condOutcomeVar X Ypot P false)).measurable.div_const _).comp
      (comap_measurable (X t))).stronglyMeasurable
  filter_upwards [condExp_mono (m := ℱ (t - 1)) hS_int integrable_condExp hG_lb,
    condExp_condExp_of_le (filtration_pred_le_preTreatSigma ℱ X pi t)
      (preTreatSigma_le ℱ (hX t) hpit) (μ := P)
      (f := fun ω' ↦ centeredScore (scoredOutcome A X Y m0 m1 pi) (targetATE Ypot P) t ω' ^ 2),
    condExp_indep_eq (hX t).comap_le (ℱ.le (t - 1)) hS_sm
      (indep_of_indep_of_le_left h_indep hX_le)] with ω hm htower hind
  rw [htower, hind, heq_int] at hm; exact (div_le_div_of_nonneg_right hnoise h1mε_pos.le).trans hm

/-- **Fixed-horizon predictable quadratic variation lower bound** (`lem:var_growth_suff`). -/
theorem predQuadVar_ge_of_hasNontrivialNoise (hT : Tset.Nonempty) (hX : ∀ s, Measurable (X s))
    (hA : ∀ t ∈ Tset, Measurable (A t)) (hpi : ∀ t ∈ Tset, Measurable (pi t))
    (hYpot1 : ∀ a, Measurable (Ypot 1 a)) (hYpott : ∀ t ∈ Tset, ∀ a, Measurable (Ypot t a))
    (hG : ∀ s, preTreatSigma ℱ X pi s ≤ mΩ) (hSUTVA : IsSUTVA A Y Ypot P Tset)
    (hIID : IsIIDArrivals ℱ X Ypot P Tset) (hLog : IsLoggingIntegrity ℱ X A pi P Tset)
    (hExog : IsExogenousPropensity ℱ X Ypot pi P hX Tset)
    (hSeq : IsSeqRandomized ℱ X A Ypot pi P hG Tset) (hMom : HasOutcomeMoments Ypot P)
    (hOverlap : HasOverlap pi P Tset ε) (hPred : IsPredictableNuis ℱ m0 m1 Tset)
    (hm0_mem2 : ∀ t ∈ Tset, MemLp (fun ω ↦ m0 t ω (X t ω)) 2 P)
    (hm1_mem2 : ∀ t ∈ Tset, MemLp (fun ω ↦ m1 t ω (X t ω)) 2 P)
    (hNoise : HasNontrivialNoise X Ypot P sigmaSqLow) : 0 < 1 - ε ∧ ∀ᵐ ω ∂P,
      (sigmaSqLow / (1 - ε)) * (Tset.card : ℝ) ≤ predQuadVar ℱ P Tset (centeredScore
        (scoredOutcome A X Y m0 m1 pi) (targetATE Ypot P)) ω := by
  obtain ⟨t₀, ht₀⟩ := hT
  have hstep t (ht : t ∈ Tset) := condExp_centeredScore_sq_pred_ge_ae ℱ ht hX (hA t ht)
    (hpi t ht) hYpot1 (hYpott t ht) hG hSUTVA hIID hLog hExog hSeq hMom hOverlap hPred
    (hm0_mem2 t ht) (hm1_mem2 t ht) hNoise
  refine ⟨(hstep t₀ ht₀).1, ?_⟩
  filter_upwards [(ae_ball_iff (Finset.countable_toSet Tset)).mpr fun t ht ↦ (hstep t ht).2]
    with ω hω
  rw [predQuadVar_apply, show (sigmaSqLow / (1 - ε)) * (Tset.card : ℝ) =
      ∑ _t ∈ Tset, sigmaSqLow / (1 - ε) by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]]
  exact Finset.sum_le_sum hω

end VarianceGrowth

section VarianceGrowthArray

/-- **Nontrivial outcome noise implies variance growth** (`cor:var_growth_suff`). -/
theorem hasVarGrowth_of_hasNontrivialNoise {Ωs : ℕ → Type*} {𝒳 : Type*}
    [mΩs : ∀ n, MeasurableSpace (Ωs n)] [∀ n, StandardBorelSpace (Ωs n)] [MeasurableSpace 𝒳]
    {ℱn : (n : ℕ) → Filtration ℕ (mΩs n)} {Xn : (n : ℕ) → ℕ → Ωs n → 𝒳}
    {An : (n : ℕ) → ℕ → Ωs n → Bool} {Yn pin : (n : ℕ) → ℕ → Ωs n → ℝ}
    {Ypotn : (n : ℕ) → ℕ → Bool → Ωs n → ℝ} {m0n m1n : (n : ℕ) → ℕ → Ωs n → 𝒳 → ℝ}
    {Pn : (n : ℕ) → Measure (Ωs n)} [∀ n, IsProbabilityMeasure (Pn n)] {Tn : ℕ → Finset ℕ}
    {ε sigmaSqLow : ℝ} (hCard : Tendsto (fun n ↦ (Tn n).card) atTop atTop)
    (hXn : ∀ n s, Measurable (Xn n s)) (hAn : ∀ n, ∀ t ∈ Tn n, Measurable (An n t))
    (hpin : ∀ n, ∀ t ∈ Tn n, Measurable (pin n t)) (hYpotn1 : ∀ n a, Measurable (Ypotn n 1 a))
    (hYpotnt : ∀ n, ∀ t ∈ Tn n, ∀ a, Measurable (Ypotn n t a))
    (hGn : ∀ n s, preTreatSigma (ℱn n) (Xn n) (pin n) s ≤ mΩs n)
    (hSUTVA : ∀ n, IsSUTVA (An n) (Yn n) (Ypotn n) (Pn n) (Tn n))
    (hIID : ∀ n, IsIIDArrivals (ℱn n) (Xn n) (Ypotn n) (Pn n) (Tn n))
    (hLog : ∀ n, IsLoggingIntegrity (ℱn n) (Xn n) (An n) (pin n) (Pn n) (Tn n))
    (hExog : ∀ n, IsExogenousPropensity (ℱn n) (Xn n) (Ypotn n) (pin n) (Pn n) (hXn n) (Tn n))
    (hSeq : ∀ n, IsSeqRandomized (ℱn n) (Xn n) (An n) (Ypotn n) (pin n) (Pn n) (hGn n) (Tn n))
    (hMom : ∀ n, HasOutcomeMoments (Ypotn n) (Pn n))
    (hOverlap : ∀ n, HasOverlap (pin n) (Pn n) (Tn n) ε)
    (hPred : ∀ n, IsPredictableNuis (ℱn n) (m0n n) (m1n n) (Tn n))
    (hm0_mem2 : ∀ n, ∀ t ∈ Tn n, MemLp (fun ω ↦ m0n n t ω (Xn n t ω)) 2 (Pn n))
    (hm1_mem2 : ∀ n, ∀ t ∈ Tn n, MemLp (fun ω ↦ m1n n t ω (Xn n t ω)) 2 (Pn n))
    (hNoise : ∀ n, HasNontrivialNoise (Xn n) (Ypotn n) (Pn n) sigmaSqLow) :
    HasVarGrowth ℱn Pn Tn (fun n ↦ centeredScore (scoredOutcome (An n) (Xn n) (Yn n) (m0n n)
      (m1n n) (pin n)) (targetATE (Ypotn n) (Pn n))) (sigmaSqLow / (1 - ε)) := by
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hCard (Ici_mem_atTop 1))
  have hpos_eps := (predQuadVar_ge_of_hasNontrivialNoise (ℱn N₀)
    (Finset.card_pos.mp (hN₀ N₀ le_rfl)) (hXn N₀) (hAn N₀) (hpin N₀) (hYpotn1 N₀) (hYpotnt N₀)
    (hGn N₀) (hSUTVA N₀) (hIID N₀) (hLog N₀) (hExog N₀) (hSeq N₀) (hMom N₀) (hOverlap N₀)
    (hPred N₀) (hm0_mem2 N₀) (hm1_mem2 N₀) (hNoise N₀)).1
  rw [hasVarGrowth_iff]
  refine ⟨div_pos ((hasNontrivialNoise_iff ..).mp (hNoise 0)).1 hpos_eps, hCard,
    tendsto_const_nhds.congr' ?_⟩
  filter_upwards [eventually_ge_atTop N₀] with n hn
  have hge := (predQuadVar_ge_of_hasNontrivialNoise (ℱn n) (Finset.card_pos.mp (hN₀ n hn))
    (hXn n) (hAn n) (hpin n) (hYpotn1 n) (hYpotnt n) (hGn n) (hSUTVA n) (hIID n) (hLog n)
    (hExog n) (hSeq n) (hMom n) (hOverlap n) (hPred n) (hm0_mem2 n) (hm1_mem2 n) (hNoise n)).2
  have hmeas_pv : Measurable (predQuadVar (ℱn n) (Pn n) (Tn n)
      (centeredScore (scoredOutcome (An n) (Xn n) (Yn n) (m0n n) (m1n n) (pin n))
        (targetATE (Ypotn n) (Pn n)))) := by
    rw [predQuadVar_def]; exact Finset.measurable_sum (Tn n) fun t _ ↦
      (stronglyMeasurable_condExp.mono ((ℱn n).le (t - 1))).measurable
  change (1 : ℝ) = ((Pn n) {ω | sigmaSqLow / (1 - ε) * (Tn n).card ≤ predQuadVar (ℱn n) (Pn n)
    (Tn n) (centeredScore (scoredOutcome (An n) (Xn n) (Yn n) (m0n n) (m1n n) (pin n))
      (targetATE (Ypotn n) (Pn n))) ω}).toReal
  rw [(mem_ae_iff_prob_eq_one (measurableSet_le measurable_const hmeas_pv)).mp hge]; simp

end VarianceGrowthArray

end Papers.arxiv_2602_15559

end
