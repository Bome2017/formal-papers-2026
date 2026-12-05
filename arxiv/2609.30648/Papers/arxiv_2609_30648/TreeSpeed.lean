module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamer Oraby, András Telcs, "Random walk in
   a non-homogeneous random environment on some random trees and the non-negative integers",
   arXiv:2609.30648, https://arxiv.org/abs/2609.30648. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_30648.BPVETGrowth
public import Papers.arxiv_2609_30648.BPVETTransience
public import Papers.arxiv_2609_30648.Environment
public import Papers.arxiv_2609_30648.HalfLineSpeed
public import Papers.arxiv_2609_30648.RSSTModel
public import Papers.arxiv_2609_30648.RootedTreeWalk
public import Papers.arxiv_2609_30648.TreeSpeedProjection

import Mathlib.Analysis.PSeries
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration

/-!
# Speed of Random Walk in a Non-Homogeneous Random Environment on `RSSTw` and `BPVETw`

Formalizes Section 2 tree-speed results of Oraby and Telcs (`arXiv:2609.30648v1`) under
standard Lean axioms:
* Factorization `s_{Tw} = s_T * s_w < 1` under Condition B$'$ (`HasCondBPrime.meanInv_tendsto_mul`).
* Theorem 4 (`\label{theoremZ2}`): quenched and annealed positive speed
  `v_{Tw} = (1 - s_T * s_w) / (1 + s_T * s_w)` on `RSSTw` (`theorem4_rsst_speed_quenched`,
  `theorem4_rsst_speed_annealed`).
* Case-1 errata analysis and sharp repair for line 211 of Theorem 4
  (`theorem4_condBPrime_vacuous_ge_one`, `theorem4_erratum_counterexample`,
  `theorem4_zero_speed_repaired`).
* Corollary 1 (`\label{cor1}`, `cor1_rsst_simple_walk_speed`, `cor1_rsst_unary_zero_speed`) and
  Remark 7 (`remark7_theoremZ2_subsumes_theoremZ1`).
* Remark 8 (`remark8_jensen_vTw_le_vBTw`) and Conjecture 2 (`\label{conj_2}`,
  `BPVETSpeedBoundsConjecture`).
* Non-degenerate joint-hypothesis witnesses (`theorem3_witness`, `theorem4_witness`).
-/

public section

namespace Papers.arxiv_2609_30648

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology

private lemma iIndepFun_const_prob {ι Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (c : ι → β) :
    iIndepFun (fun i (_ : Ω) ↦ c i) μ := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets _
  by_cases hmem : ∀ i ∈ S, c i ∈ sets i
  · have hinter : (⋂ i ∈ S, (fun _ : Ω ↦ c i) ⁻¹' sets i) = Set.univ := by
      ext x; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_univ, iff_true]; exact hmem
    rw [hinter, measure_univ, Finset.prod_eq_one]
    intro i hi
    rw [show (fun _ : Ω ↦ c i) ⁻¹' sets i = Set.univ from by ext; simp [hmem i hi], measure_univ]
  · push Not at hmem
    obtain ⟨i₀, hi₀S, hni₀⟩ := hmem
    have hinter : (⋂ i ∈ S, (fun _ : Ω ↦ c i) ⁻¹' sets i) = ∅ := by
      ext x; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
      exact fun h ↦ hni₀ (h i₀ hi₀S)
    rw [hinter, measure_empty]
    symm
    refine Finset.prod_eq_zero hi₀S ?_
    rw [show (fun _ : Ω ↦ c i₀) ⁻¹' sets i₀ = ∅ from by ext; simp [hni₀], measure_empty]

/-! ### 1. Product Factorization `s_{Tw} = s_T * s_w` under Condition B$'$ -/
section Factorization

/-- Under `IsRSST`, `IsRandomWeightEnv`, `HasCondBPrime`, `HasMeanInvOutDegree P dPlus s_T`, and
`HasMeanInvRatio Q r s_w`, the expected effective step ratios `E_{P × Q}[(d_k^+ r_{k+1})⁻¹]`
converge to `s_{Tw} = s_T * s_w ∈ [0, 1)`, and `v_{Tw} = (1 - s_T * s_w) / (1 + s_T * s_w) > 0`.
-/
theorem HasCondBPrime.meanInv_tendsto_mul {Ω_d Ω_w : Type*}
    [MeasurableSpace Ω_d] [MeasurableSpace Ω_w]
    {P : Measure Ω_d} [IsProbabilityMeasure P] {Q : Measure Ω_w} [IsProbabilityMeasure Q]
    {dPlus : ℕ → Ω_d → ℕ} {D : ℕ} {r : ℕ → Ω_w → ℝ} {s_T s_w : ℝ}
    (_hRSST : IsRSST P dPlus D) (henv : IsRandomWeightEnv Q r)
    (hB' : HasCondBPrime P Q dPlus r) (hT : HasMeanInvOutDegree P dPlus s_T)
    (hw : HasMeanInvRatio Q r s_w) :
    Tendsto (fun k : ℕ ↦ ∫ ω, ((dPlus k ω.1 : ℝ) * r (k + 1) ω.2)⁻¹ ∂(P.prod Q))
        atTop (𝓝 (s_T * s_w)) ∧
      0 ≤ s_T * s_w ∧ s_T * s_w < 1 ∧ 0 < (1 - s_T * s_w) / (1 + s_T * s_w) := by
  have ht := (tendsto_integral_inv_outDegree_mul_ratio hT hw).2
  have h1 : s_T * s_w < 1 := hB'.lt_one_of_tendsto ht
  have h0 : 0 ≤ s_T * s_w := mul_nonneg hT.nonneg (hw.nonneg henv)
  exact ⟨ht, h0, h1, div_pos (by linarith) (by linarith)⟩

end Factorization

/-! ### 2. Theorem 4 (`\label{theoremZ2}`): Speed on `RSSTw` -/
section Theorem4RSSTSpeed

/-- Ambient `List ℕ` conductance on `RSSTw` with random out-degrees `dPlus n ω.1` and random
level-constant edge weights `halfLineEdgeWeights r ω.2 k`. -/
noncomputable def rsstAmbientEnvConductance {Ω_d Ω_w : Type*}
    (dPlus : ℕ → Ω_d → ℕ) (r : ℕ → Ω_w → ℝ) (ω : Ω_d × Ω_w) : List ℕ → List ℕ → ℝ≥0 :=
  rsstAmbientConductance (fun n ↦ dPlus n ω.1) (fun k _ ↦ halfLineEdgeWeights r ω.2 k)

/-- Function-level unfolding of `rsstAmbientEnvConductance`. -/
theorem rsstAmbientEnvConductance_def {Ω_d Ω_w : Type*}
    (dPlus : ℕ → Ω_d → ℕ) (r : ℕ → Ω_w → ℝ) :
    rsstAmbientEnvConductance dPlus r = fun ω ↦
      rsstAmbientConductance (fun n ↦ dPlus n ω.1) (fun k _ ↦ halfLineEdgeWeights r ω.2 k) := by
  rfl

/-- Pointwise evaluation of `rsstAmbientEnvConductance`. -/
@[simp, grind =]
theorem rsstAmbientEnvConductance_apply {Ω_d Ω_w : Type*}
    (dPlus : ℕ → Ω_d → ℕ) (r : ℕ → Ω_w → ℝ) (ω : Ω_d × Ω_w) (u v : List ℕ) :
    rsstAmbientEnvConductance dPlus r ω u v =
      rsstAmbientConductance (fun n ↦ dPlus n ω.1)
        (fun k _ ↦ halfLineEdgeWeights r ω.2 k) u v := by
  rfl

/-- `rsstAmbientEnvConductance dPlus r ω` is locally finite on `List ℕ`. -/
theorem isLocallyFiniteConductance_rsstAmbientEnv {Ω_d Ω_w : Type*}
    (dPlus : ℕ → Ω_d → ℕ) (r : ℕ → Ω_w → ℝ) (ω : Ω_d × Ω_w) :
    IsLocallyFiniteConductance (rsstAmbientEnvConductance dPlus r ω) :=
  isLocallyFiniteConductance_rsstAmbient _ _

/-- Measurability of `ω ↦ rsstAmbientEnvConductance dPlus r ω u v` on `Ω_d × Ω_w`. -/
theorem measurable_rsstAmbientEnvConductance {Ω_d Ω_w : Type*}
    [MeasurableSpace Ω_d] [MeasurableSpace Ω_w]
    {dPlus : ℕ → Ω_d → ℕ} {r : ℕ → Ω_w → ℝ}
    (hd : ∀ n, Measurable (dPlus n)) (hr : ∀ n ≥ 1, Measurable (r n)) (u v : List ℕ) :
    Measurable (fun ω : Ω_d × Ω_w ↦ rsstAmbientEnvConductance dPlus r ω u v) :=
  measurable_rsstAmbientConductance (deg := fun (ω : Ω_d × Ω_w) n ↦ dPlus n ω.1)
    (w := fun (ω : Ω_d × Ω_w) k _ ↦ halfLineEdgeWeights r ω.2 k)
    (fun n ↦ (hd n).comp measurable_fst)
    (fun k _ ↦ (measurable_halfLineEdgeWeights hr k).comp measurable_snd) u v

private lemma ae_prod_rsst_env_valid {Ω_d Ω_w : Type*}
    [MeasurableSpace Ω_d] [MeasurableSpace Ω_w]
    {P : Measure Ω_d} {Q : Measure Ω_w}
    {dPlus : ℕ → Ω_d → ℕ} {D : ℕ} {r : ℕ → Ω_w → ℝ}
    (hRSST : IsRSST P dPlus D) (henv : IsRandomWeightEnv Q r) :
    ∀ᵐ ω : Ω_d × Ω_w ∂(P.prod Q),
      (∀ n, 1 ≤ dPlus n ω.1 ∧ dPlus n ω.1 ≤ D) ∧ (∀ j ≥ 1, 0 < r j ω.2) :=
  (MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
    hRSST.ae_forall_bounds).and
    (MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
      henv.ae_forall_pos)

/-- **Theorem 4 (`\label{theoremZ2}`, quenched):** under `IsRSST P dPlus D`,
`IsRandomWeightEnv Q r`, `HasCondBPrime P Q dPlus r`, `HasMeanInvOutDegree P dPlus s_T`, and
`HasMeanInvRatio Q r s_w`, the ambient walk on `RSSTw` has speed
`v_{Tw} = (1 - s_T * s_w) / (1 + s_T * s_w) > 0` `(P.prod Q)`-almost surely. -/
theorem theorem4_rsst_speed_quenched {Ω_d Ω_w : Type*}
    [MeasurableSpace Ω_d] [MeasurableSpace Ω_w]
    {P : Measure Ω_d} [IsProbabilityMeasure P] {Q : Measure Ω_w} [IsProbabilityMeasure Q]
    {dPlus : ℕ → Ω_d → ℕ} {D : ℕ} {r : ℕ → Ω_w → ℝ} {s_T s_w : ℝ}
    (hRSST : IsRSST P dPlus D) (henv : IsRandomWeightEnv Q r)
    (hB' : HasCondBPrime P Q dPlus r) (hT : HasMeanInvOutDegree P dPlus s_T)
    (hw : HasMeanInvRatio Q r s_w) :
    0 ≤ s_T * s_w ∧ s_T * s_w < 1 ∧ 0 < (1 - s_T * s_w) / (1 + s_T * s_w) ∧
      ∀ᵐ ω ∂(P.prod Q), HasTreeWalkSpeed
        (rwQuenchedKernel (rsstAmbientEnvConductance dPlus r) []
          (measurable_rsstAmbientEnvConductance (fun n ↦ hRSST.measurable n)
            (fun _ hn ↦ henv.measurable hn))
          (isLocallyFiniteConductance_rsstAmbientEnv dPlus r) ω)
        ((1 - s_T * s_w) / (1 + s_T * s_w)) := by
  obtain ⟨ht_lim, hs0, hs1, hv_pos⟩ := hB'.meanInv_tendsto_mul hRSST henv hT hw
  have hL : 0 < (1 + s_T * s_w) / (1 - s_T * s_w) := div_pos (by linarith) (by linarith)
  obtain ⟨cTilde, cLim, hcLim, hc_pos, hc_tend, hle⟩ := hasCondBPrime_iff.mp hB'
  let u (ω : Ω_d × Ω_w) : ℕ → ℝ≥0 :=
    rsstProjectedConductance (fun n ↦ dPlus n ω.1) (halfLineEdgeWeights r ω.2)
  let s (k : ℕ) (ω : Ω_d × Ω_w) : ℝ := ((dPlus k ω.1 : ℝ) * r (k + 1) ω.2)⁻¹
  have hvalid := ae_prod_rsst_env_valid hRSST henv
  have hu_pos : ∀ᵐ ω ∂(P.prod Q), ∀ j, 0 < u ω j := hvalid.mono fun ω ⟨hd, hr⟩ j ↦
    rsstProjectedConductance_pos (fun n ↦ (hd n).1) (fun k _ ↦ halfLineEdgeWeights_pos hr k) j
  have hs_eq : ∀ᵐ ω ∂(P.prod Q), ∀ k ≥ 1, halfLineStepRatio (u ω) k = s k ω :=
    hvalid.mono fun ω ⟨hd, hr⟩ k hk ↦
      halfLineStepRatio_rsstProjectedConductance_envWeight (fun n ↦ (hd n).1) hr hk
  have hs_meas : ∀ n ≥ 1, Measurable (s n) := fun n hn ↦ by
    have := hRSST.measurable n; have :=
      henv.measurable (by omega : 1 ≤ n + 1); dsimp only [s]; fun_prop
  have hs_nn : ∀ n ≥ 1, ∀ᵐ ω ∂(P.prod Q), 0 ≤ s n ω := fun n _ ↦ hvalid.mono fun ω ⟨hd, hr⟩ ↦
    inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) (hr (n + 1) (by omega)).le)
  have hs_le : ∀ n ≥ 1, ∀ᵐ ω ∂(P.prod Q), s n ω ≤ (cTilde n)⁻¹ := fun n hn ↦
    (hle n hn).mono fun _ hω ↦ inv_anti₀ (hc_pos n hn) hω
  have hhit := ae_tendsto_halfLineHitting_div_quenched_of_bounded hu_pos hs_eq hs_meas
    (iIndepFun_prod_rsst_env hRSST henv) hs_nn hcLim hc_pos hc_tend hs_le ht_lim
  have hae_le : ∀ᵐ ω ∂(P.prod Q), ∀ k ≥ 1, s k ω ≤ (cTilde k)⁻¹ :=
    ae_all_iff.mpr fun k ↦ if hk : 1 ≤ k then (hs_le k hk).mono fun _ h _ ↦ h
      else Eventually.of_forall fun _ h ↦ absurd h hk
  refine ⟨hs0, hs1, hv_pos, ?_⟩
  filter_upwards [hvalid, hu_pos, hs_eq, hae_le, hhit] with ω ⟨hd, hr⟩ huω hsu hleω hhitω
  simp only [rwQuenchedKernel_apply, rsstAmbientEnvConductance_def]
  rw [hasTreeWalkSpeed_iff_hasHalfLineSpeed_rsstAmbient (fun n ↦ (hd n).1)
      (fun k _ ↦ halfLineEdgeWeights_pos hr k)]
  have htr := isTransient_halfLineKernel_of_summable_inv huω
    (summable_inv_of_stepRatio_le huω hcLim hc_tend fun k hk ↦ (hsu k hk).symm ▸ hleω k hk)
  simpa [inv_div] using ae_tendsto_halfLine_speed_of_hitting_newlemma3 huω htr hL hhitω

/-- **Theorem 4 (`\label{theoremZ2}`, annealed):** under `IsRSST P dPlus D`,
`IsRandomWeightEnv Q r`, `HasCondBPrime P Q dPlus r`, `HasMeanInvOutDegree P dPlus s_T`, and
`HasMeanInvRatio Q r s_w`, the annealed walk on `RSSTw` has speed
`v_{Tw} = (1 - s_T * s_w) / (1 + s_T * s_w)` `S`-almost surely. -/
theorem theorem4_rsst_speed_annealed {Ω_d Ω_w : Type*}
    [MeasurableSpace Ω_d] [MeasurableSpace Ω_w]
    {P : Measure Ω_d} [IsProbabilityMeasure P] {Q : Measure Ω_w} [IsProbabilityMeasure Q]
    {dPlus : ℕ → Ω_d → ℕ} {D : ℕ} {r : ℕ → Ω_w → ℝ} {s_T s_w : ℝ}
    (hRSST : IsRSST P dPlus D) (henv : IsRandomWeightEnv Q r)
    (hB' : HasCondBPrime P Q dPlus r) (hT : HasMeanInvOutDegree P dPlus s_T)
    (hw : HasMeanInvRatio Q r s_w) :
    HasTreeWalkSpeed
      (annealedWalkMeasure (P.prod Q) (rsstAmbientEnvConductance dPlus r) []
        (measurable_rsstAmbientEnvConductance (fun n ↦ hRSST.measurable n)
          (fun _ hn ↦ henv.measurable hn))
        (isLocallyFiniteConductance_rsstAmbientEnv dPlus r))
      ((1 - s_T * s_w) / (1 + s_T * s_w)) := by
  rw [hasTreeWalkSpeed_iff, ae_annealedWalkMeasure_iff_ae_quenched _ _ _ _ _
    (measurableSet_tendsto_treeWalkSpeed _)]
  exact (theorem4_rsst_speed_quenched hRSST henv hB' hT hw).2.2.2.mono fun _ h ↦
    (hasTreeWalkSpeed_iff _ _).mp h

end Theorem4RSSTSpeed

/-! ### 3. Case-1 Errata and Sharp Zero-Speed Repair for Theorem 4 (`main__1_.tex` line 211) -/
section Theorem4ErrataAndRepair

/-- Under `HasCondBPrime P Q dPlus r`, `s_{Tw} = s_T * s_w < 1` holds automatically, so the
regime `s_{Tw} ≥ 1` in the final sentence of Theorem 4 (`main__1_.tex` line 211) is vacuous
under Condition B$'$. -/
theorem theorem4_condBPrime_vacuous_ge_one {Ω_d Ω_w : Type*}
    [MeasurableSpace Ω_d] [MeasurableSpace Ω_w]
    {P : Measure Ω_d} [IsProbabilityMeasure P] {Q : Measure Ω_w} [IsProbabilityMeasure Q]
    {dPlus : ℕ → Ω_d → ℕ} {r : ℕ → Ω_w → ℝ} {s_T s_w : ℝ}
    (hB' : HasCondBPrime P Q dPlus r) (hT : HasMeanInvOutDegree P dPlus s_T)
    (hw : HasMeanInvRatio Q r s_w) :
    s_T * s_w < 1 ∧ ¬ (1 ≤ s_T * s_w) :=
  let hlt := hB'.lt_one_of_tendsto (tendsto_integral_inv_outDegree_mul_ratio hT hw).2
  ⟨hlt, not_le.mpr hlt⟩

/-- Product measure for the Theorem 4 line-211 counterexample: `r_n = 1 / (2 (n + 2)^2)` with
probability `1 / (n + 2)^2` and `r_n = 2` otherwise (`s_w = 5 / 2 > 1`). -/
noncomputable def theorem4ErratumMeasure : Measure (ℕ → ℝ) :=
  twoPointEnvMeasure (fun n ↦ 1 / (2 * ((n : ℝ) + 2) ^ 2)) (fun _ ↦ (2 : ℝ)) invSqShiftProb

/-- Definitional unfolding of `theorem4ErratumMeasure`. -/
theorem theorem4ErratumMeasure_def : theorem4ErratumMeasure =
    twoPointEnvMeasure (fun n ↦ 1 / (2 * ((n : ℝ) + 2) ^ 2)) (fun _ ↦ (2 : ℝ)) invSqShiftProb := by
  rfl

instance instIsProbabilityMeasureTheorem4Erratum :
    IsProbabilityMeasure theorem4ErratumMeasure := by
  rw [theorem4ErratumMeasure_def]; infer_instance

/-- **Case-1 Erratum Counterexample for Theorem 4 (`main__1_.tex` line 211):**
On the deterministic unary tree `dPlus n _ := 1` (`s_T = 1`) with independent ratios
`r_n = 1 / (2 (n + 2)^2)` with probability `1 / (n + 2)^2` and `r_n = 2` otherwise (`s_w = 5 / 2`),
we have `s_{Tw} = s_T * s_w = 5 / 2 ≥ 1`, yet the RWRE on `RSSTw` has strictly positive speed
`v_{Tw} = 1 / 3 > 0` both quenched and annealed. -/
theorem theorem4_erratum_counterexample :
    let P : Measure Unit := Measure.dirac Unit.unit
    let dPlus : ℕ → Unit → ℕ := fun _ _ ↦ 1
    let Q := theorem4ErratumMeasure
    let r : ℕ → (ℕ → ℝ) → ℝ := fun n ω ↦ ω n
    ∃ (hRSST : IsRSST P dPlus 1) (henv : IsRandomWeightEnv Q r),
      HasMeanInvOutDegree P dPlus 1 ∧ HasMeanInvRatio Q r (5 / 2) ∧
      (1 : ℝ) ≤ 1 * (5 / 2) ∧ ¬ HasCondBPrime P Q dPlus r ∧
      (∀ᵐ ω ∂(P.prod Q), HasTreeWalkSpeed
        (rwQuenchedKernel (rsstAmbientEnvConductance dPlus r) []
          (measurable_rsstAmbientEnvConductance (fun n ↦ hRSST.measurable n)
            (fun _ hn ↦ henv.measurable hn))
          (isLocallyFiniteConductance_rsstAmbientEnv dPlus r) ω) (1 / 3)) ∧
      HasTreeWalkSpeed
        (annealedWalkMeasure (P.prod Q) (rsstAmbientEnvConductance dPlus r) []
          (measurable_rsstAmbientEnvConductance (fun n ↦ hRSST.measurable n)
            (fun _ hn ↦ henv.measurable hn))
          (isLocallyFiniteConductance_rsstAmbientEnv dPlus r)) (1 / 3) := by
  intro P dPlus Q r
  have hQ := theorem4ErratumMeasure_def
  have hRSST : IsRSST P dPlus 1 := isRSST_iff.mpr ⟨le_rfl, fun _ ↦ measurable_const,
    iIndepFun_const_prob _, fun _ ↦ Eventually.of_forall fun _ ↦ ⟨le_rfl, le_rfl⟩⟩
  have henv : IsRandomWeightEnv Q r := by
    dsimp only [Q]; rw [hQ]
    exact isRandomWeightEnv_twoPointEnv (fun _ _ ↦ by positivity) (fun _ _ ↦ by norm_num)
  have hT : HasMeanInvOutDegree P dPlus 1 := hasMeanInvOutDegree_iff.mpr
    ⟨fun _ _ ↦ by
      simp only [dPlus, Nat.cast_one, inv_one]; exact integrable_const (μ := P) (1 : ℝ),
      by simp [dPlus]⟩
  have hw : HasMeanInvRatio Q r (5 / 2) := hasMeanInvRatio_iff.mpr ⟨fun n _ ↦ by
      dsimp only [Q]; rw [hQ]; exact integrable_comp_twoPointEnv _ _ _ n measurable_inv, by
      have hint (n : ℕ) : ∫ ω, (r n ω)⁻¹ ∂Q =
          (5 / 2 : ℝ) - (1 / 2 : ℝ) * (invSqShiftProb n : ℝ) := by
        dsimp only [Q]
        rw [hQ, integral_comp_twoPointEnv _ _ _ n measurable_inv, invSqShiftProb_coe]
        have hpos : (0 : ℝ) < ((n : ℝ) + 2) ^ 2 := by positivity
        field_simp [hpos.ne']; ring
      simpa [hint] using (tendsto_const_nhds (x := (5 / 2 : ℝ))).sub
        (summable_invSqShiftProb.tendsto_atTop_zero.const_mul (1 / 2 : ℝ))⟩
  have hNotB' : ¬ HasCondBPrime P Q dPlus r := fun hB' ↦
    (theorem4_condBPrime_vacuous_ge_one hB' hT hw).2 (by norm_num)
  have hae_eq' : ∀ᵐ ω : ℕ → ℝ ∂Q, ∀ᶠ n : ℕ in atTop, ω n = 2 := by
    dsimp only [Q]; rw [hQ]
    exact ae_eventually_eq_twoPointEnv_of_summable summable_invSqShiftProb
  have hae_eq : ∀ᵐ ω : Unit × (ℕ → ℝ) ∂(P.prod Q), ∀ᶠ n : ℕ in atTop, ω.2 n = 2 :=
    MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd hae_eq'
  refine ⟨hRSST, henv, hT, hw, by norm_num, hNotB', ?_, ?_⟩
  · filter_upwards [ae_prod_rsst_env_valid hRSST henv, hae_eq] with ω ⟨hd, hr⟩ hev
    simp only [rwQuenchedKernel_apply, rsstAmbientEnvConductance_def]
    rw [hasTreeWalkSpeed_iff_hasHalfLineSpeed_rsstAmbient (fun n ↦ (hd n).1)
        (fun k _ ↦ halfLineEdgeWeights_pos hr k)]
    have hev1 : ∀ᶠ k : ℕ in atTop, ω.2 (k + 1) = 2 :=
      let ⟨N, hN⟩ := eventually_atTop.mp hev
      eventually_atTop.mpr ⟨N, fun k hk ↦ hN (k + 1) (by omega)⟩
    have hstep : ∀ᶠ k : ℕ in atTop,
        halfLineStepRatio
          (rsstProjectedConductance (fun n ↦ dPlus n ω.1) (halfLineEdgeWeights r ω.2)) k =
          (1 / 2 : ℝ) := by
      filter_upwards [eventually_ge_atTop 1, hev1] with k hk h2
      rw [halfLineStepRatio_rsstProjectedConductance_envWeight (fun n ↦ (hd n).1) hr hk]
      have hrk : r (k + 1) ω.2 = 2 := h2
      simp only [dPlus, hrk, Nat.cast_one, one_mul, one_div]
    have hspd := hasHalfLineSpeed_of_eventually_stepRatio_eq
      (rsstProjectedConductance_pos (fun n ↦ (hd n).1) (fun k _ ↦ halfLineEdgeWeights_pos hr k))
      (by norm_num) (by norm_num) hstep
    rwa [show ((1 - (1 / 2 : ℝ)) / (1 + (1 / 2 : ℝ))) = 1 / 3 by norm_num] at hspd
  · rw [hasTreeWalkSpeed_iff, ae_annealedWalkMeasure_iff_ae_quenched _ _ _ _ _
      (measurableSet_tendsto_treeWalkSpeed _)]
    filter_upwards [ae_prod_rsst_env_valid hRSST henv, hae_eq] with ω ⟨hd, hr⟩ hev
    simp only [rwQuenchedKernel_apply, rsstAmbientEnvConductance_def]
    rw [← hasTreeWalkSpeed_iff, hasTreeWalkSpeed_iff_hasHalfLineSpeed_rsstAmbient (fun n ↦ (hd n).1)
        (fun k _ ↦ halfLineEdgeWeights_pos hr k)]
    have hev1 : ∀ᶠ k : ℕ in atTop, ω.2 (k + 1) = 2 :=
      let ⟨N, hN⟩ := eventually_atTop.mp hev
      eventually_atTop.mpr ⟨N, fun k hk ↦ hN (k + 1) (by omega)⟩
    have hstep : ∀ᶠ k : ℕ in atTop,
        halfLineStepRatio
          (rsstProjectedConductance (fun n ↦ dPlus n ω.1) (halfLineEdgeWeights r ω.2)) k =
          (1 / 2 : ℝ) := by
      filter_upwards [eventually_ge_atTop 1, hev1] with k hk h2
      rw [halfLineStepRatio_rsstProjectedConductance_envWeight (fun n ↦ (hd n).1) hr hk]
      have hrk : r (k + 1) ω.2 = 2 := h2
      simp only [dPlus, hrk, Nat.cast_one, one_mul, one_div]
    have hspd := hasHalfLineSpeed_of_eventually_stepRatio_eq
      (rsstProjectedConductance_pos (fun n ↦ (hd n).1) (fun k _ ↦ halfLineEdgeWeights_pos hr k))
      (by norm_num) (by norm_num) hstep
    rwa [show ((1 - (1 / 2 : ℝ)) / (1 + (1 / 2 : ℝ))) = 1 / 3 by norm_num] at hspd

/-- **Sharp Repaired Zero-Speed Theorem 4:** under `IsRSST P dPlus D` and `IsRandomWeightEnv Q r`,
whenever `(P.prod Q)(1 - ε ≤ (d_k^+ r_{k+1})⁻¹) → 1` for every `ε ∈ (0, 1)`, the RWRE on
`RSSTw` has speed `0` quenched `(P.prod Q)`-a.s. and annealed `S`-a.s. -/
theorem theorem4_zero_speed_repaired {Ω_d Ω_w : Type*}
    [MeasurableSpace Ω_d] [MeasurableSpace Ω_w]
    {P : Measure Ω_d} [IsProbabilityMeasure P] {Q : Measure Ω_w} [IsProbabilityMeasure Q]
    {dPlus : ℕ → Ω_d → ℕ} {D : ℕ} {r : ℕ → Ω_w → ℝ}
    (hRSST : IsRSST P dPlus D) (henv : IsRandomWeightEnv Q r)
    (hprob : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, Tendsto (fun k : ℕ ↦
      (P.prod Q).real {ω | 1 - ε ≤ ((dPlus k ω.1 : ℝ) * r (k + 1) ω.2)⁻¹}) atTop (𝓝 1)) :
    (∀ᵐ ω ∂(P.prod Q), HasTreeWalkSpeed
      (rwQuenchedKernel (rsstAmbientEnvConductance dPlus r) []
        (measurable_rsstAmbientEnvConductance (fun n ↦ hRSST.measurable n)
          (fun _ hn ↦ henv.measurable hn))
        (isLocallyFiniteConductance_rsstAmbientEnv dPlus r) ω) 0) ∧
    HasTreeWalkSpeed
      (annealedWalkMeasure (P.prod Q) (rsstAmbientEnvConductance dPlus r) []
        (measurable_rsstAmbientEnvConductance (fun n ↦ hRSST.measurable n)
          (fun _ hn ↦ henv.measurable hn))
        (isLocallyFiniteConductance_rsstAmbientEnv dPlus r)) 0 := by
  let u (ω : Ω_d × Ω_w) : ℕ → ℝ≥0 :=
    rsstProjectedConductance (fun n ↦ dPlus n ω.1) (halfLineEdgeWeights r ω.2)
  let s (k : ℕ) (ω : Ω_d × Ω_w) : ℝ := ((dPlus k ω.1 : ℝ) * r (k + 1) ω.2)⁻¹
  have hvalid := ae_prod_rsst_env_valid hRSST henv
  have hu_pos : ∀ᵐ ω ∂(P.prod Q), ∀ j, 0 < u ω j := hvalid.mono fun ω ⟨hd, hr⟩ j ↦
    rsstProjectedConductance_pos (fun n ↦ (hd n).1) (fun k _ ↦ halfLineEdgeWeights_pos hr k) j
  have hs_eq : ∀ᵐ ω ∂(P.prod Q), ∀ k ≥ 1, halfLineStepRatio (u ω) k = s k ω :=
    hvalid.mono fun ω ⟨hd, hr⟩ k hk ↦
      halfLineStepRatio_rsstProjectedConductance_envWeight (fun n ↦ (hd n).1) hr hk
  have hs_meas : ∀ n ≥ 1, Measurable (s n) := fun n hn ↦ by
    have := hRSST.measurable n; have := henv.measurable (by omega : 1 ≤ n + 1)
    dsimp only [s]; fun_prop
  have hhit := ae_tendsto_halfLineHitting_div_atTop_of_prob_ge_tendsto_one
    hu_pos hs_eq hs_meas (iIndepFun_prod_rsst_env hRSST henv) hprob
  refine ⟨?_, ?_⟩
  · filter_upwards [hvalid, hhit] with ω ⟨hd, hr⟩ hTω
    simp only [rwQuenchedKernel_apply, rsstAmbientEnvConductance_def]
    rw [hasTreeWalkSpeed_iff_hasHalfLineSpeed_rsstAmbient (fun n ↦ (hd n).1)
        (fun k _ ↦ halfLineEdgeWeights_pos hr k), hasHalfLineSpeed_iff]
    exact hTω.mono fun _ hx ↦ tendsto_div_zero_of_tendsto_halfLineHitting_div_atTop_any hx
  · rw [hasTreeWalkSpeed_iff, ae_annealedWalkMeasure_iff_ae_quenched _ _ _ _ _
      (measurableSet_tendsto_treeWalkSpeed _)]
    filter_upwards [hvalid, hhit] with ω ⟨hd, hr⟩ hTω
    simp only [rwQuenchedKernel_apply, rsstAmbientEnvConductance_def]
    rw [← hasTreeWalkSpeed_iff, hasTreeWalkSpeed_iff_hasHalfLineSpeed_rsstAmbient (fun n ↦ (hd n).1)
        (fun k _ ↦ halfLineEdgeWeights_pos hr k), hasHalfLineSpeed_iff]
    exact hTω.mono fun _ hx ↦ tendsto_div_zero_of_tendsto_halfLineHitting_div_atTop_any hx

end Theorem4ErrataAndRepair

/-! ### 4. Corollary 1 (`\label{cor1}`) and Remark 7 -/
section Corollary1AndRemark7

private lemma unitEnv_eq_one (k : ℕ) :
    halfLineEdgeWeights (fun _ (_ : Unit) ↦ (1 : ℝ)) () k = 1 := by
  ext; simp [halfLineEdgeWeights_apply, envWeight_apply]

private lemma rsstSimpleConductance_eq {Ω_d : Type*} (dPlus : ℕ → Ω_d → ℕ) (ω₁ : Ω_d) :
    rsstAmbientConductance (fun n ↦ dPlus n ω₁) (fun _ _ ↦ 1) =
      rsstAmbientEnvConductance dPlus (fun _ (_ : Unit) ↦ (1 : ℝ)) (ω₁, ()) := by
  rw [rsstAmbientEnvConductance_def]; dsimp only; simp only [unitEnv_eq_one]

private lemma unitEnv_isRandomWeightEnv :
    IsRandomWeightEnv (Measure.dirac Unit.unit) (fun _ _ ↦ (1 : ℝ)) :=
  isRandomWeightEnv_iff.mpr ⟨fun _ _ ↦ measurable_const, iIndepFun_const_prob _,
    fun _ _ ↦ Eventually.of_forall fun _ ↦ zero_lt_one⟩

/-- **Corollary 1 (`\label{cor1}`, ballistic regime):** for a simple symmetric random walk on
`RSST` (`r_n ≡ 1`) with `dPlus n ω ≥ c_n` a.s. (`c_n → c > 1`) and
`HasMeanInvOutDegree P dPlus s_T`, we have `0 ≤ s_T < 1` and quenched (`P`-a.s.) and annealed
(`S`-a.s.) speed `v_T = (1 - s_T) / (1 + s_T) > 0`. -/
theorem cor1_rsst_simple_walk_speed {Ω_d : Type*} [MeasurableSpace Ω_d]
    {P : Measure Ω_d} [IsProbabilityMeasure P] {dPlus : ℕ → Ω_d → ℕ} {D : ℕ} {s_T : ℝ}
    (hRSST : IsRSST P dPlus D) (hT : HasMeanInvOutDegree P dPlus s_T)
    (hcond : ∃ (c : ℕ → ℝ) (cLim : ℝ), 1 < cLim ∧ (∀ n ≥ 1, 0 < c n) ∧ Tendsto c atTop (𝓝 cLim) ∧
      ∀ n ≥ 1, ∀ᵐ ω ∂P, c n ≤ (dPlus n ω : ℝ)) :
    0 ≤ s_T ∧ s_T < 1 ∧ 0 < (1 - s_T) / (1 + s_T) ∧
      (∀ᵐ ω₁ ∂P, HasTreeWalkSpeed
        (rwQuenchedKernel (fun ω₁ ↦ rsstAmbientConductance (fun n ↦ dPlus n ω₁) (fun _ _ ↦ 1)) []
          (measurable_rsstAmbientConductance (deg := fun ω₁ n ↦ dPlus n ω₁)
            (w := fun _ _ _ ↦ 1) (fun n ↦ hRSST.measurable n) fun _ _ ↦ measurable_const)
          (fun _ ↦ isLocallyFiniteConductance_rsstAmbient _ _) ω₁)
        ((1 - s_T) / (1 + s_T))) ∧
      HasTreeWalkSpeed
        (annealedWalkMeasure P
          (fun ω₁ ↦ rsstAmbientConductance (fun n ↦ dPlus n ω₁) (fun _ _ ↦ 1)) []
          (measurable_rsstAmbientConductance (deg := fun ω₁ n ↦ dPlus n ω₁)
            (w := fun _ _ _ ↦ 1) (fun n ↦ hRSST.measurable n) fun _ _ ↦ measurable_const)
          (fun _ ↦ isLocallyFiniteConductance_rsstAmbient _ _))
        ((1 - s_T) / (1 + s_T)) := by
  let Q : Measure Unit := Measure.dirac Unit.unit
  let r : ℕ → Unit → ℝ := fun _ _ ↦ 1
  have henv : IsRandomWeightEnv Q r := unitEnv_isRandomWeightEnv
  have hw : HasMeanInvRatio Q r 1 := hasMeanInvRatio_iff.mpr
    ⟨fun _ _ ↦ by simp only [r, inv_one]; exact integrable_const (μ := Q) (1 : ℝ), by simp [r]⟩
  obtain ⟨c, cLim, hcLim, hc_pos, hc_tend, hle⟩ := hcond
  have hB' : HasCondBPrime P Q dPlus r := hasCondBPrime_iff.mpr ⟨c, cLim, hcLim, hc_pos, hc_tend,
    fun k hk ↦
      (MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst (hle k hk)).mono
        fun ω hω ↦ by simpa [r] using hω⟩
  obtain ⟨hs0, hs1, hv_pos, hq4⟩ := theorem4_rsst_speed_quenched hRSST henv hB' hT hw
  rw [mul_one] at hs0 hs1 hv_pos hq4
  refine ⟨hs0, hs1, hv_pos, ?_, ?_⟩
  · filter_upwards [Measure.ae_ae_of_ae_prod hq4] with ω₁ hω₁
    rw [ae_dirac_iff (by measurability)] at hω₁
    simpa only [rwQuenchedKernel_apply, rsstSimpleConductance_eq] using hω₁
  · rw [hasTreeWalkSpeed_iff, ae_annealedWalkMeasure_iff_ae_quenched _ _ _ _ _
      (measurableSet_tendsto_treeWalkSpeed _)]
    filter_upwards [Measure.ae_ae_of_ae_prod hq4] with ω₁ hω₁
    rw [ae_dirac_iff (by measurability)] at hω₁
    simpa only [hasTreeWalkSpeed_iff, rwQuenchedKernel_apply, rsstSimpleConductance_eq] using hω₁

/-- **Corollary 1 (`\label{cor1}`, general `s_T ≥ 1` zero-speed regime):** under `IsRSST P dPlus D`
and `HasMeanInvOutDegree P dPlus s_T` with `1 ≤ s_T`, we necessarily have `s_T = 1` and the simple
symmetric random walk on `RSST` has speed `0` quenched `P`-a.s. and annealed `S`-a.s. (requiring no
eventual `dPlus n ω = 1` assumption). -/
theorem cor1_rsst_zero_speed_of_one_le {Ω_d : Type*} [MeasurableSpace Ω_d]
    {P : Measure Ω_d} [IsProbabilityMeasure P] {dPlus : ℕ → Ω_d → ℕ} {D : ℕ} {s_T : ℝ}
    (hRSST : IsRSST P dPlus D) (hT : HasMeanInvOutDegree P dPlus s_T) (hs_ge : 1 ≤ s_T) :
    s_T = 1 ∧
      (∀ᵐ ω₁ ∂P, HasTreeWalkSpeed
        (rwQuenchedKernel (fun ω₁ ↦ rsstAmbientConductance (fun n ↦ dPlus n ω₁) (fun _ _ ↦ 1)) []
          (measurable_rsstAmbientConductance (deg := fun ω₁ n ↦ dPlus n ω₁)
            (w := fun _ _ _ ↦ 1) (fun n ↦ hRSST.measurable n) fun _ _ ↦ measurable_const)
          (fun _ ↦ isLocallyFiniteConductance_rsstAmbient _ _) ω₁) 0) ∧
      HasTreeWalkSpeed
        (annealedWalkMeasure P
          (fun ω₁ ↦ rsstAmbientConductance (fun n ↦ dPlus n ω₁) (fun _ _ ↦ 1)) []
          (measurable_rsstAmbientConductance (deg := fun ω₁ n ↦ dPlus n ω₁)
            (w := fun _ _ _ ↦ 1) (fun n ↦ hRSST.measurable n) fun _ _ ↦ measurable_const)
          (fun _ ↦ isLocallyFiniteConductance_rsstAmbient _ _)) 0 := by
  obtain ⟨hT_int, hT_lim⟩ := hasMeanInvOutDegree_iff.mp hT
  have hs_le : s_T ≤ 1 := by
    refine le_of_tendsto hT_lim ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    calc ∫ ω, ((dPlus n ω : ℝ))⁻¹ ∂P
        ≤ ∫ _ : Ω_d, (1 : ℝ) ∂P := integral_mono_ae (hT_int n hn) (integrable_const 1)
          ((hRSST.ae_bounds n).mono fun _ hω ↦ inv_le_one_of_one_le₀ (by exact_mod_cast hω.1))
      _ = 1 := by simp
  have hs_eq : s_T = 1 := le_antisymm hs_le hs_ge
  have hne1_zero : Tendsto (fun k : ℕ ↦ P.real {ω | dPlus k ω ≠ 1}) atTop (𝓝 0) := by
    have hlim : Tendsto (fun k : ℕ ↦ 2 * (1 - ∫ ω, ((dPlus k ω : ℝ))⁻¹ ∂P)) atTop (𝓝 0) := by
      simpa [hs_eq] using ((tendsto_const_nhds (x := (1 : ℝ))).sub hT_lim).const_mul 2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ ↦ measureReal_nonneg)
      ((eventually_ge_atTop 1).mono fun k hk ↦ ?_)
    have hE_meas : MeasurableSet {ω : Ω_d | dPlus k ω ≠ 1} :=
      (measurableSet_singleton 1).compl.preimage (hRSST.measurable k)
    have hbound : (1 / 2 : ℝ) * P.real {ω | dPlus k ω ≠ 1} ≤
        ∫ ω, (1 - ((dPlus k ω : ℝ))⁻¹) ∂P := by
      have hpt : ∀ᵐ ω ∂P, {ω' : Ω_d | dPlus k ω' ≠ 1}.indicator (fun _ ↦ (1 / 2 : ℝ)) ω ≤
          1 - ((dPlus k ω : ℝ))⁻¹ := (hRSST.ae_bounds k).mono fun ω hω ↦ by
        by_cases h1 : dPlus k ω = 1
        · have hnot : ω ∉ {ω' : Ω_d | dPlus k ω' ≠ 1} := by simp [h1]
          rw [Set.indicator_of_notMem hnot, h1, Nat.cast_one, inv_one, sub_self]
        · have hmem : ω ∈ {ω' : Ω_d | dPlus k ω' ≠ 1} := h1
          rw [Set.indicator_of_mem hmem]
          have hd2 : (2 : ℝ) ≤ (dPlus k ω : ℝ) := by
            exact_mod_cast (by have := hω.1; omega : 2 ≤ dPlus k ω)
          have hinv : ((dPlus k ω : ℝ))⁻¹ ≤ 1 / 2 := by
            rw [one_div]; exact inv_anti₀ (by norm_num) hd2
          linarith
      have hint_ind : Integrable
          ({ω' : Ω_d | dPlus k ω' ≠ 1}.indicator (fun _ ↦ (1 / 2 : ℝ))) P :=
        (integrable_const (1 / 2 : ℝ)).indicator hE_meas
      have hint_rhs : Integrable (fun ω ↦ 1 - ((dPlus k ω : ℝ))⁻¹) P :=
        (integrable_const (1 : ℝ)).sub (hT_int k hk)
      have h1 := integral_mono_ae hint_ind hint_rhs hpt
      rwa [integral_indicator_const _ hE_meas, smul_eq_mul, mul_comm] at h1
    rw [integral_sub (integrable_const (1 : ℝ)) (hT_int k hk), integral_const, probReal_univ,
      smul_eq_mul, mul_one] at hbound
    linarith
  let Q : Measure Unit := Measure.dirac Unit.unit
  let r : ℕ → Unit → ℝ := fun _ _ ↦ 1
  have henv : IsRandomWeightEnv Q r := unitEnv_isRandomWeightEnv
  have hprob : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, Tendsto (fun k : ℕ ↦
      (P.prod Q).real {ω | 1 - ε ≤ ((dPlus k ω.1 : ℝ) * r (k + 1) ω.2)⁻¹}) atTop (𝓝 1) := by
    intro ε hε
    have heq1_lim : Tendsto (fun k : ℕ ↦ P.real {ω | dPlus k ω = 1}) atTop (𝓝 1) := by
      have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub hne1_zero
      rw [sub_zero] at hsub
      refine hsub.congr fun k ↦ ?_
      have hS : MeasurableSet {ω : Ω_d | dPlus k ω = 1} :=
        (measurableSet_singleton 1).preimage (hRSST.measurable k)
      rw [show {ω : Ω_d | dPlus k ω ≠ 1} = {ω : Ω_d | dPlus k ω = 1}ᶜ from rfl,
        probReal_compl_eq_one_sub hS]
      ring
    have hge (k : ℕ) : P.real {ω | dPlus k ω = 1} ≤
        (P.prod Q).real {ω | 1 - ε ≤ ((dPlus k ω.1 : ℝ) * r (k + 1) ω.2)⁻¹} := by
      have hsub : ({ω₁ : Ω_d | dPlus k ω₁ = 1} ×ˢ (Set.univ : Set Unit)) ⊆
          {ω : Ω_d × Unit | 1 - ε ≤ ((dPlus k ω.1 : ℝ) * r (k + 1) ω.2)⁻¹} := by
        rintro ⟨ω₁, _⟩ ⟨(h1 : dPlus k ω₁ = 1), _⟩
        change 1 - ε ≤ ((dPlus k ω₁ : ℝ) * r (k + 1) ())⁻¹
        simp only [r, h1, Nat.cast_one, mul_one, inv_one]
        linarith [hε.1]
      calc P.real {ω | dPlus k ω = 1}
          = (P.prod Q).real ({ω₁ : Ω_d | dPlus k ω₁ = 1} ×ˢ (Set.univ : Set Unit)) := by
            simp only [Measure.real_def, Measure.prod_prod, measure_univ, mul_one]
        _ ≤ (P.prod Q).real {ω | 1 - ε ≤ ((dPlus k ω.1 : ℝ) * r (k + 1) ω.2)⁻¹} :=
            measureReal_mono hsub
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' heq1_lim tendsto_const_nhds
      (Eventually.of_forall hge) (Eventually.of_forall fun _ ↦ measureReal_le_one)
  obtain ⟨hq4, _⟩ := theorem4_zero_speed_repaired hRSST henv hprob
  refine ⟨hs_eq, ?_, ?_⟩
  · filter_upwards [Measure.ae_ae_of_ae_prod hq4] with ω₁ hω₁
    rw [ae_dirac_iff (by measurability)] at hω₁
    simpa only [rwQuenchedKernel_apply, rsstSimpleConductance_eq] using hω₁
  · rw [hasTreeWalkSpeed_iff, ae_annealedWalkMeasure_iff_ae_quenched _ _ _ _ _
      (measurableSet_tendsto_treeWalkSpeed _)]
    filter_upwards [Measure.ae_ae_of_ae_prod hq4] with ω₁ hω₁
    rw [ae_dirac_iff (by measurability)] at hω₁
    simpa only [hasTreeWalkSpeed_iff, rwQuenchedKernel_apply, rsstSimpleConductance_eq] using hω₁

/-- **Corollary 1 (`\label{cor1}`, unary / `s_T = 1` zero-speed regime):** if `IsRSST P dPlus D`
and `dPlus n ω = 1` eventually `P`-almost surely, then `HasMeanInvOutDegree P dPlus 1` (`s_T = 1`)
and simple symmetric random walk on `RSST` has speed `0` quenched `P`-a.s. and annealed `S`-a.s.
-/
theorem cor1_rsst_unary_zero_speed {Ω_d : Type*} [MeasurableSpace Ω_d]
    {P : Measure Ω_d} [IsProbabilityMeasure P] {dPlus : ℕ → Ω_d → ℕ} {D : ℕ}
    (hRSST : IsRSST P dPlus D) (hevent : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, dPlus n ω = 1) :
    HasMeanInvOutDegree P dPlus 1 ∧
      (∀ᵐ ω₁ ∂P, HasTreeWalkSpeed
        (rwQuenchedKernel (fun ω₁ ↦ rsstAmbientConductance (fun n ↦ dPlus n ω₁) (fun _ _ ↦ 1)) []
          (measurable_rsstAmbientConductance (deg := fun ω₁ n ↦ dPlus n ω₁)
            (w := fun _ _ _ ↦ 1) (fun n ↦ hRSST.measurable n) fun _ _ ↦ measurable_const)
          (fun _ ↦ isLocallyFiniteConductance_rsstAmbient _ _) ω₁) 0) ∧
      HasTreeWalkSpeed
        (annealedWalkMeasure P
          (fun ω₁ ↦ rsstAmbientConductance (fun n ↦ dPlus n ω₁) (fun _ _ ↦ 1)) []
          (measurable_rsstAmbientConductance (deg := fun ω₁ n ↦ dPlus n ω₁)
            (w := fun _ _ _ ↦ 1) (fun n ↦ hRSST.measurable n) fun _ _ ↦ measurable_const)
          (fun _ ↦ isLocallyFiniteConductance_rsstAmbient _ _)) 0 := by
  have hint_d : ∀ n ≥ 1, Integrable (fun ω ↦ ((dPlus n ω : ℝ))⁻¹) P := fun n _ ↦
    Integrable.of_mem_Icc 0 1 ((Measurable.of_discrete.comp (hRSST.measurable n)).inv.aemeasurable)
      ((hRSST.ae_bounds n).mono fun _ hω ↦
        ⟨by positivity, inv_le_one_of_one_le₀ (by exact_mod_cast hω.1)⟩)
  have ht_d : Tendsto (fun n : ℕ ↦ ∫ ω, ((dPlus n ω : ℝ))⁻¹ ∂P) atTop (𝓝 1) := by
    simpa using tendsto_integral_of_dominated_convergence (F := fun n ω ↦ ((dPlus n ω : ℝ))⁻¹)
      (f := fun _ ↦ (1 : ℝ)) (bound := fun _ ↦ (1 : ℝ))
      (fun n ↦ ((Measurable.of_discrete (f := fun d : ℕ ↦ ((d : ℝ))⁻¹)).comp
        (hRSST.measurable n)).aestronglyMeasurable)
      (integrable_const (1 : ℝ))
      (fun n ↦ (hRSST.ae_bounds n).mono fun ω hω ↦ by
        have hnn : (0 : ℝ) ≤ ((dPlus n ω : ℝ))⁻¹ := by positivity
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]
        exact inv_le_one_of_one_le₀ (by exact_mod_cast hω.1))
      (hevent.mono fun ω hω ↦ tendsto_const_nhds.congr' (hω.mono fun n hn ↦ by simp [hn]))
  have hT : HasMeanInvOutDegree P dPlus 1 := hasMeanInvOutDegree_iff.mpr ⟨hint_d, ht_d⟩
  obtain ⟨_, hq, ha⟩ := cor1_rsst_zero_speed_of_one_le hRSST hT le_rfl
  exact ⟨hT, hq, ha⟩

/-- **Remark 7 (`main__1_.tex` lines 230–232):** specializing Theorem 4 to the deterministic line
`dPlus n _ := 1` (`P = Measure.dirac ()`, `s_T = 1`) recovers speed `(1 - s_w) / (1 + s_w)` under
Condition B (`HasCondB.hasCondBPrime`), subsuming Theorem 3. -/
theorem remark7_theoremZ2_subsumes_theoremZ1 {Ω_w : Type*} [MeasurableSpace Ω_w]
    {Q : Measure Ω_w} [IsProbabilityMeasure Q] {r : ℕ → Ω_w → ℝ} {s_w : ℝ}
    (henv : IsRandomWeightEnv Q r) (hB : HasCondB Q r) (hs : HasMeanInvRatio Q r s_w) :
    let P : Measure Unit := Measure.dirac Unit.unit
    let dPlus : ℕ → Unit → ℕ := fun _ _ ↦ 1
    ∃ (hRSST : IsRSST P dPlus 1) (_hB' : HasCondBPrime P Q dPlus r)
      (_hT : HasMeanInvOutDegree P dPlus 1),
      (∀ᵐ ω ∂(P.prod Q), HasTreeWalkSpeed
        (rwQuenchedKernel (rsstAmbientEnvConductance dPlus r) []
          (measurable_rsstAmbientEnvConductance (fun n ↦ hRSST.measurable n)
            (fun _ hn ↦ henv.measurable hn))
          (isLocallyFiniteConductance_rsstAmbientEnv dPlus r) ω)
        ((1 - s_w) / (1 + s_w))) ∧
      HasTreeWalkSpeed
        (annealedWalkMeasure (P.prod Q) (rsstAmbientEnvConductance dPlus r) []
          (measurable_rsstAmbientEnvConductance (fun n ↦ hRSST.measurable n)
            (fun _ hn ↦ henv.measurable hn))
          (isLocallyFiniteConductance_rsstAmbientEnv dPlus r))
        ((1 - s_w) / (1 + s_w)) := by
  intro P dPlus
  have hRSST : IsRSST P dPlus 1 := isRSST_iff.mpr ⟨le_rfl, fun _ ↦ measurable_const,
    iIndepFun_const_prob _, fun _ ↦ Eventually.of_forall fun _ ↦ ⟨le_rfl, le_rfl⟩⟩
  have hB' : HasCondBPrime P Q dPlus r :=
    hB.hasCondBPrime (fun _ _ ↦ Eventually.of_forall fun _ ↦ le_rfl)
  have hT : HasMeanInvOutDegree P dPlus 1 := hasMeanInvOutDegree_iff.mpr
    ⟨fun _ _ ↦ by
      simp only [dPlus, Nat.cast_one, inv_one]; exact integrable_const (μ := P) (1 : ℝ),
      by simp [dPlus]⟩
  have hq := (theorem4_rsst_speed_quenched hRSST henv hB' hT hs).2.2.2
  have ha := theorem4_rsst_speed_annealed hRSST henv hB' hT hs
  rw [one_mul] at hq ha
  exact ⟨hRSST, hB', hT, hq, ha⟩

end Corollary1AndRemark7

/-! ### 5. Remark 8 (`v_{Tw} ≤ v_{BTW}`) and Conjecture 2 (`\label{conj_2}`) -/
section Remark8AndConjecture2

/-- Annealed one-step drift parameter `v_{BTW} = lim_n E_{P × Q}[(1 - s_n) / (1 + s_n)]` with
`s_n = (d_n^+ r_{n+1})⁻¹` (`main__1_.tex` lines 236–237). -/
def HasBPVETOneStepDrift {Ω_d Ω_w : Type*} [MeasurableSpace Ω_d] [MeasurableSpace Ω_w]
    (P : Measure Ω_d) (Q : Measure Ω_w) (dPlus : ℕ → Ω_d → ℕ) (r : ℕ → Ω_w → ℝ)
    (v_BTW : ℝ) : Prop :=
  Tendsto (fun n : ℕ ↦ ∫ ω : Ω_d × Ω_w,
    (1 - ((dPlus n ω.1 : ℝ) * r (n + 1) ω.2)⁻¹) /
      (1 + ((dPlus n ω.1 : ℝ) * r (n + 1) ω.2)⁻¹) ∂(P.prod Q)) atTop (𝓝 v_BTW)

/-- Definitional unfolding of `HasBPVETOneStepDrift`. -/
theorem hasBPVETOneStepDrift_def {Ω_d Ω_w : Type*} [MeasurableSpace Ω_d] [MeasurableSpace Ω_w]
    (P : Measure Ω_d) (Q : Measure Ω_w) (dPlus : ℕ → Ω_d → ℕ) (r : ℕ → Ω_w → ℝ) (v_BTW : ℝ) :
    HasBPVETOneStepDrift P Q dPlus r v_BTW =
      Tendsto (fun n : ℕ ↦ ∫ ω : Ω_d × Ω_w,
        (1 - ((dPlus n ω.1 : ℝ) * r (n + 1) ω.2)⁻¹) /
          (1 + ((dPlus n ω.1 : ℝ) * r (n + 1) ω.2)⁻¹) ∂(P.prod Q)) atTop (𝓝 v_BTW) := by
  rfl

/-- Characterization of `HasBPVETOneStepDrift`. -/
@[simp, grind =]
theorem hasBPVETOneStepDrift_iff {Ω_d Ω_w : Type*} [MeasurableSpace Ω_d] [MeasurableSpace Ω_w]
    {P : Measure Ω_d} {Q : Measure Ω_w} {dPlus : ℕ → Ω_d → ℕ} {r : ℕ → Ω_w → ℝ} {v_BTW : ℝ} :
    HasBPVETOneStepDrift P Q dPlus r v_BTW ↔
      Tendsto (fun n : ℕ ↦ ∫ ω : Ω_d × Ω_w,
        (1 - ((dPlus n ω.1 : ℝ) * r (n + 1) ω.2)⁻¹) /
          (1 + ((dPlus n ω.1 : ℝ) * r (n + 1) ω.2)⁻¹) ∂(P.prod Q)) atTop (𝓝 v_BTW) := Iff.rfl

/-- Supporting-line convexity inequality on `[0, ∞)` for `f(x) = (1 - x) / (1 + x)`:
for all `x ≥ 0` and `m ≥ 0`, `f(m) + f'(m)(x - m) ≤ f(x)`. -/
theorem supporting_line_one_sub_div_one_add {x m : ℝ} (hx : 0 ≤ x) (hm : 0 ≤ m) :
    (1 - m) / (1 + m) - 2 / (1 + m) ^ 2 * (x - m) ≤ (1 - x) / (1 + x) := by
  have hx1 : (1 + x) ≠ 0 := by linarith
  have hm1 : (1 + m) ≠ 0 := by linarith
  have hdiff : (1 - x) / (1 + x) - ((1 - m) / (1 + m) - 2 / (1 + m) ^ 2 * (x - m)) =
      2 * (x - m) ^ 2 / ((1 + x) * (1 + m) ^ 2) := by
    field_simp [hx1, hm1]; ring
  have hnn : 0 ≤ 2 * (x - m) ^ 2 / ((1 + x) * (1 + m) ^ 2) := by positivity
  linarith

/-- **Remark 8 (`main__1_.tex` lines 240–241):** by convexity of `x ↦ (1 - x) / (1 + x)` on
`[0, ∞)` and Jensen's inequality, `v_{Tw} = (1 - s_T * s_w) / (1 + s_T * s_w) ≤ v_{BTW}`. -/
theorem remark8_jensen_vTw_le_vBTw {Ω_d Ω_w : Type*}
    [MeasurableSpace Ω_d] [MeasurableSpace Ω_w]
    {P : Measure Ω_d} [IsProbabilityMeasure P] {Q : Measure Ω_w} [IsProbabilityMeasure Q]
    {dPlus : ℕ → Ω_d → ℕ} {D : ℕ} {r : ℕ → Ω_w → ℝ} {s_T s_w v_BTW : ℝ}
    (hRSST : IsRSST P dPlus D) (henv : IsRandomWeightEnv Q r)
    (hT : HasMeanInvOutDegree P dPlus s_T) (hw : HasMeanInvRatio Q r s_w)
    (hBTW : HasBPVETOneStepDrift P Q dPlus r v_BTW) :
    (1 - s_T * s_w) / (1 + s_T * s_w) ≤ v_BTW := by
  obtain ⟨hint_s, ht_s⟩ := tendsto_integral_inv_outDegree_mul_ratio hT hw
  have hvalid := ae_prod_rsst_env_valid hRSST henv
  let s (n : ℕ) (ω : Ω_d × Ω_w) : ℝ := ((dPlus n ω.1 : ℝ) * r (n + 1) ω.2)⁻¹
  let f (x : ℝ) : ℝ := (1 - x) / (1 + x)
  have hs_int : ∀ n ≥ 1, Integrable (s n) (P.prod Q) := hint_s
  have hs_nn : ∀ n ≥ 1, ∀ᵐ ω ∂(P.prod Q), 0 ≤ s n ω := fun n _ ↦ hvalid.mono fun ω ⟨hd, hr⟩ ↦ by
    dsimp only [s]
    have : (0 : ℝ) ≤ (dPlus n ω.1 : ℝ) := Nat.cast_nonneg _
    have : 0 ≤ r (n + 1) ω.2 := (hr (n + 1) (by omega)).le
    positivity
  have hm_nn : ∀ n ≥ 1, 0 ≤ ∫ ω, s n ω ∂(P.prod Q) := fun n hn ↦ integral_nonneg_of_ae (hs_nn n hn)
  have hint_f : ∀ n ≥ 1, Integrable (fun ω ↦ f (s n ω)) (P.prod Q) := fun n hn ↦ by
    have := hRSST.measurable n; have := henv.measurable (by omega : 1 ≤ n + 1)
    have hmeas : Measurable (fun ω : Ω_d × Ω_w ↦ f (s n ω)) := by dsimp only [f, s]; fun_prop
    refine Integrable.of_mem_Icc (-1) 1 hmeas.aemeasurable ((hs_nn n hn).mono fun ω h0 ↦ ?_)
    have hden : 0 < 1 + s n ω := by linarith
    exact ⟨(le_div_iff₀ hden).mpr (by linarith), (div_le_one hden).mpr (by linarith)⟩
  have hjensen : ∀ n ≥ 1, f (∫ ω, s n ω ∂(P.prod Q)) ≤ ∫ ω, f (s n ω) ∂(P.prod Q) := by
    intro n hn
    set m := ∫ ω, s n ω ∂(P.prod Q)
    have hint_lin : Integrable (fun ω ↦ f m - 2 / (1 + m) ^ 2 * (s n ω - m)) (P.prod Q) :=
      (integrable_const _).sub (((hs_int n hn).sub (integrable_const m)).const_mul _)
    have hpt : ∀ᵐ ω ∂(P.prod Q), f m - 2 / (1 + m) ^ 2 * (s n ω - m) ≤ f (s n ω) :=
      (hs_nn n hn).mono fun ω h0 ↦ supporting_line_one_sub_div_one_add h0 (hm_nn n hn)
    have hint_eq : ∫ ω, (f m - 2 / (1 + m) ^ 2 * (s n ω - m)) ∂(P.prod Q) = f m := by
      have h1 := integral_sub (integrable_const (f m))
        (((hs_int n hn).sub (integrable_const m)).const_mul (2 / (1 + m) ^ 2))
      have h2 := integral_const_mul (2 / (1 + m) ^ 2) (fun ω ↦ s n ω - m) (μ := P.prod Q)
      have h3 := integral_sub (hs_int n hn) (integrable_const m)
      simp only [Pi.sub_apply] at h1 h2 h3
      rw [h1, h2, h3]
      simp only [integral_const, probReal_univ, one_smul]
      change f m - 2 / (1 + m) ^ 2 * (m - m) = f m
      ring
    exact hint_eq.symm.trans_le (integral_mono_ae hint_lin (hint_f n hn) hpt)
  have h0_lim : 0 ≤ s_T * s_w := mul_nonneg hT.nonneg (hw.nonneg henv)
  have hf_lim : Tendsto (fun n : ℕ ↦ f (∫ ω, s n ω ∂(P.prod Q))) atTop
      (𝓝 ((1 - s_T * s_w) / (1 + s_T * s_w))) :=
    (tendsto_const_nhds.sub ht_s).div (tendsto_const_nhds.add ht_s) (by linarith)
  exact le_of_tendsto_of_tendsto hf_lim hBTW ((eventually_ge_atTop 1).mono fun n hn ↦ hjensen n hn)

/-- **Conjecture 2 (`\label{conj_2}`, `main__1_.tex` lines 245–247):**
Under Condition B$'$, the RWRE on `BPVETw` has an almost-sure speed `v ∈ [v_{Tw}, v_{BTW}]`,
with `v = v_{BTW}` when `Var(d_n^+) → 0` and `v < v_{BTW}` when `0 < liminf_n Var(d_n^+)`. -/
def BPVETSpeedBoundsConjecture.{u} : Prop :=
  ∀ {Ω_w : Type u} [MeasurableSpace Ω_w] (μ : ℕ → Measure ℕ) [∀ n, IsProbabilityMeasure (μ n)]
    (D : ℕ) (Q : Measure Ω_w) [IsProbabilityMeasure Q] (r : ℕ → Ω_w → ℝ) (s_T s_w v_BTW : ℝ),
    HasBoundedOffspringSupport μ D → IsRandomWeightEnv Q r →
    HasCondBPrime (bpvetTreeMeasure μ) Q (fun n ω ↦ ω (List.replicate n 0)) r →
    HasMeanInvOutDegree (bpvetTreeMeasure μ) (fun n ω ↦ ω (List.replicate n 0)) s_T →
    HasMeanInvRatio Q r s_w →
    HasBPVETOneStepDrift (bpvetTreeMeasure μ) Q (fun n ω ↦ ω (List.replicate n 0)) r v_BTW →
    ∃ v : ℝ, v ∈ Set.Icc ((1 - s_T * s_w) / (1 + s_T * s_w)) v_BTW ∧
      (∀ᵐ ω ∂((bpvetTreeMeasure μ).prod Q), HasTreeWalkSpeed
        ((markovChainLaw (Measure.dirac (aliveRoot ω.1))
          (infConductanceKernel (bpvetLevelConductance ω.1 (halfLineEdgeWeights r ω.2)))).map
            (fun x n ↦ (x n).1)) v) ∧
      (Tendsto (fun n : ℕ ↦ variance (fun ω : List ℕ → ℕ ↦ (ω (List.replicate n 0) : ℝ))
        (bpvetTreeMeasure μ)) atTop (𝓝 0) → v = v_BTW) ∧
      (0 < Filter.liminf (fun n : ℕ ↦ variance (fun ω : List ℕ → ℕ ↦ (ω (List.replicate n 0) : ℝ))
        (bpvetTreeMeasure μ)) atTop → v < v_BTW)

/-- Definitional unfolding of `BPVETSpeedBoundsConjecture`. -/
theorem bpvetSpeedBoundsConjecture_def.{u} :
    BPVETSpeedBoundsConjecture.{u} =
      (∀ {Ω_w : Type u} [MeasurableSpace Ω_w] (μ : ℕ → Measure ℕ)
        [∀ n, IsProbabilityMeasure (μ n)] (D : ℕ) (Q : Measure Ω_w) [IsProbabilityMeasure Q]
        (r : ℕ → Ω_w → ℝ) (s_T s_w v_BTW : ℝ),
        HasBoundedOffspringSupport μ D → IsRandomWeightEnv Q r →
        HasCondBPrime (bpvetTreeMeasure μ) Q (fun n ω ↦ ω (List.replicate n 0)) r →
        HasMeanInvOutDegree (bpvetTreeMeasure μ) (fun n ω ↦ ω (List.replicate n 0)) s_T →
        HasMeanInvRatio Q r s_w →
        HasBPVETOneStepDrift (bpvetTreeMeasure μ) Q (fun n ω ↦ ω (List.replicate n 0)) r v_BTW →
        ∃ v : ℝ, v ∈ Set.Icc ((1 - s_T * s_w) / (1 + s_T * s_w)) v_BTW ∧
          (∀ᵐ ω ∂((bpvetTreeMeasure μ).prod Q), HasTreeWalkSpeed
            ((markovChainLaw (Measure.dirac (aliveRoot ω.1))
              (infConductanceKernel
                (bpvetLevelConductance ω.1 (halfLineEdgeWeights r ω.2)))).map
              (fun x n ↦ (x n).1)) v) ∧
          (Tendsto (fun n : ℕ ↦ variance (fun ω : List ℕ → ℕ ↦ (ω (List.replicate n 0) : ℝ))
            (bpvetTreeMeasure μ)) atTop (𝓝 0) → v = v_BTW) ∧
          (0 < Filter.liminf (fun n : ℕ ↦
            variance (fun ω : List ℕ → ℕ ↦ (ω (List.replicate n 0) : ℝ))
              (bpvetTreeMeasure μ)) atTop → v < v_BTW)) := by
  rfl

end Remark8AndConjecture2

/-! ### 6. Non-Degenerate Joint-Hypothesis Witnesses (`theorem3_witness`, `theorem4_witness`) -/
section NonDegenerateWitnesses

/-- Non-degenerate product measure for witnesses: `r_n ∈ {2, 4}` independently with fair coin. -/
noncomputable def witnessEnvMeasure : Measure (ℕ → ℝ) :=
  twoPointEnvMeasure (fun _ ↦ (2 : ℝ)) (fun _ ↦ (4 : ℝ))
    (fun _ ↦ (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval))

/-- Definitional unfolding of `witnessEnvMeasure`. -/
theorem witnessEnvMeasure_def : witnessEnvMeasure =
    twoPointEnvMeasure (fun _ ↦ (2 : ℝ)) (fun _ ↦ (4 : ℝ))
      (fun _ ↦ (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval)) := by
  rfl

instance instIsProbabilityMeasureWitnessEnv : IsProbabilityMeasure witnessEnvMeasure := by
  rw [witnessEnvMeasure_def]; infer_instance

/-- Non-degenerate product measure for random tree out-degrees: `dPlus n ∈ {2, 3}`
independently with fair coin. -/
noncomputable def witnessTreeMeasure : Measure (ℕ → ℕ) :=
  Measure.infinitePi fun _ : ℕ ↦
    bernoulliMeasure (2 : ℕ) (3 : ℕ) (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval)

/-- Definitional unfolding of `witnessTreeMeasure`. -/
theorem witnessTreeMeasure_def : witnessTreeMeasure =
    Measure.infinitePi fun _ : ℕ ↦
      bernoulliMeasure (2 : ℕ) (3 : ℕ) (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) := by
  rfl

instance instIsProbabilityMeasureWitnessTree : IsProbabilityMeasure witnessTreeMeasure := by
  rw [witnessTreeMeasure_def]; infer_instance

private lemma witnessEnv_props :
    let Q := witnessEnvMeasure
    let r : ℕ → (ℕ → ℝ) → ℝ := fun n ω ↦ ω n
    IsRandomWeightEnv Q r ∧ HasCondB Q r ∧ HasMeanInvRatio Q r (3 / 8) ∧
      (∀ n ≥ 1, ∀ᵐ ω ∂Q, 2 ≤ r n ω) ∧ 0 < Q {ω | r 1 ω = 2} ∧ 0 < Q {ω | r 1 ω = 4} := by
  intro Q r
  let p₀ : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hQ : Q = twoPointEnvMeasure (fun _ ↦ (2 : ℝ)) (fun _ ↦ (4 : ℝ)) (fun _ ↦ p₀) :=
    witnessEnvMeasure_def
  have henv : IsRandomWeightEnv Q r := by
    rw [hQ]; exact isRandomWeightEnv_twoPointEnv (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num)
  have hge2 : ∀ n ≥ 1, ∀ᵐ ω ∂Q, 2 ≤ r n ω := fun n _ ↦ by
    have hlaw := hasLaw_coord_twoPointEnv (fun _ ↦ (2 : ℝ)) (fun _ ↦ (4 : ℝ)) (fun _ ↦ p₀) n
    have hS : MeasurableSet {x : ℝ | ¬ (2 ≤ x)} :=
      (measurableSet_le measurable_const measurable_id).compl
    rw [ae_iff, hQ, show {ω : ℕ → ℝ | ¬ (2 ≤ r n ω)} =
        (fun ω : ℕ → ℝ ↦ ω n) ⁻¹' {x : ℝ | ¬ (2 ≤ x)} from rfl,
      ← Measure.map_apply (measurable_pi_apply n) hS, hlaw.map_eq,
      bernoulliMeasure_apply_of_notMem_of_notMem _ hS (by simp) (by norm_num)]
  have hB : HasCondB Q r :=
    hasCondB_iff.mpr ⟨fun _ ↦ 2, 2, one_lt_two, fun _ _ ↦ zero_lt_two, tendsto_const_nhds, hge2⟩
  have hw : HasMeanInvRatio Q r (3 / 8) :=
    hasMeanInvRatio_iff.mpr ⟨fun n _ ↦ by
      rw [hQ]; exact integrable_comp_twoPointEnv _ _ _ n measurable_inv, by
      have hint (n : ℕ) : ∫ ω, (r n ω)⁻¹ ∂Q = 3 / 8 := by
        rw [hQ, integral_comp_twoPointEnv _ _ _ n measurable_inv]; norm_num [p₀]
      simp [hint]⟩
  have hlaw1 := hasLaw_coord_twoPointEnv (fun _ ↦ (2 : ℝ)) (fun _ ↦ (4 : ℝ)) (fun _ ↦ p₀) 1
  have hpos2 : 0 < Q {ω | r 1 ω = 2} := by
    rw [hQ, show {ω : ℕ → ℝ | r 1 ω = 2} = (fun ω : ℕ → ℝ ↦ ω 1) ⁻¹' {(2 : ℝ)} from rfl,
      ← Measure.map_apply (measurable_pi_apply 1) (measurableSet_singleton _), hlaw1.map_eq,
      bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton _) (by simp) (by norm_num),
      ENNReal.coe_pos, ← NNReal.coe_pos]
    simp only [unitInterval.coe_toNNReal]; norm_num [p₀]
  have hpos4 : 0 < Q {ω | r 1 ω = 4} := by
    rw [hQ, show {ω : ℕ → ℝ | r 1 ω = 4} = (fun ω : ℕ → ℝ ↦ ω 1) ⁻¹' {(4 : ℝ)} from rfl,
      ← Measure.map_apply (measurable_pi_apply 1) (measurableSet_singleton _), hlaw1.map_eq,
      bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton _) (by norm_num) (by simp),
      ENNReal.coe_pos, ← NNReal.coe_pos]
    simp only [unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]; norm_num [p₀]
  exact ⟨henv, hB, hw, hge2, hpos2, hpos4⟩

/-- **Non-degenerate witness for Theorem 3 (`\label{theoremZ1}`):**
`r_n ∈ {2, 4}` i.i.d. fair coin satisfies `IsRandomWeightEnv`, `HasCondB`, and
`HasMeanInvRatio Q r (3 / 8)` with non-degenerate support and positive speed `v_L = 5 / 11`. -/
theorem theorem3_witness :
    let Q := witnessEnvMeasure
    let r : ℕ → (ℕ → ℝ) → ℝ := fun n ω ↦ ω n
    ∃ henv : IsRandomWeightEnv Q r, HasCondB Q r ∧ HasMeanInvRatio Q r (3 / 8) ∧
      0 < Q {ω | r 1 ω = 2} ∧ 0 < Q {ω | r 1 ω = 4} ∧
      (∀ᵐ ω ∂Q,
        HasHalfLineSpeed (halfLineQuenchedKernel r (fun _ hn ↦ henv.measurable hn) ω) (5 / 11)) ∧
      HasHalfLineSpeed (halfLineAnnealedMeasure Q r fun _ hn ↦ henv.measurable hn) (5 / 11) := by
  intro Q r
  obtain ⟨henv, hB, hw, _, hpos2, hpos4⟩ := witnessEnv_props
  have hq := (theorem3_quenched henv hB hw).2.2.2
  have ha := theorem3_annealed henv hB hw
  rw [show (1 - (3 / 8 : ℝ)) / (1 + (3 / 8 : ℝ)) = 5 / 11 by norm_num] at hq ha
  exact ⟨henv, hB, hw, hpos2, hpos4, hq, ha⟩

/-- **Non-degenerate joint witness for Theorem 4 (`\label{theoremZ2}`):**
`dPlus n ∈ {2, 3}` and `r_n ∈ {2, 4}` i.i.d. fair coins satisfy `IsRSST`, `IsRandomWeightEnv`,
`HasCondBPrime`, `HasMeanInvOutDegree _ _ (5 / 12)`, and `HasMeanInvRatio _ _ (3 / 8)` with
non-degenerate support and positive quenched and annealed speed `v_{Tw} = 27 / 37`. -/
theorem theorem4_witness :
    let P := witnessTreeMeasure
    let dPlus : ℕ → (ℕ → ℕ) → ℕ := fun n ω ↦ ω n
    let Q := witnessEnvMeasure
    let r : ℕ → (ℕ → ℝ) → ℝ := fun n ω ↦ ω n
    ∃ (hRSST : IsRSST P dPlus 3) (henv : IsRandomWeightEnv Q r),
      HasCondBPrime P Q dPlus r ∧ HasMeanInvOutDegree P dPlus (5 / 12) ∧
      HasMeanInvRatio Q r (3 / 8) ∧ 0 < P {ω | dPlus 1 ω = 2} ∧ 0 < P {ω | dPlus 1 ω = 3} ∧
      0 < Q {ω | r 1 ω = 2} ∧ 0 < Q {ω | r 1 ω = 4} ∧
      (∀ᵐ ω ∂(P.prod Q), HasTreeWalkSpeed (rwQuenchedKernel (rsstAmbientEnvConductance dPlus r) []
        (measurable_rsstAmbientEnvConductance (fun n ↦ hRSST.measurable n)
          (fun _ hn ↦ henv.measurable hn))
        (isLocallyFiniteConductance_rsstAmbientEnv dPlus r) ω) (27 / 37)) ∧
      HasTreeWalkSpeed (annealedWalkMeasure (P.prod Q) (rsstAmbientEnvConductance dPlus r) []
        (measurable_rsstAmbientEnvConductance (fun n ↦ hRSST.measurable n)
          (fun _ hn ↦ henv.measurable hn))
        (isLocallyFiniteConductance_rsstAmbientEnv dPlus r)) (27 / 37) := by
  intro P dPlus Q r
  let p₀ : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hP : P = Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure (2 : ℕ) (3 : ℕ) p₀ :=
    witnessTreeMeasure_def
  obtain ⟨henv, _, hw, hr_ge2, hr2, hr4⟩ := witnessEnv_props
  have hlaw_d (n : ℕ) :
      HasLaw (fun ω : ℕ → ℕ ↦ ω n) (bernoulliMeasure (2 : ℕ) (3 : ℕ) p₀) P :=
    ⟨(measurable_pi_apply n).aemeasurable, by
      rw [hP]; exact (measurePreserving_eval_infinitePi
        (fun _ : ℕ ↦ bernoulliMeasure (2 : ℕ) (3 : ℕ) p₀) n).map_eq⟩
  have hd_bounds : ∀ n, ∀ᵐ ω ∂P, 2 ≤ dPlus n ω ∧ dPlus n ω ≤ 3 := fun n ↦ by
    rw [ae_iff, show {ω : ℕ → ℕ | ¬ (2 ≤ dPlus n ω ∧ dPlus n ω ≤ 3)} =
        (fun ω : ℕ → ℕ ↦ ω n) ⁻¹' {d : ℕ | ¬ (2 ≤ d ∧ d ≤ 3)} from rfl,
      ← Measure.map_apply (measurable_pi_apply n) MeasurableSet.of_discrete, (hlaw_d n).map_eq,
      bernoulliMeasure_apply_of_notMem_of_notMem _ MeasurableSet.of_discrete (by simp) (by simp)]
  have hRSST : IsRSST P dPlus 3 := isRSST_iff.mpr ⟨by omega, fun n ↦ measurable_pi_apply n, by
    rw [hP]
    exact iIndepFun_infinitePi (P := fun _ : ℕ ↦ bernoulliMeasure (2 : ℕ) (3 : ℕ) p₀)
      (X := fun _ x ↦ x) fun _ ↦ measurable_id,
    fun n ↦ (hd_bounds n).mono fun _ h ↦ ⟨by omega, h.2⟩⟩
  have hT : HasMeanInvOutDegree P dPlus (5 / 12) :=
    hasMeanInvOutDegree_iff.mpr ⟨fun n _ ↦ Integrable.of_mem_Icc 0 1
      ((Measurable.of_discrete.comp (hRSST.measurable n)).inv.aemeasurable)
      ((hRSST.ae_bounds n).mono fun _ h ↦
        ⟨by positivity, inv_le_one_of_one_le₀ (by exact_mod_cast h.1)⟩), by
      have hint (n : ℕ) : ∫ ω, ((dPlus n ω : ℝ))⁻¹ ∂P = 5 / 12 := by
        change ∫ ω, ((fun d : ℕ ↦ ((d : ℝ))⁻¹) ∘ fun ω : ℕ → ℕ ↦ ω n) ω ∂P = 5 / 12
        rw [(hlaw_d n).integral_comp (Measurable.of_discrete.aestronglyMeasurable),
          integral_bernoulliMeasure]; norm_num [p₀]
      simp [hint]⟩
  have hB' : HasCondBPrime P Q dPlus r := hasCondBPrime_iff.mpr ⟨fun _ ↦ 4, 4, by norm_num,
    fun _ _ ↦ by norm_num, tendsto_const_nhds, fun k hk ↦ by
      filter_upwards [MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
          ((hd_bounds k).mono fun _ h ↦ h.1),
        MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
          (hr_ge2 (k + 1) (by omega))] with ω h1 h2
      have : (2 : ℝ) ≤ (dPlus k ω.1 : ℝ) := by exact_mod_cast h1
      nlinarith⟩
  have hd2 : 0 < P {ω | dPlus 1 ω = 2} := by
    rw [show {ω : ℕ → ℕ | dPlus 1 ω = 2} = (fun ω : ℕ → ℕ ↦ ω 1) ⁻¹' {(2 : ℕ)} from rfl,
      ← Measure.map_apply (measurable_pi_apply 1) (measurableSet_singleton _), (hlaw_d 1).map_eq,
      bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton _) (by simp) (by simp),
      ENNReal.coe_pos, ← NNReal.coe_pos]
    simp only [unitInterval.coe_toNNReal]; norm_num [p₀]
  have hd3 : 0 < P {ω | dPlus 1 ω = 3} := by
    rw [show {ω : ℕ → ℕ | dPlus 1 ω = 3} = (fun ω : ℕ → ℕ ↦ ω 1) ⁻¹' {(3 : ℕ)} from rfl,
      ← Measure.map_apply (measurable_pi_apply 1) (measurableSet_singleton _), (hlaw_d 1).map_eq,
      bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton _) (by simp) (by simp),
      ENNReal.coe_pos, ← NNReal.coe_pos]
    simp only [unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]; norm_num [p₀]
  have hq := (theorem4_rsst_speed_quenched hRSST henv hB' hT hw).2.2.2
  have ha := theorem4_rsst_speed_annealed hRSST henv hB' hT hw
  rw [show (1 - (5 / 12 : ℝ) * (3 / 8 : ℝ)) / (1 + (5 / 12 : ℝ) * (3 / 8 : ℝ)) = 27 / 37 by
    norm_num] at hq ha
  exact ⟨hRSST, henv, hB', hT, hw, hd2, hd3, hr2, hr4, hq, ha⟩

end NonDegenerateWitnesses

end Papers.arxiv_2609_30648
