module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Forré, "Type-II Error Bounds for
   Test Supermartingales from Lower-Tail Hypotheses", arXiv:2609.27766 (v1),
   https://arxiv.org/abs/2609.27766. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_27766.MasterPrinciple
public import Papers.arxiv_2609_27766.ObservableRung
public import Papers.arxiv_2609_27766.RungFive
public import Papers.arxiv_2609_27766.RungFour
public import Papers.arxiv_2609_27766.RungFourPrime
public import Papers.arxiv_2609_27766.RungOne
public import Papers.arxiv_2609_27766.RungSix
public import Papers.arxiv_2609_27766.RungThree
public import Papers.arxiv_2609_27766.RungTwo
public import Papers.arxiv_2609_27766.RungTwoDoublePrime

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Function.ConditionalLExpectation
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Non-Implication Counterexamples, Source-Repair Witnesses, and Non-Vacuity

This module formalizes the non-implication counterexamples of Remark `rem:notachain` and Lemma
`lem:implications`(c), (f), (g), compiling counterexamples for the two minor source issues
documented in `## Formalization Notes` of `README.md`, and an intended-domain joint non-vacuity
witness for Patrick Forré, *Type-II Error Bounds for Test Supermartingales from Lower-Tail
Hypotheses* (`arXiv:2609.27766v1`):

1. **Non-implication counterexamples** (`rem:notachain`, `lem:implications`(c), (f), (g)):
   * `pareto_subgaussian_not_freedman_crashTwo_tiltvar`: Pareto-type heavy upper tail
     `P₁(L_n - c_n > x) = (1 + x)^{-2}` on `(0, ∞)` satisfies `IsDriftCertificate` and
     `IsSubGaussianHyp` with `σ² = 0`, yet fails `IsFreedmanHyp`, `IsCrashTwoHyp`, and
     `IsTiltedVarianceHyp`.
   * `logSqTail_subgaussian_not_crash`: winning-side tail `e / (x log² x)` on `[e, ∞)` has finite
     mean and satisfies `IsDriftCertificate` and `IsSubGaussianHyp` with `σ² = 0`, yet fails
     `IsCrashHyp` at every admissible exponent `p ∈ (1, 2]`.
   * `shiftedExp_crash_not_subgaussian_freedman`: shifted exponential crash tail
     `L_n = (1 / a + ε) - X` with `X ~ Exp(a)` satisfies `IsDriftCertificate`, `IsCrashHyp` at
     `p = 2`, and `IsCrashTwoHyp`, yet fails `IsSubGaussianHyp` and `IsFreedmanHyp`.
   * `expOne_tiltvar_not_bounded`: `L_n ~ Exp(1)` satisfies `IsDriftCertificate` and
     `IsTiltedVarianceHyp` with `sMax = ⊤` and `v_n ≡ 1`, yet fails `IsBoundedLogHyp`.
2. **Source-repair counterexamples** (all standing assumptions satisfied under standard Lean
axioms):
   * `counterexample_rung1_kappa_neg`: genuine i.i.d. Bernoulli likelihood-ratio betting sequence
     satisfying `IsLocallyAbsCont`, `IsBettingSequence`, `IsDriftCertificate`, and `IsCramerHyp`
     with `rung1Kappa ρ (1 / 2) c n ω < 0` everywhere (`cor:rung1`, `rem:jensenfloor`).
   * `counterexample_master_interior_tilt_no_right_cont`: genuine i.i.d. Bernoulli
     likelihood-ratio betting sequence with aggregate `Ψ 4` satisfying every hypothesis of
     `thm:master`(c) except right-continuity at `0`, admitting a unique interior critical point
     `sStar > 0` where `sStar * Δ - (Ψ 4 sStar).toReal < 0` and `rateFun ⊤ (Ψ 4) Δ = 0`.
3. **Intended-domain joint non-vacuity witness**:
   * `intendedDomain_nonvacuity_witness`: simultaneous satisfaction of `IsLocallyAbsCont`,
     `IsBettingSequence`, `IsDriftCertificate`, `IsBoundedLogHyp`, `IsIIDIncHyp`, `IsCeilingHyp`,
     positive deviation `0 < Δ_4`, and the anytime-valid type-I guarantee `P₀(τ_{1/2} < ∞) ≤ 1/2`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2609_27766

/-! ### Shared i.i.d. helpers -/

section IIDHelpers

private lemma eq_const_of_measurable_bot {Ω α : Type*} [Nonempty Ω] [MeasurableSpace α]
    [MeasurableSingletonClass α] {f : Ω → α} (hf : Measurable[⊥] f) :
    ∃ c : α, ∀ ω : Ω, f ω = c := by
  obtain ⟨ω₀⟩ := ‹Nonempty Ω›
  refine ⟨f ω₀, fun ω ↦ ?_⟩
  have hmem : ω₀ ∈ f ⁻¹' {f ω₀} := rfl
  rcases MeasurableSpace.measurableSet_bot_iff.mp (hf (measurableSet_singleton (f ω₀))) with
    h | h
  · exact False.elim (Set.notMem_empty _ (h ▸ hmem))
  · exact (Set.ext_iff.mp h ω).mpr trivial

private lemma iid_indep_coord {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳}
    [IsProbabilityMeasure μ] (n : ℕ) :
    Indep (MeasurableSpace.comap (fun ω : ℕ → 𝒳 ↦ ω n) inferInstance)
      (iidFiltration 𝒳 n) (iidMeasure μ) := by
  have hpi : iIndep
      (fun k : ℕ ↦ MeasurableSpace.comap (fun ω : ℕ → 𝒳 ↦ ω k) inferInstance)
      (iidMeasure μ) := by
    rw [iidMeasure_def]
    exact iIndepFun_infinitePi (P := fun _ : ℕ ↦ μ) (X := fun _ x ↦ x) fun _ ↦ measurable_id
  simpa [iidFiltration_apply, iSup_singleton] using indep_iSup_of_disjoint
    (fun k ↦ (measurable_pi_apply k).comap_le) hpi
    (by simp [Set.disjoint_singleton_left] : Disjoint ({n} : Set ℕ) {k : ℕ | k < n})

private lemma iid_map_coord {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳}
    [IsProbabilityMeasure μ] (n : ℕ) :
    (iidMeasure μ).map (fun ω : ℕ → 𝒳 ↦ ω n) = μ := by
  rw [iidMeasure_def]
  exact Measure.infinitePi_map_eval (fun _ : ℕ ↦ μ) n

private lemma iid_condLExp_eq_const {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳}
    [IsProbabilityMeasure μ] {g : 𝒳 → ℝ≥0∞} (hg : Measurable g) (n : ℕ) :
    (iidMeasure μ)⁻[fun ω ↦ g (ω n) | iidFiltration 𝒳 n] =ᵐ[iidMeasure μ]
      fun _ ↦ ∫⁻ x, g x ∂μ := by
  refine (ae_eq_condLExp ((iidFiltration 𝒳).le n) (iidMeasure μ)
    (fun ω ↦ g (ω n)) measurable_const fun A hA ↦ ?_).symm
  rw [setLIntegral_const, ← lintegral_indicator ((iidFiltration 𝒳).le n A hA)]
  have hmul := lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace
    (measurable_pi_apply n).comap_le ((iidFiltration 𝒳).le n) (iid_indep_coord (μ := μ) n)
    (hg.comp (Measurable.of_comap_le le_rfl))
    ((measurable_const (a := (1 : ℝ≥0∞))).indicator hA)
  have h_ind : A.indicator (fun ω : ℕ → 𝒳 ↦ g (ω n)) =
      fun ω ↦ (g ∘ fun f : ℕ → 𝒳 ↦ f n) ω * A.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω := by
    ext ω; by_cases hω : ω ∈ A <;> simp [hω]
  have hmap : ∫⁻ x, g x ∂μ = ∫⁻ ω, (g ∘ fun f : ℕ → 𝒳 ↦ f n) ω ∂iidMeasure μ := by
    conv_lhs => rw [← iid_map_coord (μ := μ) n]
    exact lintegral_map hg (measurable_pi_apply (X := fun _ : ℕ ↦ 𝒳) n)
  rw [h_ind, hmul, show A.indicator (fun _ ↦ (1 : ℝ≥0∞)) = A.indicator 1 from rfl,
    lintegral_indicator_one ((iidFiltration 𝒳).le n A hA), hmap, mul_comm]

private lemma iid_not_condLExp_le_ofReal {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳}
    [IsProbabilityMeasure μ] {g : 𝒳 → ℝ≥0∞} (hg : Measurable g) (htop : ∫⁻ x, g x ∂μ = ⊤)
    (f : (ℕ → 𝒳) → ℝ) (n : ℕ) :
    ¬ (iidMeasure μ)⁻[fun ω ↦ g (ω n) | iidFiltration 𝒳 n] ≤ᵐ[iidMeasure μ]
      fun ω ↦ ENNReal.ofReal (f ω) := by
  intro hle
  have : (ae (iidMeasure μ)).NeBot := ae_neBot.mpr (IsProbabilityMeasure.ne_zero _)
  obtain ⟨ω, h1, h2⟩ := ((iid_condLExp_eq_const (μ := μ) hg n).and hle).exists
  rw [h1, htop] at h2
  exact (not_lt_of_ge h2) ENNReal.ofReal_lt_top

private lemma iid_condLogLaw_ae_eq {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳}
    [IsProbabilityMeasure μ] {L : 𝒳 → ℝ} (hL : Measurable L) (n : ℕ) :
    condLogLaw (fun k ω ↦ ENNReal.ofReal (Real.exp (L (ω k)))) (iidFiltration 𝒳)
      (iidMeasure μ) n =ᵐ[iidMeasure μ] fun _ ↦ μ.map L := by
  let P := iidMeasure μ
  let ℱ := iidFiltration 𝒳
  let E : ℕ → (ℕ → 𝒳) → ℝ≥0∞ := fun k ω ↦ ENNReal.ofReal (Real.exp (L (ω k)))
  have hm : ℱ n ≤ (inferInstance : MeasurableSpace (ℕ → 𝒳)) := ℱ.le n
  have hL_eq : logIncrementReal E n = fun ω ↦ L (ω n) := by
    ext ω
    rw [logIncrementReal_eq_real_log (ENNReal.ofReal_pos.mpr (Real.exp_pos _))
      ENNReal.ofReal_lt_top, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]
  have hLn_meas : Measurable (logIncrementReal E n) := by
    rw [hL_eq]; exact hL.comp (measurable_pi_apply n)
  have hid : @Measurable (ℕ → 𝒳) (ℕ → 𝒳) inferInstance (ℱ n) id := measurable_id'' hm
  have : IsProbabilityMeasure (μ.map L) :=
    (Measure.isProbabilityMeasure_map_iff hL.aemeasurable).mpr inferInstance
  let κ : Kernel[ℱ n, inferInstance] (ℕ → 𝒳) ℝ :=
    @Kernel.const (ℕ → 𝒳) ℝ (ℱ n) inferInstance (μ.map L)
  have hcomp : @Measure.map (ℕ → 𝒳) ((ℕ → 𝒳) × ℝ) inferInstance ((ℱ n).prod inferInstance)
      (fun ω ↦ (id ω, logIncrementReal E n ω)) P =
      (@Measure.map (ℕ → 𝒳) (ℕ → 𝒳) inferInstance (ℱ n) id P) ⊗ₘ κ := by
    dsimp [κ]
    rw [Measure.compProd_const]
    have : IsFiniteMeasure (@Measure.map (ℕ → 𝒳) (ℕ → 𝒳) inferInstance (ℱ n) id P) :=
      @Measure.isFiniteMeasure_map (ℕ → 𝒳) (ℕ → 𝒳) (ℱ n) inferInstance P _ id
    refine (@Measure.prod_eq (ℕ → 𝒳) ℝ (ℱ n) inferInstance _ _ _ _ _ fun A B hA hB ↦ ?_).symm
    have hpair : @Measurable (ℕ → 𝒳) ((ℕ → 𝒳) × ℝ) inferInstance ((ℱ n).prod inferInstance)
        (fun ω ↦ (ω, logIncrementReal E n ω)) := hid.prodMk hLn_meas
    rw [@Measure.map_apply (ℕ → 𝒳) ((ℕ → 𝒳) × ℝ) inferInstance ((ℱ n).prod inferInstance)
      P _ hpair (A ×ˢ B) (hA.prod hB),
      @Measure.map_apply (ℕ → 𝒳) (ℕ → 𝒳) inferInstance (ℱ n) P id hid A hA,
      Measure.map_apply hL hB]
    have hpre : (fun ω ↦ (ω, logIncrementReal E n ω)) ⁻¹' (A ×ˢ B) =
        ((fun ω : ℕ → 𝒳 ↦ ω n) ⁻¹' (L ⁻¹' B)) ∩ A := by
      ext ω; simp [hL_eq, and_comm]
    rw [hpre]
    have hind := iid_indep_coord (μ := μ) n
    have hB_comap : MeasurableSet[MeasurableSpace.comap (fun ω : ℕ → 𝒳 ↦ ω n) inferInstance]
        ((fun ω : ℕ → 𝒳 ↦ ω n) ⁻¹' (L ⁻¹' B)) := ⟨L ⁻¹' B, hL hB, rfl⟩
    rw [(Indep_iff _ _ _).mp hind _ _ hB_comap hA, mul_comm,
      ← Measure.map_apply (measurable_pi_apply n) (hL hB), iid_map_coord (μ := μ) n]
    rfl
  have hae_trim : condLogLaw E ℱ P n =ᵐ[@Measure.map (ℕ → 𝒳) (ℕ → 𝒳) inferInstance (ℱ n) id P]
      κ := by
    rw [condLogLaw_def]
    exact @ProbabilityTheory.condDistrib_ae_eq_of_measure_eq_compProd (ℕ → 𝒳) (ℕ → 𝒳) ℝ
      inferInstance inferInstance inferInstance inferInstance P _ _ _ (ℱ n)
      (@Measurable.aemeasurable (ℕ → 𝒳) (ℕ → 𝒳) inferInstance (ℱ n) id P hid)
      hLn_meas.aemeasurable κ _ hcomp
  rw [← trim_eq_map hm] at hae_trim
  exact ae_of_ae_trim hm hae_trim

private lemma iid_exp_isDriftCertificate_of_ae_nonneg {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hnn : ∀ᵐ x ∂μ, 0 ≤ x) :
    IsDriftCertificate (fun n ω ↦ ENNReal.ofReal (Real.exp (ω n))) (fun _ _ ↦ 0)
      (iidFiltration ℝ) (iidMeasure μ) := by
  let P := iidMeasure μ
  let ℱ := iidFiltration ℝ
  let E : ℕ → (ℕ → ℝ) → ℝ≥0∞ := fun n ω ↦ ENNReal.ofReal (Real.exp (ω n))
  let c : ℕ → (ℕ → ℝ) → ℝ := fun _ _ ↦ 0
  have hneg0 : ∀ n, logExcessNeg E c n =ᵐ[P] 0 := fun n ↦ by
    have hnn_n : ∀ᵐ ω ∂P, 0 ≤ ω n := by
      have hmap := iid_map_coord (μ := μ) n
      rw [← hmap] at hnn
      exact ae_of_ae_map (measurable_pi_apply n).aemeasurable hnn
    filter_upwards [hnn_n] with ω hω
    rw [logExcessNeg_def, logIncrement_eq_coe_logIncrementReal
      (ENNReal.ofReal_pos.mpr (Real.exp_pos _)) ENNReal.ofReal_lt_top,
      logIncrementReal_eq_real_log (ENNReal.ofReal_pos.mpr (Real.exp_pos _))
      ENNReal.ofReal_lt_top, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]
    simp [c, hω]
  refine isDriftCertificate_iff.mpr ⟨fun _ ↦ measurable_const, fun n ↦ ?_, fun n ↦ ?_⟩
  · have hc0 : P⁻[logExcessNeg E c n | ℱ n] =ᵐ[P] 0 :=
      (condLExp_congr_ae (hneg0 n)).trans (by rw [condLExp_zero P])
    filter_upwards [hc0] with ω hω; rw [hω]; simp
  · have hc0 : P⁻[logExcessNeg E c n | ℱ n] =ᵐ[P] 0 :=
      (condLExp_congr_ae (hneg0 n)).trans (by rw [condLExp_zero P])
    filter_upwards [hc0] with ω hω; rw [hω]; exact bot_le

private lemma iid_exp_isSubGaussian_zero_of_ae_nonneg {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hnn : ∀ᵐ x ∂μ, 0 ≤ x) :
    IsSubGaussianHyp (fun n ω ↦ ENNReal.ofReal (Real.exp (ω n))) (fun _ _ ↦ 0) (fun _ _ ↦ 0)
      (iidFiltration ℝ) (iidMeasure μ) := by
  let P := iidMeasure μ
  let ℱ := iidFiltration ℝ
  let E : ℕ → (ℕ → ℝ) → ℝ≥0∞ := fun n ω ↦ ENNReal.ofReal (Real.exp (ω n))
  let c : ℕ → (ℕ → ℝ) → ℝ := fun _ _ ↦ 0
  have hE_meas : ∀ n, Measurable[ℱ (n + 1)] (E n) := fun n ↦
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_coord_iidFiltration ℝ n))
  refine isSubGaussianHyp_iff.mpr ⟨fun _ ↦ measurable_const, fun _ _ ↦ le_rfl, fun n s hs0 ↦ ?_⟩
  have hpull := anchoredCondMGF_ae_eq_mul_condLExp (ℱ := ℱ) (c := c) P measurable_const
    ((hE_meas n).mono (ℱ.le (n + 1)) le_rfl) s
  have hrew : (fun ω : ℕ → ℝ ↦ E n ω ^ (-s)) =
      fun ω ↦ ENNReal.ofReal (Real.exp (-s * ω n)) := by
    ext ω
    rw [rpow_neg_eq_ofReal_exp_logIncrementReal (ENNReal.ofReal_pos.mpr (Real.exp_pos _))
      ENNReal.ofReal_lt_top s,
      logIncrementReal_eq_real_log (ENNReal.ofReal_pos.mpr (Real.exp_pos _))
      ENNReal.ofReal_lt_top, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]
  have hcond := iid_condLExp_eq_const (μ := μ)
    (by fun_prop : Measurable fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-s * x))) n
  have hle1 : ∫⁻ x, ENNReal.ofReal (Real.exp (-s * x)) ∂μ ≤ 1 :=
    (lintegral_mono_ae (hnn.mono fun x hx ↦
      ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr (by nlinarith)))).trans (by simp)
  filter_upwards [hpull, hcond] with ω h1 h2
  rw [anchoredCondCGF_def, h1, hrew]
  change ENNReal.log (ENNReal.ofReal (Real.exp (s * 0)) *
      (iidMeasure μ)⁻[fun ω' ↦ ENNReal.ofReal (Real.exp (-s * ω' n)) | iidFiltration ℝ n] ω) ≤ _
  rw [h2, mul_zero, Real.exp_zero, ENNReal.ofReal_one, one_mul]
  exact (ENNReal.log_monotone hle1).trans (by simp)

private lemma lintegral_Ioi_const_mul_inv_eq_top {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∫⁻ x in Ioi a, ENNReal.ofReal (c * x⁻¹) ∂volume = ⊤ := by
  by_contra hne
  have hint_pos : IntegrableOn (fun x : ℝ ↦ c * x⁻¹) (Ioi a) volume := by
    refine ⟨(measurable_const.mul measurable_inv).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hcongr : ∀ᵐ x ∂volume.restrict (Ioi a), ‖c * x⁻¹‖ₑ = ENNReal.ofReal (c * x⁻¹) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [Real.eNorm_eq_ofReal (mul_nonneg hc.le (inv_nonneg.mpr (ha.trans hx).le))]
    rw [lintegral_congr_ae hcongr]
    exact lt_top_iff_ne_top.mpr hne
  have hint_inv : IntegrableOn (fun x : ℝ ↦ x ^ (-1 : ℝ)) (Ioi a) volume := by
    have hinv : IntegrableOn (fun x : ℝ ↦ x⁻¹) (Ioi a) volume := by
      have h : IntegrableOn (fun x : ℝ ↦ c⁻¹ * (c * x⁻¹)) (Ioi a) volume := hint_pos.const_mul c⁻¹
      exact IntegrableOn.congr_fun h (fun x _ ↦ by field_simp [hc.ne']) measurableSet_Ioi
    exact IntegrableOn.congr_fun hinv (fun x _ ↦ by rw [Real.rpow_neg_one]) measurableSet_Ioi
  have hlt := (integrableOn_Ioi_rpow_iff ha).mp hint_inv
  linarith

end IIDHelpers

/-! ### 1. Non-implication counterexamples (`rem:notachain`, `lem:implications`(c), (f), (g)) -/

section NonImplicationCounterexamples

private noncomputable def paretoPDF (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (if 0 < x then 2 / (1 + x) ^ 3 else 0)

private lemma measurable_paretoPDF : Measurable paretoPDF := by
  unfold paretoPDF
  exact ENNReal.measurable_ofReal.comp
    (Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const)

private noncomputable def paretoMeasure : Measure ℝ :=
  volume.withDensity paretoPDF

private lemma paretoMeasure_Ioi (a : ℝ) (ha : 0 ≤ a) :
    paretoMeasure (Ioi a) = ENNReal.ofReal ((1 + a) ^ (-2 : ℝ)) := by
  rw [paretoMeasure, withDensity_apply _ measurableSet_Ioi]
  have hcongr : ∀ᵐ x ∂volume.restrict (Ioi a),
      paretoPDF x = ENNReal.ofReal (2 / (1 + x) ^ 3) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    simp [paretoPDF, lt_of_le_of_lt ha hx]
  rw [lintegral_congr_ae hcongr]
  have hderiv : ∀ x ∈ Ioi a,
      HasDerivAt (fun t : ℝ ↦ -((1 + t) ^ 2)⁻¹) (2 / (1 + x) ^ 3) x := fun x hx ↦ by
    have hpos : 0 < 1 + x := by linarith [mem_Ioi.mp hx]
    have h1 : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ 2) (2 * (1 + x)) x := by
      simpa using ((hasDerivAt_id x).const_add 1).fun_pow 2
    convert (h1.fun_inv (pow_ne_zero 2 hpos.ne')).fun_neg using 1
    field_simp [hpos.ne']
  have hnn : ∀ x ∈ Ioi a, (0 : ℝ) ≤ 2 / (1 + x) ^ 3 := fun x hx ↦
    div_nonneg zero_le_two (pow_nonneg (by linarith [mem_Ioi.mp hx]) 3)
  have hcont : ContinuousWithinAt (fun t : ℝ ↦ -((1 + t) ^ 2)⁻¹) (Ici a) a := by
    have hpos : (1 + a) ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith)
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))
  have htend : Tendsto (fun t : ℝ ↦ -((1 + t) ^ 2)⁻¹) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ (1 + t) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
        (tendsto_atTop_add_const_left atTop 1 tendsto_id)
    simpa using (tendsto_inv_atTop_zero.comp h1).neg
  have hint := integrableOn_Ioi_deriv_of_nonneg hcont hderiv hnn htend
  have hint_eq := integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv hnn htend
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Ioi hnn), hint_eq]
  congr 1
  rw [zero_sub, neg_neg, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
    Real.rpow_neg (by linarith), Real.rpow_natCast]

private lemma isProbabilityMeasure_paretoMeasure : IsProbabilityMeasure paretoMeasure := by
  refine ⟨?_⟩
  rw [paretoMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hzero : ∫⁻ x in (Ioi (0 : ℝ))ᶜ, paretoPDF x ∂volume = 0 :=
    setLIntegral_eq_zero measurableSet_Ioi.compl fun x hx ↦ by
      simp [paretoPDF, mem_Ioi.not.mp hx]
  rw [← lintegral_add_compl paretoPDF measurableSet_Ioi, hzero, add_zero]
  have hIoi := paretoMeasure_Ioi 0 le_rfl
  rw [paretoMeasure, withDensity_apply _ measurableSet_Ioi] at hIoi
  rw [hIoi]; simp

private lemma ae_pos_paretoMeasure : ∀ᵐ x ∂paretoMeasure, 0 < x := by
  rw [ae_iff, show {x : ℝ | ¬ 0 < x} = (Ioi (0 : ℝ))ᶜ by ext x; simp,
    paretoMeasure, withDensity_apply _ measurableSet_Ioi.compl]
  exact setLIntegral_eq_zero measurableSet_Ioi.compl fun x hx ↦ by
    simp [paretoPDF, mem_Ioi.not.mp hx]

private lemma lintegral_sq_sub_paretoMeasure_eq_top (m : ℝ) :
    ∫⁻ x, ENNReal.ofReal ((x - m) ^ 2) ∂paretoMeasure = ⊤ := by
  let R : ℝ := max 1 (2 * |m|)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hRm : 2 * |m| ≤ R := le_max_right _ _
  have hR0 : 0 < R := by linarith
  rw [eq_top_iff, ← lintegral_Ioi_const_mul_inv_eq_top hR0 (by norm_num : (0 : ℝ) < 1 / 16)]
  rw [paretoMeasure, lintegral_withDensity_eq_lintegral_mul _ measurable_paretoPDF (by fun_prop)]
  calc ∫⁻ x in Ioi R, ENNReal.ofReal ((1 / 16) * x⁻¹) ∂volume
      ≤ ∫⁻ x in Ioi R, paretoPDF x * ENNReal.ofReal ((x - m) ^ 2) ∂volume := by
        refine setLIntegral_mono' measurableSet_Ioi fun x hx ↦ ?_
        have hxR : R < x := mem_Ioi.mp hx
        have hx0 : 0 < x := hR0.trans hxR
        have hx1 : 1 < x := lt_of_le_of_lt hR1 hxR
        have hxm : x / 2 ≤ x - m := by linarith [le_abs_self m]
        have h1x : 1 + x ≤ 2 * x := by linarith
        simp only [paretoPDF, hx0, ↓reduceIte]
        rw [← ENNReal.ofReal_mul (div_nonneg zero_le_two (pow_nonneg (by linarith) 3))]
        refine ENNReal.ofReal_le_ofReal ?_
        have hsq : (x / 2) ^ 2 ≤ (x - m) ^ 2 := by nlinarith
        have hcub : (1 + x) ^ 3 ≤ (2 * x) ^ 3 := pow_le_pow_left₀ (by linarith) h1x 3
        have hdiv : 2 / (2 * x) ^ 3 ≤ 2 / (1 + x) ^ 3 :=
          div_le_div_of_nonneg_left zero_le_two (pow_pos (by linarith) 3) hcub
        calc (1 / 16 : ℝ) * x⁻¹ = 2 / (2 * x) ^ 3 * (x / 2) ^ 2 := by
              field_simp [hx0.ne']; ring
          _ ≤ 2 / (1 + x) ^ 3 * (x - m) ^ 2 :=
              mul_le_mul hdiv hsq (by positivity) (div_nonneg zero_le_two (by positivity))
    _ ≤ ∫⁻ x, paretoPDF x * ENNReal.ofReal ((x - m) ^ 2) ∂volume :=
        setLIntegral_le_lintegral _ _

/-- **Pareto-type heavy upper tail** (`rem:notachain`): an i.i.d. sequence with survival function
`P₁(L_n - c_n > x) = (1 + x)^{-2}` on `(0, ∞)` (`c_n ≡ 0`) satisfies `IsDriftCertificate` and
`IsSubGaussianHyp` with `σ² = 0`, yet fails `IsFreedmanHyp`, `IsCrashTwoHyp`, and
`IsTiltedVarianceHyp` because `E[(L_n - c_n)²] = ∞` and `Var_{Q_{n,0}}(L_n) = ∞`. -/
theorem pareto_subgaussian_not_freedman_crashTwo_tiltvar :
    ∃ (P : Measure (ℕ → ℝ)) (_ : IsProbabilityMeasure P),
      let ℱ : Filtration ℕ inferInstance := iidFiltration ℝ
      let E : ℕ → (ℕ → ℝ) → ℝ≥0∞ := fun n ω ↦ ENNReal.ofReal (Real.exp (ω n))
      let c : ℕ → (ℕ → ℝ) → ℝ := fun _ _ ↦ 0
      (∀ n x, 0 ≤ x →
          P {ω | x < logIncrementReal E n ω - c n ω} = ENNReal.ofReal ((1 + x) ^ (-2 : ℝ))) ∧
        IsDriftCertificate E c ℱ P ∧
        IsSubGaussianHyp E c (fun _ _ ↦ 0) ℱ P ∧
        (¬ ∃ b w, IsFreedmanHyp E c b w ℱ P) ∧
        (¬ ∃ a K w0, IsCrashTwoHyp E c a K w0 ℱ P) ∧
        (¬ ∃ sMax v, IsTiltedVarianceHyp E c sMax v ℱ P) := by
  have : IsProbabilityMeasure paretoMeasure := isProbabilityMeasure_paretoMeasure
  let P := iidMeasure paretoMeasure
  have hP : IsProbabilityMeasure P := by dsimp [P]; infer_instance
  refine ⟨P, hP, ?_⟩
  intro ℱ E c
  have hL_eq : ∀ n ω, logIncrementReal E n ω = ω n := fun n ω ↦ by
    rw [logIncrementReal_eq_real_log (ENNReal.ofReal_pos.mpr (Real.exp_pos _))
      ENNReal.ofReal_lt_top, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]
  have hnn : ∀ᵐ x ∂paretoMeasure, 0 ≤ x := ae_pos_paretoMeasure.mono fun _ h ↦ h.le
  have hsq_top : ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂paretoMeasure = ⊤ := by
    simpa using lintegral_sq_sub_paretoMeasure_eq_top 0
  have hsurv : ∀ n x, 0 ≤ x →
      P {ω | x < logIncrementReal E n ω - c n ω} = ENNReal.ofReal ((1 + x) ^ (-2 : ℝ)) := by
    intro n x hx
    have hset : {ω : ℕ → ℝ | x < logIncrementReal E n ω - c n ω} =
        (fun ω : ℕ → ℝ ↦ ω n) ⁻¹' Ioi x := by
      ext ω; simp [hL_eq, c]
    rw [hset, ← Measure.map_apply (measurable_pi_apply n) measurableSet_Ioi,
      iid_map_coord (μ := paretoMeasure) n, paretoMeasure_Ioi x hx]
  refine ⟨hsurv, iid_exp_isDriftCertificate_of_ae_nonneg hnn,
    iid_exp_isSubGaussian_zero_of_ae_nonneg hnn, ?_, ?_, ?_⟩
  · rintro ⟨b, w, hF⟩
    have h2 := (isFreedmanHyp_iff.mp hF).2.2.2.2.2 0
    have hrew : (fun ω : ℕ → ℝ ↦ ENNReal.ofReal ((logIncrementReal E 0 ω - c 0 ω) ^ 2)) =
        fun ω ↦ ENNReal.ofReal ((ω 0) ^ 2) := by
      ext ω; simp [hL_eq, c]
    rw [hrew] at h2
    exact iid_not_condLExp_le_ofReal (μ := paretoMeasure) (by fun_prop) hsq_top (w 0) 0 h2
  · rintro ⟨a, K, w0, hC2⟩
    have h2 := (isCrashTwoHyp_iff.mp hC2).2.2.2 0
    have hrew : (fun ω : ℕ → ℝ ↦ ENNReal.ofReal ((logIncrementReal E 0 ω - c 0 ω) ^ 2)) =
        fun ω ↦ ENNReal.ofReal ((ω 0) ^ 2) := by
      ext ω; simp [hL_eq, c]
    rw [hrew] at h2
    exact iid_not_condLExp_le_ofReal (μ := paretoMeasure) (by fun_prop) hsq_top (w0 0) 0 h2
  · rintro ⟨sMax, v, hTV⟩
    obtain ⟨hsMax, _, _, _, hvar⟩ := isTiltedVarianceHyp_iff.mp hTV
    have hvar0 := hvar 0 0 le_rfl (by simpa using hsMax)
    have hlaw := iid_condLogLaw_ae_eq (μ := paretoMeasure) measurable_id 0
    have : (ae P).NeBot := ae_neBot.mpr (IsProbabilityMeasure.ne_zero P)
    obtain ⟨ω, hle, hκ⟩ := (hvar0.and hlaw).exists
    have ht0 : tiltedCondLogLaw E ℱ P 0 0 ω = paretoMeasure := by
      rw [tiltedCondLogLaw_eq_tilted_sub E c ℱ P 0 0 ω, Measure.tilted]
      simp only [neg_zero, zero_mul, Real.exp_zero, integral_const, probReal_univ, one_smul,
        div_one, ENNReal.ofReal_one]
      simpa using hκ
    rw [ht0] at hle
    have hev_top : ProbabilityTheory.evariance id paretoMeasure = ⊤ := by
      rw [ProbabilityTheory.evariance]
      have hcongr : ∀ x : ℝ, ‖x - ∫ y, y ∂paretoMeasure‖ₑ ^ 2 =
          ENNReal.ofReal ((x - ∫ y, y ∂paretoMeasure) ^ 2) := fun x ↦ by
        rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
      simp_rw [id_eq, hcongr]
      exact lintegral_sq_sub_paretoMeasure_eq_top (∫ y, y ∂paretoMeasure)
    rw [hev_top] at hle
    exact (not_lt_of_ge hle) ENNReal.ofReal_lt_top

private noncomputable def logSqPDF (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal
    (if Real.exp 1 < x then Real.exp 1 * (Real.log x + 2) / (x ^ 2 * (Real.log x) ^ 3) else 0)

private lemma measurable_logSqPDF : Measurable logSqPDF := by
  unfold logSqPDF
  exact ENNReal.measurable_ofReal.comp
    (Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const)

private noncomputable def logSqMeasure : Measure ℝ :=
  volume.withDensity logSqPDF

private lemma hasDerivAt_logSqAnti (x : ℝ) (hx : Real.exp 1 < x) :
    HasDerivAt (fun t : ℝ ↦ -(Real.exp 1 / (t * (Real.log t) ^ 2)))
      (Real.exp 1 * (Real.log x + 2) / (x ^ 2 * (Real.log x) ^ 3)) x := by
  have hx0 : 0 < x := (Real.exp_pos 1).trans hx
  have hlog1 : 1 < Real.log x := by
    rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) hx
  have hlog0 : 0 < Real.log x := zero_lt_one.trans hlog1
  have hu : HasDerivAt (fun t : ℝ ↦ t * (Real.log t) ^ 2)
      ((Real.log x) ^ 2 + x * (2 * Real.log x * x⁻¹)) x := by
    have hsq : HasDerivAt (fun t : ℝ ↦ (Real.log t) ^ 2) (2 * Real.log x * x⁻¹) x := by
      simpa [mul_assoc] using (Real.hasDerivAt_log hx0.ne').fun_pow 2
    simpa [one_mul] using (hasDerivAt_id x).fun_mul hsq
  have hinv := hu.fun_inv (mul_ne_zero hx0.ne' (pow_ne_zero 2 hlog0.ne'))
  have hfull := (hinv.const_mul (Real.exp 1)).fun_neg
  have hfun : (fun t : ℝ ↦ -(Real.exp 1 / (t * (Real.log t) ^ 2))) =
      fun t ↦ -(Real.exp 1 * (t * (Real.log t) ^ 2)⁻¹) := by ext t; rw [div_eq_mul_inv]
  rw [hfun]
  convert hfull using 1
  field_simp [hx0.ne', hlog0.ne']

private lemma logSqMeasure_Ioi (a : ℝ) (ha : Real.exp 1 ≤ a) :
    logSqMeasure (Ioi a) = ENNReal.ofReal (Real.exp 1 / (a * (Real.log a) ^ 2)) := by
  have ha0 : 0 < a := (Real.exp_pos 1).trans_le ha
  have hloga : 1 ≤ Real.log a := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) ha
  have hloga0 : 0 < Real.log a := lt_of_lt_of_le zero_lt_one hloga
  rw [logSqMeasure, withDensity_apply _ measurableSet_Ioi]
  have hcongr : ∀ᵐ x ∂volume.restrict (Ioi a),
      logSqPDF x =
        ENNReal.ofReal (Real.exp 1 * (Real.log x + 2) / (x ^ 2 * (Real.log x) ^ 3)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    simp [logSqPDF, lt_of_le_of_lt ha hx]
  rw [lintegral_congr_ae hcongr]
  have hderiv : ∀ x ∈ Ioi a,
      HasDerivAt (fun t : ℝ ↦ -(Real.exp 1 / (t * (Real.log t) ^ 2)))
        (Real.exp 1 * (Real.log x + 2) / (x ^ 2 * (Real.log x) ^ 3)) x := fun x hx ↦
    hasDerivAt_logSqAnti x (lt_of_le_of_lt ha hx)
  have hnn : ∀ x ∈ Ioi a,
      (0 : ℝ) ≤ Real.exp 1 * (Real.log x + 2) / (x ^ 2 * (Real.log x) ^ 3) := fun x hx ↦ by
    have hx0 : 0 < x := ha0.trans hx
    have hlog0 : 0 < Real.log x := lt_of_lt_of_le hloga0 (Real.log_le_log ha0 (le_of_lt hx))
    positivity
  have hcont : ContinuousWithinAt (fun t : ℝ ↦ -(Real.exp 1 / (t * (Real.log t) ^ 2)))
      (Ici a) a := by
    have hden : a * (Real.log a) ^ 2 ≠ 0 := mul_ne_zero ha0.ne' (pow_ne_zero 2 hloga0.ne')
    have hlogc : ContinuousAt Real.log a := Real.continuousAt_log ha0.ne'
    exact ((continuousAt_const.div (continuousAt_id.mul (hlogc.pow 2)) hden).neg).continuousWithinAt
  have htend : Tendsto (fun t : ℝ ↦ -(Real.exp 1 / (t * (Real.log t) ^ 2))) atTop (𝓝 0) := by
    have hden : Tendsto (fun t : ℝ ↦ t * (Real.log t) ^ 2) atTop atTop :=
      tendsto_id.atTop_mul_atTop₀ ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
        Real.tendsto_log_atTop)
    have hinv : Tendsto (fun t : ℝ ↦ Real.exp 1 / (t * (Real.log t) ^ 2)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hden).const_mul (Real.exp 1)
    simpa using hinv.neg
  have hint := integrableOn_Ioi_deriv_of_nonneg hcont hderiv hnn htend
  have hint_eq := integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv hnn htend
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Ioi hnn), hint_eq]
  congr 1; linarith

private lemma isProbabilityMeasure_logSqMeasure : IsProbabilityMeasure logSqMeasure := by
  refine ⟨?_⟩
  rw [logSqMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hzero : ∫⁻ x in (Ioi (Real.exp 1))ᶜ, logSqPDF x ∂volume = 0 :=
    setLIntegral_eq_zero measurableSet_Ioi.compl fun x hx ↦ by
      simp [logSqPDF, mem_Ioi.not.mp hx]
  rw [← lintegral_add_compl logSqPDF measurableSet_Ioi, hzero, add_zero]
  have hIoi := logSqMeasure_Ioi (Real.exp 1) le_rfl
  rw [logSqMeasure, withDensity_apply _ measurableSet_Ioi] at hIoi
  rw [hIoi]
  simp

private lemma ae_gt_exp_one_logSqMeasure : ∀ᵐ x ∂logSqMeasure, Real.exp 1 < x := by
  rw [ae_iff, show {x : ℝ | ¬ Real.exp 1 < x} = (Ioi (Real.exp 1))ᶜ by ext x; simp,
    logSqMeasure, withDensity_apply _ measurableSet_Ioi.compl]
  exact setLIntegral_eq_zero measurableSet_Ioi.compl fun x hx ↦ by
    simp [logSqPDF, mem_Ioi.not.mp hx]

private lemma integrable_id_logSqMeasure : Integrable (id : ℝ → ℝ) logSqMeasure := by
  have hderiv : ∀ x ∈ Ioi (Real.exp 1),
      HasDerivAt (fun t : ℝ ↦ -(3 * Real.exp 1 / Real.log t))
        (3 * Real.exp 1 / (x * (Real.log x) ^ 2)) x := fun x hx ↦ by
    have hx0 : 0 < x := (Real.exp_pos 1).trans hx
    have hlog1 : 1 < Real.log x := by
      rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) hx
    have hlog0 : 0 < Real.log x := zero_lt_one.trans hlog1
    have hfull := (((Real.hasDerivAt_log hx0.ne').fun_inv hlog0.ne').const_mul
      (3 * Real.exp 1)).fun_neg
    have hfun : (fun t : ℝ ↦ -(3 * Real.exp 1 / Real.log t)) =
        fun t ↦ -(3 * Real.exp 1 * (Real.log t)⁻¹) := by ext t; rw [div_eq_mul_inv]
    rw [hfun]
    convert hfull using 1
    field_simp [hx0.ne', hlog0.ne']
  have hnn : ∀ x ∈ Ioi (Real.exp 1), (0 : ℝ) ≤ 3 * Real.exp 1 / (x * (Real.log x) ^ 2) := by
    intro x hx
    have hx0 : 0 < x := (Real.exp_pos 1).trans hx
    have hlog0 : 0 < Real.log x :=
      zero_lt_one.trans (by rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) hx)
    positivity
  have hcont : ContinuousWithinAt (fun t : ℝ ↦ -(3 * Real.exp 1 / Real.log t))
      (Ici (Real.exp 1)) (Real.exp 1) := by
    have hlogc : ContinuousAt Real.log (Real.exp 1) := Real.continuousAt_log (Real.exp_pos 1).ne'
    exact ((continuousAt_const.div hlogc (by simp)).neg).continuousWithinAt
  have htend : Tendsto (fun t : ℝ ↦ -(3 * Real.exp 1 / Real.log t)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun t : ℝ ↦ 3 * Real.exp 1 / Real.log t) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).const_mul (3 * Real.exp 1)
    simpa using hinv.neg
  have hdom := integrableOn_Ioi_deriv_of_nonneg hcont hderiv hnn htend
  refine ⟨aestronglyMeasurable_id, ?_⟩
  rw [show (id : ℝ → ℝ) = fun x ↦ x from rfl,
    hasFiniteIntegral_iff_ofReal (ae_gt_exp_one_logSqMeasure.mono fun x hx ↦
      ((Real.exp_pos 1).trans hx).le)]
  rw [logSqMeasure, lintegral_withDensity_eq_lintegral_mul _ measurable_logSqPDF (by fun_prop)]
  have hzero : ∫⁻ x in (Ioi (Real.exp 1))ᶜ, logSqPDF x * ENNReal.ofReal x ∂volume = 0 :=
    setLIntegral_eq_zero measurableSet_Ioi.compl fun x hx ↦ by
      simp [logSqPDF, mem_Ioi.not.mp hx]
  change ∫⁻ x, logSqPDF x * ENNReal.ofReal x ∂volume < ⊤
  rw [← lintegral_add_compl (fun x ↦ logSqPDF x * ENNReal.ofReal x) measurableSet_Ioi,
    hzero, add_zero]
  refine lt_of_le_of_lt (b := ∫⁻ x in Ioi (Real.exp 1),
      ENNReal.ofReal (3 * Real.exp 1 / (x * (Real.log x) ^ 2)) ∂volume) ?_ ?_
  · refine setLIntegral_mono' measurableSet_Ioi fun x hx ↦ ?_
    have hx' : Real.exp 1 < x := hx
    have hx0 : 0 < x := (Real.exp_pos 1).trans hx'
    have hlog1 : 1 < Real.log x := by
      rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) hx'
    have hlog0 : 0 < Real.log x := zero_lt_one.trans hlog1
    simp only [logSqPDF, hx', ↓reduceIte]
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : Real.log x + 2 ≤ 3 * Real.log x := by linarith
    have hmul : Real.exp 1 * (Real.log x + 2) / (x ^ 2 * (Real.log x) ^ 3) * x =
        Real.exp 1 * (Real.log x + 2) / (x * (Real.log x) ^ 3) := by
      field_simp [hx0.ne', hlog0.ne']
    rw [hmul]
    calc Real.exp 1 * (Real.log x + 2) / (x * (Real.log x) ^ 3)
        ≤ Real.exp 1 * (3 * Real.log x) / (x * (Real.log x) ^ 3) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (Real.exp_pos 1).le)
            (by positivity)
      _ = 3 * Real.exp 1 / (x * (Real.log x) ^ 2) := by
          field_simp [hx0.ne', hlog0.ne']
  · rw [← ofReal_integral_eq_lintegral_ofReal hdom
      (ae_restrict_of_forall_mem measurableSet_Ioi hnn)]
    exact ENNReal.ofReal_lt_top

private lemma lintegral_rpow_logSqMeasure_eq_top {p : ℝ} (hp : 1 < p) :
    ∫⁻ x, ENNReal.ofReal ((max x 0) ^ p) ∂logSqMeasure = ⊤ := by
  let ε : ℝ := (p - 1) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hc : 0 < Real.exp 1 * ε ^ 2 := by positivity
  rw [eq_top_iff, ← lintegral_Ioi_const_mul_inv_eq_top (Real.exp_pos 1) hc]
  rw [logSqMeasure, lintegral_withDensity_eq_lintegral_mul _ measurable_logSqPDF (by fun_prop)]
  calc ∫⁻ x in Ioi (Real.exp 1), ENNReal.ofReal ((Real.exp 1 * ε ^ 2) * x⁻¹) ∂volume
      ≤ ∫⁻ x in Ioi (Real.exp 1), logSqPDF x * ENNReal.ofReal ((max x 0) ^ p) ∂volume := by
        refine setLIntegral_mono' measurableSet_Ioi fun x hx ↦ ?_
        have hx' : Real.exp 1 < x := hx
        have hx0 : 0 < x := (Real.exp_pos 1).trans hx'
        have hlog1 : 1 < Real.log x := by
          rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) hx'
        have hlog0 : 0 < Real.log x := zero_lt_one.trans hlog1
        simp only [logSqPDF, hx', ↓reduceIte, max_eq_left hx0.le]
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hlog_le : Real.log x ≤ x ^ ε / ε := by
          have h1 : Real.log (x ^ ε) ≤ x ^ ε :=
            (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx0 ε)).trans (by linarith)
          rw [Real.log_rpow hx0] at h1
          exact (le_div_iff₀ hε).mpr (by linarith)
        have hlog_sq : (Real.log x) ^ 2 ≤ x ^ (p - 1) / ε ^ 2 := by
          calc (Real.log x) ^ 2 ≤ (x ^ ε / ε) ^ 2 := pow_le_pow_left₀ hlog0.le hlog_le 2
            _ = (x ^ ε) ^ (2 : ℝ) / ε ^ 2 := by rw [div_pow, Real.rpow_two]
            _ = x ^ (p - 1) / ε ^ 2 := by
                rw [← Real.rpow_mul hx0.le]; congr 2; dsimp [ε]; ring
        have hxp : x ^ (p - 1) * x = x ^ p := by
          rw [← Real.rpow_add_one hx0.ne']; ring_nf
        have hstep1 : Real.exp 1 / (x ^ 2 * (Real.log x) ^ 2) ≤
            Real.exp 1 * (Real.log x + 2) / (x ^ 2 * (Real.log x) ^ 3) := by
          have hle : Real.log x ≤ Real.log x + 2 := by linarith
          calc Real.exp 1 / (x ^ 2 * (Real.log x) ^ 2)
              = Real.exp 1 * Real.log x / (x ^ 2 * (Real.log x) ^ 3) := by
                field_simp [hx0.ne', hlog0.ne']
            _ ≤ Real.exp 1 * (Real.log x + 2) / (x ^ 2 * (Real.log x) ^ 3) :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle (Real.exp_pos 1).le)
                  (by positivity)
        have hstep2 : Real.exp 1 * ε ^ 2 * x⁻¹ ≤
            Real.exp 1 / (x ^ 2 * (Real.log x) ^ 2) * x ^ p := by
          rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < x ^ 2 * (Real.log x) ^ 2)]
          have : Real.exp 1 * ε ^ 2 * x⁻¹ * (x ^ 2 * (Real.log x) ^ 2) =
              Real.exp 1 * x * (ε ^ 2 * (Real.log x) ^ 2) := by
            field_simp [hx0.ne']
          rw [this]
          have hεlog : ε ^ 2 * (Real.log x) ^ 2 ≤ x ^ (p - 1) := by
            have := mul_le_mul_of_nonneg_left hlog_sq (sq_nonneg ε)
            rwa [mul_div_cancel₀ _ (pow_ne_zero 2 hε.ne')] at this
          calc Real.exp 1 * x * (ε ^ 2 * (Real.log x) ^ 2)
              ≤ Real.exp 1 * x * x ^ (p - 1) :=
                mul_le_mul_of_nonneg_left hεlog (by positivity)
            _ = Real.exp 1 * (x ^ (p - 1) * x) := by ring
            _ = Real.exp 1 * x ^ p := by rw [hxp]
        exact hstep2.trans (mul_le_mul_of_nonneg_right hstep1 (Real.rpow_nonneg hx0.le p))
    _ ≤ ∫⁻ x, logSqPDF x * ENNReal.ofReal ((max x 0) ^ p) ∂volume :=
        setLIntegral_le_lintegral _ _

/-- **`1 / (x log² x)` winning-tail counterexample** (`rem:notachain`, `lem:implications`(c)):
an i.i.d. sequence on `[e, ∞)` with survival `P₁(L_n - c_n > x) = e / (x (log x)²)` (`c_n ≡ 0`)
has finite mean, satisfies `IsDriftCertificate` and `IsSubGaussianHyp` with `σ² = 0`, yet fails
`IsCrashHyp` at every admissible exponent `p ∈ (1, 2]`. -/
theorem logSqTail_subgaussian_not_crash :
    ∃ (P : Measure (ℕ → ℝ)) (_ : IsProbabilityMeasure P),
      let ℱ : Filtration ℕ inferInstance := iidFiltration ℝ
      let E : ℕ → (ℕ → ℝ) → ℝ≥0∞ := fun n ω ↦ ENNReal.ofReal (Real.exp (ω n))
      let c : ℕ → (ℕ → ℝ) → ℝ := fun _ _ ↦ 0
      (∀ n x, Real.exp 1 ≤ x →
          P {ω | x < logIncrementReal E n ω - c n ω} =
            ENNReal.ofReal (Real.exp 1 / (x * (Real.log x) ^ 2))) ∧
        (∀ n, Integrable (logIncrementReal E n) P) ∧
        IsDriftCertificate E c ℱ P ∧
        IsSubGaussianHyp E c (fun _ _ ↦ 0) ℱ P ∧
        (¬ ∃ a p K M, IsCrashHyp E c a p K M ℱ P) := by
  have : IsProbabilityMeasure logSqMeasure := isProbabilityMeasure_logSqMeasure
  let P := iidMeasure logSqMeasure
  have hP : IsProbabilityMeasure P := by dsimp [P]; infer_instance
  refine ⟨P, hP, ?_⟩
  intro ℱ E c
  have hL_eq : ∀ n ω, logIncrementReal E n ω = ω n := fun n ω ↦ by
    rw [logIncrementReal_eq_real_log (ENNReal.ofReal_pos.mpr (Real.exp_pos _))
      ENNReal.ofReal_lt_top, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]
  have hnn : ∀ᵐ x ∂logSqMeasure, 0 ≤ x :=
    ae_gt_exp_one_logSqMeasure.mono fun x hx ↦ ((Real.exp_pos 1).trans hx).le
  have hsurv : ∀ n x, Real.exp 1 ≤ x →
      P {ω | x < logIncrementReal E n ω - c n ω} =
        ENNReal.ofReal (Real.exp 1 / (x * (Real.log x) ^ 2)) := by
    intro n x hx
    have hset : {ω : ℕ → ℝ | x < logIncrementReal E n ω - c n ω} =
        (fun ω : ℕ → ℝ ↦ ω n) ⁻¹' Ioi x := by
      ext ω; simp [hL_eq, c]
    rw [hset, ← Measure.map_apply (measurable_pi_apply n) measurableSet_Ioi,
      iid_map_coord (μ := logSqMeasure) n, logSqMeasure_Ioi x hx]
  have hint : ∀ n, Integrable (logIncrementReal E n) P := fun n ↦ by
    have hfun : logIncrementReal E n = id ∘ fun ω : ℕ → ℝ ↦ ω n := by ext ω; exact hL_eq n ω
    rw [hfun]
    have hcomp := (integrable_map_measure (μ := P) (f := fun ω : ℕ → ℝ ↦ ω n)
      (g := (id : ℝ → ℝ)) aestronglyMeasurable_id (measurable_pi_apply n).aemeasurable).mp
    rw [iid_map_coord (μ := logSqMeasure) n] at hcomp
    exact hcomp integrable_id_logSqMeasure
  refine ⟨hsurv, hint, iid_exp_isDriftCertificate_of_ae_nonneg hnn,
    iid_exp_isSubGaussian_zero_of_ae_nonneg hnn, ?_⟩
  rintro ⟨a, p, K, M, hC⟩
  obtain ⟨hp1, _, _, _, _, hM⟩ := isCrashHyp_iff.mp hC
  have h0 := hM 0
  have hrew : (fun ω : ℕ → ℝ ↦ ENNReal.ofReal ((max (logIncrementReal E 0 ω - c 0 ω) 0) ^ p)) =
      fun ω ↦ ENNReal.ofReal ((max (ω 0) 0) ^ p) := by
    ext ω; simp [hL_eq, c]
  rw [hrew] at h0
  exact iid_not_condLExp_le_ofReal (μ := logSqMeasure) (by fun_prop)
    (lintegral_rpow_logSqMeasure_eq_top hp1) (M 0) 0 h0

private lemma lintegral_sq_sub_expMeasure {a ε : ℝ} (ha : 0 < a) :
    ∫⁻ x, ENNReal.ofReal ((1 / a + ε - x) ^ 2) ∂expMeasure a =
      ENNReal.ofReal (1 / a ^ 2 + ε ^ 2) := by
  have : IsProbabilityMeasure (expMeasure a) := isProbabilityMeasure_expMeasure ha
  let m₀ : ℝ := 1 / a + ε
  have h1 : Integrable (fun x : ℝ ↦ x) (expMeasure a) := by
    have hpow := TauCeti.Probability.integrable_pow_expMeasure ha 1
    simpa only [pow_one] using hpow
  have h2 : Integrable (fun x : ℝ ↦ x ^ 2) (expMeasure a) :=
    TauCeti.Probability.integrable_pow_expMeasure ha 2
  have hfun : (fun x : ℝ ↦ (m₀ - x) ^ 2) = fun x ↦ (m₀ ^ 2 - 2 * m₀ * x) + x ^ 2 := by
    ext x; ring
  have hsub_int : Integrable (fun x : ℝ ↦ m₀ ^ 2 - 2 * m₀ * x) (expMeasure a) :=
    (integrable_const (m₀ ^ 2)).sub (h1.const_mul (2 * m₀))
  have hsq_int : Integrable (fun x : ℝ ↦ (m₀ - x) ^ 2) (expMeasure a) := by
    rw [hfun]; exact hsub_int.add h2
  have hint : ∫ x, (m₀ - x) ^ 2 ∂expMeasure a = 1 / a ^ 2 + ε ^ 2 := by
    rw [hfun, integral_add hsub_int h2,
      integral_sub (integrable_const (m₀ ^ 2)) (h1.const_mul (2 * m₀)),
      integral_const, probReal_univ, one_smul, integral_const_mul,
      TauCeti.Probability.integral_id_expMeasure ha,
      TauCeti.Probability.integral_sq_expMeasure ha]
    dsimp [m₀]
    field_simp [ha.ne']
    ring
  rw [← ofReal_integral_eq_lintegral_ofReal hsq_int (ae_of_all _ fun _ ↦ sq_nonneg _), hint]

/-- **Shifted exponential crash tail** (`rem:notachain`): for any `a > 0` and `ε > 0`, taking
`X_n ~ Exp(a)` i.i.d., `L_n = (1 / a + ε) - X_n`, and `c_n ≡ 0`, the process satisfies
`IsDriftCertificate`, `IsCrashHyp` (at `p = 2` with `K = exp(-1 - a ε)` and
`M = 1 / a² + ε²`), and `IsCrashTwoHyp`, yet fails both `IsSubGaussianHyp` (since the MGF blows up
at `s = a`) and `IsFreedmanHyp` (since `L_n` is unbounded below). -/
theorem shiftedExp_crash_not_subgaussian_freedman {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    ∃ (P : Measure (ℕ → ℝ)) (_ : IsProbabilityMeasure P),
      let ℱ : Filtration ℕ inferInstance := iidFiltration ℝ
      let E : ℕ → (ℕ → ℝ) → ℝ≥0∞ := fun n ω ↦ ENNReal.ofReal (Real.exp ((1 / a + ε) - ω n))
      let c : ℕ → (ℕ → ℝ) → ℝ := fun _ _ ↦ 0
      IsDriftCertificate E c ℱ P ∧
        IsCrashHyp E c a 2 (fun _ _ ↦ Real.exp (-1 - a * ε)) (fun _ _ ↦ 1 / a ^ 2 + ε ^ 2) ℱ P ∧
        IsCrashTwoHyp E c a (fun _ _ ↦ Real.exp (-1 - a * ε)) (fun _ _ ↦ 1 / a ^ 2 + ε ^ 2) ℱ P ∧
        (¬ ∃ σSq, IsSubGaussianHyp E c σSq ℱ P) ∧
        (¬ ∃ b w, IsFreedmanHyp E c b w ℱ P) := by
  have : IsProbabilityMeasure (expMeasure a) := isProbabilityMeasure_expMeasure ha
  have hP : IsProbabilityMeasure (iidMeasure (expMeasure a)) := inferInstance
  refine ⟨iidMeasure (expMeasure a), hP, ?_⟩
  intro ℱ E c
  let m₀ : ℝ := 1 / a + ε
  have hE_meas : ∀ n, Measurable[ℱ (n + 1)] (E n) := fun n ↦
    ENNReal.measurable_ofReal.comp
      (Real.measurable_exp.comp (measurable_const.sub (measurable_coord_iidFiltration ℝ n)))
  have hL_eq : ∀ n ω, logIncrementReal E n ω = m₀ - ω n := fun n ω ↦ by
    rw [logIncrementReal_eq_real_log (ENNReal.ofReal_pos.mpr (Real.exp_pos _))
      ENNReal.ofReal_lt_top, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]
  have h1_int : Integrable (fun x : ℝ ↦ x) (expMeasure a) := by
    simpa only [pow_one] using TauCeti.Probability.integrable_pow_expMeasure ha 1
  have hL_int : Integrable (fun x : ℝ ↦ m₀ - x) (expMeasure a) :=
    (integrable_const m₀).sub h1_int
  have hdrift : IsDriftCertificate E c ℱ (iidMeasure (expMeasure a)) := by
    have hpos_int : Integrable (fun x : ℝ ↦ max (m₀ - x) 0) (expMeasure a) := hL_int.pos_part
    have hneg_int : Integrable (fun x : ℝ ↦ max (-(m₀ - x)) 0) (expMeasure a) := hL_int.neg.pos_part
    have hle_int :
        ∫ x, max (-(m₀ - x)) 0 ∂expMeasure a ≤ ∫ x, max (m₀ - x) 0 ∂expMeasure a := by
      have hdiff : ∀ x : ℝ, max (m₀ - x) 0 - max (-(m₀ - x)) 0 = m₀ - x := fun x ↦ by
        rcases le_total (m₀ - x) 0 with h | h
        · rw [max_eq_right h, max_eq_left (by linarith)]; ring
        · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      have hsub : (∫ x, max (m₀ - x) 0 ∂expMeasure a) -
          ∫ x, max (-(m₀ - x)) 0 ∂expMeasure a = ε := by
        rw [← integral_sub hpos_int hneg_int]
        simp_rw [hdiff]
        rw [integral_sub (integrable_const m₀) h1_int, integral_const, probReal_univ, one_smul,
          TauCeti.Probability.integral_id_expMeasure ha]
        dsimp [m₀]; rw [one_div]; ring
      linarith
    have hneg_eq : ∀ n, logExcessNeg E c n =
        fun ω ↦ ENNReal.ofReal (max (-(m₀ - ω n)) 0) := fun n ↦ by
      ext ω
      rw [logExcessNeg_def, logIncrement_eq_coe_logIncrementReal
        (ENNReal.ofReal_pos.mpr (Real.exp_pos _)) ENNReal.ofReal_lt_top, hL_eq]
      dsimp [c]
      rw [zero_sub, ← EReal.coe_sub, ← EReal.coe_neg]
      rcases le_total (-(m₀ - ω n)) 0 with h | h
      · rw [max_eq_right h, max_eq_right (EReal.coe_nonpos.mpr h), EReal.toENNReal_zero,
          ENNReal.ofReal_zero]
      · rw [max_eq_left h, max_eq_left (EReal.coe_nonneg.mpr h),
          EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe]
    have hpos_eq : ∀ n, logExcessPos E c n =
        fun ω ↦ ENNReal.ofReal (max (m₀ - ω n) 0) := fun n ↦ by
      ext ω
      rw [logExcessPos_def, logIncrement_eq_coe_logIncrementReal
        (ENNReal.ofReal_pos.mpr (Real.exp_pos _)) ENNReal.ofReal_lt_top, hL_eq]
      dsimp [c]
      rw [sub_zero, ← EReal.coe_sub]
      rcases le_total (m₀ - ω n) 0 with h | h
      · rw [max_eq_right h, max_eq_right (EReal.coe_nonpos.mpr h), EReal.toENNReal_zero,
          ENNReal.ofReal_zero]
      · rw [max_eq_left h, max_eq_left (EReal.coe_nonneg.mpr h),
          EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe]
    refine isDriftCertificate_iff.mpr ⟨fun _ ↦ measurable_const, fun n ↦ ?_, fun n ↦ ?_⟩
    · rw [hneg_eq]
      have hcond := iid_condLExp_eq_const (μ := expMeasure a)
        (by fun_prop : Measurable fun x : ℝ ↦ ENNReal.ofReal (max (-(m₀ - x)) 0)) n
      filter_upwards [hcond] with ω hω
      dsimp [ℱ]
      rw [hω, ← ofReal_integral_eq_lintegral_ofReal hneg_int (ae_of_all _ fun _ ↦ le_max_right _ _)]
      exact ENNReal.ofReal_lt_top
    · rw [hneg_eq, hpos_eq]
      have h1 := iid_condLExp_eq_const (μ := expMeasure a)
        (by fun_prop : Measurable fun x : ℝ ↦ ENNReal.ofReal (max (-(m₀ - x)) 0)) n
      have h2 := iid_condLExp_eq_const (μ := expMeasure a)
        (by fun_prop : Measurable fun x : ℝ ↦ ENNReal.ofReal (max (m₀ - x) 0)) n
      filter_upwards [h1, h2] with ω h1ω h2ω
      dsimp [ℱ]
      rw [h1ω, h2ω,
        ← ofReal_integral_eq_lintegral_ofReal hneg_int (ae_of_all _ fun _ ↦ le_max_right _ _),
        ← ofReal_integral_eq_lintegral_ofReal hpos_int (ae_of_all _ fun _ ↦ le_max_right _ _)]
      exact ENNReal.ofReal_le_ofReal hle_int
  have htail : IsCrashTail E c a (fun _ _ ↦ Real.exp (-1 - a * ε)) ℱ
      (iidMeasure (expMeasure a)) := by
    refine isCrashTail_iff.mpr ⟨ha, fun _ ↦ measurable_const, fun _ _ ↦ (Real.exp_pos _).le,
      fun n x hx ↦ ?_⟩
    have hset : {ω : ℕ → ℝ | logIncrement E n ω ≤ ((c n ω - x : ℝ) : EReal)} =
        (fun ω : ℕ → ℝ ↦ ω n) ⁻¹' Ici (m₀ + x) := by
      ext ω
      rw [mem_ofPred_eq, logIncrement_eq_coe_logIncrementReal
        (ENNReal.ofReal_pos.mpr (Real.exp_pos _)) ENNReal.ofReal_lt_top, hL_eq]
      dsimp [c]
      rw [← EReal.coe_sub, ← EReal.coe_zero, ← EReal.coe_sub, EReal.coe_le_coe_iff, mem_preimage,
        mem_Ici]
      constructor <;> intro h <;> linarith
    have hind_eq : ({ω : ℕ → ℝ | logIncrement E n ω ≤ ((c n ω - x : ℝ) : EReal)}).indicator
        (1 : (ℕ → ℝ) → ℝ≥0∞) =
        fun ω ↦ (Ici (m₀ + x)).indicator (1 : ℝ → ℝ≥0∞) (ω n) := by
      ext ω; rw [hset]; by_cases h : ω n ∈ Ici (m₀ + x) <;> simp [h]
    rw [hind_eq]
    have hmeas_ind : Measurable ((Ici (m₀ + x)).indicator (1 : ℝ → ℝ≥0∞)) :=
      measurable_const.indicator measurableSet_Ici
    filter_upwards [iid_condLExp_eq_const (μ := expMeasure a) hmeas_ind n] with ω hω
    dsimp [ℱ]
    rw [hω, lintegral_indicator_one measurableSet_Ici]
    have hIci_eq : expMeasure a (Ici (m₀ + x)) = expMeasure a (Ioi (m₀ + x)) := by
      rw [← Ioi_union_left, measure_union (disjoint_singleton_right.mpr (by simp))
        (measurableSet_singleton _), measure_singleton, add_zero]
    rw [hIci_eq, TauCeti.Probability.measure_Ioi_expMeasure ha (m₀ + x)]
    have hm0x : 0 ≤ m₀ + x := by dsimp [m₀]; positivity
    simp only [hm0x, ↓reduceIte]
    refine le_of_eq (congrArg ENNReal.ofReal ?_)
    rw [← Real.exp_add]
    congr 1; dsimp [m₀]; field_simp [ha.ne']; ring
  have hsq_int_val : ∫⁻ x, ENNReal.ofReal ((m₀ - x) ^ 2) ∂expMeasure a =
      ENNReal.ofReal (1 / a ^ 2 + ε ^ 2) :=
    lintegral_sq_sub_expMeasure ha
  have hC2 : IsCrashTwoHyp E c a (fun _ _ ↦ Real.exp (-1 - a * ε))
      (fun _ _ ↦ 1 / a ^ 2 + ε ^ 2) ℱ (iidMeasure (expMeasure a)) := by
    refine isCrashTwoHyp_iff.mpr ⟨htail, fun _ ↦ measurable_const, fun _ _ ↦ by positivity,
      fun n ↦ ?_⟩
    have hrew : (fun ω : ℕ → ℝ ↦ ENNReal.ofReal ((logIncrementReal E n ω - c n ω) ^ 2)) =
        fun ω ↦ ENNReal.ofReal ((m₀ - ω n) ^ 2) := by
      ext ω; simp [hL_eq, c]
    rw [hrew]
    have hcond := iid_condLExp_eq_const (μ := expMeasure a)
      (by fun_prop : Measurable fun x : ℝ ↦ ENNReal.ofReal ((m₀ - x) ^ 2)) n
    filter_upwards [hcond] with ω hω
    dsimp [ℱ]; rw [hω, hsq_int_val]
  have hC : IsCrashHyp E c a 2 (fun _ _ ↦ Real.exp (-1 - a * ε))
      (fun _ _ ↦ 1 / a ^ 2 + ε ^ 2) ℱ (iidMeasure (expMeasure a)) := by
    refine isCrashHyp_iff.mpr ⟨by norm_num, le_rfl, htail, fun _ ↦ measurable_const,
      fun _ _ ↦ by positivity, fun n ↦ ?_⟩
    have hle_pt : (fun ω : ℕ → ℝ ↦
          ENNReal.ofReal ((max (logIncrementReal E n ω - c n ω) 0) ^ (2 : ℝ))) ≤ᵐ[
          iidMeasure (expMeasure a)]
        fun ω ↦ ENNReal.ofReal ((logIncrementReal E n ω - c n ω) ^ 2) :=
      ae_of_all _ fun ω ↦ by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Real.rpow_two]
        rcases le_total (logIncrementReal E n ω - c n ω) 0 with h | h
        · rw [max_eq_right h]; nlinarith
        · rw [max_eq_left h]
    exact (condLExp_mono hle_pt).trans ((isCrashTwoHyp_iff.mp hC2).2.2.2 n)
  refine ⟨hdrift, hC, hC2, ?_, ?_⟩
  · rintro ⟨σSq, hSG⟩
    have hbd := (isSubGaussianHyp_iff.mp hSG).2.2 0 a ha.le
    have hpull := anchoredCondMGF_ae_eq_mul_condLExp (ℱ := ℱ) (c := c) (iidMeasure (expMeasure a))
      measurable_const ((hE_meas 0).mono (ℱ.le 1) le_rfl) a
    have hrew : (fun ω : ℕ → ℝ ↦ E 0 ω ^ (-a)) =
        fun ω ↦ ENNReal.ofReal (Real.exp (-a * (m₀ - ω 0))) := by
      ext ω
      rw [rpow_neg_eq_ofReal_exp_logIncrementReal (ENNReal.ofReal_pos.mpr (Real.exp_pos _))
        ENNReal.ofReal_lt_top a, hL_eq]
    have htop : ∫⁻ x, ENNReal.ofReal (Real.exp (-a * (m₀ - x))) ∂expMeasure a = ⊤ := by
      rw [TauCeti.Probability.expMeasure_eq_withDensity a,
        lintegral_withDensity_eq_lintegral_mul _ (by unfold exponentialPDF; fun_prop) (by fun_prop)]
      have hpos_c : 0 < a * Real.exp (-a * m₀) := by positivity
      rw [eq_top_iff]
      calc ⊤ = ENNReal.ofReal (a * Real.exp (-a * m₀)) * volume (Ioi (0 : ℝ)) := by
            rw [Real.volume_Ioi, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hpos_c).ne']
        _ = ∫⁻ _x in Ioi (0 : ℝ), ENNReal.ofReal (a * Real.exp (-a * m₀)) ∂volume :=
            (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ x in Ioi (0 : ℝ),
              exponentialPDF a x * ENNReal.ofReal (Real.exp (-a * (m₀ - x))) ∂volume := by
            refine setLIntegral_mono' measurableSet_Ioi fun x hx ↦ ?_
            rw [exponentialPDF_of_nonneg (mem_Ioi.mp hx).le, ← ENNReal.ofReal_mul (by positivity)]
            refine le_of_eq (congrArg ENNReal.ofReal ?_)
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ ∫⁻ x, exponentialPDF a x * ENNReal.ofReal (Real.exp (-a * (m₀ - x))) ∂volume :=
            setLIntegral_le_lintegral _ _
    have hcond := iid_condLExp_eq_const (μ := expMeasure a)
      (by fun_prop : Measurable fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-a * (m₀ - x)))) 0
    have : (ae (iidMeasure (expMeasure a))).NeBot :=
      ae_neBot.mpr (IsProbabilityMeasure.ne_zero _)
    obtain ⟨ω, h1, h2, h3⟩ := (hbd.and (hpull.and hcond)).exists
    rw [anchoredCondCGF_def, h2, hrew] at h1
    dsimp only [ℱ, c] at h1
    rw [h3, htop, mul_zero, Real.exp_zero, ENNReal.ofReal_one, one_mul, ENNReal.log_top] at h1
    exact (not_lt_of_ge h1) (EReal.coe_lt_top _)
  · rintro ⟨b, w, hF⟩
    obtain ⟨hb_meas, _, _, _, hfloor, _⟩ := isFreedmanHyp_iff.mp hF
    obtain ⟨b₀, hb₀⟩ := eq_const_of_measurable_bot (iidFiltration_zero ℝ ▸ hb_meas 0)
    have hnull : (iidMeasure (expMeasure a)) {ω : ℕ → ℝ | m₀ + b₀ < ω 0} = 0 := by
      refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp (hfloor 0))
      simp only [mem_ofPred_eq, not_le]
      rw [hb₀ ω]; dsimp [c, E]
      refine (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).mpr (Real.exp_lt_exp.mpr ?_)
      linarith [mem_ofPred_eq.mp hω]
    have hpos_m : 0 < expMeasure a (Ioi (m₀ + b₀)) := by
      rw [TauCeti.Probability.measure_Ioi_expMeasure ha (m₀ + b₀)]
      split_ifs <;> exact ENNReal.ofReal_pos.mpr (by positivity)
    have heq : (iidMeasure (expMeasure a)) {ω : ℕ → ℝ | m₀ + b₀ < ω 0} =
        expMeasure a (Ioi (m₀ + b₀)) := by
      have : {ω : ℕ → ℝ | m₀ + b₀ < ω 0} = (fun ω : ℕ → ℝ ↦ ω 0) ⁻¹' Ioi (m₀ + b₀) := rfl
      rw [this, ← Measure.map_apply (measurable_pi_apply 0) measurableSet_Ioi,
        iid_map_coord (μ := expMeasure a) 0]
    exact hpos_m.ne' (heq.symm.trans hnull)

private lemma tilted_expMeasure_one (s : ℝ) (hs : 0 ≤ s) :
    (expMeasure 1).tilted (fun y : ℝ ↦ -s * y) = expMeasure (1 + s) := by
  have hmgf : ∫ y, Real.exp (-s * y) ∂(expMeasure 1) = (1 + s)⁻¹ := by
    have h := TauCeti.Probability.mgf_id_expMeasure (r := 1) zero_lt_one (t := -s) (by linarith)
    rw [mgf] at h
    simpa [one_div, sub_neg_eq_add] using h
  rw [Measure.tilted, hmgf, TauCeti.Probability.expMeasure_eq_withDensity 1,
    TauCeti.Probability.expMeasure_eq_withDensity (1 + s),
    ← withDensity_mul _ (by unfold exponentialPDF; fun_prop) (by fun_prop)]
  congr 1; ext y
  rw [Pi.mul_apply]
  by_cases hy : 0 ≤ y
  · rw [exponentialPDF_of_nonneg hy, exponentialPDF_of_nonneg hy,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [div_inv_eq_mul, one_mul, one_mul, mul_comm (Real.exp (-s * y)), ← mul_assoc,
      mul_comm (Real.exp (-y)), mul_assoc, ← Real.exp_add]
    congr 2; ring
  · push Not at hy
    rw [exponentialPDF_of_neg hy, exponentialPDF_of_neg hy, zero_mul]

/-- **Non-reversal of `IsBoundedLogHyp → IsTiltedVarianceHyp`** (`lem:implications`(f)):
for i.i.d. `L_n ~ Exp(1)` with `c_n ≡ 0`, every exponentially tilted conditional law is
`Exp(1 + s)` with variance `(1 + s)^{-2} ≤ 1`, so `IsDriftCertificate` and `IsTiltedVarianceHyp`
hold with `sMax = ⊤` and `v_n ≡ 1`, while `IsBoundedLogHyp` fails because `L_n` is unbounded above.
-/
theorem expOne_tiltvar_not_bounded :
    ∃ (P : Measure (ℕ → ℝ)) (_ : IsProbabilityMeasure P),
      let ℱ : Filtration ℕ inferInstance := iidFiltration ℝ
      let E : ℕ → (ℕ → ℝ) → ℝ≥0∞ := fun n ω ↦ ENNReal.ofReal (Real.exp (ω n))
      let c : ℕ → (ℕ → ℝ) → ℝ := fun _ _ ↦ 0
      IsDriftCertificate E c ℱ P ∧
        IsTiltedVarianceHyp E c ⊤ (fun _ _ ↦ 1) ℱ P ∧
        (¬ ∃ lLo lHi, IsBoundedLogHyp E lLo lHi ℱ P) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hP : IsProbabilityMeasure (iidMeasure (expMeasure 1)) := inferInstance
  refine ⟨iidMeasure (expMeasure 1), hP, ?_⟩
  intro ℱ E c
  have hE_meas : ∀ n, Measurable[ℱ (n + 1)] (E n) := fun n ↦
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_coord_iidFiltration ℝ n))
  have hnn : ∀ᵐ x ∂expMeasure 1, 0 ≤ x :=
    (TauCeti.Probability.ae_pos_expMeasure 1).mono fun _ h ↦ h.le
  have hTV : IsTiltedVarianceHyp E c ⊤ (fun _ _ ↦ 1) ℱ (iidMeasure (expMeasure 1)) := by
    refine isTiltedVarianceHyp_iff.mpr ⟨ENNReal.zero_lt_top, fun _ ↦ measurable_const,
      fun _ _ ↦ zero_le_one, fun n s hs0 _ ↦ ?_, fun n s hs0 _ ↦ ?_⟩
    · have hpull := anchoredCondMGF_ae_eq_mul_condLExp (ℱ := ℱ) (c := c)
        (iidMeasure (expMeasure 1)) measurable_const ((hE_meas n).mono (ℱ.le (n + 1)) le_rfl) s
      have hrew : (fun ω : ℕ → ℝ ↦ E n ω ^ (-s)) =
          fun ω ↦ ENNReal.ofReal (Real.exp (-s * ω n)) := by
        ext ω
        rw [rpow_neg_eq_ofReal_exp_logIncrementReal (ENNReal.ofReal_pos.mpr (Real.exp_pos _))
          ENNReal.ofReal_lt_top s,
          logIncrementReal_eq_real_log (ENNReal.ofReal_pos.mpr (Real.exp_pos _))
          ENNReal.ofReal_lt_top, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]
      have hcond := iid_condLExp_eq_const (μ := expMeasure 1)
        (by fun_prop : Measurable fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-s * x))) n
      have hle1 : ∫⁻ x, ENNReal.ofReal (Real.exp (-s * x)) ∂expMeasure 1 ≤ 1 :=
        (lintegral_mono_ae (hnn.mono fun x hx ↦
          ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr (by nlinarith)))).trans (by simp)
      filter_upwards [hpull, hcond] with ω h1 h2
      rw [h1, hrew]
      dsimp only [ℱ, c]
      rw [h2, mul_zero, Real.exp_zero, ENNReal.ofReal_one, one_mul]
      exact hle1.trans_lt ENNReal.one_lt_top
    · filter_upwards [iid_condLogLaw_ae_eq (μ := expMeasure 1) measurable_id n] with ω hω
      have htilted : tiltedCondLogLaw E ℱ (iidMeasure (expMeasure 1)) n s ω =
          expMeasure (1 + s) := by
        rw [tiltedCondLogLaw_eq_tilted_sub E c ℱ (iidMeasure (expMeasure 1)) n s ω,
          show condLogLaw E ℱ (iidMeasure (expMeasure 1)) n ω = expMeasure 1 by simpa using hω]
        simpa [c] using tilted_expMeasure_one s hs0
      rw [htilted]
      have hs1 : 0 < 1 + s := by linarith
      have : IsProbabilityMeasure (expMeasure (1 + s)) := isProbabilityMeasure_expMeasure hs1
      rw [← ProbabilityTheory.ofReal_variance (TauCeti.Probability.memLp_id_expMeasure hs1),
        TauCeti.Probability.variance_id_expMeasure hs1]
      exact ENNReal.ofReal_le_ofReal (inv_le_one_of_one_le₀ (by nlinarith))
  refine ⟨iid_exp_isDriftCertificate_of_ae_nonneg hnn, hTV, ?_⟩
  rintro ⟨lLo, lHi, hB⟩
  obtain ⟨_, hhi_meas, _, hbd⟩ := isBoundedLogHyp_iff.mp hB
  obtain ⟨M, hM⟩ := eq_const_of_measurable_bot (iidFiltration_zero ℝ ▸ hhi_meas 0)
  have hnull : (iidMeasure (expMeasure 1)) {ω : ℕ → ℝ | M < ω 0} = 0 := by
    refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp (hbd 0))
    simp only [mem_ofPred_eq, not_and_or, not_le]
    right
    rw [hM ω]; dsimp [E]
    exact (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).mpr (Real.exp_lt_exp.mpr hω)
  have hpos_m : 0 < expMeasure 1 (Ioi M) := by
    rw [TauCeti.Probability.measure_Ioi_expMeasure zero_lt_one M]
    split_ifs <;> exact ENNReal.ofReal_pos.mpr (by positivity)
  have heq : (iidMeasure (expMeasure 1)) {ω : ℕ → ℝ | M < ω 0} = expMeasure 1 (Ioi M) := by
    have : {ω : ℕ → ℝ | M < ω 0} = (fun ω : ℕ → ℝ ↦ ω 0) ⁻¹' Ioi M := rfl
    rw [this, ← Measure.map_apply (measurable_pi_apply 0) measurableSet_Ioi,
      iid_map_coord (μ := expMeasure 1) 0]
  exact hpos_m.ne' (heq.symm.trans hnull)

end NonImplicationCounterexamples

/-! ### 2. Shared Bernoulli likelihood-ratio model & Source-repair / Non-Vacuity witnesses -/

section BernoulliLikelihoodRatio

private noncomputable def boolLRμ₀ : Measure Bool :=
  ENNReal.ofReal (1 / 4) • Measure.dirac true + ENNReal.ofReal (3 / 4) • Measure.dirac false

private noncomputable def boolLRμ₁ : Measure Bool :=
  ENNReal.ofReal (3 / 4) • Measure.dirac true + ENNReal.ofReal (1 / 4) • Measure.dirac false

private noncomputable def boolLReStep (b : Bool) : ℝ≥0∞ :=
  ENNReal.ofReal (if b then 3 else 1 / 3)

private noncomputable def boolLRE (n : ℕ) (ω : ℕ → Bool) : ℝ≥0∞ :=
  boolLReStep (ω n)

private lemma isProbabilityMeasure_boolLRμ₀ : IsProbabilityMeasure boolLRμ₀ := by
  refine ⟨?_⟩
  simp only [boolLRμ₀, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, mul_one,
    ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (0 : ℝ) ≤ 3 / 4)]
  norm_num

private lemma isProbabilityMeasure_boolLRμ₁ : IsProbabilityMeasure boolLRμ₁ := by
  refine ⟨?_⟩
  simp only [boolLRμ₁, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, mul_one,
    ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  norm_num

private lemma boolLRμ₁_ac_boolLRμ₀ : boolLRμ₁ ≪ boolLRμ₀ := by
  intro s hs0
  simp only [boolLRμ₀, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    add_eq_zero, mul_eq_zero] at hs0
  have ht : true ∉ s := by
    intro hmem
    rcases hs0.1 with h14 | hd
    · exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne' h14
    · simp [Measure.dirac_apply_of_mem hmem] at hd
  have hf : false ∉ s := by
    intro hmem
    rcases hs0.2 with h34 | hd
    · exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne' h34
    · simp [Measure.dirac_apply_of_mem hmem] at hd
  have hs_empty : s = ∅ := by ext b; cases b <;> simp [ht, hf]
  rw [hs_empty, measure_empty]

private lemma lintegral_boolLRμ₀ (g : Bool → ℝ≥0∞) :
    ∫⁻ b, g b ∂boolLRμ₀ = ENNReal.ofReal (1 / 4) * g true + ENNReal.ofReal (3 / 4) * g false := by
  simp [boolLRμ₀, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac]

private lemma lintegral_boolLRμ₁ (g : Bool → ℝ≥0∞) :
    ∫⁻ b, g b ∂boolLRμ₁ = ENNReal.ofReal (3 / 4) * g true + ENNReal.ofReal (1 / 4) * g false := by
  simp [boolLRμ₁, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac]

private lemma boolLRE_pos (n : ℕ) (ω : ℕ → Bool) : 0 < boolLRE n ω := by
  dsimp [boolLRE, boolLReStep]
  split_ifs <;> exact ENNReal.ofReal_pos.mpr (by norm_num)

private lemma boolLRE_lt_top (n : ℕ) (ω : ℕ → Bool) : boolLRE n ω < ⊤ :=
  ENNReal.ofReal_lt_top

private lemma logIncrementReal_boolLRE (n : ℕ) (ω : ℕ → Bool) :
    logIncrementReal boolLRE n ω = if ω n then Real.log 3 else -Real.log 3 := by
  rw [logIncrementReal_eq_real_log (boolLRE_pos n ω) (boolLRE_lt_top n ω)]
  dsimp [boolLRE, boolLReStep]
  split_ifs
  · rw [ENNReal.toReal_ofReal (by norm_num)]
  · rw [ENNReal.toReal_ofReal (by norm_num), one_div, Real.log_inv]

private lemma one_lt_log_three : (1 : ℝ) < Real.log 3 := by
  rw [← Real.log_exp 1]
  exact Real.log_lt_log (Real.exp_pos 1) (Real.exp_one_lt_d9.trans (by norm_num))

private lemma log_three_lt_six_fifths : Real.log 3 < 6 / 5 := by
  have h1 : (3 : ℝ) < Real.exp (6 / 5) := by
    have hsum := Real.sum_le_exp_of_nonneg (x := (6 / 5 : ℝ)) (by norm_num) 4
    norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
    linarith
  calc Real.log 3 < Real.log (Real.exp (6 / 5)) := Real.log_lt_log (by norm_num) h1
    _ = 6 / 5 := Real.log_exp _

private lemma isBettingSequence_boolLRE :
    IsBettingSequence boolLRE (iidFiltration Bool) (iidMeasure boolLRμ₀) := by
  have : IsProbabilityMeasure boolLRμ₀ := isProbabilityMeasure_boolLRμ₀
  refine isBettingSequence_iid (measurable_of_countable _) ?_
  rw [lintegral_boolLRμ₀]
  dsimp [boolLReStep]
  rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

private lemma isDriftCertificate_boolLRE {c₀ : ℝ} (hc_lo : -Real.log 3 ≤ c₀)
    (hc_hi : c₀ ≤ (1 / 2) * Real.log 3) :
    IsDriftCertificate boolLRE (fun _ _ ↦ c₀) (iidFiltration Bool) (iidMeasure boolLRμ₁) := by
  have : IsProbabilityMeasure boolLRμ₁ := isProbabilityMeasure_boolLRμ₁
  have hlog3_pos : 0 < Real.log 3 := zero_lt_one.trans one_lt_log_three
  let gNeg : Bool → ℝ≥0∞ := fun b ↦ ENNReal.ofReal (if b then 0 else c₀ + Real.log 3)
  let gPos : Bool → ℝ≥0∞ := fun b ↦ ENNReal.ofReal (if b then Real.log 3 - c₀ else 0)
  have hneg_eq : ∀ n, logExcessNeg boolLRE (fun _ _ ↦ c₀) n = fun ω ↦ gNeg (ω n) := fun n ↦ by
    ext ω
    rw [logExcessNeg_def, logIncrement_eq_coe_logIncrementReal (boolLRE_pos n ω)
      (boolLRE_lt_top n ω), logIncrementReal_boolLRE]
    cases h : ω n
    · dsimp [gNeg]
      rw [← EReal.coe_neg, ← EReal.coe_sub, sub_neg_eq_add,
        max_eq_left (EReal.coe_nonneg.mpr (by linarith)),
        EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe]
    · dsimp [gNeg]
      rw [← EReal.coe_sub, max_eq_right (EReal.coe_nonpos.mpr (by linarith)),
        EReal.toENNReal_zero, ENNReal.ofReal_zero]
  have hpos_eq : ∀ n, logExcessPos boolLRE (fun _ _ ↦ c₀) n = fun ω ↦ gPos (ω n) := fun n ↦ by
    ext ω
    rw [logExcessPos_def, logIncrement_eq_coe_logIncrementReal (boolLRE_pos n ω)
      (boolLRE_lt_top n ω), logIncrementReal_boolLRE]
    cases h : ω n
    · dsimp [gPos]
      rw [← EReal.coe_neg, ← EReal.coe_sub, max_eq_right (EReal.coe_nonpos.mpr (by linarith)),
        EReal.toENNReal_zero, ENNReal.ofReal_zero]
    · dsimp [gPos]
      rw [← EReal.coe_sub, max_eq_left (EReal.coe_nonneg.mpr (by linarith)),
        EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe]
  refine isDriftCertificate_iff.mpr ⟨fun _ ↦ measurable_const, fun n ↦ ?_, fun n ↦ ?_⟩
  · rw [hneg_eq]
    filter_upwards [iid_condLExp_eq_const (μ := boolLRμ₁) (measurable_of_countable gNeg) n] with
      ω hω
    rw [hω, lintegral_boolLRμ₁]
    dsimp [gNeg]
    simp only [ENNReal.ofReal_zero, mul_zero, zero_add]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  · rw [hneg_eq, hpos_eq]
    filter_upwards [iid_condLExp_eq_const (μ := boolLRμ₁) (measurable_of_countable gNeg) n,
      iid_condLExp_eq_const (μ := boolLRμ₁) (measurable_of_countable gPos) n] with ω h1 h2
    rw [h1, h2, lintegral_boolLRμ₁, lintegral_boolLRμ₁]
    dsimp [gNeg, gPos]
    simp only [ENNReal.ofReal_zero, mul_zero, zero_add, add_zero]
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by linarith)

private lemma isBoundedLogHyp_boolLRE :
    IsBoundedLogHyp boolLRE (fun _ _ ↦ -Real.log 3) (fun _ _ ↦ Real.log 3)
      (iidFiltration Bool) (iidMeasure boolLRμ₁) := by
  have hlog3_pos : 0 < Real.log 3 := zero_lt_one.trans one_lt_log_three
  refine isBoundedLogHyp_iff.mpr ⟨fun _ ↦ measurable_const, fun _ ↦ measurable_const,
    fun _ _ ↦ by linarith, fun n ↦ ae_of_all _ fun ω ↦ ?_⟩
  dsimp [boolLRE, boolLReStep]
  rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 3), ← one_div]
  split_ifs <;> constructor <;> exact ENNReal.ofReal_le_ofReal (by norm_num)

/-- **Source-repair counterexample 1** (`cor:rung1`, `rem:jensenfloor`; see `## Formalization Notes`
in `README.md`): on the genuine i.i.d. Bernoulli likelihood-ratio space `ℕ → Bool`
(`μ₀ = (1/4, 3/4)`, `μ₁ = (3/4, 1/4)`, `E_n ∈ {3, 1/3}`), all standing assumptions
(`IsLocallyAbsCont`, `IsBettingSequence`, `IsDriftCertificate` with `c_n ≡ 1 / 100`, and
`IsCramerHyp` with `s₀ = 1 / 2`, `ρ_n ≡ 9 / 10`) hold simultaneously while
`rung1Kappa ρ (1 / 2) c n ω < 0` everywhere. -/
theorem counterexample_rung1_kappa_neg :
    ∃ (P₀ P₁ : Measure (ℕ → Bool)) (_ : IsProbabilityMeasure P₀) (_ : IsProbabilityMeasure P₁),
      let ℱ : Filtration ℕ inferInstance := iidFiltration Bool
      let E : ℕ → (ℕ → Bool) → ℝ≥0∞ := fun n ω ↦ ENNReal.ofReal (if ω n then 3 else 1 / 3)
      let c : ℕ → (ℕ → Bool) → ℝ := fun _ _ ↦ 1 / 100
      let ρ : ℕ → (ℕ → Bool) → ℝ := fun _ _ ↦ 9 / 10
      IsLocallyAbsCont P₁ P₀ ℱ ∧
        IsBettingSequence E ℱ P₀ ∧
        IsDriftCertificate E c ℱ P₁ ∧
        IsCramerHyp E (1 / 2) ρ ℱ P₁ ∧
        (∀ n ω, rung1Kappa ρ (1 / 2) c n ω < 0) := by
  have : IsProbabilityMeasure boolLRμ₀ := isProbabilityMeasure_boolLRμ₀
  have : IsProbabilityMeasure boolLRμ₁ := isProbabilityMeasure_boolLRμ₁
  have hP₀ : IsProbabilityMeasure (iidMeasure boolLRμ₀) := inferInstance
  have hP₁ : IsProbabilityMeasure (iidMeasure boolLRμ₁) := inferInstance
  refine ⟨iidMeasure boolLRμ₀, iidMeasure boolLRμ₁, hP₀, hP₁, ?_⟩
  intro ℱ E c ρ
  have hlog3 := one_lt_log_three
  have hcram : IsCramerHyp E (1 / 2) ρ ℱ (iidMeasure boolLRμ₁) := by
    refine isCramerHyp_iff.mpr ⟨by norm_num, fun _ ↦ measurable_const, fun _ _ ↦ by norm_num,
      fun n ↦ ?_⟩
    let g : Bool → ℝ≥0∞ := fun b ↦ boolLReStep b ^ (-(1 / 2 : ℝ))
    have hrew : (fun ω : ℕ → Bool ↦ E n ω ^ (-(1 / 2 : ℝ))) = fun ω ↦ g (ω n) := rfl
    rw [hrew]
    filter_upwards [iid_condLExp_eq_const (μ := boolLRμ₁) (measurable_of_countable g) n] with ω hω
    dsimp only [ℱ, ρ]
    rw [hω, lintegral_boolLRμ₁]
    dsimp [g, boolLReStep]
    rw [ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 3),
      ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 3),
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3_neg : (3 : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt 3)⁻¹ := by
      rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
    have h3_inv : (1 / 3 : ℝ) ^ (-(1 / 2 : ℝ)) = Real.sqrt 3 := by
      rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv,
        ← Real.sqrt_eq_rpow]
    rw [h3_neg, h3_inv]
    have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hval : 3 / 4 * (Real.sqrt 3)⁻¹ + 1 / 4 * Real.sqrt 3 = Real.sqrt 3 / 2 := by
      field_simp [hs3_pos.ne']
      nlinarith
    rw [hval]
    have hlt : Real.sqrt 3 ≤ 9 / 5 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    linarith
  refine ⟨isLocallyAbsCont_iidMeasure boolLRμ₁_ac_boolLRμ₀, isBettingSequence_boolLRE,
    isDriftCertificate_boolLRE (by linarith) (by linarith), hcram, fun n ω ↦ ?_⟩
  rw [rung1Kappa_def]
  dsimp [ρ, c]
  have hlog : Real.log (9 / 10 : ℝ) ≤ 9 / 10 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  linarith

/-- **Source-repair counterexample 2** (`thm:master`(c); see `## Formalization Notes` in
`README.md`): on the genuine i.i.d. Bernoulli likelihood-ratio betting sequence (`c_n ≡ 1 / 2`,
`α = 1 / 2`, `t = 4`), the deterministic aggregate `Ψ t s = if t = 0 ∨ s ≤ 0 then 0 else
1 + t * s²` satisfies `IsAggregate` with `rung5QuadMajorant`, `Ψ 4 0 = 0`, finiteness,
differentiability, strict convexity on `(0, ∞)`, `Ψ'(0⁺) = 0 < Δ_4`, and admits a unique interior
critical point `s* ∈ (0, ∞)` solving `Ψ'(s*) = Δ_4`, yet `s* Δ_4 - Ψ 4 s* < 0` and
`rateFun ⊤ (Ψ 4) Δ_4 = 0` (the supremum is attained at `s = 0` because `Ψ 4` fails
right-continuity at `0`). -/
theorem counterexample_master_interior_tilt_no_right_cont :
    ∃ (P₀ P₁ : Measure (ℕ → Bool)) (_ : IsProbabilityMeasure P₀) (_ : IsProbabilityMeasure P₁),
      let ℱ : Filtration ℕ inferInstance := iidFiltration Bool
      let E : ℕ → (ℕ → Bool) → ℝ≥0∞ := fun n ω ↦ ENNReal.ofReal (if ω n then 3 else 1 / 3)
      let c : ℕ → (ℕ → Bool) → ℝ := fun _ _ ↦ 1 / 2
      let lLo : ℕ → (ℕ → Bool) → ℝ := fun _ _ ↦ -Real.log 3
      let lHi : ℕ → (ℕ → Bool) → ℝ := fun _ _ ↦ Real.log 3
      let ψ := rung5QuadMajorant (boundedRange lLo lHi)
      let C : ℕ → ℝ := fun t ↦ (t : ℝ) * (1 / 2)
      let Ψ : ℕ → ℝ → ℝ≥0∞ := fun t s ↦
        if t = 0 ∨ s ≤ 0 then 0 else ENNReal.ofReal (1 + (t : ℝ) * s ^ 2)
      let Δ : ℝ := deviation C (1 / 2) 4
      IsLocallyAbsCont P₁ P₀ ℱ ∧
        IsBettingSequence E ℱ P₀ ∧
        IsDriftCertificate E c ℱ P₁ ∧
        IsMajorant E c ⊤ ψ ℱ P₁ ∧
        IsAggregate c ⊤ ψ C Ψ P₁ ∧
        Ψ 4 0 = 0 ∧
        (∀ s : ℝ, 0 < s → Ψ 4 s ≠ ⊤) ∧
        DifferentiableOn ℝ (fun s ↦ (Ψ 4 s).toReal) (Ioi 0) ∧
        StrictConvexOn ℝ (Ioi 0) (fun s ↦ (Ψ 4 s).toReal) ∧
        Tendsto (deriv (fun s ↦ (Ψ 4 s).toReal)) (𝓝[>] 0) (𝓝 0) ∧
        0 < Δ ∧
        (∃! sStar : ℝ, sStar ∈ Ioi 0 ∧ deriv (fun s ↦ (Ψ 4 s).toReal) sStar = Δ) ∧
        (∀ sStar : ℝ, sStar ∈ Ioi 0 → deriv (fun s ↦ (Ψ 4 s).toReal) sStar = Δ →
          sStar * Δ - (Ψ 4 sStar).toReal < 0) ∧
        rateFun ⊤ (Ψ 4) Δ = 0 := by
  have : IsProbabilityMeasure boolLRμ₀ := isProbabilityMeasure_boolLRμ₀
  have : IsProbabilityMeasure boolLRμ₁ := isProbabilityMeasure_boolLRμ₁
  have hP₀ : IsProbabilityMeasure (iidMeasure boolLRμ₀) := inferInstance
  have hP₁ : IsProbabilityMeasure (iidMeasure boolLRμ₁) := inferInstance
  refine ⟨iidMeasure boolLRμ₀, iidMeasure boolLRμ₁, hP₀, hP₁, ?_⟩
  intro ℱ E c lLo lHi ψ C Ψ Δ
  have hlog3_gt := one_lt_log_three
  have hlog3_lt := log_three_lt_six_fifths
  have hE_meas : ∀ n, Measurable[ℱ (n + 1)] (E n) := fun n ↦
    (measurable_of_countable boolLReStep).comp (measurable_coord_iidFiltration Bool n)
  have hdrift : IsDriftCertificate E c ℱ (iidMeasure boolLRμ₁) :=
    isDriftCertificate_boolLRE (by linarith) (by linarith)
  have hmaj : IsMajorant E c ⊤ ψ ℱ (iidMeasure boolLRμ₁) :=
    isMajorant_rung5Quad isBoundedLogHyp_boolLRE hE_meas hdrift
  have hagg : IsAggregate c ⊤ ψ C Ψ (iidMeasure boolLRμ₁) := by
    refine isAggregate_iff.mpr ⟨by simp [C], fun s ↦ by simp [Ψ], fun t ↦ by simp [Ψ],
      fun t ↦ ae_of_all _ fun ω ↦ by simp [C, c], fun t s hs0 _ ↦ ae_of_all _ fun ω ↦ ?_⟩
    by_cases ht : t = 0
    · subst ht; simp [Ψ]
    · rcases eq_or_lt_of_le hs0 with rfl | hs_pos
      · simp [Ψ, ψ]
      · have hnot : ¬ (t = 0 ∨ s ≤ 0) := by push Not; exact ⟨ht, hs_pos⟩
        simp only [Ψ, hnot, ↓reduceIte]
        have hstep : ∀ k : ℕ, ψ k s ω = ENNReal.ofReal ((Real.log 3) ^ 2 / 2 * s ^ 2) := fun k ↦ by
          dsimp [ψ]
          rw [rung5QuadMajorant_def, boundedRange_def]
          dsimp [lLo, lHi]; congr 1; ring
        simp_rw [hstep]
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          show (t : ℝ≥0∞) = ENNReal.ofReal (t : ℝ) by simp,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg t)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hcoeff : (Real.log 3) ^ 2 / 2 ≤ 1 := by nlinarith
        have hle1 : (t : ℝ) * ((Real.log 3) ^ 2 / 2 * s ^ 2) ≤ (t : ℝ) * s ^ 2 :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hcoeff (sq_nonneg s) |>.trans_eq (one_mul _))
            (Nat.cast_nonneg t)
        linarith
  have hφ_eq : ∀ s : ℝ, 0 < s → (Ψ 4 s).toReal = 1 + 4 * s ^ 2 := fun s hs ↦ by
    have hnot : ¬ ((4 : ℕ) = 0 ∨ s ≤ 0) := by push Not; exact ⟨by norm_num, hs⟩
    simp only [Ψ, hnot, ↓reduceIte, Nat.cast_ofNat]
    exact ENNReal.toReal_ofReal (by positivity)
  have hφ_ev : ∀ s : ℝ, 0 < s → (fun u ↦ (Ψ 4 u).toReal) =ᶠ[𝓝 s] fun u ↦ 1 + 4 * u ^ 2 :=
    fun s hs ↦ Filter.eventually_of_mem (Ioi_mem_nhds hs) fun u hu ↦ hφ_eq u hu
  have hhasDeriv : ∀ s : ℝ, 0 < s → HasDerivAt (fun u ↦ (Ψ 4 u).toReal) (8 * s) s := fun s hs ↦ by
    have hq : HasDerivAt (fun u : ℝ ↦ 1 + 4 * u ^ 2) (8 * s) s := by
      have h1 : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * s) s := by
        simpa using (hasDerivAt_id s).fun_pow 2
      convert ((h1.const_mul 4).const_add 1) using 1; ring
    exact hq.congr_of_eventuallyEq (hφ_ev s hs)
  have hderiv_eq : ∀ s : ℝ, 0 < s → deriv (fun u ↦ (Ψ 4 u).toReal) s = 8 * s := fun s hs ↦
    (hhasDeriv s hs).deriv
  have hdiff : DifferentiableOn ℝ (fun s ↦ (Ψ 4 s).toReal) (Ioi 0) := fun s hs ↦
    (hhasDeriv s hs).differentiableAt.differentiableWithinAt
  have hconv : StrictConvexOn ℝ (Ioi 0) (fun s ↦ (Ψ 4 s).toReal) := by
    have hmono : StrictMonoOn (deriv (fun s ↦ (Ψ 4 s).toReal)) (interior (Ioi (0 : ℝ))) := by
      rw [interior_Ioi]
      intro x hx y hy hxy
      rw [hderiv_eq x hx, hderiv_eq y hy]; linarith
    exact hmono.strictConvexOn_of_deriv (convex_Ioi 0) hdiff.continuousOn
  have htend0 : Tendsto (deriv (fun s ↦ (Ψ 4 s).toReal)) (𝓝[>] 0) (𝓝 0) := by
    have hlin : Tendsto (fun s : ℝ ↦ 8 * s) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun s : ℝ ↦ 8 * s) := continuous_const.mul continuous_id
      simpa using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    exact hlin.congr' (eventually_nhdsWithin_of_forall fun s hs ↦ (hderiv_eq s hs).symm)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt1 : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
  have hΔ_eq : Δ = 2 - Real.log 2 := by
    dsimp [Δ, C]; rw [deviation_def, one_div_one_div]; norm_num; linarith
  have hΔ_pos : 0 < Δ := by linarith
  have hΔ_lt2 : Δ < 2 := by linarith
  have huniq : ∃! sStar : ℝ, sStar ∈ Ioi 0 ∧ deriv (fun s ↦ (Ψ 4 s).toReal) sStar = Δ := by
    refine ⟨Δ / 8, ⟨by rw [mem_Ioi]; linarith, ?_⟩, ?_⟩
    · rw [hderiv_eq (Δ / 8) (by linarith)]; ring
    · rintro s ⟨hs, hds⟩; rw [hderiv_eq s hs] at hds; linarith
  have hneg_at_star : ∀ sStar : ℝ, sStar ∈ Ioi 0 → deriv (fun s ↦ (Ψ 4 s).toReal) sStar = Δ →
      sStar * Δ - (Ψ 4 sStar).toReal < 0 := by
    intro sStar hs hds
    rw [hderiv_eq sStar hs] at hds
    have hs_eq : sStar = Δ / 8 := by linarith
    rw [hφ_eq sStar hs, hs_eq]; nlinarith
  have hrate0 : rateFun ⊤ (Ψ 4) Δ = 0 := by
    refine le_antisymm (rateFun_le fun s hs0 _ _ ↦ ?_) bot_le
    rcases eq_or_lt_of_le hs0 with rfl | hs_pos
    · simp [Ψ]
    · rw [hφ_eq s hs_pos]
      refine le_of_eq (ENNReal.ofReal_eq_zero.mpr ?_)
      have hquad : s * Δ - (1 + 4 * s ^ 2) = Δ ^ 2 / 16 - 1 - 4 * (s - Δ / 8) ^ 2 := by ring
      rw [hquad]; nlinarith [sq_nonneg (s - Δ / 8)]
  refine ⟨isLocallyAbsCont_iidMeasure boolLRμ₁_ac_boolLRμ₀, isBettingSequence_boolLRE, hdrift,
    hmaj, hagg, by simp [Ψ], fun s hs ↦ by simp [Ψ, not_le.mpr hs],
    hdiff, hconv, htend0, hΔ_pos, huniq, hneg_at_star, hrate0⟩

/-- **Intended-domain joint non-vacuity witness**: on the i.i.d. Bernoulli likelihood-ratio
filtered space `(ℕ → Bool)` (`μ₀ = (1/4, 3/4)`, `μ₁ = (3/4, 1/4)`, `E_n ∈ {3, 1/3}`, `c_n ≡ 1 / 2`,
`α = 1 / 2`, `t = 4`), all standing assumptions (`IsLocallyAbsCont`, `IsBettingSequence`,
`IsDriftCertificate`), ladder hypotheses (`IsBoundedLogHyp`, `IsIIDIncHyp`, `IsCeilingHyp`),
strictly positive deviation `0 < Δ_4`, and the anytime-valid type-I guarantee hold simultaneously.
-/
theorem intendedDomain_nonvacuity_witness :
    ∃ (μ₀ μ₁ : Measure Bool) (_ : IsProbabilityMeasure μ₀) (_ : IsProbabilityMeasure μ₁)
      (P₀ P₁ : Measure (ℕ → Bool)) (_ : IsProbabilityMeasure P₀) (_ : IsProbabilityMeasure P₁),
      let ℱ : Filtration ℕ inferInstance := iidFiltration Bool
      let eStep : Bool → ℝ≥0∞ := fun b ↦ ENNReal.ofReal (if b then 3 else 1 / 3)
      let E : ℕ → (ℕ → Bool) → ℝ≥0∞ := fun n ω ↦ eStep (ω n)
      let c : ℕ → (ℕ → Bool) → ℝ := fun _ _ ↦ 1 / 2
      P₀ = iidMeasure μ₀ ∧
        P₁ = iidMeasure μ₁ ∧
        IsLocallyAbsCont P₁ P₀ ℱ ∧
        IsBettingSequence E ℱ P₀ ∧
        IsDriftCertificate E c ℱ P₁ ∧
        IsBoundedLogHyp E (fun _ _ ↦ -Real.log 3) (fun _ _ ↦ Real.log 3) ℱ P₁ ∧
        IsIIDIncHyp μ₁ eStep ((1 / 2) * Real.log 3) ∧
        IsCeilingHyp E c (Real.log 3 - 1 / 2) ℱ P₁ ∧
        0 < deviation (fun k ↦ (k : ℝ) * (1 / 2)) (1 / 2) 4 ∧
        P₀.real {ω | rejectionTime E (1 / 2) ω < ⊤} ≤ 1 / 2 := by
  have hμ₀ : IsProbabilityMeasure boolLRμ₀ := isProbabilityMeasure_boolLRμ₀
  have hμ₁ : IsProbabilityMeasure boolLRμ₁ := isProbabilityMeasure_boolLRμ₁
  have hP₀ : IsProbabilityMeasure (iidMeasure boolLRμ₀) := inferInstance
  have hP₁ : IsProbabilityMeasure (iidMeasure boolLRμ₁) := inferInstance
  refine ⟨boolLRμ₀, boolLRμ₁, hμ₀, hμ₁, iidMeasure boolLRμ₀, iidMeasure boolLRμ₁, hP₀, hP₁, ?_⟩
  intro ℱ eStep E c
  have hlog3 := one_lt_log_three
  have hlogVal : ∀ b : Bool, logVal eStep b = if b then Real.log 3 else -Real.log 3 := fun b ↦ by
    rw [logVal_def]; dsimp [eStep]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ENNReal.log_ofReal_of_pos (by norm_num : (0 : ℝ) < 1 / 3), EReal.toReal_coe,
        one_div, Real.log_inv]
    · simp only [↓reduceIte]
      rw [ENNReal.log_ofReal_of_pos (by norm_num : (0 : ℝ) < 3), EReal.toReal_coe]
  have hiid : IsIIDIncHyp boolLRμ₁ eStep ((1 / 2) * Real.log 3) := by
    refine isIIDIncHyp_iff.mpr ⟨measurable_of_countable _, ae_of_all _ fun b ↦ ?_,
      Integrable.of_finite, ?_, by linarith⟩
    · dsimp [eStep]
      split_ifs <;> exact ⟨ENNReal.ofReal_pos.mpr (by norm_num), ENNReal.ofReal_lt_top⟩
    · rw [integral_fintype Integrable.of_finite]
      simp only [Fintype.sum_bool, hlogVal, ↓reduceIte, Bool.false_eq_true, smul_eq_mul]
      have hrt : boolLRμ₁.real {true} = 3 / 4 := by
        rw [measureReal_def]
        simp [boolLRμ₁, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3 / 4)]
      have hrf : boolLRμ₁.real {false} = 1 / 4 := by
        rw [measureReal_def]
        simp [boolLRμ₁]
      rw [hrt, hrf]; ring
  have hceil : IsCeilingHyp E c (Real.log 3 - 1 / 2) ℱ (iidMeasure boolLRμ₁) := by
    refine isCeilingHyp_iff.mpr
      ⟨fun _ ↦ measurable_const, by linarith, fun n ↦ ae_of_all _ fun ω ↦ ?_⟩
    change logIncrement boolLRE n ω ≤ _
    rw [logIncrement_eq_coe_logIncrementReal (boolLRE_pos n ω) (boolLRE_lt_top n ω),
      logIncrementReal_boolLRE]
    dsimp [c]; rw [← EReal.coe_sub, ← EReal.coe_add, EReal.coe_le_coe_iff]; split_ifs <;> linarith
  have hΔ : 0 < deviation (fun k ↦ (k : ℝ) * (1 / 2)) (1 / 2) 4 := by
    rw [deviation_def, one_div_one_div]
    have hlog2 : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
    norm_num; linarith
  exact ⟨rfl, rfl, isLocallyAbsCont_iidMeasure boolLRμ₁_ac_boolLRμ₀, isBettingSequence_boolLRE,
    isDriftCertificate_boolLRE (by linarith) (by linarith), isBoundedLogHyp_boolLRE, hiid, hceil,
    hΔ, typeI_error_le isBettingSequence_boolLRE (by norm_num)⟩

end BernoulliLikelihoodRatio

end Papers.arxiv_2609_27766
