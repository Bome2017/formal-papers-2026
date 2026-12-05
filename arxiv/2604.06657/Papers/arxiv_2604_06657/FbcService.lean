module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanxi Zhang, Mingwu Yao, Qinghai Yang, Muyu
   Mei, "Network-Wide PAoI Guarantee in CF-mMIMO Networks with S&C Coexistence: A Unified
   Framework for Spatial Partitioning Toward xURLLC", arXiv:2604.06657 (v1),
   https://arxiv.org/abs/2604.06657. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_06657.SncQueue
public import PaperLib.InformationTheory.ChannelCapacity.FiniteBlocklength.Dispersion
public import PaperLib.Probability.Cdf.QuantileConvergence
public import PaperLib.Probability.Concentration.GeometricSum
public import PaperLib.Probability.GaussianTail.MillsRatio
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Probability.Moments.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Geometric.Basic

/-!
# Finite-Blocklength Service Rate, Shifted-Geometric MGFs, and Stochastic Dominance

Formalization of finite-blocklength coding (FBC) rate/error inversion, shifted-geometric MGF
identities, joint non-vacuity of Lemma 2, and first-order stochastic dominance for the
conditional service-time MGF from `arXiv:2604.06657v1` under standard Lean axioms:

1. **FBC rate & decoding error (`Eq. (1)`, Sec. II-A & VI-D)**: `fbcRate`,
   `fbcRate_eq_mul_fblAchievableRate`, `fbcEffectiveRate`, `fbcErrorProb`,
   `fbcErrorProb_eq_fblDecodingError`, `fbcErrorProb_pos`, `fbcErrorProb_lt_one`,
   `fbcErrorProb_mem_Ioo`, `fbcRate_fbcErrorProb`, `fbcRate_eq_effective_iff`,
   `fbcErrorProb_fbcRate`, `strictAntiOn_fbcErrorProb`.
2. **Shifted-geometric MGF (`Eq. (10)`, Sec. IV-B) & Lemma 2 witness**:
   `shiftedGeometric_integrable_exp_iff`, `shiftedGeometric_mgf_eq`,
   `shiftedGeometric_mgf_eq_inv`, `shiftedGeometric_not_integrable_exp_of_le`,
   `lemma2_hypotheses_nonvacuous`.
3. **Conditional service MGF & `Remark 1` stochastic dominance (Sec. VI-D)**: `condServiceMgf`,
   `condServiceMgf_eq_div_exp_neg`, `condServiceMgf_eq_mgf`, `strictAntiOn_condServiceMgf_fbc`,
   `stochastic_dominance_cdf_iff_ccdf`, `stochastic_dominance_antitone_integral_le`,
   `condServiceMgf_fbc_integral_le`.
-/

namespace Papers.arxiv_2604_06657

public section

noncomputable section

open MeasureTheory ProbabilityTheory PaperLib
open scoped Topology

/-! ### 1. FBC Achievable Rate and Decoding Error Probability (Sec. II-A, VI-D) -/

/-- FBC achievable data rate (Eq. (1), `bare_jrnl.tex:768`) in bits/s for
bandwidth `B_c`, blocklength `N_blk`, SINR `γ`, and decoding error probability `ε`. -/
def fbcRate (B_c N_blk γ ε : ℝ) : ℝ := (B_c / Real.log 2) * (Real.log (1 + γ) -
  Real.sqrt (InformationTheory.channelDispersion γ / N_blk) *
    ProbabilityTheory.stdNormalUpperQuantile ε)

/-- Definitional unfolding of `fbcRate`. -/
lemma fbcRate_def (B_c N_blk γ ε : ℝ) : fbcRate B_c N_blk γ ε = (B_c / Real.log 2) *
    (Real.log (1 + γ) - Real.sqrt (InformationTheory.channelDispersion γ / N_blk) *
      ProbabilityTheory.stdNormalUpperQuantile ε) := by rfl

/-- Simp evaluation of `fbcRate`. -/
@[simp] theorem fbcRate_apply (B_c N_blk γ ε : ℝ) : fbcRate B_c N_blk γ ε =
    (B_c / Real.log 2) * (Real.log (1 + γ) -
      Real.sqrt (InformationTheory.channelDispersion γ / N_blk) *
        ProbabilityTheory.stdNormalUpperQuantile ε) := by rfl

/-- Bridge from `fbcRate` to `InformationTheory.fblAchievableRate` on a single AWGN channel. -/
theorem fbcRate_eq_mul_fblAchievableRate {B_c N_blk γ ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) :
    fbcRate B_c N_blk γ ε =
      B_c * InformationTheory.fblAchievableRate N_blk (fun _ : Fin 1 ↦ γ) ε := by
  rw [fbcRate_apply, InformationTheory.fblAchievableRate_const, Nat.cast_one, one_mul,
    ProbabilityTheory.stdNormalUpperQuantile_apply,
    ProbabilityTheory.stdNormalQuantile_one_sub hε.1 hε.2,
    ProbabilityTheory.stdNormalQuantile_eq_quantile, Real.logb]
  ring

/-- Effective downlink rate `R_eff = B_c * L / τ_d` (Sec. VI-D, `bare_jrnl.tex:1028`). -/
def fbcEffectiveRate (B_c L τ_d : ℝ) : ℝ := B_c * L / τ_d
/-- Definitional unfolding of `fbcEffectiveRate`. -/
lemma fbcEffectiveRate_def (B_c L τ_d : ℝ) : fbcEffectiveRate B_c L τ_d = B_c * L / τ_d := by rfl
/-- Simp evaluation of `fbcEffectiveRate`. -/
@[simp] theorem fbcEffectiveRate_apply (B_c L τ_d : ℝ) :
    fbcEffectiveRate B_c L τ_d = B_c * L / τ_d := by rfl

/-- FBC decoding error probability `ε(γ)` for packet length `L`, data blocklength `τ_d`, and
SINR `γ` (`bare_jrnl.tex:1030`). -/
def fbcErrorProb (L τ_d γ : ℝ) : ℝ := ProbabilityTheory.gaussianQ
  ((Real.log (1 + γ) - L * Real.log 2 / τ_d) /
    Real.sqrt (InformationTheory.channelDispersion γ / τ_d))

/-- Definitional unfolding of `fbcErrorProb`. -/
lemma fbcErrorProb_def (L τ_d γ : ℝ) : fbcErrorProb L τ_d γ = ProbabilityTheory.gaussianQ
    ((Real.log (1 + γ) - L * Real.log 2 / τ_d) /
      Real.sqrt (InformationTheory.channelDispersion γ / τ_d)) := by rfl

/-- Simp evaluation of `fbcErrorProb`. -/
@[simp] theorem fbcErrorProb_apply (L τ_d γ : ℝ) : fbcErrorProb L τ_d γ =
    ProbabilityTheory.gaussianQ ((Real.log (1 + γ) - L * Real.log 2 / τ_d) /
      Real.sqrt (InformationTheory.channelDispersion γ / τ_d)) := by rfl

/-- Bridge from `fbcErrorProb` to `InformationTheory.fblDecodingError` for `0 < τ_d`. -/
theorem fbcErrorProb_eq_fblDecodingError (L : ℝ) {τ_d : ℝ} (hτ : 0 < τ_d) (γ : ℝ) :
    fbcErrorProb L τ_d γ =
      InformationTheory.fblDecodingError τ_d (fun _ : Fin 1 ↦ γ) (L / τ_d) := by
  rw [fbcErrorProb_apply, InformationTheory.fblDecodingError_def,
    InformationTheory.fblNormalArg_const Nat.zero_lt_one,
    InformationTheory.fblNormalArgScalar_def, Nat.cast_one, div_one, Real.sqrt_div' _ hτ.le]
  congr 1; rw [div_div_eq_mul_div, mul_comm _ (Real.sqrt τ_d), div_mul_eq_mul_div]

/-- `fbcErrorProb` is strictly positive everywhere. -/
theorem fbcErrorProb_pos (L τ_d γ : ℝ) : 0 < fbcErrorProb L τ_d γ := gaussianQ_pos _
/-- `fbcErrorProb` is strictly less than `1` everywhere. -/
theorem fbcErrorProb_lt_one (L τ_d γ : ℝ) : fbcErrorProb L τ_d γ < 1 := gaussianQ_lt_one _
/-- `fbcErrorProb` takes values in `(0, 1)`. -/
theorem fbcErrorProb_mem_Ioo (L τ_d γ : ℝ) : fbcErrorProb L τ_d γ ∈ Set.Ioo 0 1 :=
  ⟨fbcErrorProb_pos L τ_d γ, fbcErrorProb_lt_one L τ_d γ⟩

/-- Evaluating `fbcRate` at `fbcErrorProb L τ_d γ` recovers `fbcEffectiveRate`. -/
theorem fbcRate_fbcErrorProb (B_c L : ℝ) {τ_d γ : ℝ} (hτ : 0 < τ_d) (hγ : 0 < γ) :
    fbcRate B_c τ_d γ (fbcErrorProb L τ_d γ) = fbcEffectiveRate B_c L τ_d := by
  rw [fbcRate_eq_mul_fblAchievableRate (fbcErrorProb_mem_Ioo L τ_d γ),
    fbcErrorProb_eq_fblDecodingError L hτ,
    InformationTheory.fblAchievableRate_fblDecodingError (L / τ_d) Nat.zero_lt_one hτ
      (fun _ ↦ hγ),
    fbcEffectiveRate_apply, mul_div_assoc]

/-- Equivalence between matching the effective rate and matching `fbcErrorProb` (`0 < B_c`). -/
theorem fbcRate_eq_effective_iff {B_c L τ_d γ ε : ℝ} (hB : 0 < B_c) (hτ : 0 < τ_d)
    (hγ : 0 < γ) (hε : ε ∈ Set.Ioo 0 1) :
    fbcRate B_c τ_d γ ε = fbcEffectiveRate B_c L τ_d ↔ fbcErrorProb L τ_d γ = ε := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [← h]; exact fbcRate_fbcErrorProb B_c L hτ hγ⟩
  rw [fbcRate_eq_mul_fblAchievableRate hε, fbcEffectiveRate_apply, mul_div_assoc] at h
  have hrate : InformationTheory.fblAchievableRate τ_d (fun _ : Fin 1 ↦ γ) ε = L / τ_d :=
    mul_left_cancel₀ hB.ne' h
  rw [fbcErrorProb_eq_fblDecodingError L hτ, ← hrate]
  exact InformationTheory.fblDecodingError_fblAchievableRate Nat.zero_lt_one hτ (fun _ ↦ hγ)
    hε.1 hε.2

/-- Inverting `fbcRate = fbcEffectiveRate` yields `fbcErrorProb = ε`. -/
theorem fbcErrorProb_fbcRate {B_c L τ_d γ ε : ℝ} (hB : 0 < B_c) (hτ : 0 < τ_d) (hγ : 0 < γ)
    (hε : ε ∈ Set.Ioo 0 1) (hrate : fbcRate B_c τ_d γ ε = fbcEffectiveRate B_c L τ_d) :
    fbcErrorProb L τ_d γ = ε :=
  (fbcRate_eq_effective_iff hB hτ hγ hε).mp hrate

/-- For `0 < τ_d` and `0 ≤ L`, `fbcErrorProb L τ_d` is strictly decreasing in SNR `γ > 0`. -/
theorem strictAntiOn_fbcErrorProb {L τ_d : ℝ} (hτ : 0 < τ_d) (hL : 0 ≤ L) :
    StrictAntiOn (fbcErrorProb L τ_d) (Set.Ioi 0) := fun γ₁ hγ₁ γ₂ hγ₂ hlt ↦ by
  rw [fbcErrorProb_eq_fblDecodingError L hτ, fbcErrorProb_eq_fblDecodingError L hτ]
  exact InformationTheory.strictAntiOn_fblDecodingError_const_snr Nat.zero_lt_one hτ
    (div_nonneg hL hτ.le) hγ₁ hγ₂ hlt

/-! ### 2. Shifted-Geometric MGF (Eq. (10)) and Lemma 2 Non-Vacuity -/

/-- Exact exponential integrability domain for `ω ↦ (ι ω : ℝ) * T_s` when `ι` follows
`shiftedGeometricMeasure p` (`p ≠ 0`). -/
theorem shiftedGeometric_integrable_exp_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ι : Ω → ℕ} {p : unitInterval} (hp : p ≠ 0) (hι : HasLaw ι (shiftedGeometricMeasure p) P)
    (T_s θ : ℝ) :
    Integrable (fun ω ↦ Real.exp (θ * ((ι ω : ℝ) * T_s))) P ↔
      (1 - (p : ℝ)) * Real.exp (θ * T_s) < 1 := by
  have hcast : Measurable (Nat.cast : ℕ → ℝ) := Measurable.of_discrete
  have hsucc : Measurable Nat.succ := Measurable.of_discrete
  have hlaw : HasLaw (fun ω ↦ (ι ω : ℝ)) ((shiftedGeometricMeasure p).map Nat.cast) P :=
    (hasLaw_map hcast.aemeasurable).fun_comp hι
  rw [show (fun ω ↦ Real.exp (θ * ((ι ω : ℝ) * T_s))) =
      (fun x : ℝ ↦ Real.exp ((θ * T_s) * x)) ∘ (fun ω ↦ (ι ω : ℝ)) from by
        ext ω; dsimp; ring_nf,
    ← integrable_map_measure (by fun_prop) hlaw.aemeasurable, hlaw.map_eq,
    shiftedGeometricMeasure_def, Measure.map_map hcast hsucc,
    integrable_map_measure (by fun_prop) (hcast.comp hsucc).aemeasurable]
  have hfun : (fun k : ℕ ↦ Real.exp ((θ * T_s) * ((Nat.cast : ℕ → ℝ) k.succ))) =
      fun k : ℕ ↦ Real.exp (θ * T_s) * Real.exp ((θ * T_s) * (k : ℝ)) := by
    ext k; simp only [Nat.cast_succ]; rw [mul_add, mul_one, add_comm, Real.exp_add]
  change Integrable (fun k : ℕ ↦ Real.exp ((θ * T_s) * ((Nat.cast : ℕ → ℝ) k.succ)))
    (geometricMeasure p) ↔ _
  rw [hfun, integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (Real.exp_ne_zero _))]
  have hgeom := TauCeti.Probability.integrable_exp_mul_id_map_cast_geometricMeasure_iff hp (θ * T_s)
  rwa [integrable_map_measure (by fun_prop) hcast.aemeasurable] at hgeom

/-- MGF of a scaled 1-based geometric variable (`Eq. (10)`, first line)
on its exact convergence domain `(1 - p) * exp (θ * T_s) < 1`. -/
theorem shiftedGeometric_mgf_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ι : Ω → ℕ}
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hι : HasLaw ι (shiftedGeometricMeasure p) P)
    {T_s θ : ℝ} (hconv : (1 - (p : ℝ)) * Real.exp (θ * T_s) < 1) :
    mgf (fun ω ↦ (ι ω : ℝ) * T_s) P θ =
      (p : ℝ) * Real.exp (θ * T_s) / (1 - (1 - (p : ℝ)) * Real.exp (θ * T_s)) := by
  have hp : p ≠ 0 := fun h ↦ hp0.ne' (congrArg Subtype.val h)
  have hcast : Measurable (Nat.cast : ℕ → ℝ) := Measurable.of_discrete
  have hsucc : Measurable Nat.succ := Measurable.of_discrete
  have hlaw : HasLaw (fun ω ↦ (ι ω : ℝ)) ((shiftedGeometricMeasure p).map Nat.cast) P :=
    (hasLaw_map hcast.aemeasurable).fun_comp hι
  rw [show mgf (fun ω ↦ (ι ω : ℝ) * T_s) P θ = mgf (fun ω ↦ (ι ω : ℝ)) P (θ * T_s) from by
        simp only [mgf]; congr 1; ext ω; ring,
    ← mgf_id_map hlaw.aemeasurable, hlaw.map_eq, shiftedGeometricMeasure_def,
    Measure.map_map hcast hsucc, mgf_id_map (hcast.comp hsucc).aemeasurable,
    show ((Nat.cast : ℕ → ℝ) ∘ Nat.succ) = fun k : ℕ ↦ (k : ℝ) + 1 from by
      ext k; simp [Nat.succ_eq_add_one],
    mgf_add_const, mul_one, ← mgf_id_map hcast.aemeasurable,
    TauCeti.Probability.mgf_id_map_cast_geometricMeasure hp hconv, div_mul_eq_mul_div]

/-- Inverse-reciprocal form of the scaled shifted-geometric MGF (`Eq. (10)`, second line). -/
theorem shiftedGeometric_mgf_eq_inv {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ι : Ω → ℕ}
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hι : HasLaw ι (shiftedGeometricMeasure p) P)
    {T_s θ : ℝ} (hconv : (1 - (p : ℝ)) * Real.exp (θ * T_s) < 1) :
    mgf (fun ω ↦ (ι ω : ℝ) * T_s) P θ =
      ((Real.exp (-(θ * T_s)) - 1) * (p : ℝ)⁻¹ + 1)⁻¹ := by
  rw [shiftedGeometric_mgf_eq hp0 hι hconv]
  have hden1 : 1 - (1 - (p : ℝ)) * Real.exp (θ * T_s) ≠ 0 := (sub_pos.mpr hconv).ne'
  have hexp_pos : 0 < Real.exp (θ * T_s) := Real.exp_pos _
  have hden2 : (Real.exp (-(θ * T_s)) - 1) * (p : ℝ)⁻¹ + 1 ≠ 0 := fun h ↦ by
    have hid : ((Real.exp (-(θ * T_s)) - 1) * (p : ℝ)⁻¹ + 1) *
        ((p : ℝ) * Real.exp (θ * T_s)) = 1 - (1 - (p : ℝ)) * Real.exp (θ * T_s) := by
      rw [Real.exp_neg]; field_simp [hp0.ne', hexp_pos.ne']; ring
    exact hden1 (hid ▸ (by rw [h, zero_mul]))
  rw [Real.exp_neg]; field_simp [hp0.ne', hexp_pos.ne', hden1, hden2]; ring

/-- Non-integrability outside the shifted-geometric MGF pole (`1 ≤ (1 - p) * exp (θ * T_s)`). -/
theorem shiftedGeometric_not_integrable_exp_of_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ι : Ω → ℕ} {p : unitInterval} (hp : p ≠ 0) (hι : HasLaw ι (shiftedGeometricMeasure p) P)
    {T_s θ : ℝ} (hle : 1 ≤ (1 - (p : ℝ)) * Real.exp (θ * T_s)) :
    ¬ Integrable (fun ω ↦ Real.exp (θ * ((ι ω : ℝ) * T_s))) P := by
  rw [shiftedGeometric_integrable_exp_iff hp hι T_s θ]; exact not_lt_of_ge hle

/-- Joint non-vacuity of all hypotheses of `paoi_mgf_bound` and `pavp_mgf_upper_bound` (`Lemma 2`):
an infinite product of shifted-geometric inter-arrival times (`p_A = 1/2`, `T_s = 1`) and
shifted-geometric service times (`p_S = 3/4`, `T_c = 1`) at `θ = Real.log (5 / 4) > 0`, where
`mgf A₁ P (-θ) * mgf S₁ P θ = (2 / 3) * (15 / 11) = 10 / 11 < 1`. -/
theorem lemma2_hypotheses_nonvacuous :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (TA TS : ℕ → Ω → ℝ) (θ : ℝ),
      0 < θ ∧
      (∀ k, 1 ≤ k → Measurable (fun ω ↦ TA (k + 1) ω - TA k ω)) ∧
      (∀ k, 1 ≤ k → Measurable (TS k)) ∧
      (∀ k, 1 ≤ k → ∀ ω, 0 ≤ TA (k + 1) ω - TA k ω) ∧
      iIndepFun (Sum.elim (fun k : ℕ ↦ fun ω ↦ TA (k + 2) ω - TA (k + 1) ω)
        (fun k : ℕ ↦ TS (k + 1))) P ∧
      (∀ k, 1 ≤ k → IdentDistrib (fun ω ↦ TA (k + 1) ω - TA k ω)
        (fun ω ↦ TA 2 ω - TA 1 ω) P P) ∧
      (∀ k, 1 ≤ k → IdentDistrib (TS k) (TS 1) P P) ∧
      Integrable (fun ω ↦ Real.exp (θ * (TA 2 ω - TA 1 ω))) P ∧
      Integrable (fun ω ↦ Real.exp (θ * TS 1 ω)) P ∧
      mgf (fun ω ↦ TA 2 ω - TA 1 ω) P (-θ) * mgf (TS 1) P θ = 10 / 11 ∧
      mgf (fun ω ↦ TA 2 ω - TA 1 ω) P (-θ) * mgf (TS 1) P θ < 1 := by
  let pA : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let pS : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩
  let μ : ℕ ⊕ ℕ → Measure ℕ :=
    Sum.elim (fun _ ↦ shiftedGeometricMeasure pA) (fun _ ↦ shiftedGeometricMeasure pS)
  have : ∀ i, IsProbabilityMeasure (μ i) := fun i ↦ by
    cases i <;> exact instIsProbabilityMeasureShiftedGeometricMeasure _
  let Ω := (ℕ ⊕ ℕ) → ℕ; let P : Measure Ω := Measure.infinitePi μ
  let TA : ℕ → Ω → ℝ := fun m ω ↦ ∑ j ∈ Finset.range m, (ω (.inl j) : ℝ)
  let TS : ℕ → Ω → ℝ := fun m ω ↦ (ω (.inr m) : ℝ)
  let θ : ℝ := Real.log (5 / 4)
  have hθ : 0 < θ := Real.log_pos (by norm_num)
  have hdiff : ∀ k ω, TA (k + 1) ω - TA k ω = (ω (Sum.inl k) : ℝ) := fun k ω ↦ by
    simp only [TA, Finset.sum_range_succ, add_sub_cancel_left]
  have hcast : Measurable (Nat.cast : ℕ → ℝ) := Measurable.of_discrete
  have hA_meas : ∀ k, 1 ≤ k → Measurable (fun ω ↦ TA (k + 1) ω - TA k ω) := fun k _ ↦ by
    simp_rw [hdiff]; exact hcast.comp (measurable_pi_apply (Sum.inl k))
  have hS_meas : ∀ k, 1 ≤ k → Measurable (TS k) := fun k _ ↦
    hcast.comp (measurable_pi_apply (Sum.inr k))
  have hlaw_A : ∀ k : ℕ, HasLaw (fun ω : Ω ↦ ω (Sum.inl k)) (shiftedGeometricMeasure pA) P :=
    fun k ↦ ⟨(measurable_pi_apply _).aemeasurable, Measure.infinitePi_map_eval μ (Sum.inl k)⟩
  have hlaw_S : ∀ k : ℕ, HasLaw (fun ω : Ω ↦ ω (Sum.inr k)) (shiftedGeometricMeasure pS) P :=
    fun k ↦ ⟨(measurable_pi_apply _).aemeasurable, Measure.infinitePi_map_eval μ (Sum.inr k)⟩
  have hindep : iIndepFun (Sum.elim (fun k : ℕ ↦ fun ω ↦ TA (k + 2) ω - TA (k + 1) ω)
      (fun k : ℕ ↦ TS (k + 1))) P := by
    have hpre := (ProbabilityTheory.iIndepFun_infinitePi (P := μ)
      (X := fun _ (n : ℕ) ↦ (n : ℝ)) (fun _ ↦ hcast)).precomp
      (Sum.map_injective.mpr ⟨Nat.succ_injective, Nat.succ_injective⟩)
    rwa [show (fun i (ω : Ω) ↦ (ω (Sum.map Nat.succ Nat.succ i) : ℝ)) = Sum.elim
        (fun k : ℕ ↦ fun ω ↦ TA (k + 2) ω - TA (k + 1) ω) (fun k : ℕ ↦ TS (k + 1)) from by
      ext i ω; cases i with | inl k => simp [hdiff (k + 1) ω] | inr k => rfl] at hpre
  have hA_ident : ∀ k, 1 ≤ k → IdentDistrib (fun ω ↦ TA (k + 1) ω - TA k ω)
      (fun ω ↦ TA 2 ω - TA 1 ω) P P := fun k hk ↦ ⟨(hA_meas k hk).aemeasurable,
    (hA_meas 1 le_rfl).aemeasurable, by
      rw [show (fun ω ↦ TA (k + 1) ω - TA k ω) = (Nat.cast : ℕ → ℝ) ∘ fun ω ↦ ω (.inl k) from
          funext (hdiff k),
        show (fun ω ↦ TA 2 ω - TA 1 ω) = (Nat.cast : ℕ → ℝ) ∘ fun ω ↦ ω (.inl 1) from
          funext (hdiff 1),
        ← Measure.map_map hcast (measurable_pi_apply _),
        ← Measure.map_map hcast (measurable_pi_apply _), (hlaw_A k).map_eq, (hlaw_A 1).map_eq]⟩
  have hS_ident : ∀ k, 1 ≤ k → IdentDistrib (TS k) (TS 1) P P := fun k hk ↦
    ⟨(hS_meas k hk).aemeasurable, (hS_meas 1 le_rfl).aemeasurable, by
      change P.map ((Nat.cast : ℕ → ℝ) ∘ fun ω ↦ ω (.inr k)) =
        P.map ((Nat.cast : ℕ → ℝ) ∘ fun ω ↦ ω (.inr 1))
      rw [← Measure.map_map hcast (measurable_pi_apply _),
        ← Measure.map_map hcast (measurable_pi_apply _), (hlaw_S k).map_eq, (hlaw_S 1).map_eq]⟩
  have hexp_pos : Real.exp θ = 5 / 4 := Real.exp_log (by norm_num)
  have hexp_neg : Real.exp (-θ) = 4 / 5 := by rw [Real.exp_neg, hexp_pos]; norm_num
  have hpA_ne : pA ≠ 0 := fun h ↦ by have := congrArg Subtype.val h; norm_num [pA] at this
  have hpS_ne : pS ≠ 0 := fun h ↦ by have := congrArg Subtype.val h; norm_num [pS] at this
  have hA_int : Integrable (fun ω ↦ Real.exp (θ * (TA 2 ω - TA 1 ω))) P := by
    simpa [hdiff, mul_one] using (shiftedGeometric_integrable_exp_iff hpA_ne (hlaw_A 1) 1 θ).mpr
      (by rw [mul_one, hexp_pos]; norm_num [pA])
  have hS_int : Integrable (fun ω ↦ Real.exp (θ * TS 1 ω)) P := by
    simpa [TS, mul_one] using (shiftedGeometric_integrable_exp_iff hpS_ne (hlaw_S 1) 1 θ).mpr
      (by rw [mul_one, hexp_pos]; norm_num [pS])
  have hmgfA : mgf (fun ω ↦ TA 2 ω - TA 1 ω) P (-θ) = 2 / 3 := by
    have h := shiftedGeometric_mgf_eq (by norm_num [pA] : 0 < (pA : ℝ)) (hlaw_A 1)
      (by rw [mul_one, hexp_neg]; norm_num [pA])
    rw [show (fun ω ↦ TA 2 ω - TA 1 ω) = fun ω ↦ (ω (.inl 1) : ℝ) * 1 from by
        ext ω; rw [hdiff 1, mul_one], h, mul_one, hexp_neg]; norm_num [pA]
  have hmgfS : mgf (TS 1) P θ = 15 / 11 := by
    have h := shiftedGeometric_mgf_eq (by norm_num [pS] : 0 < (pS : ℝ)) (hlaw_S 1)
      (by rw [mul_one, hexp_pos]; norm_num [pS])
    rw [show TS 1 = fun ω ↦ (ω (.inr 1) : ℝ) * 1 from by ext ω; simp [TS],
      h, mul_one, hexp_pos]; norm_num [pS]
  have hprod : mgf (fun ω ↦ TA 2 ω - TA 1 ω) P (-θ) * mgf (TS 1) P θ = 10 / 11 := by
    rw [hmgfA, hmgfS]; norm_num
  exact ⟨Ω, inferInstance, P, inferInstance, TA, TS, θ, hθ, hA_meas, hS_meas,
    fun k _ ω ↦ by rw [hdiff k ω]; exact Nat.cast_nonneg _, hindep, hA_ident, hS_ident,
    hA_int, hS_int, hprod, by linarith⟩

/-! ### 3. Conditional Service MGF and Remark 1 Stochastic Dominance -/

/-- Conditional service-time MGF `M_{T^S|Γ}(θ | γ)` at decoding error probability `ε`,
slot duration `T_c`, and tilt `θ` (`bare_jrnl.tex:1036`). -/
def condServiceMgf (ε T_c θ : ℝ) : ℝ :=
  ((1 - ε) * Real.exp (θ * T_c)) / (1 - ε * Real.exp (θ * T_c))
/-- Definitional unfolding of `condServiceMgf`. -/
lemma condServiceMgf_def (ε T_c θ : ℝ) : condServiceMgf ε T_c θ =
    ((1 - ε) * Real.exp (θ * T_c)) / (1 - ε * Real.exp (θ * T_c)) := by rfl
/-- Simp evaluation of `condServiceMgf`. -/
@[simp] theorem condServiceMgf_apply (ε T_c θ : ℝ) : condServiceMgf ε T_c θ =
    ((1 - ε) * Real.exp (θ * T_c)) / (1 - ε * Real.exp (θ * T_c)) := by rfl

/-- Reciprocal-exponential form `(1 - ε) / (exp (-(θ * T_c)) - ε)` of `condServiceMgf`
(`bare_jrnl.tex:1046`). -/
theorem condServiceMgf_eq_div_exp_neg (ε T_c θ : ℝ) :
    condServiceMgf ε T_c θ = (1 - ε) / (Real.exp (-(θ * T_c)) - ε) := by
  have hexp : Real.exp (θ * T_c) ≠ 0 := Real.exp_ne_zero _
  rw [condServiceMgf_apply, Real.exp_neg,
    ← mul_div_mul_right (1 - ε) ((Real.exp (θ * T_c))⁻¹ - ε) hexp]
  congr 1; rw [sub_mul, inv_mul_cancel₀ hexp]

/-- Bridge from a 1-based geometric retransmission count `J ~ Geom(1 - ε)` to `condServiceMgf`. -/
theorem condServiceMgf_eq_mgf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {J : Ω → ℕ}
    {ε T_c θ : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hJ : HasLaw J (shiftedGeometricMeasure ⟨1 - ε, sub_nonneg.mpr hε1.le,
      sub_le_self 1 hε0⟩) P)
    (hconv : ε * Real.exp (θ * T_c) < 1) :
    mgf (fun ω ↦ (J ω : ℝ) * T_c) P θ = condServiceMgf ε T_c θ := by
  let p : unitInterval := ⟨1 - ε, sub_nonneg.mpr hε1.le, sub_le_self 1 hε0⟩
  have h1p : 1 - (p : ℝ) = ε := by simp [p]
  rw [shiftedGeometric_mgf_eq (sub_pos.mpr hε1) hJ (by rwa [h1p]), h1p, condServiceMgf_apply]

private lemma strictMonoOn_condServiceMgf {T_c θ : ℝ} (hTc : 0 < T_c) (hθ : 0 < θ) :
    StrictMonoOn (fun ε ↦ condServiceMgf ε T_c θ) {ε : ℝ | ε * Real.exp (θ * T_c) < 1} := by
  intro ε₁ hε₁ ε₂ hε₂ hlt
  set a : ℝ := Real.exp (θ * T_c)
  have ha : 1 < a := Real.one_lt_exp_iff.mpr (mul_pos hθ hTc)
  rw [Set.mem_ofPred_eq] at hε₁ hε₂
  dsimp only; rw [condServiceMgf_apply, condServiceMgf_apply]
  change (1 - ε₁) * a / (1 - ε₁ * a) < (1 - ε₂) * a / (1 - ε₂ * a)
  rw [div_lt_div_iff₀ (sub_pos.mpr hε₁) (sub_pos.mpr hε₂)]
  have hfac : (1 - ε₂) * a * (1 - ε₁ * a) - (1 - ε₁) * a * (1 - ε₂ * a) =
      a * (ε₂ - ε₁) * (a - 1) := by ring
  linarith [mul_pos (mul_pos (zero_lt_one.trans ha) (sub_pos.mpr hlt)) (sub_pos.mpr ha)]

/-- For `0 < τ_d`, `0 ≤ L`, `0 < T_c`, and `0 < θ`,
`γ ↦ condServiceMgf (fbcErrorProb L τ_d γ) T_c θ` is strictly decreasing in SINR `γ > 0` on its
convergence domain. -/
theorem strictAntiOn_condServiceMgf_fbc {L τ_d T_c θ : ℝ} (hτ : 0 < τ_d) (hL : 0 ≤ L)
    (hTc : 0 < T_c) (hθ : 0 < θ) :
    StrictAntiOn (fun γ ↦ condServiceMgf (fbcErrorProb L τ_d γ) T_c θ)
      {γ : ℝ | 0 < γ ∧ fbcErrorProb L τ_d γ * Real.exp (θ * T_c) < 1} := fun _ h₁ _ h₂ hlt ↦
  strictMonoOn_condServiceMgf hTc hθ h₂.2 h₁.2 (strictAntiOn_fbcErrorProb hτ hL h₁.1 h₂.1 hlt)

private lemma probReal_Ioi_eq_one_sub {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : Measurable Z) (x : ℝ) :
    P.real {ω | x < Z ω} = 1 - P.real {ω | Z ω ≤ x} := by
  rw [show {ω | x < Z ω} = {ω | Z ω ≤ x}ᶜ by ext ω; simp [not_le],
    probReal_compl_eq_one_sub (measurableSet_le hZ measurable_const)]

private lemma probReal_preimage_Iic_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : Measurable Z) (c : ℝ) :
    P.real (Z ⁻¹' Set.Iic c) = 1 - P.real {ω | c < Z ω} := by
  rw [show Z ⁻¹' Set.Iic c = {ω | c < Z ω}ᶜ by ext ω; simp [not_lt],
    probReal_compl_eq_one_sub (measurableSet_lt measurable_const hZ)]

private lemma probReal_preimage_Iio_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : Measurable Z) (c : ℝ) :
    P.real (Z ⁻¹' Set.Iio c) = 1 - P.real {ω | c ≤ Z ω} := by
  rw [show Z ⁻¹' Set.Iio c = {ω | c ≤ Z ω}ᶜ by ext ω; simp [not_le],
    probReal_compl_eq_one_sub (measurableSet_le measurable_const hZ)]

/-- First-order stochastic dominance equivalence between CDFs and CCDFs for real random variables
on probability spaces. -/
theorem stochastic_dominance_cdf_iff_ccdf {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁]
    [IsProbabilityMeasure P₂] {X : Ω₁ → ℝ} {Y : Ω₂ → ℝ} (hX : Measurable X)
    (hY : Measurable Y) :
    (∀ x : ℝ, P₂.real {ω | Y ω ≤ x} ≤ P₁.real {ω | X ω ≤ x}) ↔
      (∀ x : ℝ, P₁.real {ω | x < X ω} ≤ P₂.real {ω | x < Y ω}) := by
  simp_rw [probReal_Ioi_eq_one_sub P₁ hX, probReal_Ioi_eq_one_sub P₂ hY, sub_le_sub_iff_left]

private lemma tendsto_probReal_sub_one_div {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : Measurable Z) (c : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ P.real {ω | c - 1 / ((n : ℝ) + 1) < Z ω})
      Filter.atTop (𝓝 (P.real {ω | c ≤ Z ω})) := by
  let s : ℕ → Set Ω := fun n ↦ {ω | c - 1 / ((n : ℝ) + 1) < Z ω}
  have hs_anti : Antitone s := fun m n hmn ω hω ↦ lt_of_le_of_lt
    (sub_le_sub_left (one_div_le_one_div_of_le (by positivity) (by gcongr)) c) hω
  have hi : ⋂ n : ℕ, s n = {ω | c ≤ Z ω} := by
    ext ω; simp only [Set.mem_iInter, Set.mem_ofPred_eq, s]
    refine ⟨fun h ↦ le_of_not_gt fun hlt ↦ ?_, fun hc n ↦ ?_⟩
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt); linarith [h n]
    · linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
  rw [← hi]
  exact (ENNReal.tendsto_toReal (measure_ne_top P _)).comp
    (MeasureTheory.tendsto_measure_iInter_atTop (μ := P)
      (fun n ↦ (measurableSet_lt measurable_const hZ).nullMeasurableSet) hs_anti
      ⟨0, measure_ne_top P _⟩)

private lemma stochastic_dominance_non_strict {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁]
    [IsProbabilityMeasure P₂] {X : Ω₁ → ℝ} {Y : Ω₂ → ℝ} (hX : Measurable X)
    (hY : Measurable Y) (hdom : ∀ t : ℝ, P₁.real {ω | t < X ω} ≤ P₂.real {ω | t < Y ω})
    (c : ℝ) : P₁.real {ω | c ≤ X ω} ≤ P₂.real {ω | c ≤ Y ω} :=
  le_of_tendsto_of_tendsto' (tendsto_probReal_sub_one_div hX c)
    (tendsto_probReal_sub_one_div hY c) fun n ↦ hdom (c - 1 / ((n : ℝ) + 1))

private lemma ae_le_of_probReal_eq_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X) {a : ℝ}
    (ha : P.real {ω | a ≤ X ω} = 1) : ∀ᵐ ω ∂P, a ≤ X ω := by
  have hcompl : P.real {ω | a ≤ X ω}ᶜ = 0 := by
    rw [probReal_compl_eq_one_sub (measurableSet_le measurable_const hX), ha, sub_self]
  exact ae_iff.mpr ((measureReal_eq_zero_iff (μ := P) (s := {ω | a ≤ X ω}ᶜ)).mp hcompl)

/-- First-order stochastic dominance expectation reversal for antitone nonnegative functions on
`Set.Ici a`: if `X` is supported on `Set.Ici a` and `P₁(t < X) ≤ P₂(t < Y)` for all `t`, then
`∫ ω, h (Y ω) ∂P₂ ≤ ∫ ω, h (X ω) ∂P₁`. -/
theorem stochastic_dominance_antitone_integral_le {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁]
    [IsProbabilityMeasure P₂] {X : Ω₁ → ℝ} {Y : Ω₂ → ℝ} (hX : Measurable X)
    (hY : Measurable Y) {a : ℝ} {h : ℝ → ℝ} (h_anti : AntitoneOn h (Set.Ici a))
    (h_nonneg : ∀ x, a ≤ x → 0 ≤ h x) (ha : P₁.real {ω | a ≤ X ω} = 1)
    (hdom : ∀ t : ℝ, P₁.real {ω | t < X ω} ≤ P₂.real {ω | t < Y ω})
    (hint : Integrable (fun ω ↦ h (X ω)) P₁) :
    ∫ ω, h (Y ω) ∂P₂ ≤ ∫ ω, h (X ω) ∂P₁ := by
  let h' : ℝ → ℝ := fun x ↦ h (max a x)
  have h'_anti : Antitone h' := fun x y hxy ↦
    h_anti (le_max_left a x) (le_max_left a y) (max_le_max le_rfl hxy)
  have h'_nonneg : ∀ x : ℝ, 0 ≤ h' x := fun x ↦ h_nonneg (max a x) (le_max_left a x)
  have haY : P₂.real {ω | a ≤ Y ω} = 1 := le_antisymm
    ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
    (ha ▸ stochastic_dominance_non_strict hX hY hdom a)
  have haeX : (fun ω ↦ h (X ω)) =ᵐ[P₁] (fun ω ↦ h' (X ω)) := by
    filter_upwards [ae_le_of_probReal_eq_one hX ha] with ω hω; simp only [h', max_eq_right hω]
  have haeY : (fun ω ↦ h (Y ω)) =ᵐ[P₂] (fun ω ↦ h' (Y ω)) := by
    filter_upwards [ae_le_of_probReal_eq_one hY haY] with ω hω; simp only [h', max_eq_right hω]
  have htail : ∀ u : ℝ, P₂ {ω | u < h' (Y ω)} ≤ P₁ {ω | u < h' (X ω)} := fun u ↦ by
    rw [← ENNReal.toReal_le_toReal (measure_ne_top P₂ _) (measure_ne_top P₁ _),
      ← measureReal_def, ← measureReal_def]
    let S : Set ℝ := {x : ℝ | u < h' x}
    change P₂.real (Y ⁻¹' S) ≤ P₁.real (X ⁻¹' S)
    by_cases hne : S.Nonempty
    · by_cases hbdd : BddAbove S
      · set c : ℝ := sSup S
        by_cases hc : c ∈ S
        · have hS : S = Set.Iic c := Set.Subset.antisymm (fun _ hx ↦ le_csSup hbdd hx)
            (fun _ hx ↦ lt_of_lt_of_le hc (h'_anti hx))
          rw [hS, probReal_preimage_Iic_eq P₂ hY, probReal_preimage_Iic_eq P₁ hX]; linarith [hdom c]
        · have hS : S = Set.Iio c := by
            ext x
            refine ⟨fun hx ↦ lt_of_le_of_ne (le_csSup hbdd hx) (fun hxc ↦ hc (hxc ▸ hx)),
              fun hx ↦ ?_⟩
            obtain ⟨y, hyS, hxy⟩ := exists_lt_of_lt_csSup hne hx
            exact lt_of_lt_of_le hyS (h'_anti hxy.le)
          rw [hS, probReal_preimage_Iio_eq P₂ hY, probReal_preimage_Iio_eq P₁ hX]
          linarith [stochastic_dominance_non_strict hX hY hdom c]
      · rw [show S = Set.univ from Set.eq_univ_iff_forall.mpr fun x ↦ by
          obtain ⟨_, hyS, hxy⟩ := not_bddAbove_iff.mp hbdd x
          exact lt_of_lt_of_le hyS (h'_anti hxy.le)]; simp [probReal_univ]
    · rw [Set.not_nonempty_iff_eq_empty] at hne; rw [hne]; simp
  have hint' : Integrable (fun ω ↦ h' (X ω)) P₁ := hint.congr haeX
  have hlint_le : ∫⁻ ω, ENNReal.ofReal (h' (Y ω)) ∂P₂ ≤ ∫⁻ ω, ENNReal.ofReal (h' (X ω)) ∂P₁ := by
    rw [MeasureTheory.lintegral_eq_lintegral_meas_lt P₂
        (Filter.Eventually.of_forall (fun ω ↦ h'_nonneg (Y ω)))
        (h'_anti.measurable.comp hY).aemeasurable,
      MeasureTheory.lintegral_eq_lintegral_meas_lt P₁
        (Filter.Eventually.of_forall (fun ω ↦ h'_nonneg (X ω)))
        (h'_anti.measurable.comp hX).aemeasurable]
    exact MeasureTheory.lintegral_mono htail
  have hintY' : Integrable (fun ω ↦ h' (Y ω)) P₂ :=
    ⟨(h'_anti.measurable.comp hY).aestronglyMeasurable, by
      change ∫⁻ ω, ‖h' (Y ω)‖ₑ ∂P₂ < ⊤; simp_rw [Real.eNorm_of_nonneg (h'_nonneg _)]
      exact hlint_le.trans_lt (Integrable.lintegral_lt_top hint')⟩
  rw [integral_congr_ae haeY, integral_congr_ae haeX,
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (fun ω ↦ h'_nonneg (Y ω)))
      hintY'.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (fun ω ↦ h'_nonneg (X ω)))
      hint'.aestronglyMeasurable]
  exact ENNReal.toReal_mono (Integrable.lintegral_lt_top hint').ne hlint_le

/-- `Remark 1` (`bare_jrnl.tex:1051`): when the conditional coverage bound SINR `Γ_bound` is
first-order stochastically dominated by the true conditional SINR `Γ_true` on `[γ_th, ∞)`, the
conditional FBC service-time MGF under `Γ_true` is upper-bounded by that under `Γ_bound`. -/
theorem condServiceMgf_fbc_integral_le {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {Γ_bound : Ω₁ → ℝ} {Γ_true : Ω₂ → ℝ} (hΓb : Measurable Γ_bound) (hΓt : Measurable Γ_true)
    {L τ_d T_c θ γ_th : ℝ} (hτ : 0 < τ_d) (hL : 0 ≤ L) (hTc : 0 < T_c) (hθ : 0 < θ)
    (hγ_th : 0 < γ_th) (hconv : fbcErrorProb L τ_d γ_th * Real.exp (θ * T_c) < 1)
    (hsupp : P₁.real {ω | γ_th ≤ Γ_bound ω} = 1)
    (hdom : ∀ t : ℝ, P₁.real {ω | t < Γ_bound ω} ≤ P₂.real {ω | t < Γ_true ω}) :
    ∫ ω, condServiceMgf (fbcErrorProb L τ_d (Γ_true ω)) T_c θ ∂P₂ ≤
      ∫ ω, condServiceMgf (fbcErrorProb L τ_d (Γ_bound ω)) T_c θ ∂P₁ := by
  let h : ℝ → ℝ := fun γ ↦ condServiceMgf (fbcErrorProb L τ_d γ) T_c θ
  have hmem : ∀ γ : ℝ, γ_th ≤ γ →
      γ ∈ {x : ℝ | 0 < x ∧ fbcErrorProb L τ_d x * Real.exp (θ * T_c) < 1} := fun γ hγ ↦
    ⟨lt_of_lt_of_le hγ_th hγ, (mul_le_mul_of_nonneg_right
      ((strictAntiOn_fbcErrorProb hτ hL).antitoneOn (Set.mem_Ioi.mpr hγ_th)
        (Set.mem_Ioi.mpr (lt_of_lt_of_le hγ_th hγ)) hγ)
      (Real.exp_pos _).le).trans_lt hconv⟩
  have h_anti : AntitoneOn h (Set.Ici γ_th) := fun γ₁ h₁ γ₂ h₂ hle ↦
    (strictAntiOn_condServiceMgf_fbc hτ hL hTc hθ).antitoneOn (hmem γ₁ h₁) (hmem γ₂ h₂) hle
  have h_nonneg : ∀ γ : ℝ, γ_th ≤ γ → 0 ≤ h γ := fun γ hγ ↦ by
    dsimp only [h]; rw [condServiceMgf_apply]
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr (fbcErrorProb_lt_one L τ_d γ).le)
      (Real.exp_pos _).le) (sub_pos.mpr (hmem γ hγ).2).le
  let h' : ℝ → ℝ := fun γ ↦ h (max γ_th γ)
  have h'_anti : Antitone h' := fun x y hxy ↦
    h_anti (le_max_left γ_th x) (le_max_left γ_th y) (max_le_max le_rfl hxy)
  have hint' : Integrable (fun ω ↦ h' (Γ_bound ω)) P₁ :=
    Integrable.of_bound (h'_anti.measurable.comp hΓb).aestronglyMeasurable (h γ_th)
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (h_nonneg _ (le_max_left _ _))]
        exact h_anti le_rfl (le_max_left _ _) (le_max_left _ _))
  exact stochastic_dominance_antitone_integral_le hΓb hΓt h_anti h_nonneg hsupp hdom
    (hint'.congr ((ae_le_of_probReal_eq_one hΓb hsupp).mono fun _ hω ↦ by
      simp only [h', max_eq_right hω]))

end

end

end Papers.arxiv_2604_06657
