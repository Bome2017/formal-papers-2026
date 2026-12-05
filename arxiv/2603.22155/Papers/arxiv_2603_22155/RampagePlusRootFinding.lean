module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhankun Luo, M. Berk Sahin, Antesh
   Upadhyay, Behzad Sharif, Abolfazl Hashemi, "RAMPAGE: RAndomized Mid-Point for debiAsed
   Gradient Extrapolation", arXiv:2603.22155 (v2), https://arxiv.org/abs/2603.22155. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Papers.arxiv_2603_22155.GeneralizedLipschitzAndGap

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Positivity

/-!
# RAMPAGE+ Convergence for Root-Finding Problems

Formalization of Section 3.1 (`sec:rampage+`, lines 269–324) and Appendix F
(`sec:esramp_cocoercive`, `sec:es_ramp_general`, `sec:rampage_plus_alpha_monotone`, lines 736–949)
of `arXiv:2603.22155v2`.

## Main declarations

- `rampagePlusCocoerciveConst_pos`, `rampagePlus_cocoercive_step_le`, `rampagePlus_cocoercive`,
  `rampagePlus_cocoercive_hasLaw`: deterministic and probability-space `O(1/k)` convergence for
  Lipschitz cocoercive operators (`0 < η ≤ 2 μ` and `η < 1 / (√3 L)`).
- `rampagePlus_cohypo_step_le`, `rampagePlus_general`, `rampagePlus_general_hasLaw`,
  `rampagePlusCohypoConst_zero`, `rampagePlusCohypoConst_zero_pos_iff`, `rampagePlus_monotone`:
  deterministic and probability-space `O(1/k)` convergence for Lipschitz cohypomonotone and
  monotone operators with restored `η²` denominator factor.
- `rampagePlusCohypoConst_zero_sub_rampageCohypoConst_zero`, `rampagePlusCohypoConst_zero_sub_pos`:
  variance-reduction descent-multiplier comparison against RAMPAGE in the monotone regime.
- `rampagePlus_alpha_monotone_integrable`, `rampagePlus_alpha_monotone`,
  `rampagePlus_alpha_monotone_tendstoInMeasure`, `rampagePlus_alpha_monotone_exists_best_iterate`,
  `rampagePlus_alpha_monotone_lip_zero`, `rampagePlus_alpha_half_rate`: adaptive RAMPAGE+ `O(1/k)`
  weighted bound, convergence in probability, `L₁ = 0` specialization, and Remark 2 `α = 1/2` rate.

## Source correspondence

Read against `arXiv.tex` (`arXiv:2603.22155v2`):
- Theorem 1 (`thm:esramp_cocoercive`, Section 3.1, lines 272–278; Appendix F.1,
  `sec:esramp_cocoercive`, lines 736–802): `rampagePlus_cocoercive`,
  `rampagePlus_cocoercive_hasLaw`.
- Theorem 2 (`thm:es_ramp_general`, Section 3.1, lines 282–294; Appendix F.2, `sec:es_ramp_general`,
  lines 805–878): `rampagePlus_general`, `rampagePlus_general_hasLaw`, `rampagePlus_monotone`.
- Remark 1 (`rem:var`, Section 3.1, lines 296–300):
  `rampagePlusCohypoConst_zero_sub_rampageCohypoConst_zero`, `rampagePlusCohypoConst_zero_sub_pos`.
- Theorem 3 (`thm:rampage_plus_alpha_monotone`, Section 3.1, lines 303–314; Appendix F.3,
  `sec:rampage_plus_alpha_monotone`, lines 881–949): `rampagePlus_alpha_monotone`,
  `rampagePlus_alpha_monotone_tendstoInMeasure`, `rampagePlus_alpha_monotone_exists_best_iterate`,
  `rampagePlus_alpha_monotone_lip_zero`.
- Remark 2 (`rem:alpha_rampage`, Section 3.1, lines 315–324): `rampagePlus_alpha_half_rate`.

## Source divergence note

- Theorem 2 (`thm:es_ramp_general`, `arXiv.tex` line 289 and proof line 875): omits the `η²` factor
  multiplying `rampagePlusCohypoConst L ρ η` in the denominator; `rampagePlus_general` and its
  corollaries retain the `η²` factor derived at line 875.
-/

public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2603_22155

section SharedRampagePlusHelpers

private lemma inner_young {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c d : ℝ) (a b : E) : 2 * (c * d) * ⟪a, b⟫_ℝ ≤ c ^ 2 * ‖a‖ ^ 2 + d ^ 2 * ‖b‖ ^ 2 := by
  have h := sq_nonneg ‖c • a - d • b‖
  rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    real_inner_smul_left, real_inner_smul_right, mul_pow, mul_pow, sq_abs, sq_abs] at h
  linarith only [h]

private lemma finset_inf'_le_avg {k : ℕ} (f : ℕ → ℝ) :
    (Finset.range (k + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩ f ≤
      ((k + 1 : ℕ) : ℝ)⁻¹ * ∑ l ∈ Finset.range (k + 1), f l := by
  have h : ∑ _ ∈ Finset.range (k + 1), (Finset.range (k + 1)).inf'
      ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩ f ≤ ∑ l ∈ Finset.range (k + 1), f l :=
    Finset.sum_le_sum fun _ hl ↦ Finset.inf'_le f hl
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  exact (le_inv_mul_iff₀ (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ))).mpr h

private lemma rampagePlus_det_rate_of_step {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) {η c : ℝ} (hc : 0 < c) (θStar θ₀ : E) {u : ℕ → ℝ}
    (hstep : ∀ t : ℕ, ‖rampagePlusSeq F (fun _ ↦ η) u θ₀ (t + 1) - θStar‖ ^ 2 ≤
      ‖rampagePlusSeq F (fun _ ↦ η) u θ₀ t - θStar‖ ^ 2 -
        c * ‖F (rampagePlusSeq F (fun _ ↦ η) u θ₀ t)‖ ^ 2) (k : ℕ) :
    let θ := rampagePlusSeq F (fun _ ↦ η) u θ₀
    (Finset.range (k + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩
      (fun l ↦ ‖F (θ l)‖ ^ 2) ≤ ((k + 1 : ℕ) : ℝ)⁻¹ * ∑ l ∈ Finset.range (k + 1), ‖F (θ l)‖ ^ 2 ∧
    ((k + 1 : ℕ) : ℝ)⁻¹ * ∑ l ∈ Finset.range (k + 1), ‖F (θ l)‖ ^ 2 ≤
      ‖θ₀ - θStar‖ ^ 2 / (c * ((k : ℝ) + 1)) := by
  intro θ
  have hle : ∑ t ∈ Finset.range (k + 1), c * ‖F (θ t)‖ ^ 2 ≤
      ∑ t ∈ Finset.range (k + 1), (‖θ t - θStar‖ ^ 2 - ‖θ (t + 1) - θStar‖ ^ 2) :=
    Finset.sum_le_sum fun t _ ↦ by linarith only [hstep t]
  rw [← Finset.mul_sum, Finset.sum_range_sub' (fun t ↦ ‖θ t - θStar‖ ^ 2) (k + 1)] at hle
  have hsum : c * ∑ l ∈ Finset.range (k + 1), ‖F (θ l)‖ ^ 2 ≤ ‖θ₀ - θStar‖ ^ 2 := by
    rw [show θ 0 = θ₀ from rfl] at hle; linarith only [hle, sq_nonneg ‖θ (k + 1) - θStar‖]
  exact ⟨finset_inf'_le_avg _, (le_div_iff₀ (mul_pos hc (by positivity))).mpr
    (le_of_eq_of_le (by push_cast; field_simp) hsum)⟩

private lemma rampagePlusSeq_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (ηFun : E → ℝ) {u₁ u₂ : ℕ → ℝ} (θ₀ : E) (t : ℕ) (h : ∀ j < t, u₁ j = u₂ j) :
    rampagePlusSeq F ηFun u₁ θ₀ t = rampagePlusSeq F ηFun u₂ θ₀ t := by
  induction t with | zero => rfl | succ t ih =>
    simp only [rampagePlusSeq_succ]; rw [ih fun j hj ↦ h j (by omega), h t (by omega)]

private def pickFin (n : ℕ) (p : (Fin n → ℝ) × ℝ) (j : ℕ) : ℝ :=
  if hj : j < n then p.1 ⟨j, hj⟩ else if j = n then p.2 else 0

private lemma pickFin_continuous {n : ℕ} (j : ℕ) : Continuous (fun p ↦ pickFin n p j) := by
  by_cases hj : j < n
  · simp only [pickFin, hj, ↓reduceDIte]; exact (continuous_apply _).comp continuous_fst
  · by_cases heq : j = n <;> simp [pickFin, hj, heq, continuous_snd, continuous_const]

private lemma pickFin_eq_u {Ω : Type*} (u : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) {j : ℕ} (hj : j ≤ t) :
    pickFin t (fun i : Fin t ↦ u i.1 ω, u t ω) j = u j ω := by
  by_cases hlt : j < t; · simp [pickFin, hlt]
  · obtain rfl := le_antisymm hj (not_lt.mp hlt); simp [pickFin]

private lemma rampagePlusSeq_continuous_of {E αS : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace αS] {F : E → E} {ηFun : E → ℝ}
    (hmid : Continuous (fun p : E × ℝ ↦ ηFun p.1 • F (rampageMid F (ηFun p.1) p.2 p.1)))
    {u : αS → ℕ → ℝ} (hu : ∀ j, Continuous (fun a ↦ u a j)) (θ₀ : E) (t : ℕ) :
    Continuous (fun a ↦ rampagePlusSeq F ηFun (u a) θ₀ t) := by
  induction t with | zero => simpa only [rampagePlusSeq_zero] using continuous_const | succ t ih =>
    have hs : ∀ (θ : E) (s : ℝ), rampagePlusStep F (ηFun θ) s θ = θ - (1 / 2 : ℝ) •
        (ηFun θ • F (rampageMid F (ηFun θ) s θ) + ηFun θ • F (rampageMid F (ηFun θ) (1 - s) θ)) :=
      fun θ s ↦ by simp only [rampagePlusStep_apply, rampagePlusField_apply,
        rampagePlusAntiMid_apply, rampageMid_apply, smul_add, smul_smul, mul_comm (ηFun θ)]
    simp only [rampagePlusSeq_succ]; simp_rw [hs]
    exact ih.sub (continuous_const.smul ((hmid.comp (ih.prodMk (hu t))).add
      (hmid.comp (ih.prodMk (continuous_const.sub (hu t))))))

private lemma continuous_const_smul_rampageMid {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : E → E} (hF : Continuous F) (η : ℝ) :
    Continuous (fun p : E × ℝ ↦ η • F (rampageMid F η p.2 p.1)) :=
  continuous_const.smul (hF.comp (continuous_fst.sub
    (((continuous_const (y := 2 * η)).mul continuous_snd).smul (hF.comp continuous_fst))))

private lemma integrable_rampagePlusSeq_comp {E Ω : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {F : E → E}
    {ηFun : E → ℝ}
    (hmid : Continuous (fun p : E × ℝ ↦ ηFun p.1 • F (rampageMid F (ηFun p.1) p.2 p.1)))
    {u : ℕ → Ω → ℝ} (hlaw : ∀ i, HasLaw (u i) (TauCeti.Probability.uniformMeasure 0 1) P)
    {φ : E → ℝ} (hφ : Continuous φ) (θ₀ : E) (l : ℕ) :
    Integrable (fun ω ↦ φ (rampagePlusSeq F ηFun (fun i ↦ u i ω) θ₀ l)) P := by
  have hae : ∀ i, u i =ᵐ[P] (hlaw i).aemeasurable.mk (u i) :=
    fun i ↦ (hlaw i).aemeasurable.ae_eq_mk
  have hΦ : Continuous (fun c : Fin l → ℝ ↦ φ (rampagePlusSeq F ηFun (pickFin l (c, 0)) θ₀ l)) :=
    hφ.comp (rampagePlusSeq_continuous_of hmid
      (fun j ↦ (pickFin_continuous j).comp (continuous_id.prodMk continuous_const)) θ₀ l)
  obtain ⟨M, hM⟩ := (isCompact_univ_pi fun _ ↦ isCompact_Icc).bddAbove_image hΦ.norm.continuousOn
  have hXmem : ∀ᵐ ω ∂P, (fun i : Fin l ↦ (hlaw i.1).aemeasurable.mk (u i.1) ω) ∈
      Set.pi Set.univ fun _ : Fin l ↦ Icc 0 1 :=
    (ae_all_iff.mpr fun i : Fin l ↦ (ae_mem_Icc_of_hasLaw_uniformMeasure (hlaw i.1)).mp
      ((hae i.1).mono fun _ h2 h1 ↦ by simpa [h2] using h1)).mono fun _ hω i _ ↦ hω i
  refine (Integrable.of_bound (hΦ.measurable.comp (measurable_pi_iff.mpr fun i ↦
    (hlaw i.1).aemeasurable.measurable_mk)).aestronglyMeasurable (max M 0)
    (hXmem.mono fun ω hω ↦ (hM ⟨_, hω, rfl⟩).trans (le_max_left M 0))).congr ?_
  exact (ae_all_iff.mpr fun i : Fin l ↦ hae i.1).mono fun _ hω ↦ congrArg φ
    (rampagePlusSeq_congr F ηFun θ₀ l fun j hj ↦ by
      simp only [pickFin, hj, ↓reduceDIte]; exact (hω ⟨j, hj⟩).symm)

private lemma hasLaw_avg_norm_sq_of_det {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {F : E → E} (hF : Continuous F)
    (η : ℝ) {u : ℕ → Ω → ℝ} (hlaw : ∀ i, HasLaw (u i) (TauCeti.Probability.uniformMeasure 0 1) P)
    (θ₀ : E) (k : ℕ) (bound : ℝ)
    (hdet : ∀ u' : ℕ → ℝ, (∀ t, u' t ∈ Set.Icc (0 : ℝ) 1) → ((k + 1 : ℕ) : ℝ)⁻¹ *
      ∑ l ∈ Finset.range (k + 1), ‖F (rampagePlusSeq F (fun _ ↦ η) u' θ₀ l)‖ ^ 2 ≤ bound) :
    let θ := fun t ω ↦ rampagePlusSeq F (fun _ ↦ η) (fun i ↦ u i ω) θ₀ t
    (∀ᵐ ω ∂P, ((k + 1 : ℕ) : ℝ)⁻¹ * ∑ l ∈ Finset.range (k + 1), ‖F (θ l ω)‖ ^ 2 ≤ bound) ∧
      (∀ l, Integrable (fun ω ↦ ‖F (θ l ω)‖ ^ 2) P) ∧
      (Finset.range (k + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩
        (fun l ↦ ∫ ω, ‖F (θ l ω)‖ ^ 2 ∂P) ≤ ((k + 1 : ℕ) : ℝ)⁻¹ *
        ∑ l ∈ Finset.range (k + 1), ∫ ω, ‖F (θ l ω)‖ ^ 2 ∂P ∧
      ((k + 1 : ℕ) : ℝ)⁻¹ * ∑ l ∈ Finset.range (k + 1), ∫ ω, ‖F (θ l ω)‖ ^ 2 ∂P ≤ bound := by
  intro θ
  have hae : ∀ᵐ ω ∂P, ((k + 1 : ℕ) : ℝ)⁻¹ * ∑ l ∈ Finset.range (k + 1), ‖F (θ l ω)‖ ^ 2 ≤ bound :=
    (ae_all_iff.mpr fun t ↦ ae_mem_Icc_of_hasLaw_uniformMeasure (hlaw t)).mono fun _ hω ↦ hdet _ hω
  have hint : ∀ l, Integrable (fun ω ↦ ‖F (θ l ω)‖ ^ 2) P := fun l ↦
    integrable_rampagePlusSeq_comp (continuous_const_smul_rampageMid hF η) hlaw (hF.norm.pow 2) θ₀ l
  have hm := integral_mono_ae ((integrable_finsetSum _ fun l _ ↦ hint l).const_mul _)
    (integrable_const bound) hae
  simp only [integral_const_mul, integral_finsetSum _ fun l _ ↦ hint l, integral_const,
    Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul] at hm
  exact ⟨hae, hint, finset_inf'_le_avg _, hm⟩

private lemma rampagePlus_mid_lip_bounds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {L η u : ℝ} (hLip : IsLipschitzOp L F) (hu : u ∈ Set.Icc (0 : ℝ) 1) (θ : E)
    (hη : 0 ≤ η) :
    ‖F (rampageMid F η u θ) - F θ‖ ≤ 2 * L * η * u * ‖F θ‖ ∧
      ‖F (rampagePlusAntiMid F η u θ) - F θ‖ ≤ 2 * L * η * (1 - u) * ‖F θ‖ := by
  have h : ∀ {s : ℝ}, 0 ≤ s → ‖F (rampageMid F η s θ) - F θ‖ ≤ 2 * L * η * s * ‖F θ‖ :=
    fun {s} hs ↦ by
      have h1 := hLip.norm_sub_le (rampageMid F η s θ) θ
      rw [show rampageMid F η s θ - θ = -(2 * η * s) • F θ by simp [rampageMid_apply], norm_smul,
        Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)] at h1; exact h1.trans_eq (by ring)
  exact ⟨h hu.1, h (sub_nonneg.mpr hu.2)⟩

private lemma rampagePlus_step_identity {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : E → E) (η u : ℝ) (θ θStar : E) :
    let y := rampageMid F η u θ; let yTilde := rampagePlusAntiMid F η u θ
    let A := F y - F θ; let B := F yTilde - F θ
    ‖rampagePlusStep F η u θ - θStar‖ ^ 2 = ‖θ - θStar‖ ^ 2 - η * ⟪F y, y - θStar⟫_ℝ -
      η * ⟪F yTilde, yTilde - θStar⟫_ℝ + η ^ 2 * (1 / 2 - u) * ‖F y‖ ^ 2 +
      η ^ 2 * (u - 1 / 2) * ‖F yTilde‖ ^ 2 - η ^ 2 * ‖F θ‖ ^ 2 + η ^ 2 * u * ‖A‖ ^ 2 +
      η ^ 2 * (1 - u) * ‖B‖ ^ 2 - η ^ 2 / 4 * ‖A - B‖ ^ 2 := by
  intro y yTilde A B
  have hnorm : ‖rampagePlusStep F η u θ - θStar‖ ^ 2 = ‖θ - θStar‖ ^ 2 -
      η * ⟪F y + F yTilde, θ - θStar⟫_ℝ + (η ^ 2 / 4) * ‖F y + F yTilde‖ ^ 2 := by
    rw [show rampagePlusStep F η u θ - θStar = (θ - θStar) - (η / 2) • (F y + F yTilde) by
        simp only [rampagePlusStep_apply, rampagePlusField_apply, y, yTilde]; module,
      norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_comm (θ - θStar)]; ring
  have hdec : ∀ (s : ℝ) (z : E), z = rampageMid F η s θ → ⟪F z, θ - θStar⟫_ℝ =
      ⟪F z, z - θStar⟫_ℝ + 2 * η * s * ⟪F z, F θ⟫_ℝ := fun s z hz ↦ by
    rw [show θ - θStar = (z - θStar) + (2 * η * s) • F θ by simp [hz, rampageMid_apply]; abel,
      inner_add_right, real_inner_smul_right]
  have hpara : ‖F y + F yTilde‖ ^ 2 = 2 * ‖F y‖ ^ 2 + 2 * ‖F yTilde‖ ^ 2 - ‖A - B‖ ^ 2 := by
    rw [show A - B = F y - F yTilde by simp only [A, B]; abel]
    linarith only [norm_add_sq_real (F y) (F yTilde), norm_sub_sq_real (F y) (F yTilde)]
  rw [hnorm, hpara, inner_add_left, hdec u y rfl, hdec (1 - u) yTilde rfl]
  linear_combination -η ^ 2 * u * (by linarith only [norm_sub_sq_real (F y) (F θ)] :
      2 * ⟪F y, F θ⟫_ℝ = ‖F y‖ ^ 2 + ‖F θ‖ ^ 2 - ‖A‖ ^ 2) -
    η ^ 2 * (1 - u) * (by linarith only [norm_sub_sq_real (F yTilde) (F θ)] :
      2 * ⟪F yTilde, F θ⟫_ℝ = ‖F yTilde‖ ^ 2 + ‖F θ‖ ^ 2 - ‖B‖ ^ 2)

private lemma rampagePlus_step_sq_cohypo_bound {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {F : E → E} {ρ η u : ℝ}
    (hCohypo : IsCohypomonotoneOp ρ F) {θStar : E} (hzer : F θStar = 0) (hη : 0 ≤ η) (θ : E) :
    let A := F (rampageMid F η u θ) - F θ; let B := F (rampagePlusAntiMid F η u θ) - F θ
    ‖rampagePlusStep F η u θ - θStar‖ ^ 2 ≤ ‖θ - θStar‖ ^ 2 - (η ^ 2 - 2 * η * ρ) * ‖F θ‖ ^ 2 +
      2 * η * ⟪F θ, ρ • (A + B) + (η * (1 / 2 - u)) • (A - B)⟫_ℝ +
      η * (ρ + η / 2) * (‖A‖ ^ 2 + ‖B‖ ^ 2) - η ^ 2 / 4 * ‖A - B‖ ^ 2 := by
  intro A B; set y := rampageMid F η u θ; set yTilde := rampagePlusAntiMid F η u θ
  have hy : ∀ z : E, -ρ * ‖F z‖ ^ 2 ≤ ⟪F z, z - θStar⟫_ℝ := fun z ↦ by
    simpa [hzer] using (isCohypomonotoneOp_iff.mp hCohypo).2 z θStar
  have hlin : ‖rampagePlusStep F η u θ - θStar‖ ^ 2 ≤ ‖θ - θStar‖ ^ 2 + η * ρ * ‖F y‖ ^ 2 +
      η * ρ * ‖F yTilde‖ ^ 2 + η ^ 2 * (1 / 2 - u) * ‖F y‖ ^ 2 +
      η ^ 2 * (u - 1 / 2) * ‖F yTilde‖ ^ 2 - η ^ 2 * ‖F θ‖ ^ 2 + η ^ 2 * u * ‖A‖ ^ 2 +
      η ^ 2 * (1 - u) * ‖B‖ ^ 2 - η ^ 2 / 4 * ‖A - B‖ ^ 2 := by
    linarith only [rampagePlus_step_identity F η u θ θStar,
      mul_le_mul_of_nonneg_left (hy y) hη, mul_le_mul_of_nonneg_left (hy yTilde) hη]
  refine hlin.trans_eq ?_
  rw [show ‖F y‖ ^ 2 = ‖F θ‖ ^ 2 + 2 * ⟪F θ, A⟫_ℝ + ‖A‖ ^ 2 from by
      rw [show F y = F θ + A by simp only [A]; abel, norm_add_sq_real],
    show ‖F yTilde‖ ^ 2 = ‖F θ‖ ^ 2 + 2 * ⟪F θ, B⟫_ℝ + ‖B‖ ^ 2 from by
      rw [show F yTilde = F θ + B by simp only [B]; abel, norm_add_sq_real],
    show ⟪F θ, ρ • (A + B) + (η * (1 / 2 - u)) • (A - B)⟫_ℝ = (ρ + η * (1 / 2 - u)) * ⟪F θ, A⟫_ℝ +
      (ρ - η * (1 / 2 - u)) * ⟪F θ, B⟫_ℝ from by
      simp only [inner_add_right, inner_sub_right, real_inner_smul_right]; ring]; ring

private lemma mul_mul_rpow_alpha_div {α η r : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hη : 0 ≤ η) (hr : 0 ≤ r) : η * (η * r) ^ (α / (1 - α)) = (η * r ^ α) ^ (1 / (1 - α)) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  rcases eq_or_lt_of_le hη with rfl | hηp
  · simp [Real.zero_rpow (div_ne_zero hα.1.ne' h1α.ne'), Real.zero_rpow (inv_ne_zero h1α.ne')]
  rcases eq_or_lt_of_le hr with rfl | hrp
  · simp [Real.zero_rpow (div_ne_zero hα.1.ne' h1α.ne'), Real.zero_rpow hα.1.ne',
      Real.zero_rpow (inv_ne_zero h1α.ne')]
  have h1 : η * η ^ (α / (1 - α)) = η ^ (1 / (1 - α)) := by
    conv_lhs => arg 1; rw [← Real.rpow_one η]
    rw [← Real.rpow_add hηp]; congr 1; field_simp [h1α.ne']; ring
  rw [Real.mul_rpow hηp.le hrp.le, ← mul_assoc, h1, show α / (1 - α) = α * (1 / (1 - α)) by ring,
    Real.rpow_mul hrp.le, ← Real.mul_rpow hηp.le (Real.rpow_nonneg hrp.le _)]

end SharedRampagePlusHelpers

section Cocoercive

private lemma quad_form_box_le {u r x y : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (hr : 0 ≤ r)
    (hx0 : 0 ≤ x) (hxa : x ≤ r * u) (hy0 : 0 ≤ y) (hyb : y ≤ r * (1 - u)) :
    u * x ^ 2 + (1 - u) * y ^ 2 - (1 / 4 : ℝ) * (x - y) ^ 2 ≤ (3 / 4 : ℝ) * r ^ 2 := by
  have hid : ∀ u' s t : ℝ, u' * s ^ 2 + (1 - u') * t ^ 2 - (1 / 4 : ℝ) * (s - t) ^ 2 =
      (u' - 1 / 4) * s ^ 2 + (3 / 4 - u') * t ^ 2 + 1 / 2 * s * t := fun _ _ _ ↦ by ring
  have hle1 : ∀ {u' x' y' : ℝ}, 0 ≤ u' → u' ≤ 1 / 4 → 0 ≤ x' → x' ≤ r * u' → 0 ≤ y' →
      y' ≤ r * (1 - u') → u' * x' ^ 2 + (1 - u') * y' ^ 2 - (1 / 4 : ℝ) * (x' - y') ^ 2 ≤
        (3 / 4 : ℝ) * r ^ 2 := fun {u' x' y'} hu0 hu1 _ hxa' hy' hyb' ↦ by
    rw [hid]; have h34 : 0 ≤ 3 / 4 - u' := by linarith only [hu1]
    have h2 : (3 / 4 - u') * y' ^ 2 + 1 / 2 * x' * y' ≤
        r ^ 2 * (3 / 4 - u' * ((u' - 9 / 8) ^ 2 + 47 / 64)) :=
      (by gcongr : (3 / 4 - u') * y' ^ 2 + 1 / 2 * x' * y' ≤ (3 / 4 - u') * (r * (1 - u')) ^ 2 +
        1 / 2 * (r * u') * (r * (1 - u'))).trans_eq (by ring)
    linarith only [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu1) (sq_nonneg x'), h2,
      mul_nonneg (sq_nonneg r) (mul_nonneg hu0 (by positivity : 0 ≤ (u' - 9 / 8) ^ 2 + 47 / 64))]
  rcases le_total u (1 / 4) with h1 | h1; · exact hle1 hu.1 h1 hx0 hxa hy0 hyb
  rcases le_total u (3 / 4) with h2 | h2
  · rw [hid]
    have hbd : (u - 1 / 4) * x ^ 2 + (3 / 4 - u) * y ^ 2 + 1 / 2 * x * y ≤
        r ^ 2 * (3 / 4 - 2 * u * (1 - u)) :=
      (by gcongr : (u - 1 / 4) * x ^ 2 + (3 / 4 - u) * y ^ 2 + 1 / 2 * x * y ≤
        (u - 1 / 4) * (r * u) ^ 2 + (3 / 4 - u) * (r * (1 - u)) ^ 2 +
          1 / 2 * (r * u) * (r * (1 - u))).trans_eq (by ring)
    linarith only [hbd,
      mul_nonneg (sq_nonneg r) (by nlinarith only [hu.1, hu.2] : 0 ≤ 2 * u * (1 - u))]
  · exact (hle1 (sub_nonneg.mpr hu.2) (by linarith only [h2]) hy0 hyb hx0
      (by simpa only [sub_sub_cancel] using hxa)).trans_eq' (by ring)

/-- Positivity of `rampagePlusCocoerciveConst L η` under `0 < L`, `0 < η`, and
`η < 1 / (Real.sqrt 3 * L)`. -/
theorem rampagePlusCocoerciveConst_pos {L η : ℝ} (hL : 0 < L) (hη0 : 0 < η)
    (hηL : η < 1 / (Real.sqrt 3 * L)) : 0 < rampagePlusCocoerciveConst L η := by
  rw [rampagePlusCocoerciveConst_def]
  have hsq := pow_lt_pow_left₀ ((lt_div_iff₀ (by positivity : 0 < Real.sqrt 3 * L)).mp hηL)
    (by positivity) (by norm_num : 2 ≠ 0)
  rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), one_pow] at hsq
  exact mul_pos (sq_pos_of_pos hη0) (by linarith only [hsq])

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- One-step deterministic descent for RAMPAGE+ on an `L`-Lipschitz `μ`-cocoercive operator. -/
theorem rampagePlus_cocoercive_step_le {F : E → E} {L μ η : ℝ} (hLip : IsLipschitzOp L F)
    (hCoco : IsCocoerciveOp μ F) {θStar : E} (hzer : F θStar = 0) (hη0 : 0 < η) (hημ : η ≤ 2 * μ)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (θ : E) :
    ‖rampagePlusStep F η u θ - θStar‖ ^ 2 ≤
      ‖θ - θStar‖ ^ 2 - rampagePlusCocoerciveConst L η * ‖F θ‖ ^ 2 := by
  let y := rampageMid F η u θ; let yTilde := rampagePlusAntiMid F η u θ
  let A := F y - F θ; let B := F yTilde - F θ
  have hy : ∀ z : E, μ * ‖F z‖ ^ 2 ≤ ⟪F z, z - θStar⟫_ℝ := fun z ↦ by
    simpa [hzer] using (isCocoerciveOp_iff.mp hCoco).2 z θStar
  have hvar : ‖rampagePlusStep F η u θ - θStar‖ ^ 2 ≤ ‖θ - θStar‖ ^ 2 - η ^ 2 * ‖F θ‖ ^ 2 +
      (η ^ 2 * u * ‖A‖ ^ 2 + η ^ 2 * (1 - u) * ‖B‖ ^ 2 - η ^ 2 / 4 * ‖A - B‖ ^ 2) := by
    linarith only [rampagePlus_step_identity F η u θ θStar,
      mul_le_mul_of_nonneg_left (hy y) hη0.le, mul_le_mul_of_nonneg_left (hy yTilde) hη0.le,
      mul_nonpos_of_nonpos_of_nonneg (by nlinarith only [hu.1, hu.2, hη0, hημ] :
        η ^ 2 * (1 / 2 - u) - η * μ ≤ 0) (sq_nonneg ‖F y‖),
      mul_nonpos_of_nonpos_of_nonneg (by nlinarith only [hu.1, hu.2, hη0, hημ] :
        η ^ 2 * (u - 1 / 2) - η * μ ≤ 0) (sq_nonneg ‖F yTilde‖)]
  have htri : (‖A‖ - ‖B‖) ^ 2 ≤ ‖A - B‖ ^ 2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le A B) 2
  obtain ⟨hA, hB⟩ := rampagePlus_mid_lip_bounds hLip hu θ hη0.le; have hL := hLip.pos
  have h2 := (mul_le_mul_of_nonneg_left (quad_form_box_le hu (by positivity : 0 ≤ 2 * η * L * ‖F θ‖)
    (norm_nonneg _) (hA.trans_eq (by ring)) (norm_nonneg _) (hB.trans_eq (by ring)))
    (sq_nonneg η)).trans_eq (by ring : η ^ 2 * ((3 / 4 : ℝ) * (2 * η * L * ‖F θ‖) ^ 2) =
      3 * η ^ 4 * L ^ 2 * ‖F θ‖ ^ 2)
  rw [rampagePlusCocoerciveConst_def]
  linarith only [hvar, mul_le_mul_of_nonneg_left htri (by positivity : 0 ≤ η ^ 2 / 4), h2]

/-- Purely deterministic `O(1/k)` convergence of RAMPAGE+ for an `L`-Lipschitz, `μ`-cocoercive
operator (`u t ∈ [0, 1]`, `0 < η ≤ 2 * μ`, `η < 1 / (√3 * L)`). -/
theorem rampagePlus_cocoercive {F : E → E} {L μ η : ℝ} (hLip : IsLipschitzOp L F)
    (hCoco : IsCocoerciveOp μ F) {θStar : E} (hzer : F θStar = 0) (hη0 : 0 < η) (hημ : η ≤ 2 * μ)
    (hηL : η < 1 / (Real.sqrt 3 * L)) {u : ℕ → ℝ} (hu : ∀ t, u t ∈ Set.Icc (0 : ℝ) 1)
    (θ₀ : E) (k : ℕ) :
    let θ := rampagePlusSeq F (fun _ ↦ η) u θ₀
    (Finset.range (k + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩
      (fun l ↦ ‖F (θ l)‖ ^ 2) ≤ ((k + 1 : ℕ) : ℝ)⁻¹ * ∑ l ∈ Finset.range (k + 1), ‖F (θ l)‖ ^ 2 ∧
    ((k + 1 : ℕ) : ℝ)⁻¹ * ∑ l ∈ Finset.range (k + 1), ‖F (θ l)‖ ^ 2 ≤
      ‖θ₀ - θStar‖ ^ 2 / (rampagePlusCocoerciveConst L η * ((k : ℝ) + 1)) :=
  rampagePlus_det_rate_of_step F (rampagePlusCocoerciveConst_pos hLip.pos hη0 hηL) θStar θ₀
    (fun t ↦ rampagePlus_cocoercive_step_le hLip hCoco hzer hη0 hημ (hu t) _) k

/-- Probability-space `HasLaw` specialization of `rampagePlus_cocoercive`: holds almost
surely and in expectation without requiring independence. -/
theorem rampagePlus_cocoercive_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : E → E} {L μ η : ℝ} (hLip : IsLipschitzOp L F)
    (hCoco : IsCocoerciveOp μ F) {θStar : E} (hzer : F θStar = 0) (hη0 : 0 < η) (hημ : η ≤ 2 * μ)
    (hηL : η < 1 / (Real.sqrt 3 * L)) {u : ℕ → Ω → ℝ}
    (hlaw : ∀ i, HasLaw (u i) (TauCeti.Probability.uniformMeasure 0 1) P) (θ₀ : E) (k : ℕ) :
    let θ := fun t ω ↦ rampagePlusSeq F (fun _ ↦ η) (fun i ↦ u i ω) θ₀ t
    (∀ᵐ ω ∂P, ((k + 1 : ℕ) : ℝ)⁻¹ * ∑ l ∈ Finset.range (k + 1), ‖F (θ l ω)‖ ^ 2 ≤
        ‖θ₀ - θStar‖ ^ 2 / (rampagePlusCocoerciveConst L η * ((k : ℝ) + 1))) ∧
      (∀ l, Integrable (fun ω ↦ ‖F (θ l ω)‖ ^ 2) P) ∧
      (Finset.range (k + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩
        (fun l ↦ ∫ ω, ‖F (θ l ω)‖ ^ 2 ∂P) ≤ ((k + 1 : ℕ) : ℝ)⁻¹ *
        ∑ l ∈ Finset.range (k + 1), ∫ ω, ‖F (θ l ω)‖ ^ 2 ∂P ∧
      ((k + 1 : ℕ) : ℝ)⁻¹ * ∑ l ∈ Finset.range (k + 1), ∫ ω, ‖F (θ l ω)‖ ^ 2 ∂P ≤
        ‖θ₀ - θStar‖ ^ 2 / (rampagePlusCocoerciveConst L η * ((k : ℝ) + 1)) :=
  hasLaw_avg_norm_sq_of_det hLip.continuous η hlaw θ₀ k _ fun _ hω ↦
    (rampagePlus_cocoercive hLip hCoco hzer hη0 hημ hηL hω θ₀ k).2

end

end Cocoercive

section CohypomonotoneAndMonotone

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- One-step deterministic descent for RAMPAGE+ on an `L`-Lipschitz `ρ`-cohypomonotone
operator. -/
theorem rampagePlus_cohypo_step_le {F : E → E} {L ρ η : ℝ} (hLip : IsLipschitzOp L F)
    (hCohypo : IsCohypomonotoneOp ρ F) {θStar : E} (hzer : F θStar = 0) (hη0 : 0 < η)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (θ : E) :
    ‖rampagePlusStep F η u θ - θStar‖ ^ 2 ≤
      ‖θ - θStar‖ ^ 2 - η ^ 2 * rampagePlusCohypoConst L ρ η * ‖F θ‖ ^ 2 := by
  let A := F (rampageMid F η u θ) - F θ; let B := F (rampagePlusAntiMid F η u θ) - F θ
  let Y : E := ρ • (A + B) + (η * (1 / 2 - u)) • (A - B)
  have hρ : 0 ≤ ρ := (isCohypomonotoneOp_iff.mp hCohypo).1
  obtain ⟨hA, hB⟩ := rampagePlus_mid_lip_bounds hLip hu θ hη0.le
  have hY_le : ‖Y‖ ≤ (ρ + η / 2) * (2 * L * η * ‖F θ‖) := by
    have h1 : ‖ρ • (A + B)‖ ≤ ρ * (‖A‖ + ‖B‖) := by
      rw [norm_smul, Real.norm_of_nonneg hρ]; exact mul_le_mul_of_nonneg_left (norm_add_le A B) hρ
    have hc : |1 / 2 - u| ≤ 1 / 2 := abs_le.mpr ⟨by linarith only [hu.2], by linarith only [hu.1]⟩
    have h2 : ‖(η * (1 / 2 - u)) • (A - B)‖ ≤ η * (1 / 2 : ℝ) * (‖A‖ + ‖B‖) := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hη0]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hc hη0.le) (norm_sub_le A B) (norm_nonneg _)
        (by positivity)
    exact (((norm_add_le _ _).trans (add_le_add h1 h2)).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_left ((add_le_add hA hB).trans_eq (by ring)) (by positivity))
  have hY_sq : 4 * ‖Y‖ ^ 2 ≤ 16 * L ^ 2 * η ^ 2 * (ρ + η / 2) ^ 2 * ‖F θ‖ ^ 2 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hY_le 2) zero_le_four).trans_eq
      (by ring)
  have hAB_sq : ‖A‖ ^ 2 + ‖B‖ ^ 2 ≤ 4 * L ^ 2 * η ^ 2 * ‖F θ‖ ^ 2 := by
    have h2 := mul_le_mul_of_nonneg_left (by nlinarith only [hu.1, hu.2] : u ^ 2 + (1 - u) ^ 2 ≤ 1)
      (sq_nonneg (2 * L * η * ‖F θ‖))
    linarith only [add_le_add (pow_le_pow_left₀ (norm_nonneg _) hA 2)
        (pow_le_pow_left₀ (norm_nonneg _) hB 2), h2,
      show (2 * L * η * u * ‖F θ‖) ^ 2 + (2 * L * η * (1 - u) * ‖F θ‖) ^ 2 =
        (2 * L * η * ‖F θ‖) ^ 2 * (u ^ 2 + (1 - u) ^ 2) by ring,
      show (2 * L * η * ‖F θ‖) ^ 2 * 1 = 4 * L ^ 2 * η ^ 2 * ‖F θ‖ ^ 2 by ring]
  have hVQ := (mul_le_mul_of_nonneg_left hAB_sq (by positivity : 0 ≤ η * (ρ + η / 2))).trans_eq
    (by ring : η * (ρ + η / 2) * (4 * L ^ 2 * η ^ 2 * ‖F θ‖ ^ 2) =
      4 * L ^ 2 * η ^ 3 * (ρ + η / 2) * ‖F θ‖ ^ 2)
  have hcoef : η ^ 2 * rampagePlusCohypoConst L ρ η * ‖F θ‖ ^ 2 =
      (η ^ 2 - 2 * η * ρ - (1 / 4 : ℝ) * η ^ 2 - 16 * L ^ 2 * η ^ 2 * (ρ + η / 2) ^ 2 -
        4 * L ^ 2 * η ^ 3 * (ρ + η / 2)) * ‖F θ‖ ^ 2 := by
    rw [rampagePlusCohypoConst_def]; field_simp [hη0.ne']; ring
  linarith only [rampagePlus_step_sq_cohypo_bound hCohypo hzer hη0.le (u := u) θ,
    inner_young (η / 2) 2 (F θ) Y, hY_sq, hVQ, hcoef, show (0 : ℝ) ≤ η ^ 2 / 4 * ‖A - B‖ ^ 2 by
      positivity]

/-- Purely deterministic `O(1/k)` convergence of RAMPAGE+ for an `L`-Lipschitz,
`ρ`-cohypomonotone operator (`u t ∈ [0, 1]`, denominator `η ^ 2 * rampagePlusCohypoConst`). -/
theorem rampagePlus_general {F : E → E} {L ρ η : ℝ} (hLip : IsLipschitzOp L F)
    (hCohypo : IsCohypomonotoneOp ρ F) {θStar : E} (hzer : F θStar = 0) (hη0 : 0 < η)
    (hC : 0 < rampagePlusCohypoConst L ρ η) {u : ℕ → ℝ} (hu : ∀ t, u t ∈ Set.Icc (0 : ℝ) 1)
    (θ₀ : E) (k : ℕ) :
    let θ := rampagePlusSeq F (fun _ ↦ η) u θ₀
    (Finset.range (k + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩
      (fun l ↦ ‖F (θ l)‖ ^ 2) ≤ ((k + 1 : ℕ) : ℝ)⁻¹ * ∑ l ∈ Finset.range (k + 1), ‖F (θ l)‖ ^ 2 ∧
    ((k + 1 : ℕ) : ℝ)⁻¹ * ∑ l ∈ Finset.range (k + 1), ‖F (θ l)‖ ^ 2 ≤
      ‖θ₀ - θStar‖ ^ 2 / (η ^ 2 * rampagePlusCohypoConst L ρ η * ((k : ℝ) + 1)) :=
  rampagePlus_det_rate_of_step F (mul_pos (sq_pos_of_pos hη0) hC) θStar θ₀
    (fun t ↦ rampagePlus_cohypo_step_le hLip hCohypo hzer hη0 (hu t) _) k

/-- Probability-space `HasLaw` specialization of `rampagePlus_general`: holds almost surely
and in expectation without requiring independence. -/
theorem rampagePlus_general_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : E → E} {L ρ η : ℝ} (hLip : IsLipschitzOp L F)
    (hCohypo : IsCohypomonotoneOp ρ F) {θStar : E} (hzer : F θStar = 0) (hη0 : 0 < η)
    (hC : 0 < rampagePlusCohypoConst L ρ η) {u : ℕ → Ω → ℝ}
    (hlaw : ∀ i, HasLaw (u i) (TauCeti.Probability.uniformMeasure 0 1) P) (θ₀ : E) (k : ℕ) :
    let θ := fun t ω ↦ rampagePlusSeq F (fun _ ↦ η) (fun i ↦ u i ω) θ₀ t
    (∀ᵐ ω ∂P, ((k + 1 : ℕ) : ℝ)⁻¹ * ∑ l ∈ Finset.range (k + 1), ‖F (θ l ω)‖ ^ 2 ≤
        ‖θ₀ - θStar‖ ^ 2 / (η ^ 2 * rampagePlusCohypoConst L ρ η * ((k : ℝ) + 1))) ∧
      (∀ l, Integrable (fun ω ↦ ‖F (θ l ω)‖ ^ 2) P) ∧
      (Finset.range (k + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩
        (fun l ↦ ∫ ω, ‖F (θ l ω)‖ ^ 2 ∂P) ≤ ((k + 1 : ℕ) : ℝ)⁻¹ *
        ∑ l ∈ Finset.range (k + 1), ∫ ω, ‖F (θ l ω)‖ ^ 2 ∂P ∧
      ((k + 1 : ℕ) : ℝ)⁻¹ * ∑ l ∈ Finset.range (k + 1), ∫ ω, ‖F (θ l ω)‖ ^ 2 ∂P ≤
        ‖θ₀ - θStar‖ ^ 2 / (η ^ 2 * rampagePlusCohypoConst L ρ η * ((k : ℝ) + 1)) :=
  hasLaw_avg_norm_sq_of_det hLip.continuous η hlaw θ₀ k _ fun _ hω ↦
    (rampagePlus_general hLip hCohypo hzer hη0 hC hω θ₀ k).2

end

/-- Closed-form evaluation of `rampagePlusCohypoConst` at `ρ = 0`. -/
@[simp] theorem rampagePlusCohypoConst_zero (L η : ℝ) :
    rampagePlusCohypoConst L 0 η = 3 / 4 - 6 * L ^ 2 * η ^ 2 := by
  rw [rampagePlusCohypoConst_def]; ring

/-- Equivalence between `0 < rampagePlusCohypoConst L 0 η` and `η < Real.sqrt 2 / (4 * L)`. -/
theorem rampagePlusCohypoConst_zero_pos_iff {L η : ℝ} (hL : 0 < L) (hη : 0 < η) :
    0 < rampagePlusCohypoConst L 0 η ↔ η < Real.sqrt 2 / (4 * L) := by
  rw [rampagePlusCohypoConst_zero, lt_div_iff₀ (by positivity),
    show 0 < 3 / 4 - 6 * L ^ 2 * η ^ 2 ↔ (η * (4 * L)) ^ 2 < (Real.sqrt 2) ^ 2 by
      rw [Real.sq_sqrt zero_le_two]; constructor <;> intro h <;> linarith only [h]]
  exact ⟨fun h ↦ lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg 2) h,
    fun h ↦ pow_lt_pow_left₀ h (by positivity) (by norm_num : 2 ≠ 0)⟩

/-- Monotone specialization (`ρ = 0`) of `rampagePlus_general` for
`0 < η < Real.sqrt 2 / (4 * L)`. -/
theorem rampagePlus_monotone {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : E → E} {L η : ℝ} (hLip : IsLipschitzOp L F) (hMono : IsMonotoneOp F)
    {θStar : E} (hzer : F θStar = 0) (hη0 : 0 < η) (hηL : η < Real.sqrt 2 / (4 * L))
    {u : ℕ → ℝ} (hu : ∀ t, u t ∈ Set.Icc (0 : ℝ) 1) (θ₀ : E) (k : ℕ) :
    let θ := rampagePlusSeq F (fun _ ↦ η) u θ₀
    (Finset.range (k + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩
      (fun l ↦ ‖F (θ l)‖ ^ 2) ≤ ((k + 1 : ℕ) : ℝ)⁻¹ * ∑ l ∈ Finset.range (k + 1), ‖F (θ l)‖ ^ 2 ∧
    ((k + 1 : ℕ) : ℝ)⁻¹ * ∑ l ∈ Finset.range (k + 1), ‖F (θ l)‖ ^ 2 ≤
      ‖θ₀ - θStar‖ ^ 2 / (η ^ 2 * (3 / 4 - 6 * L ^ 2 * η ^ 2) * ((k : ℝ) + 1)) := by
  simpa [rampagePlusCohypoConst_zero] using rampagePlus_general hLip
    hMono.isCohypomonotoneOp_zero hzer hη0
    ((rampagePlusCohypoConst_zero_pos_iff hLip.pos hη0).mpr hηL) hu θ₀ k

/-- Exact difference `rampagePlusCohypoConst L 0 η - rampageCohypoConst L 0 η =
1 / 4 - 2 * L ^ 2 * η ^ 2` between RAMPAGE+ and RAMPAGE descent multipliers when `ρ = 0`. -/
theorem rampagePlusCohypoConst_zero_sub_rampageCohypoConst_zero (L η : ℝ) :
    rampagePlusCohypoConst L 0 η - rampageCohypoConst L 0 η = 1 / 4 - 2 * L ^ 2 * η ^ 2 := by
  rw [rampagePlusCohypoConst_zero, rampageCohypoConst_zero]; ring

/-- Strict positivity of the RAMPAGE+ vs. RAMPAGE descent-multiplier gain
`rampagePlusCohypoConst L 0 η - rampageCohypoConst L 0 η` for
`0 < η < Real.sqrt 2 / (4 * L)`. -/
theorem rampagePlusCohypoConst_zero_sub_pos {L η : ℝ} (hL : 0 < L) (hη0 : 0 < η)
    (hηL : η < Real.sqrt 2 / (4 * L)) :
    0 < rampagePlusCohypoConst L 0 η - rampageCohypoConst L 0 η := by
  rw [rampagePlusCohypoConst_zero_sub_rampageCohypoConst_zero]
  have h2 := pow_lt_pow_left₀ ((lt_div_iff₀ (by positivity)).mp hηL)
    (by positivity) (by norm_num : 2 ≠ 0)
  rw [Real.sq_sqrt zero_le_two] at h2; linarith only [h2]

end CohypomonotoneAndMonotone

section AlphaSymmetricMonotone

private lemma alphaC_pos {L₁ α : ℝ} (hL₁ : 0 < L₁) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    0 < alphaC L₁ α := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2; rw [alphaC_def, prop1K1_def, prop1K2_def]; positivity

private lemma continuous_alphaStepSize_smul_rampageMid {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {L₀ L₁ α ν : ℝ} {F : E → E}
    (hF : IsAlphaSymmetricLipschitz L₀ L₁ α F) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hL : 0 < L₀ ∨ 0 < L₁) (hν : 0 ≤ ν) :
    Continuous (fun p : E × ℝ ↦ alphaStepSize L₀ L₁ α ν F p.1 •
      F (rampageMid F (alphaStepSize L₀ L₁ α ν F p.1) p.2 p.1)) := by
  set η := alphaStepSize L₀ L₁ α ν F; have hF_c := hF.continuous hα
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2; have hL₁_nn : 0 ≤ L₁ := hF.2.1
  have hK2_nn : 0 ≤ prop1K2 L₁ α := by rw [prop1K2_def]; positivity
  have hC_nn : 0 ≤ alphaC L₁ α := by rw [alphaC_def, prop1K1_def]; positivity
  have hg := continuous_alphaStepSize_smul hF hα hL hν
  let mid : E × ℝ → E := fun p ↦ p.1 - (2 * p.2) • (η p.1 • F p.1)
  refine Continuous.congr (f := fun p : E × ℝ ↦ η p.1 • F (mid p)) ?_ fun p ↦ by
    simp only [rampageMid_apply, mid, smul_smul]; rw [mul_right_comm 2 (η p.1) p.2]
  rw [continuous_iff_continuousAt]; rintro ⟨θ, u⟩
  by_cases hdenom : prop1K0 L₀ α + alphaC L₁ α * ‖F θ‖ ^ α ≠ 0
  · exact ((continuousAt_const.div (continuousAt_const.add (continuousAt_const.mul
      ((hF_c.norm.rpow_const fun _ ↦ Or.inr hα.1.le).comp continuous_fst).continuousAt))
      hdenom).congr (Filter.Eventually.of_forall fun p ↦
        (alphaStepSize_def L₀ L₁ α ν F p.1).symm)).smul (hF_c.continuousAt.comp
      (continuous_fst.sub ((continuous_const.mul continuous_snd).smul
        (hg.comp continuous_fst))).continuousAt)
  · push Not at hdenom
    have hK0_nn : 0 ≤ prop1K0 L₀ α := by rw [prop1K0_def]; exact mul_nonneg hF.1 (by positivity)
    have hK0_z : prop1K0 L₀ α = 0 := by
      linarith only [hdenom, hK0_nn, mul_nonneg hC_nn (Real.rpow_nonneg (norm_nonneg (F θ)) α)]
    have hL0_z : L₀ = 0 := (mul_eq_zero.mp (by rwa [prop1K0_def] at hK0_z)).resolve_right
      (add_pos_of_nonneg_of_pos (Real.rpow_nonneg zero_le_two _) zero_lt_one).ne'
    have hC_pos : 0 < alphaC L₁ α := alphaC_pos (hL.resolve_left (by linarith only [hL0_z])) hα
    have hF_z : F θ = 0 := norm_eq_zero.mp ((Real.rpow_eq_zero (norm_nonneg _) hα.1.ne').mp
      ((mul_eq_zero.mp (by linarith only [hdenom, hK0_z] :
        alphaC L₁ α * ‖F θ‖ ^ α = 0)).resolve_left hC_pos.ne'))
    rw [Metric.continuousAt_iff, show η θ • F (mid (θ, u)) = 0 by simp [mid, hF_z]]
    intro ε hε; let M : ℝ := 2 * (|u| + 1)
    let Cbd : ℝ := 1 + (prop1K1 L₁ α * (ν / alphaC L₁ α) +
      prop1K2 L₁ α * M ^ (α / (1 - α)) * (ν / alphaC L₁ α) ^ (1 / (1 - α))) * M
    have hCbd_nn : 0 ≤ Cbd := by dsimp only [Cbd, M]; rw [prop1K1_def]; positivity
    have htend : Filter.Tendsto (fun p : E × ℝ ↦ Cbd * ‖η p.1 • F p.1‖) (nhds (θ, u)) (nhds 0) :=
      by simpa [hF_z] using tendsto_const_nhds.mul (hg.norm.continuousAt.comp continuousAt_fst :
        ContinuousAt (fun p : E × ℝ ↦ ‖η p.1 • F p.1‖) (θ, u))
    obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhds_nhds.mp htend ε hε
    refine ⟨min δ 1, lt_min hδ zero_lt_one, fun {p} hp ↦ ?_⟩; obtain ⟨θ', u'⟩ := p
    have hbd : dist (η θ' • F (mid (θ', u'))) 0 ≤ Cbd * ‖η θ' • F θ'‖ := by
      rw [dist_zero_right]; rcases eq_or_ne (F θ') 0 with h0 | hne; · simp [mid, h0]
      have hnp : 0 < ‖F θ'‖ := norm_pos_iff.mpr hne
      have hη'_eq : η θ' = ν / (alphaC L₁ α * ‖F θ'‖ ^ α) := by
        simp only [η, alphaStepSize_def, hK0_z, zero_add]
      have hη'_nn : 0 ≤ η θ' := by rw [hη'_eq]; positivity
      have hη'_pow : η θ' * ‖F θ'‖ ^ α = ν / alphaC L₁ α := by
        rw [hη'_eq]; field_simp [hC_pos.ne', (Real.rpow_pos_of_pos hnp α).ne']
      let D : ℝ := η θ' * ‖F θ'‖
      have hm_bd : ‖θ' - mid (θ', u')‖ ≤ M * D := by
        have h1 : |u' - u| < 1 := by
          simpa [Real.dist_eq] using (le_max_right _ _).trans_lt (hp.trans_le (min_le_right _ _))
        rw [show θ' - mid (θ', u') = (2 * u' * η θ') • F θ' by simp only [mid, smul_smul]; module,
          norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_two, abs_of_nonneg hη'_nn]
        have hM2 : 2 * |u'| ≤ M := by
          dsimp only [M]; linarith only [abs_sub_abs_le_abs_sub u' u, h1]
        exact (mul_le_mul_of_nonneg_right hM2 (by positivity)).trans_eq'
          (by dsimp only [D]; ring)
      have hlip := norm_sub_le_of_isAlphaSymmetricLipschitz hF hα θ' (mid (θ', u'))
      rw [hK0_z, zero_add, norm_sub_rev] at hlip
      have hdiff_le : η θ' * ‖F (mid (θ', u')) - F θ'‖ ≤ (Cbd - 1) * D := by
        have h1 := hlip.trans (mul_le_mul (add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (norm_nonneg _) hm_bd (div_nonneg hα.1.le h1α.le)) hK2_nn))
          hm_bd (norm_nonneg _) (by rw [prop1K1_def]; positivity))
        refine (mul_le_mul_of_nonneg_left h1 hη'_nn).trans_eq ?_
        rw [show η θ' * ((prop1K1 L₁ α * ‖F θ'‖ ^ α + prop1K2 L₁ α * (M * D) ^ (α / (1 - α))) *
            (M * D)) = (prop1K1 L₁ α * (η θ' * ‖F θ'‖ ^ α) + prop1K2 L₁ α *
            (η θ' * (M * D) ^ (α / (1 - α)))) * M * D by ring,
          hη'_pow, Real.mul_rpow (by dsimp only [M]; positivity) (by positivity),
          mul_left_comm (η θ'), mul_mul_rpow_alpha_div hα hη'_nn hnp.le, hη'_pow]
        dsimp only [Cbd]; ring
      have htri := mul_le_mul_of_nonneg_left
        (norm_le_norm_add_norm_sub' (F (mid (θ', u'))) (F θ')) hη'_nn
      rw [norm_smul, Real.norm_of_nonneg hη'_nn]
      linarith only [htri, hdiff_le, show (1 + (Cbd - 1)) * D = Cbd * ‖η θ' • F θ'‖ by
        dsimp only [D]; rw [norm_smul, Real.norm_of_nonneg hη'_nn]; ring]
    have habs := hball (hp.trans_le (min_le_left _ _))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hCbd_nn (norm_nonneg _))] at habs
    exact hbd.trans_lt habs

private lemma rampagePlus_alpha_det_baseline {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {F : E → E}
    (hMono : IsMonotoneOp F) {θStar : E} (hzer : F θStar = 0) {η u : ℝ}
    (hη : 0 ≤ η) (hu : u ∈ Set.Icc (0 : ℝ) 1) (θ : E) :
    let y := rampageMid F η u θ; let yTilde := rampagePlusAntiMid F η u θ
    ‖rampagePlusStep F η u θ - θStar‖ ^ 2 ≤ ‖θ - θStar‖ ^ 2 - (1 / 2 : ℝ) * η ^ 2 * ‖F θ‖ ^ 2 +
      η ^ 2 * ‖F y - F θ‖ ^ 2 + η ^ 2 * ‖F yTilde - F θ‖ ^ 2 := by
  intro y yTilde; let A := F y - F θ; let B := F yTilde - F θ
  have hiso := rampagePlus_step_sq_cohypo_bound hMono.isCohypomonotoneOp_zero hzer hη (u := u) θ
  simp only [zero_smul, zero_add, mul_zero, sub_zero, real_inner_smul_right] at hiso
  have hpara : ‖A - B‖ ^ 2 ≤ 2 * ‖A‖ ^ 2 + 2 * ‖B‖ ^ 2 := by
    linarith only [norm_add_sq_real A B, norm_sub_sq_real A B, sq_nonneg ‖A + B‖]
  have h2u : (2 * (1 / 2 - u) ^ 2 - 1 / 4) * ‖A - B‖ ^ 2 ≤ (1 / 2) * ‖A‖ ^ 2 + (1 / 2) * ‖B‖ ^ 2 :=
    (mul_le_mul_of_nonneg_right (by nlinarith only [hu.1, hu.2] :
      2 * (1 / 2 - u) ^ 2 - 1 / 4 ≤ 1 / 4) (sq_nonneg _)).trans (by linarith only [hpara])
  linarith only [hiso, mul_le_mul_of_nonneg_left (by
    linarith only [inner_young 1 (2 * (1 / 2 - u)) (F θ) (A - B), h2u] :
    2 * (1 / 2 - u) * ⟪F θ, A - B⟫_ℝ - 1 / 4 * ‖A - B‖ ^ 2 ≤
      1 / 2 * ‖F θ‖ ^ 2 + 1 / 2 * ‖A‖ ^ 2 + 1 / 2 * ‖B‖ ^ 2) (sq_nonneg η),
    show 2 * η * (η * (1 / 2 - u) * ⟪F θ, A - B⟫_ℝ) + η * (η / 2) * (‖A‖ ^ 2 + ‖B‖ ^ 2) -
      η ^ 2 / 4 * ‖A - B‖ ^ 2 = η ^ 2 * (2 * (1 / 2 - u) * ⟪F θ, A - B⟫_ℝ -
        1 / 4 * ‖A - B‖ ^ 2) + η ^ 2 / 2 * (‖A‖ ^ 2 + ‖B‖ ^ 2) by ring]

private lemma alpha_nu_Q_le {L₀ L₁ α ν : ℝ} (hL₀ : 0 ≤ L₀) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hL₁ : 0 < L₁) (hν0 : 0 < ν)
    (hν_le : ν ≤ min (Real.sqrt 6 * alphaC L₁ α / (16 * (alphaC L₁ α + prop1K1 L₁ α)))
      (alphaC L₁ α * (Real.sqrt 6 / (16 * (alphaC L₁ α - prop1K1 L₁ α))) ^ (1 - α)))
    (r : ℝ) (hr : 0 ≤ r) :
    let η := ν / (prop1K0 L₀ α + alphaC L₁ α * r ^ α)
    η * (prop1K0 L₀ α + prop1K1 L₁ α * r ^ α +
      prop1K2 L₁ α * (2 * η * r) ^ (α / (1 - α))) ≤ Real.sqrt 6 / 8 := by
  intro η; set K₀ := prop1K0 L₀ α; set K₁ := prop1K1 L₁ α; set K₂ := prop1K2 L₁ α
  set C := alphaC L₁ α; have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hK0_nn : 0 ≤ K₀ := by dsimp only [K₀]; rw [prop1K0_def]; exact mul_nonneg hL₀ (by positivity)
  have hK1_pos : 0 < K₁ := by dsimp only [K₁]; rw [prop1K1_def]; positivity
  have hC_pos : 0 < C := alphaC_pos hL₁ hα; have hη_nn : 0 ≤ η := div_nonneg hν0.le (by positivity)
  have hK0_bd : η * K₀ ≤ ν := by
    rcases eq_or_lt_of_le hK0_nn with h0 | hp; · simp [← h0, hν0.le]
    exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hν0.le hp
      (le_add_of_nonneg_right (by positivity))) hp.le).trans_eq (div_mul_cancel₀ ν hp.ne')
  have hη_r : η * r ^ α ≤ ν / C := by
    rcases eq_or_lt_of_le hr with rfl | hrp
    · simp only [Real.zero_rpow hα.1.ne', mul_zero]; exact div_nonneg hν0.le hC_pos.le
    · have hnp : 0 < r ^ α := Real.rpow_pos_of_pos hrp α
      exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hν0.le (mul_pos hC_pos hnp)
        (le_add_of_nonneg_left hK0_nn)) hnp.le).trans_eq (by field_simp [hC_pos.ne', hnp.ne'])
  have hCK : C - K₁ = 2 ^ (α / (1 - α)) * K₂ := by dsimp only [C, K₁, K₂]; rw [alphaC_def]; ring
  have hCK_pos : 0 < C - K₁ := by rw [hCK]; dsimp only [K₂]; rw [prop1K2_def]; positivity
  have hB_bd : η * (K₂ * (2 * η * r) ^ (α / (1 - α))) ≤ (C - K₁) * (ν / C) ^ (1 / (1 - α)) := by
    rw [mul_assoc 2 η r, Real.mul_rpow (by positivity) (mul_nonneg hη_nn hr),
      show η * (K₂ * ((2 : ℝ) ^ (α / (1 - α)) * (η * r) ^ (α / (1 - α)))) =
        (C - K₁) * (η * (η * r) ^ (α / (1 - α))) by rw [hCK]; ring,
      mul_mul_rpow_alpha_div hα hη_nn hr]; gcongr
  have hp1 : ν * (1 + K₁ / C) ≤ Real.sqrt 6 / 16 :=
    (mul_le_mul_of_nonneg_right (hν_le.trans (min_le_left _ _)) (by positivity)).trans_eq
      (by field_simp [hC_pos.ne', (add_pos hC_pos hK1_pos).ne'])
  have hp2 : (C - K₁) * (ν / C) ^ (1 / (1 - α)) ≤ Real.sqrt 6 / 16 := by
    have hpow := Real.rpow_le_rpow (div_nonneg hν0.le hC_pos.le) ((div_le_iff₀ hC_pos).mpr
      ((hν_le.trans (min_le_right _ _)).trans_eq (mul_comm C _))) (by positivity : 0 ≤ 1 / (1 - α))
    rw [← Real.rpow_mul (by positivity : 0 ≤ Real.sqrt 6 / (16 * (C - K₁))),
      mul_one_div_cancel h1α.ne', Real.rpow_one] at hpow
    exact (mul_le_mul_of_nonneg_left hpow hCK_pos.le).trans_eq (by field_simp [hCK_pos.ne'])
  linarith only [hK0_bd, hB_bd, mul_le_mul_of_nonneg_left hη_r hK1_pos.le, hp1, hp2,
    show η * (K₀ + K₁ * r ^ α + K₂ * (2 * η * r) ^ (α / (1 - α))) =
      η * K₀ + K₁ * (η * r ^ α) + η * (K₂ * (2 * η * r) ^ (α / (1 - α))) by ring,
    show ν + K₁ * (ν / C) = ν * (1 + K₁ / C) by ring]

private lemma rampagePlus_alpha_interval_step_nonpos {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {L₀ L₁ α ν : ℝ} {F : E → E}
    (hMono : IsMonotoneOp F) (hAlpha : IsAlphaSymmetricLipschitz L₀ L₁ α F)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hL₁ : 0 < L₁) {θStar : E} (hzer : F θStar = 0) (hν0 : 0 < ν)
    (hν_le : ν ≤ min (Real.sqrt 6 * alphaC L₁ α / (16 * (alphaC L₁ α + prop1K1 L₁ α)))
      (alphaC L₁ α * (Real.sqrt 6 / (16 * (alphaC L₁ α - prop1K1 L₁ α))) ^ (1 - α)))
    (θ : E) :
    let η := alphaStepSize L₀ L₁ α ν F θ
    ∫ s in (0 : ℝ)..1, (‖rampagePlusStep F η s θ - θStar‖ ^ 2 - ‖θ - θStar‖ ^ 2 +
      (1 / 4 : ℝ) * (η ^ 2 * ‖F θ‖ ^ 2)) ≤ 0 := by
  intro η; have hF_c := hAlpha.continuous hα; have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hK0_nn : 0 ≤ prop1K0 L₀ α := by rw [prop1K0_def]; exact mul_nonneg hAlpha.1 (by positivity)
  have hK1_nn : 0 ≤ prop1K1 L₁ α := by rw [prop1K1_def]; positivity
  have hK2_nn : 0 ≤ prop1K2 L₁ α := by rw [prop1K2_def]; positivity
  have hC_pos := alphaC_pos hL₁ hα
  have hη_nn : 0 ≤ η := div_nonneg hν0.le (add_nonneg hK0_nn (by positivity))
  let fA : ℝ → ℝ := fun s ↦ ‖F (rampageMid F η s θ) - F θ‖ ^ 2
  let fB : ℝ → ℝ := fun s ↦ ‖F (rampagePlusAntiMid F η s θ) - F θ‖ ^ 2
  have hcA : Continuous (fun s : ℝ ↦ rampageMid F η s θ) :=
    continuous_const.sub ((continuous_const.mul continuous_id).smul continuous_const)
  have hA_c : Continuous fA := ((hF_c.comp hcA).sub continuous_const).norm.pow 2
  have hB_c : Continuous fB := hA_c.comp (continuous_const.sub continuous_id)
  have hstep_c : Continuous (fun s : ℝ ↦ ‖rampagePlusStep F η s θ - θStar‖ ^ 2 -
      ‖θ - θStar‖ ^ 2 + (1 / 4 : ℝ) * (η ^ 2 * ‖F θ‖ ^ 2)) :=
    ((((continuous_const.sub (continuous_const.smul (continuous_const.smul ((hF_c.comp hcA).add
      (hF_c.comp (hcA.comp (continuous_const.sub continuous_id))))))).sub
        continuous_const).norm.pow 2).sub continuous_const).add continuous_const
  have hrhs_c : Continuous (fun s ↦ -(1 / 4 : ℝ) * η ^ 2 * ‖F θ‖ ^ 2 +
      η ^ 2 * fA s + η ^ 2 * fB s) :=
    (continuous_const.add (continuous_const.mul hA_c)).add (continuous_const.mul hB_c)
  have hmono := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    (hstep_c.intervalIntegrable 0 1) (hrhs_c.intervalIntegrable 0 1) fun s hs ↦ by
      linarith only [rampagePlus_alpha_det_baseline hMono hzer hη_nn hs θ]
  have hanti_eq : ∫ s in (0 : ℝ)..1, fB s = ∫ s in (0 : ℝ)..1, fA s := by
    rw [show fB = fun s ↦ fA (1 - s) from rfl, intervalIntegral.integral_comp_sub_left fA 1]
    norm_num
  have hi0 : IntervalIntegrable (fun _ : ℝ ↦ -(1 / 4 : ℝ) * η ^ 2 * ‖F θ‖ ^ 2) volume 0 1 :=
    continuous_const.intervalIntegrable 0 1
  have hiA : IntervalIntegrable (fun s ↦ η ^ 2 * fA s) volume 0 1 :=
    (continuous_const.mul hA_c).intervalIntegrable 0 1
  have hiB : IntervalIntegrable (fun s ↦ η ^ 2 * fB s) volume 0 1 :=
    (continuous_const.mul hB_c).intervalIntegrable 0 1
  have hint_rhs : ∫ s in (0 : ℝ)..1, (-(1 / 4 : ℝ) * η ^ 2 * ‖F θ‖ ^ 2 + η ^ 2 * fA s +
      η ^ 2 * fB s) = -(1 / 4 : ℝ) * η ^ 2 * ‖F θ‖ ^ 2 + 2 * η ^ 2 * ∫ s in (0 : ℝ)..1, fA s := by
    rw [intervalIntegral.integral_add (f := fun s ↦ -(1 / 4 : ℝ) * η ^ 2 * ‖F θ‖ ^ 2 + η ^ 2 * fA s)
        (hi0.add hiA) hiB, intervalIntegral.integral_add hi0 hiA, intervalIntegral.integral_const,
      sub_zero, one_smul, intervalIntegral.integral_const_mul (r := η ^ 2),
      intervalIntegral.integral_const_mul (r := η ^ 2), hanti_eq]; ring
  let A₀ := prop1K0 L₀ α + prop1K1 L₁ α * ‖F θ‖ ^ α
  let B₀ := prop1K2 L₁ α * (2 * η * ‖F θ‖) ^ (α / (1 - α))
  have hint_A_le : ∫ s in (0 : ℝ)..1, fA s ≤ (4 / 3 : ℝ) * η ^ 2 * (A₀ + B₀) ^ 2 * ‖F θ‖ ^ 2 := by
    have hpt : ∀ s ∈ Set.Icc (0 : ℝ) 1, fA s ≤ 4 * η ^ 2 * (A₀ + B₀) ^ 2 * ‖F θ‖ ^ 2 * s ^ 2 :=
      fun s hs ↦ by
        have hy_dist : ‖θ - rampageMid F η s θ‖ = 2 * η * ‖F θ‖ * s := by
          rw [show θ - rampageMid F η s θ = (2 * η * s) • F θ by simp [rampageMid_apply],
            norm_smul, Real.norm_of_nonneg (mul_nonneg (mul_nonneg zero_le_two hη_nn) hs.1)]; ring
        have hp1 := norm_sub_le_of_isAlphaSymmetricLipschitz hAlpha hα θ (rampageMid F η s θ)
        rw [norm_sub_rev, hy_dist] at hp1
        have hpow_le : (2 * η * ‖F θ‖ * s) ^ (α / (1 - α)) ≤ (2 * η * ‖F θ‖) ^ (α / (1 - α)) := by
          rw [Real.mul_rpow (by positivity) hs.1]
          exact mul_le_of_le_one_right (Real.rpow_nonneg (by positivity) _)
            (Real.rpow_le_one hs.1 hs.2 (div_nonneg hα.1.le h1α.le))
        have hsum_le : prop1K0 L₀ α + prop1K1 L₁ α * ‖F θ‖ ^ α +
            prop1K2 L₁ α * (2 * η * ‖F θ‖ * s) ^ (α / (1 - α)) ≤ A₀ + B₀ := by
          dsimp only [A₀, B₀]; gcongr
        exact (pow_le_pow_left₀ (norm_nonneg _)
          (hp1.trans (mul_le_mul_of_nonneg_right hsum_le (mul_nonneg (by positivity) hs.1)))
          2).trans_eq (by ring)
    have hmonoA := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
      (hA_c.intervalIntegrable 0 1) (show IntervalIntegrable
        (fun s : ℝ ↦ 4 * η ^ 2 * (A₀ + B₀) ^ 2 * ‖F θ‖ ^ 2 * s ^ 2) volume 0 1 from
        (continuous_const.mul (continuous_pow 2)).intervalIntegrable 0 1) hpt
    rw [intervalIntegral.integral_const_mul, integral_pow] at hmonoA; exact hmonoA.trans_eq (by
      norm_num; ring)
  have hQ_sq : (8 / 3 : ℝ) * η ^ 2 * (A₀ + B₀) ^ 2 ≤ 1 / 4 := by
    have hQ_le : η * (A₀ + B₀) ≤ Real.sqrt 6 / 8 := by
      simpa only [A₀, B₀, η, alphaStepSize_def] using
        alpha_nu_Q_le hAlpha.1 hα hL₁ hν0 hν_le ‖F θ‖ (norm_nonneg _)
    have h1 := pow_le_pow_left₀ (mul_nonneg hη_nn (add_nonneg (add_nonneg hK0_nn
      (mul_nonneg hK1_nn (by positivity))) (mul_nonneg hK2_nn (by positivity)))) hQ_le 2
    rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num)] at h1; linarith only [h1]
  have hle : -(1 / 4 : ℝ) * η ^ 2 * ‖F θ‖ ^ 2 +
      2 * η ^ 2 * ((4 / 3 : ℝ) * η ^ 2 * (A₀ + B₀) ^ 2 * ‖F θ‖ ^ 2) ≤ 0 :=
    (mul_nonpos_of_nonpos_of_nonneg (by linarith only [hQ_sq] :
      (8 / 3 : ℝ) * η ^ 2 * (A₀ + B₀) ^ 2 - 1 / 4 ≤ 0)
      (by positivity : 0 ≤ η ^ 2 * ‖F θ‖ ^ 2)).trans_eq' (by ring)
  linarith only [hmono, hint_rhs, hle,
    mul_le_mul_of_nonneg_left hint_A_le (by positivity : 0 ≤ 2 * η ^ 2)]

private lemma tendstoInMeasure_of_scaled_rate {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (M : ℝ → ℝ) (D : ℝ)
    (hX_nn : ∀ k ω, 0 ≤ X k ω) (hM_nn : ∀ x, 0 ≤ M x)
    (hM_mono : MonotoneOn M (Set.Ici 0)) (hM_pos : ∀ ε, 0 < ε → 0 < M ε)
    (hM_int : ∀ k, Integrable (fun ω ↦ M (X k ω)) P)
    (hrate : ∀ k : ℕ, ∫ ω, M (X k ω) ∂P ≤ D / ((k : ℝ) + 1)) :
    TendstoInMeasure P X Filter.atTop 0 := by
  rw [MeasureTheory.tendstoInMeasure_iff_measureReal_norm]; intro ε hε; have hMe := hM_pos ε hε
  have hle : ∀ k : ℕ, P.real {ω | ε ≤ ‖X k ω - 0‖} ≤ (D / M ε) / ((k : ℝ) + 1) := fun k ↦ by
    have hsub : {ω | ε ≤ ‖X k ω - 0‖} ⊆ {ω | M ε ≤ M (X k ω)} := fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq, sub_zero, Real.norm_of_nonneg (hX_nn k ω)] at hω ⊢
      exact hM_mono hε.le (hX_nn k ω) hω
    have hmk := MeasureTheory.mul_meas_ge_le_integral_of_nonneg
      (ae_of_all P fun ω ↦ hM_nn (X k ω)) (hM_int k) (M ε)
    have hdiv : P.real {ω | M ε ≤ M (X k ω)} ≤ (D / ((k : ℝ) + 1)) / M ε := (le_div_iff₀ hMe).mpr
      (by linarith only [hrate k, hmk, mul_comm (M ε) (P.real {ω | M ε ≤ M (X k ω)})])
    exact (measureReal_mono hsub).trans (hdiv.trans_eq (by ring))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    (fun _ ↦ ENNReal.toReal_nonneg) hle

section
variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Integrability of `η_t ^ 2 * ‖F (θ_t)‖ ^ 2` and `‖F (θ_t)‖` for the adaptive `α`-symmetric
RAMPAGE+ iterates. -/
theorem rampagePlus_alpha_monotone_integrable {L₀ L₁ α ν : ℝ} {F : E → E}
    (hAlpha : IsAlphaSymmetricLipschitz L₀ L₁ α F) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hL₁ : 0 < L₁) (hν0 : 0 < ν) {u : ℕ → Ω → ℝ}
    (hlaw : ∀ i, HasLaw (u i) (TauCeti.Probability.uniformMeasure 0 1) P) (θ₀ : E) (t : ℕ) :
    let η := alphaStepSize L₀ L₁ α ν F
    let θ := fun m ω ↦ rampagePlusSeq F η (fun i ↦ u i ω) θ₀ m
    Integrable (fun ω ↦ η (θ t ω) ^ 2 * ‖F (θ t ω)‖ ^ 2) P ∧
      Integrable (fun ω ↦ ‖F (θ t ω)‖) P := by
  have hmid := continuous_alphaStepSize_smul_rampageMid hAlpha hα (Or.inr hL₁) hν0.le
  exact ⟨integrable_rampagePlusSeq_comp hmid hlaw
      (continuous_alphaStepSize_sq_norm_sq hAlpha hα (Or.inr hL₁) hν0.le) θ₀ t,
    integrable_rampagePlusSeq_comp hmid hlaw (hAlpha.continuous hα).norm θ₀ t⟩

/-- Expected `O(1/k)` weighted average and best-iterate convergence of adaptive RAMPAGE+ for
monotone `α`-symmetric `(L₀, L₁)`-Lipschitz operators (`0 < L₁`, `α ∈ (0, 1)`). -/
theorem rampagePlus_alpha_monotone {L₀ L₁ α ν : ℝ} {F : E → E}
    (hMono : IsMonotoneOp F) (hAlpha : IsAlphaSymmetricLipschitz L₀ L₁ α F)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hL₁ : 0 < L₁) {θStar : E} (hzer : F θStar = 0) (hν0 : 0 < ν)
    (hν_le : ν ≤ min (Real.sqrt 6 * alphaC L₁ α / (16 * (alphaC L₁ α + prop1K1 L₁ α)))
      (alphaC L₁ α * (Real.sqrt 6 / (16 * (alphaC L₁ α - prop1K1 L₁ α))) ^ (1 - α)))
    {u : ℕ → Ω → ℝ} (hindep : iIndepFun u P)
    (hlaw : ∀ i, HasLaw (u i) (TauCeti.Probability.uniformMeasure 0 1) P) (θ₀ : E) (k : ℕ) :
    let η := alphaStepSize L₀ L₁ α ν F
    let θ := fun t ω ↦ rampagePlusSeq F η (fun i ↦ u i ω) θ₀ t
    (Finset.range (k + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩
        (fun l ↦ ∫ ω, η (θ l ω) ^ 2 * ‖F (θ l ω)‖ ^ 2 ∂P) ≤
      ((k + 1 : ℕ) : ℝ)⁻¹ * ∑ l ∈ Finset.range (k + 1), ∫ ω, η (θ l ω) ^ 2 * ‖F (θ l ω)‖ ^ 2 ∂P ∧
    ((k + 1 : ℕ) : ℝ)⁻¹ * ∑ l ∈ Finset.range (k + 1), ∫ ω, η (θ l ω) ^ 2 * ‖F (θ l ω)‖ ^ 2 ∂P ≤
      4 * ‖θ₀ - θStar‖ ^ 2 / ((k : ℝ) + 1) := by
  intro η θ; have hmid := continuous_alphaStepSize_smul_rampageMid hAlpha hα (Or.inr hL₁) hν0.le
  let Φ : E → E → ℝ := fun x y ↦
    ‖y - θStar‖ ^ 2 - ‖x - θStar‖ ^ 2 + (1 / 4 : ℝ) * (η x ^ 2 * ‖F x‖ ^ 2)
  have hstep_int : ∀ t : ℕ, (1 / 4 : ℝ) * ∫ ω, η (θ t ω) ^ 2 * ‖F (θ t ω)‖ ^ 2 ∂P ≤
      ∫ ω, ‖θ t ω - θStar‖ ^ 2 ∂P - ∫ ω, ‖θ (t + 1) ω - θStar‖ ^ 2 ∂P := fun t ↦ by
    let θ_d : (Fin t → ℝ) × ℝ → E := fun p ↦ rampagePlusSeq F η (pickFin t p) θ₀ t
    let θ1_d : (Fin t → ℝ) × ℝ → E := fun p ↦ rampagePlusSeq F η (pickFin t p) θ₀ (t + 1)
    have hθ_c : Continuous θ_d := rampagePlusSeq_continuous_of hmid pickFin_continuous θ₀ t
    have hθ1_c : Continuous θ1_d := rampagePlusSeq_continuous_of hmid pickFin_continuous θ₀ (t + 1)
    have hΦd : Continuous (fun p ↦ Φ (θ_d p) (θ1_d p)) :=
      (((hθ1_c.sub continuous_const).norm.pow 2).sub ((hθ_c.sub continuous_const).norm.pow 2)).add
        (continuous_const.mul
          ((continuous_alphaStepSize_sq_norm_sq hAlpha hα (Or.inr hL₁) hν0.le).comp hθ_c))
    have hconst : ∀ (v : Fin t → ℝ) (s : ℝ), θ_d (v, s) = θ_d (v, 0) := fun v s ↦
      rampagePlusSeq_congr F η θ₀ t fun j hj ↦ by simp [pickFin, hj]
    have hdiff_np : ∫ ω, Φ (θ t ω) (θ (t + 1) ω) ∂P ≤ 0 := by
      rw [show (fun ω ↦ Φ (θ t ω) (θ (t + 1) ω)) = fun ω ↦
          Φ (θ_d (fun i : Fin t ↦ u i.1 ω, u t ω)) (θ1_d (fun i : Fin t ↦ u i.1 ω, u t ω)) from
          funext fun ω ↦ by simp only [rampagePlusSeq_congr F η θ₀ t fun _ hj ↦
            pickFin_eq_u u t ω hj.le, rampagePlusSeq_congr F η θ₀ (t + 1) fun _ hj ↦
            pickFin_eq_u u t ω (Nat.lt_succ_iff.mp hj), θ, θ_d, θ1_d],
        (integral_comp_finPrefix_step hindep hlaw t hΦd).2.2]
      refine integral_nonpos fun ω ↦ le_of_eq_of_le (intervalIntegral.integral_congr fun s _ ↦ ?_)
        (rampagePlus_alpha_interval_step_nonpos hMono hAlpha hα hL₁ hzer hν0 hν_le
          (θ_d (fun i : Fin t ↦ u i.1 ω, 0)))
      dsimp only [Φ, θ1_d]; rw [rampagePlusSeq_succ, hconst _ s]
      rw [show rampagePlusSeq F η (pickFin t (fun i : Fin t ↦ u i.1 ω, s)) θ₀ t =
        θ_d (fun i : Fin t ↦ u i.1 ω, 0) from hconst _ s]; simp [pickFin, η]
    have hsq_c : Continuous (fun x : E ↦ ‖x - θStar‖ ^ 2) :=
      (continuous_id.sub continuous_const).norm.pow 2
    have hp := integrable_rampagePlusSeq_comp hmid hlaw hsq_c θ₀ t
    have hn := integrable_rampagePlusSeq_comp hmid hlaw hsq_c θ₀ (t + 1)
    have hm := (rampagePlus_alpha_monotone_integrable hAlpha hα hL₁ hν0 hlaw θ₀ t).1
    have hlin : ∫ ω, Φ (θ t ω) (θ (t + 1) ω) ∂P = ∫ ω, ‖θ (t + 1) ω - θStar‖ ^ 2 ∂P -
        ∫ ω, ‖θ t ω - θStar‖ ^ 2 ∂P + (1 / 4 : ℝ) * ∫ ω, η (θ t ω) ^ 2 * ‖F (θ t ω)‖ ^ 2 ∂P := by
      dsimp only [Φ]
      rw [integral_add (f := fun ω ↦ ‖θ (t + 1) ω - θStar‖ ^ 2 - ‖θ t ω - θStar‖ ^ 2)
          (hn.sub hp) (hm.const_mul _),
        integral_sub (f := fun ω ↦ ‖θ (t + 1) ω - θStar‖ ^ 2) hn hp, integral_const_mul]
    linarith only [hdiff_np, hlin]
  have hle : ∑ l ∈ Finset.range (k + 1), (1 / 4 : ℝ) * ∫ ω, η (θ l ω) ^ 2 * ‖F (θ l ω)‖ ^ 2 ∂P ≤
      ∑ l ∈ Finset.range (k + 1),
        (∫ ω, ‖θ l ω - θStar‖ ^ 2 ∂P - ∫ ω, ‖θ (l + 1) ω - θStar‖ ^ 2 ∂P) :=
    Finset.sum_le_sum fun t _ ↦ hstep_int t
  rw [← Finset.mul_sum, Finset.sum_range_sub' (fun t ↦ ∫ ω, ‖θ t ω - θStar‖ ^ 2 ∂P) (k + 1)] at hle
  have h0 : ∫ ω, ‖θ 0 ω - θStar‖ ^ 2 ∂P = ‖θ₀ - θStar‖ ^ 2 := by simp [θ, integral_const]
  have hsum : ∑ l ∈ Finset.range (k + 1), ∫ ω, η (θ l ω) ^ 2 * ‖F (θ l ω)‖ ^ 2 ∂P ≤
      4 * ‖θ₀ - θStar‖ ^ 2 := by
    linarith only [hle, h0, integral_nonneg (μ := P) fun ω ↦ sq_nonneg ‖θ (k + 1) ω - θStar‖]
  refine ⟨finset_inf'_le_avg _, (mul_le_mul_of_nonneg_left hsum
    (by positivity : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ)⁻¹)).trans_eq (by push_cast; field_simp)⟩

/-- Convergence in measure (`TendstoInMeasure` to `0`) of any best-iterate sequence
`‖F (θ (lStar k) ω)‖` under `rampagePlus_alpha_monotone`. -/
theorem rampagePlus_alpha_monotone_tendstoInMeasure {L₀ L₁ α ν : ℝ} {F : E → E}
    (hMono : IsMonotoneOp F) (hAlpha : IsAlphaSymmetricLipschitz L₀ L₁ α F)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hL₁ : 0 < L₁) {θStar : E} (hzer : F θStar = 0) (hν0 : 0 < ν)
    (hν_le : ν ≤ min (Real.sqrt 6 * alphaC L₁ α / (16 * (alphaC L₁ α + prop1K1 L₁ α)))
      (alphaC L₁ α * (Real.sqrt 6 / (16 * (alphaC L₁ α - prop1K1 L₁ α))) ^ (1 - α)))
    {u : ℕ → Ω → ℝ} (hindep : iIndepFun u P)
    (hlaw : ∀ i, HasLaw (u i) (TauCeti.Probability.uniformMeasure 0 1) P)
    (θ₀ : E) {lStar : ℕ → ℕ}
    (hlStar : ∀ k, lStar k ≤ k ∧ ∀ l ≤ k,
      let η := alphaStepSize L₀ L₁ α ν F
      let θ := fun t ω ↦ rampagePlusSeq F η (fun i ↦ u i ω) θ₀ t
      ∫ ω, η (θ (lStar k) ω) ^ 2 * ‖F (θ (lStar k) ω)‖ ^ 2 ∂P ≤
        ∫ ω, η (θ l ω) ^ 2 * ‖F (θ l ω)‖ ^ 2 ∂P) :
    let η := alphaStepSize L₀ L₁ α ν F
    let θ := fun t ω ↦ rampagePlusSeq F η (fun i ↦ u i ω) θ₀ t
    TendstoInMeasure P (fun k ω ↦ ‖F (θ (lStar k) ω)‖) Filter.atTop 0 := by
  intro η θ; let K₀ := prop1K0 L₀ α; let C := alphaC L₁ α
  have hK₀_nn : 0 ≤ K₀ := by
    dsimp only [K₀]; rw [prop1K0_def]; exact mul_nonneg hAlpha.1 (by positivity)
  have hC_pos : 0 < C := alphaC_pos hL₁ hα
  have hM_strict := strictMonoOn_alphaScaleSq hK₀_nn hC_pos.le (Or.inr hC_pos) hα hν0
  have hM_eq : ∀ x : E, η x ^ 2 * ‖F x‖ ^ 2 = alphaScaleSq K₀ C α ν ‖F x‖ := fun x ↦ by
    simp only [η, alphaStepSize_def, alphaScaleSq_def, K₀, C]; ring
  refine tendstoInMeasure_of_scaled_rate (fun k ω ↦ ‖F (θ (lStar k) ω)‖)
    (alphaScaleSq K₀ C α ν) (4 * ‖θ₀ - θStar‖ ^ 2) (fun _ _ ↦ norm_nonneg _)
    (alphaScaleSq_nonneg K₀ C α ν) hM_strict.monotoneOn
    (fun ε hε ↦ (alphaScaleSq_zero (K₀ := K₀) (C := C) (ν := ν) hα.1) ▸
      hM_strict (Set.mem_Ici.mpr le_rfl) hε.le hε)
    (fun k ↦ by
      simp_rw [← hM_eq]
      exact (rampagePlus_alpha_monotone_integrable hAlpha hα hL₁ hν0 hlaw θ₀ (lStar k)).1)
    fun k ↦ by
      have hinf := rampagePlus_alpha_monotone hMono hAlpha hα hL₁ hzer hν0 hν_le hindep hlaw θ₀ k
      simp_rw [← hM_eq]
      exact (Finset.le_inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩ _ fun l hl ↦
        (hlStar k).2 l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))).trans (hinf.1.trans hinf.2)

/-- Existence of a best-iterate index sequence `lStar k ≤ k` satisfying the `O(1/k)` weighted
bound and converging in measure to `0` under `rampagePlus_alpha_monotone`. -/
theorem rampagePlus_alpha_monotone_exists_best_iterate {L₀ L₁ α ν : ℝ} {F : E → E}
    (hMono : IsMonotoneOp F) (hAlpha : IsAlphaSymmetricLipschitz L₀ L₁ α F)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hL₁ : 0 < L₁) {θStar : E} (hzer : F θStar = 0) (hν0 : 0 < ν)
    (hν_le : ν ≤ min (Real.sqrt 6 * alphaC L₁ α / (16 * (alphaC L₁ α + prop1K1 L₁ α)))
      (alphaC L₁ α * (Real.sqrt 6 / (16 * (alphaC L₁ α - prop1K1 L₁ α))) ^ (1 - α)))
    {u : ℕ → Ω → ℝ} (hindep : iIndepFun u P)
    (hlaw : ∀ i, HasLaw (u i) (TauCeti.Probability.uniformMeasure 0 1) P) (θ₀ : E) :
    let η := alphaStepSize L₀ L₁ α ν F
    let θ := fun t ω ↦ rampagePlusSeq F η (fun i ↦ u i ω) θ₀ t
    ∃ lStar : ℕ → ℕ, (∀ k, lStar k ≤ k) ∧
      (∀ k, ∫ ω, η (θ (lStar k) ω) ^ 2 * ‖F (θ (lStar k) ω)‖ ^ 2 ∂P ≤
        4 * ‖θ₀ - θStar‖ ^ 2 / ((k : ℝ) + 1)) ∧
      TendstoInMeasure P (fun k ω ↦ ‖F (θ (lStar k) ω)‖) Filter.atTop 0 := by
  intro η θ; let g : ℕ → ℝ := fun l ↦ ∫ ω, η (θ l ω) ^ 2 * ‖F (θ l ω)‖ ^ 2 ∂P
  choose lStar hlStar_mem hlStar_min using fun k : ℕ ↦
    Finset.exists_min_image (Finset.range (k + 1)) g ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩
  have hlStar_prop : ∀ k, lStar k ≤ k ∧ ∀ l ≤ k, g (lStar k) ≤ g l := fun k ↦
    ⟨Nat.lt_succ_iff.mp (Finset.mem_range.mp (hlStar_mem k)),
      fun l hl ↦ hlStar_min k l (Finset.mem_range.mpr (Nat.lt_succ_of_le hl))⟩
  have hrate : ∀ k, g (lStar k) ≤ 4 * ‖θ₀ - θStar‖ ^ 2 / ((k : ℝ) + 1) := fun k ↦ by
    have hinf := rampagePlus_alpha_monotone hMono hAlpha hα hL₁ hzer hν0 hν_le hindep hlaw θ₀ k
    exact (Finset.le_inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩ _ fun l hl ↦
      hlStar_min k l hl).trans (hinf.1.trans hinf.2)
  exact ⟨lStar, fun k ↦ (hlStar_prop k).1, hrate,
    rampagePlus_alpha_monotone_tendstoInMeasure hMono hAlpha hα hL₁ hzer hν0 hν_le hindep hlaw θ₀
      hlStar_prop⟩

/-- Constant step-size specialization of adaptive RAMPAGE+ convergence when `L₁ = 0` and
`0 < L₀`, valid for any `0 < η ≤ Real.sqrt 6 / (16 * L₀)`. -/
theorem rampagePlus_alpha_monotone_lip_zero {L₀ α η : ℝ} {F : E → E}
    (hMono : IsMonotoneOp F) (hAlpha : IsAlphaSymmetricLipschitz L₀ 0 α F)
    (hL₀ : 0 < L₀) {θStar : E} (hzer : F θStar = 0) (hη0 : 0 < η)
    (hη_le : η ≤ Real.sqrt 6 / (16 * L₀))
    {u : ℕ → Ω → ℝ} (hlaw : ∀ i, HasLaw (u i) (TauCeti.Probability.uniformMeasure 0 1) P)
    (θ₀ : E) :
    let θ := fun t ω ↦ rampagePlusSeq F (fun _ ↦ η) (fun i ↦ u i ω) θ₀ t
    (∀ k, (Finset.range (k + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩
          (fun l ↦ ∫ ω, η ^ 2 * ‖F (θ l ω)‖ ^ 2 ∂P) ≤
        ((k + 1 : ℕ) : ℝ)⁻¹ * ∑ l ∈ Finset.range (k + 1), ∫ ω, η ^ 2 * ‖F (θ l ω)‖ ^ 2 ∂P ∧
      ((k + 1 : ℕ) : ℝ)⁻¹ * ∑ l ∈ Finset.range (k + 1), ∫ ω, η ^ 2 * ‖F (θ l ω)‖ ^ 2 ∂P ≤
        4 * ‖θ₀ - θStar‖ ^ 2 / ((k : ℝ) + 1)) ∧
      (∀ (lStar : ℕ → ℕ), (∀ k, lStar k ≤ k ∧ ∀ l ≤ k,
          ∫ ω, η ^ 2 * ‖F (θ (lStar k) ω)‖ ^ 2 ∂P ≤ ∫ ω, η ^ 2 * ‖F (θ l ω)‖ ^ 2 ∂P) →
        TendstoInMeasure P (fun k ω ↦ ‖F (θ (lStar k) ω)‖) Filter.atTop 0) := by
  intro θ
  have hLip : IsLipschitzOp L₀ F :=
    ⟨hL₀, fun x y ↦ by simpa only [zero_mul, add_zero] using hAlpha.2.2.2.2 x y⟩
  have h6 : Real.sqrt 6 < 4 * Real.sqrt 2 := lt_of_pow_lt_pow_left₀ 2 (by positivity) (by
    rw [Real.sq_sqrt (by norm_num), mul_pow, Real.sq_sqrt zero_le_two]; norm_num)
  have hC_pos := (rampagePlusCohypoConst_zero_pos_iff hL₀ hη0).mpr
    (hη_le.trans_lt ((div_lt_div_of_pos_right h6 (by positivity)).trans_eq (by ring)))
  have hC_ge : (1 / 4 : ℝ) ≤ rampagePlusCohypoConst L₀ 0 η := by
    rw [rampagePlusCohypoConst_zero]
    have h2 := pow_le_pow_left₀ (by positivity) ((le_div_iff₀ (by positivity)).mp hη_le) 2
    rw [Real.sq_sqrt (by norm_num)] at h2; linarith only [h2]
  have hrate : ∀ k : ℕ,
      (Finset.range (k + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩
          (fun l ↦ ∫ ω, η ^ 2 * ‖F (θ l ω)‖ ^ 2 ∂P) ≤
        ((k + 1 : ℕ) : ℝ)⁻¹ * ∑ l ∈ Finset.range (k + 1), ∫ ω, η ^ 2 * ‖F (θ l ω)‖ ^ 2 ∂P ∧
      ((k + 1 : ℕ) : ℝ)⁻¹ * ∑ l ∈ Finset.range (k + 1), ∫ ω, η ^ 2 * ‖F (θ l ω)‖ ^ 2 ∂P ≤
        4 * ‖θ₀ - θStar‖ ^ 2 / ((k : ℝ) + 1) := fun k ↦ by
    have hgen := rampagePlus_general_hasLaw hLip hMono.isCohypomonotoneOp_zero hzer hη0 hC_pos
      hlaw θ₀ k
    refine ⟨finset_inf'_le_avg _, ?_⟩; simp_rw [integral_const_mul, ← Finset.mul_sum]
    have h1 : η ^ 2 * (((k + 1 : ℕ) : ℝ)⁻¹ * ∑ l ∈ Finset.range (k + 1), ∫ ω, ‖F (θ l ω)‖ ^ 2 ∂P) ≤
        ‖θ₀ - θStar‖ ^ 2 / (rampagePlusCohypoConst L₀ 0 η * ((k : ℝ) + 1)) :=
      (mul_le_mul_of_nonneg_left hgen.2.2.2 (sq_nonneg η)).trans_eq (by field_simp [hη0.ne'])
    have h2 : ‖θ₀ - θStar‖ ^ 2 / (rampagePlusCohypoConst L₀ 0 η * ((k : ℝ) + 1)) ≤
        4 * ‖θ₀ - θStar‖ ^ 2 / ((k : ℝ) + 1) := (div_le_div_of_nonneg_left (sq_nonneg _)
      (by positivity) (mul_le_mul_of_nonneg_right hC_ge (by positivity))).trans_eq (by field_simp)
    exact (h1.trans h2).trans_eq' (by ring)
  refine ⟨hrate, fun lStar hlStar ↦ tendstoInMeasure_of_scaled_rate
    (fun k ω ↦ ‖F (θ (lStar k) ω)‖) (fun x ↦ η ^ 2 * x ^ 2) (4 * ‖θ₀ - θStar‖ ^ 2)
    (fun _ _ ↦ norm_nonneg _) (fun _ ↦ by positivity)
    (fun _ hx _ _ hxy ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy 2) (sq_nonneg η))
    (fun _ hε ↦ mul_pos (sq_pos_of_pos hη0) (sq_pos_of_pos hε))
    (fun k ↦ (integrable_rampagePlusSeq_comp
      (continuous_const_smul_rampageMid hLip.continuous η) hlaw
      (hLip.continuous.norm.pow 2) θ₀ (lStar k)).const_mul _)
    fun k ↦ (Finset.le_inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩ _ fun l hl ↦
      (hlStar k).2 l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))).trans
        ((hrate k).1.trans (hrate k).2)⟩

/-- Explicit `α = 1 / 2` expected residual rate `4 C² ν⁻² ‖θ₀ - θ*‖² / (k + 1) +
(2 K₀ / ν) √(4 ‖θ₀ - θ*‖² / (k + 1))` for adaptive RAMPAGE+ via
`rem_alpha_rampage_half_corrected`. -/
theorem rampagePlus_alpha_half_rate {L₀ L₁ ν : ℝ} {F : E → E}
    (hMono : IsMonotoneOp F) (hAlpha : IsAlphaSymmetricLipschitz L₀ L₁ (1 / 2) F)
    (hL₁ : 0 < L₁) {θStar : E} (hzer : F θStar = 0) (hν0 : 0 < ν)
    (hν_le : ν ≤ min
      (Real.sqrt 6 * alphaC L₁ (1 / 2) / (16 * (alphaC L₁ (1 / 2) + prop1K1 L₁ (1 / 2))))
      (alphaC L₁ (1 / 2) *
        (Real.sqrt 6 / (16 * (alphaC L₁ (1 / 2) - prop1K1 L₁ (1 / 2)))) ^ (1 - (1 / 2 : ℝ))))
    {u : ℕ → Ω → ℝ} (hindep : iIndepFun u P)
    (hlaw : ∀ i, HasLaw (u i) (TauCeti.Probability.uniformMeasure 0 1) P) (θ₀ : E) (k : ℕ) :
    let K₀ := prop1K0 L₀ (1 / 2); let C := alphaC L₁ (1 / 2)
    let η := alphaStepSize L₀ L₁ (1 / 2) ν F
    let θ := fun t ω ↦ rampagePlusSeq F η (fun i ↦ u i ω) θ₀ t
    (Finset.range (k + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩
        (fun l ↦ ∫ ω, ‖F (θ l ω)‖ ∂P) ≤
      alphaScaleSqInvHalf K₀ C ν (4 * ‖θ₀ - θStar‖ ^ 2 / ((k : ℝ) + 1)) ∧
    (Finset.range (k + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩
        (fun l ↦ ∫ ω, ‖F (θ l ω)‖ ∂P) ≤
      4 * C ^ 2 * ν ^ (-2 : ℝ) * ‖θ₀ - θStar‖ ^ 2 / ((k : ℝ) + 1) +
        (2 * K₀ / ν) * Real.sqrt (4 * ‖θ₀ - θStar‖ ^ 2 / ((k : ℝ) + 1)) := by
  intro K₀ C η θ; have hα : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hC_pos : 0 < C := alphaC_pos hL₁ hα
  let g : ℕ → ℝ := fun l ↦ ∫ ω, η (θ l ω) ^ 2 * ‖F (θ l ω)‖ ^ 2 ∂P
  obtain ⟨lStar, hlStar_mem, hlStar_min⟩ :=
    Finset.exists_min_image (Finset.range (k + 1)) g ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩
  have heq : ∀ l (ω : Ω), alphaScaleSq K₀ C (1 / 2) ν ‖F (θ l ω)‖ =
      η (θ l ω) ^ 2 * ‖F (θ l ω)‖ ^ 2 := fun l ω ↦ by
    simp only [η, alphaStepSize_def, alphaScaleSq_def, K₀, C]; ring
  have hrate_full := rampagePlus_alpha_monotone hMono hAlpha hα hL₁ hzer hν0 hν_le hindep hlaw θ₀ k
  have hrate : ∫ ω, alphaScaleSq K₀ C (1 / 2) ν ‖F (θ lStar ω)‖ ∂P ≤
      4 * ‖θ₀ - θStar‖ ^ 2 / ((k : ℝ) + 1) := by
    simp_rw [heq lStar]
    exact (Finset.le_inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩ g hlStar_min).trans
      (hrate_full.1.trans hrate_full.2)
  have hcor := rem_alpha_rampage_half_corrected (mul_nonneg hAlpha.1 (by positivity)) hC_pos.le
    (Or.inr hC_pos) hν0 (fun _ _ ↦ ae_of_all P fun _ ↦ norm_nonneg _)
    (fun l _ ↦ (rampagePlus_alpha_monotone_integrable hAlpha hα hL₁ hν0 hlaw θ₀ l).2)
    (fun l _ ↦ ((rampagePlus_alpha_monotone_integrable hAlpha hα hL₁ hν0 hlaw θ₀ l).1).congr
      (ae_of_all P fun ω ↦ (heq l ω).symm))
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hlStar_mem)) hrate
  have hinf_le := Finset.inf'_le (fun l ↦ ∫ ω, ‖F (θ l ω)‖ ∂P) hlStar_mem
  exact ⟨hinf_le.trans hcor.1, hinf_le.trans hcor.2⟩

end

end AlphaSymmetricMonotone

end Papers.arxiv_2603_22155
