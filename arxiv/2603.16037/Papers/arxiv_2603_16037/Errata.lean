module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stathis Chadjiconstantinidis, Apostolos
   Bozikas, "On the cumulative residual interval entropy of doubly truncated random variables",
   arXiv:2603.16037, https://arxiv.org/abs/2603.16037. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_16037.HazardComparisons

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Probability.Cdf
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Counterexamples for Sections 2–4 Bounds (Part 1)

Compiling counterexamples under standard Lean axioms for published claims in
Chadjiconstantinidis and Bozikas (`arXiv:2603.16037`) across Sections 2–4:

1. **Vacuous global monotonicity to `τ₂` and global `IsICRIE`**:
   `not_monotoneOn_dtMrl_of_continuous`, `not_antitoneOn_genFailureRate_of_continuous`, and
   `not_isICRIE_of_nullSingletonClass` show that no atomless (or continuous-density) law admits
   globally increasing $m_{X,1}(\cdot, \tau_2)$ up to $\tau_2$, globally decreasing
   $h_{X,1}(\cdot, \tau_2)$ up to $\tau_2$, or global `IsICRIE`.
2. **Lemma 3(ii) (`ArXiv.tex` eq (13))**: reversed inequality sign for decreasing $\varphi$
   (`expMeasure 2` vs `expMeasure 1`, $\varphi(x) = -x$).
3. **Lemma 4 (`ArXiv.tex` L414)**: missing `(decreasing)` qualification on the RHS of `(≥)`.
4. **Definition 4 (`ArXiv.tex` eq (24)) & Theorem 4 (`ArXiv.tex` L659)**: literal self-referential
   survival and denominator misprints.
5. **Remark 6(i) (`ArXiv.tex` L872)**: global median comparison $L_C \ge (\le) L_R$ fails on
   the `IsDFR` law `lomaxMeasure 1 2` ($x_m = \sqrt{2} - 1 > 0$, yet $L_C = 1/3 < 2/3 = L_R$).
6. **Remark 7(ii) (`ArXiv.tex` L964)**: `CRIKL = 0` does not imply global $\overline{F}_X =
   \overline{F}_Y$ (`uniformMeasure 0 1` vs `uniformMeasure 0 2` on `(0, 1)`).
7. **Remark 8 (`ArXiv.tex` L1002)**: wrong $2 m_X^2(t)$ denominator (`expMeasure (1/2)` at $t = 0$).
8. **Proposition 7 (`ArXiv.tex` L1010–1011)**: reversed signs (`uniformMeasure 0 1`, $\varphi(x)=2x$
   and $\varphi(x)=x/2$).
9. **Theorem 7 (`ArXiv.tex` L1019)**: unconditional $\mathbb{E}(X)$ instead of conditional
   $\mu_X(\tau_1, \tau_2)$ (`expMeasure 1` on `(10, 11)`).

Section 4 comparison errata (Theorem 8, Proposition 8, Proposition 9) appear in
`ErrataComparisons.lean`, and Section 5 errata (Theorem 10, Theorem 11, Corollary 10) appear in
`ErrataMonotonicity.lean`.
-/

public section

namespace Papers.arxiv_2603_16037

open Filter Function MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### Local exponential and uniform helpers -/

section Helpers

private lemma expMeasure_eq_withDensity_ofReal' {r : ℝ} :
    expMeasure r = volume.withDensity fun x ↦ ENNReal.ofReal (exponentialPDFReal r x) := by
  rw [TauCeti.Probability.expMeasure_eq_withDensity]; rfl

private lemma exponentialPDFReal_eq_of_nonneg' {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x) :
    exponentialPDFReal r x = r * Real.exp (-r * x) := by
  have h := exponentialPDF_of_nonneg (r := r) hx
  rw [exponentialPDF, ENNReal.ofReal_eq_ofReal_iff (exponentialPDFReal_nonneg hr x)
    (mul_nonneg hr.le (Real.exp_pos _).le)] at h
  simpa only [neg_mul] using h

private lemma mem_intervalDomain_expMeasure' {r τ₁ τ₂ : ℝ} (hr : 0 < r) (hτ₁ : 0 ≤ τ₁)
    (hτ : τ₁ < τ₂) : (τ₁, τ₂) ∈ intervalDomain (expMeasure r) := by
  rw [mem_intervalDomain_iff, cdf_expMeasure_eq hr, cdf_expMeasure_eq hr, ite_eq_left hτ₁,
    ite_eq_left (hτ₁.trans hτ.le)]
  linarith [Real.exp_lt_exp.mpr (by nlinarith : -(r * τ₂) < -(r * τ₁))]

private lemma mem_intervalDomain_uniformMeasure' {a b τ₁ τ₂ : ℝ} (ha : a ≤ τ₁) (hτ : τ₁ < τ₂)
    (hb : τ₂ ≤ b) : (τ₁, τ₂) ∈ intervalDomain (uniformMeasure a b) := by
  have hab : a < b := ha.trans_lt (hτ.trans_le hb)
  rw [mem_intervalDomain_iff, TauCeti.Probability.cdf_uniformMeasure hab τ₁,
    TauCeti.Probability.cdf_uniformMeasure hab τ₂]
  by_cases h1 : τ₁ ≤ a
  · have h1eq : τ₁ = a := le_antisymm h1 ha
    subst h1eq
    simp only [le_rfl, ↓reduceIte, not_le.mpr hτ]
    split_ifs with hbτ₂
    · exact zero_lt_one
    · exact div_pos (sub_pos.mpr hτ) (sub_pos.mpr hab)
  · have h2 : ¬τ₂ ≤ a := not_le.mpr (ha.trans_lt hτ)
    simp only [h1, h2, ↓reduceIte]
    split_ifs with hb1 hb2 hb2
    · exfalso; linarith
    · exfalso; linarith
    · exact div_lt_one (sub_pos.mpr hab) |>.mpr (by linarith)
    · exact div_lt_div_of_pos_right (by linarith) (sub_pos.mpr hab)

end Helpers

/-! ### 1. Vacuity of global monotonicity to `τ₂` and global `IsICRIE` -/

section GlobalEndpointVacuity

/-- For any probability measure `μ` and `(τ₁, τ₂) ∈ intervalDomain μ`, `dtMrl μ · τ₂` cannot be
monotone on `[τ₁, τ₂)` because `0 < dtMrl μ τ₁ τ₂` while `dtMrl μ x τ₂ → 0` as `x ↑ τ₂`. -/
theorem not_monotoneOn_dtMrl_of_continuous {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {τ₁ τ₂ : ℝ} (hdom : (τ₁, τ₂) ∈ intervalDomain μ) :
    ¬ MonotoneOn (fun x ↦ dtMrl μ x τ₂) (Set.Ico τ₁ τ₂) := by
  intro hmono
  have hlt : τ₁ < τ₂ := lt_of_mem_intervalDomain hdom
  have hpos : 0 < dtMrl μ τ₁ τ₂ := dtMrl_pos hdom
  have hev : ∀ᶠ x in 𝓝[<] τ₂, dtMrl μ x τ₂ < dtMrl μ τ₁ τ₂ :=
    (tendsto_dtMrl_nhdsLT_eq_zero μ τ₂).eventually (Iio_mem_nhds hpos)
  obtain ⟨x, hx_lt, hx_mem⟩ := (hev.and (Ioo_mem_nhdsLT hlt)).exists
  have hle : dtMrl μ τ₁ τ₂ ≤ dtMrl μ x τ₂ :=
    hmono ⟨le_rfl, hlt⟩ ⟨hx_mem.1.le, hx_mem.2⟩ hx_mem.1.le
  linarith

/-- For any continuous-CDF probability measure `μ` with density `f` and `[τ₁, τ₂) × {τ₂} ⊆
intervalDomain μ`, `genFailureRate μ f · τ₂` cannot be antitone on `[τ₁, τ₂)`. -/
theorem not_antitoneOn_genFailureRate_of_continuous {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hfnn : 0 ≤ᵐ[volume] f) {τ₁ τ₂ : ℝ} (hτ : τ₁ < τ₂)
    (hdom : ∀ x ∈ Set.Ico τ₁ τ₂, (x, τ₂) ∈ intervalDomain μ) :
    ¬ AntitoneOn (fun x ↦ genFailureRate μ f x τ₂) (Set.Ico τ₁ τ₂) := by
  intro hanti
  set M : ℝ := max (genFailureRate μ f τ₁ τ₂) 0
  have hlb : ∀ x ∈ Set.Ioo τ₁ τ₂,
      Real.exp (-(M * (τ₂ - τ₁))) ≤
        (survivalFun μ x - survivalFun μ τ₂) / (survivalFun μ τ₁ - survivalFun μ τ₂) := by
    intro x hx
    have ⟨hint, hratio⟩ := genFailureRate_inversion_ratio hμ hfm hfnn hx.1.le
      (hdom x ⟨hx.1.le, hx.2⟩)
    rw [hratio]
    refine Real.exp_le_exp.mpr (neg_le_neg ?_)
    have hint_le : ∫ t in τ₁..x, genFailureRate μ f t τ₂ ≤ ∫ _ in τ₁..x, M := by
      refine intervalIntegral.integral_mono_on hx.1.le hint intervalIntegrable_const fun t ht ↦ ?_
      exact (hanti ⟨le_rfl, hτ⟩ ⟨ht.1, ht.2.trans_lt hx.2⟩ ht.1).trans (le_max_left _ _)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hint_le
    exact hint_le.trans ((mul_le_mul_of_nonneg_right (by linarith [hx.2])
      (le_max_right _ _)).trans_eq (mul_comm _ _))
  have hlim : Tendsto
      (fun x ↦ (survivalFun μ x - survivalFun μ τ₂) / (survivalFun μ τ₁ - survivalFun μ τ₂))
      (𝓝[<] τ₂) (𝓝 0) := by
    have hc : Tendsto (survivalFun μ) (𝓝[<] τ₂) (𝓝 (survivalFun μ τ₂)) :=
      (continuous_survivalFun_of_noAtoms μ).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [sub_self, zero_div] using
      (hc.sub (tendsto_const_nhds (x := survivalFun μ τ₂))).div_const
        (survivalFun μ τ₁ - survivalFun μ τ₂)
  have hle0 : Real.exp (-(M * (τ₂ - τ₁))) ≤ 0 :=
    ge_of_tendsto hlim (eventually_of_mem (Ioo_mem_nhdsLT hτ) hlb)
  linarith [Real.exp_pos (-(M * (τ₂ - τ₁)))]

/-- No atomless probability measure on `ℝ` satisfies global `IsICRIE` (because `crie μ τ₁ τ₂ > 0`
on `intervalDomain μ` while `crie μ x τ₂ → 0` as `x ↑ τ₂`). -/
theorem not_isICRIE_of_nullSingletonClass (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] : ¬ IsICRIE μ := by
  intro hicrie
  have hbot : ∃ a : ℝ, ∀ x ≤ a, cdf μ x < (1 / 2 : ℝ) := by
    simpa only [eventually_atBot] using
      (ProbabilityTheory.tendsto_cdf_atBot (μ := μ)).eventually
        (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have htop : ∃ b : ℝ, ∀ x ≥ b, (1 / 2 : ℝ) < cdf μ x := by
    simpa only [eventually_atTop] using
      (ProbabilityTheory.tendsto_cdf_atTop (μ := μ)).eventually
        (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  obtain ⟨a, ha⟩ := hbot
  obtain ⟨b, hb⟩ := htop
  set τ₁ := min a b
  set τ₂ := max a b + 1
  have hc₁ : cdf μ τ₁ < 1 / 2 := ha τ₁ (min_le_left a b)
  have hc₂ : 1 / 2 < cdf μ τ₂ := hb τ₂ (by linarith [le_max_right a b])
  set A : Set ℝ := {y | τ₁ ≤ y ∧ survivalFun μ y = survivalFun μ τ₂}
  have hA_ne : A.Nonempty := ⟨τ₂, by linarith [min_le_left a b, le_max_left a b], rfl⟩
  have hA_bd : BddBelow A := ⟨τ₁, fun _ hy ↦ hy.1⟩
  have hA_cl : IsClosed A :=
    isClosed_Ici.inter (isClosed_singleton.preimage (continuous_survivalFun_of_noAtoms μ))
  set b₀ := sInf A
  have hb₀_mem : b₀ ∈ A := hA_cl.csInf_mem hA_ne hA_bd
  have hS_lt : survivalFun μ b₀ < survivalFun μ τ₁ := by
    rw [hb₀_mem.2, survivalFun_def, survivalFun_def]; linarith
  have hdom₁ : (τ₁, b₀) ∈ intervalDomain μ := by
    rw [mem_intervalDomain_iff]; rw [survivalFun_def, survivalFun_def] at hS_lt; linarith
  have htb₀ : τ₁ < b₀ := lt_of_mem_intervalDomain hdom₁
  have hpos : 0 < crie μ τ₁ b₀ := crie_pos hdom₁
  have hev := (tendsto_crie_nhdsLT_eq_zero μ b₀).eventually (Iio_mem_nhds hpos)
  obtain ⟨x, hx_lt, hx_mem⟩ := (hev.and (Ioo_mem_nhdsLT htb₀)).exists
  have hx_not : x ∉ A := fun hxA ↦ hx_mem.2.not_ge (csInf_le hA_bd hxA)
  have hx_ne : survivalFun μ x ≠ survivalFun μ τ₂ := fun heq ↦ hx_not ⟨hx_mem.1.le, heq⟩
  have hx_gt : survivalFun μ b₀ < survivalFun μ x :=
    lt_of_le_of_ne (antitone_survivalFun μ hx_mem.2.le) fun h ↦ hx_ne (h.symm.trans hb₀_mem.2)
  have hdomₓ : (x, b₀) ∈ intervalDomain μ := by
    rw [mem_intervalDomain_iff]; rw [survivalFun_def, survivalFun_def] at hx_gt; linarith
  have hle : crie μ τ₁ b₀ ≤ crie μ x b₀ := (isICRIE_iff.mp hicrie) b₀ hdom₁ hdomₓ hx_mem.1.le
  linarith

/-- Concrete non-`IsICRIE` witness: `uniformMeasure 0 1`. -/
theorem not_isICRIE_uniformMeasure : ¬ IsICRIE (uniformMeasure 0 1) := by
  have _ := isProbabilityMeasure_uniformMeasure zero_lt_one
  have _ : NullSingletonClass (uniformMeasure 0 1) := ⟨fun x ↦ by
    rw [TauCeti.Probability.uniformMeasure_eq_withDensity,
      withDensity_apply _ (measurableSet_singleton x)]
    simp⟩
  exact not_isICRIE_of_nullSingletonClass (uniformMeasure 0 1)

/-- Concrete non-`IsICRIE` witness: `expMeasure 1`. -/
theorem not_isICRIE_expMeasure : ¬ IsICRIE (expMeasure 1) := by
  have _ := isProbabilityMeasure_expMeasure zero_lt_one
  exact not_isICRIE_of_nullSingletonClass (expMeasure 1)

/-- Concrete non-`IsICRIE` witness: `lomaxMeasure 1 1`. -/
theorem not_isICRIE_lomaxMeasure : ¬ IsICRIE (lomaxMeasure 1 1) := by
  have _ := isProbabilityMeasure_lomaxMeasure zero_lt_one zero_lt_one
  have _ := nullSingletonClass_of_eq_withDensity (lomaxMeasure_eq_withDensity_ofReal (lam := 1)
    (α := 1))
  exact not_isICRIE_of_nullSingletonClass (lomaxMeasure 1 1)

end GlobalEndpointVacuity

/-! ### 2. Lemma 3(ii), Lemma 4, Definition 4, Theorem 4, Remark 7(ii) -/

section Sections2And3Errata

private lemma exponentialPDFReal_eq_zero_of_neg' {r x : ℝ} (hr : 0 < r) (hx : x < 0) :
    exponentialPDFReal r x = 0 := by
  have h := exponentialPDF_of_neg (r := r) hx
  rw [exponentialPDF, ENNReal.ofReal_eq_zero] at h
  exact le_antisymm h (exponentialPDFReal_nonneg hr x)

private lemma isLikelihoodRatioDominated_exp2_exp1 :
    IsLikelihoodRatioDominated (exponentialPDFReal 2) (exponentialPDFReal 1) := by
  rw [isLikelihoodRatioDominated_iff]
  refine ⟨exponentialPDFReal_nonneg two_pos, exponentialPDFReal_nonneg zero_lt_one,
    fun x y hxy ↦ ?_⟩
  rcases lt_or_ge x 0 with hx0 | hx0
  · rw [exponentialPDFReal_eq_zero_of_neg' two_pos hx0,
      exponentialPDFReal_eq_zero_of_neg' zero_lt_one hx0]
    simp
  · rw [exponentialPDFReal_eq_of_nonneg' two_pos hx0,
      exponentialPDFReal_eq_of_nonneg' two_pos (hx0.trans hxy),
      exponentialPDFReal_eq_of_nonneg' zero_lt_one hx0,
      exponentialPDFReal_eq_of_nonneg' zero_lt_one (hx0.trans hxy)]
    have hmul : 2 * Real.exp (-2 * y) * (1 * Real.exp (-1 * x)) ≤
        2 * Real.exp (-2 * x) * (1 * Real.exp (-1 * y)) ↔
        Real.exp (-2 * y + -1 * x) ≤ Real.exp (-2 * x + -1 * y) := by
      rw [Real.exp_add, Real.exp_add]; constructor <;> intro h <;> nlinarith
    rw [hmul, Real.exp_le_exp]; linarith

private lemma dtMrl_expMeasure_zero_one {r : ℝ} (hr : 0 < r) :
    dtMrl (expMeasure r) 0 1 = 1 / r - Real.exp (-r) / (1 - Real.exp (-r)) := by
  have _ := isProbabilityMeasure_expMeasure hr
  have hdom := mem_intervalDomain_expMeasure' hr le_rfl zero_lt_one
  have hS0 : survivalFun (expMeasure r) 0 = 1 := by
    rw [survivalFun_expMeasure_of_nonneg hr le_rfl, mul_zero, Real.exp_zero]
  have hS1 : survivalFun (expMeasure r) 1 = Real.exp (-r) := by
    rw [survivalFun_expMeasure_of_nonneg hr zero_le_one, mul_one]
  have h1r : 1 - Real.exp (-r) ≠ 0 :=
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hr))).ne'
  have hcongr : ∫ x in (0 : ℝ)..1, (survivalFun (expMeasure r) x - Real.exp (-r)) =
      ∫ x in (0 : ℝ)..1, (Real.exp (-r * x) - Real.exp (-r)) :=
    intervalIntegral.integral_congr fun x hx ↦ by
      rw [uIcc_of_le zero_le_one] at hx
      rw [survivalFun_expMeasure_of_nonneg hr hx.1, neg_mul]
  rw [dtMrl_eq_integral_ratio hdom, hS0, hS1, integral_div, ← intervalIntegral.integral_of_le
    zero_le_one, hcongr]
  have hi_e : IntervalIntegrable (fun x : ℝ ↦ Real.exp (-r * x)) volume 0 1 :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  have hint_exp : ∫ x in (0 : ℝ)..1, Real.exp (-r * x) = (1 - Real.exp (-r)) / r := by
    have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun z ↦ -Real.exp (-r * z) / r) (Real.exp (-r * x)) x := fun x _ ↦ by
      refine ((((hasDerivAt_id' x).const_mul (-r)).exp).neg.div_const r).congr_deriv ?_
      simp [hr.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi_e]
    simp; ring
  rw [intervalIntegral.integral_sub hi_e intervalIntegrable_const, hint_exp,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul]
  field_simp [hr.ne', h1r]

/-- Lemma 3(ii) (`ArXiv.tex` eq (13)) counterexample: for `X = expMeasure 2` and `Y = expMeasure 1`,
`h_{Y,1} ≤ h_{X,1}` everywhere on `D_X ∩ D_Y` and `φ := fun x ↦ -x` is `Antitone`, yet
`∫ y, φ y ∂(truncIntervalMeasure Y 0 1) < ∫ x, φ x ∂(truncIntervalMeasure X 0 1)` (strictly
violating the paper's `≥`). -/
theorem erratum_lemma3_decreasing_false :
    (∀ τ₁ τ₂, (τ₁, τ₂) ∈ intervalDomain (expMeasure 2) ∩ intervalDomain (expMeasure 1) →
      genFailureRate (expMeasure 1) (exponentialPDFReal 1) τ₁ τ₂ ≤
        genFailureRate (expMeasure 2) (exponentialPDFReal 2) τ₁ τ₂) ∧
    Antitone (fun x : ℝ ↦ -x) ∧
    ∫ y, (-y) ∂(truncIntervalMeasure (expMeasure 1) 0 1) <
      ∫ x, (-x) ∂(truncIntervalMeasure (expMeasure 2) 0 1) := by
  have _ := isProbabilityMeasure_expMeasure (r := 2) two_pos
  have _ := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  refine ⟨fun τ₁ τ₂ h ↦ ?_, fun _ _ hle ↦ neg_le_neg hle, ?_⟩
  · exact genFailureRate_le_of_isLikelihoodRatioDominated expMeasure_eq_withDensity_ofReal'
      (measurable_exponentialPDFReal 1).aemeasurable (ae_of_all _ (exponentialPDFReal_nonneg
        zero_lt_one))
      expMeasure_eq_withDensity_ofReal' (measurable_exponentialPDFReal 2).aemeasurable
      (ae_of_all _ (exponentialPDFReal_nonneg two_pos))
      isLikelihoodRatioDominated_exp2_exp1 h.2 h.1
  · have hm1 : dtMrl (expMeasure 1) 0 1 =
        ∫ x, x ∂(truncIntervalMeasure (expMeasure 1) 0 1) := by
      have := dtMean_eq_add_dtMrl (mem_intervalDomain_expMeasure' zero_lt_one le_rfl zero_lt_one)
      rw [dtMean_def, zero_add] at this; exact this.symm
    have hm2 : dtMrl (expMeasure 2) 0 1 =
        ∫ x, x ∂(truncIntervalMeasure (expMeasure 2) 0 1) := by
      have := dtMean_eq_add_dtMrl (mem_intervalDomain_expMeasure' two_pos le_rfl zero_lt_one)
      rw [dtMean_def, zero_add] at this; exact this.symm
    rw [integral_neg, integral_neg, neg_lt_neg_iff, ← hm1, ← hm2,
      dtMrl_expMeasure_zero_one two_pos, dtMrl_expMeasure_zero_one zero_lt_one]
    set e₁ : ℝ := Real.exp (-1)
    have he2 : Real.exp (-2) = e₁ ^ 2 := by
      rw [show (-2 : ℝ) = (-1) + (-1) by norm_num, Real.exp_add, sq]
    have he₁_pos : 0 < e₁ := Real.exp_pos (-1)
    have he₁_lt : e₁ < 2 / 5 := by
      rw [show e₁ = (Real.exp 1)⁻¹ by simp only [e₁, Real.exp_neg]]
      exact inv_lt_of_inv_lt₀ (by norm_num) (by linarith [Real.exp_one_gt_d9])
    have he₁_lt1 : e₁ < 1 := he₁_lt.trans (by norm_num)
    have hden1 : 0 < 1 - e₁ := sub_pos.mpr he₁_lt1
    have hden2 : 0 < 1 - e₁ ^ 2 := sub_pos.mpr (by nlinarith)
    rw [he2]
    have hdiff : (1 / 1 - e₁ / (1 - e₁)) - (1 / 2 - e₁ ^ 2 / (1 - e₁ ^ 2)) =
        (1 - 2 * e₁ - e₁ ^ 2) / (2 * (1 - e₁ ^ 2)) := by
      have hne1 : 1 - e₁ ≠ 0 := hden1.ne'
      have hne2 : 1 - e₁ ^ 2 ≠ 0 := hden2.ne'
      field_simp [hne1, hne2]; ring
    linarith [div_pos (by nlinarith : 0 < 1 - 2 * e₁ - e₁ ^ 2) (mul_pos two_pos hden2)]

/-- Lemma 4 (`ArXiv.tex` L414) counterexample: for `X = expMeasure 1` and `Y = expMeasure 2`,
`h_{X,1} ≤ h_{Y,1}` on `D_X ∩ D_Y`, yet `gfrRatio X Y · 0 1` is not increasing on `[0, 1)`
(strictly decreasing; Lemma 4 omitted `(decreasing)` on the RHS of `(≥)`). -/
theorem erratum_lemma4_not_increasing :
    (∀ τ₁ τ₂, (τ₁, τ₂) ∈ intervalDomain (expMeasure 1) ∩ intervalDomain (expMeasure 2) →
      genFailureRate (expMeasure 1) (exponentialPDFReal 1) τ₁ τ₂ ≤
        genFailureRate (expMeasure 2) (exponentialPDFReal 2) τ₁ τ₂) ∧
    ¬ MonotoneOn (fun x ↦ gfrRatio (expMeasure 1) (expMeasure 2) x 0 1) (Set.Ico 0 1) := by
  have _ := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  have _ := isProbabilityMeasure_expMeasure (r := 2) two_pos
  refine ⟨fun τ₁ τ₂ h ↦ ?_, fun hmono ↦ ?_⟩
  · exact genFailureRate_le_of_isLikelihoodRatioDominated expMeasure_eq_withDensity_ofReal'
      (measurable_exponentialPDFReal 1).aemeasurable (ae_of_all _ (exponentialPDFReal_nonneg
        zero_lt_one))
      expMeasure_eq_withDensity_ofReal' (measurable_exponentialPDFReal 2).aemeasurable
      (ae_of_all _ (exponentialPDFReal_nonneg two_pos))
      isLikelihoodRatioDominated_exp2_exp1 h.1 h.2
  · have hle : gfrRatio (expMeasure 1) (expMeasure 2) 0 0 1 ≤
        gfrRatio (expMeasure 1) (expMeasure 2) (1 / 2) 0 1 :=
      hmono ⟨le_rfl, zero_lt_one⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
    have hd1 := mem_intervalDomain_expMeasure' zero_lt_one le_rfl zero_lt_one
    have hd2 := mem_intervalDomain_expMeasure' two_pos le_rfl zero_lt_one
    have hS10 : survivalFun (expMeasure 1) 0 = 1 := by
      rw [survivalFun_expMeasure_of_nonneg zero_lt_one le_rfl, mul_zero, Real.exp_zero]
    have hS20 : survivalFun (expMeasure 2) 0 = 1 := by
      rw [survivalFun_expMeasure_of_nonneg two_pos le_rfl, mul_zero, Real.exp_zero]
    set a : ℝ := Real.exp (-(1 / 2))
    have hS1h : survivalFun (expMeasure 1) (1 / 2) = a := by
      rw [survivalFun_expMeasure_of_nonneg zero_lt_one (by norm_num)]
      dsimp only [a]; congr 1; ring
    have hS2h : survivalFun (expMeasure 2) (1 / 2) = a ^ 2 := by
      rw [survivalFun_expMeasure_of_nonneg two_pos (by norm_num),
        show -(2 : ℝ) * (1 / 2) = -(1 / 2) + -(1 / 2) by norm_num, Real.exp_add, sq]
    have hS11 : survivalFun (expMeasure 1) 1 = a ^ 2 := by
      rw [survivalFun_expMeasure_of_nonneg zero_lt_one zero_le_one,
        show -(1 : ℝ) * 1 = -(1 / 2) + -(1 / 2) by norm_num, Real.exp_add, sq]
    have hS21 : survivalFun (expMeasure 2) 1 = a ^ 4 := by
      rw [survivalFun_expMeasure_of_nonneg two_pos zero_le_one,
        show -(2 : ℝ) * 1 = (-1 : ℝ) + (-1 : ℝ) by norm_num, Real.exp_add,
        show (-1 : ℝ) = -(1 / 2) + -(1 / 2) by norm_num, Real.exp_add]
      ring
    rw [gfrRatio_eq_div hd1 hd2 ⟨le_rfl, zero_le_one⟩,
      gfrRatio_eq_div hd1 hd2 ⟨by norm_num, by norm_num⟩,
      hS10, hS20, hS1h, hS2h, hS11, hS21] at hle
    have ha_pos : 0 < a := Real.exp_pos _
    have ha_lt1 : a < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have hd_a2 : 0 < 1 - a ^ 2 := sub_pos.mpr (by nlinarith)
    have hd_a4 : 0 < 1 - a ^ 4 := sub_pos.mpr (by nlinarith [sq_nonneg a])
    have hr1 : ((1 - a ^ 4) / (1 - a ^ 4)) / ((1 - a ^ 2) / (1 - a ^ 2)) = 1 := by
      rw [div_self hd_a4.ne', div_self hd_a2.ne', div_one]
    have hr2 : ((a ^ 2 - a ^ 4) / (1 - a ^ 4)) / ((a - a ^ 2) / (1 - a ^ 2)) =
        (a * (1 + a)) / (1 + a ^ 2) := by
      have ha_ne : a ≠ 0 := ha_pos.ne'
      have h1a : 1 + a ≠ 0 := by linarith
      have h1a2 : 1 + a ^ 2 ≠ 0 := by positivity
      have h1ma : 1 - a ≠ 0 := (sub_pos.mpr ha_lt1).ne'
      have h1ma2 : 1 - a ^ 2 ≠ 0 := hd_a2.ne'
      have h1ma4 : 1 - a ^ 4 ≠ 0 := hd_a4.ne'
      field_simp [h1ma2, h1ma4, h1ma, h1a, h1a2, ha_ne]; ring
    rw [hr1, hr2, le_div_iff₀ (by positivity)] at hle
    nlinarith [sq_nonneg (1 - a)]

/-- Definition 4 (`ArXiv.tex` eq (24)) self-referential typo check: for `uniformMeasure 0 1` on
`(0, 1)` at `x = 1/2`, the true `relevationSurvival` is positive, whereas the literal RHS of
eq (24) printing `relevationSurvival` in place of `survivalFun (truncIntervalMeasure ...)` is
strictly larger than `relevationSurvival`. -/
theorem erratum_def4_literal_eq24_ne :
    let μ := uniformMeasure 0 1
    let f := TauCeti.Probability.uniformPDFReal 0 1
    let S_rel := relevationSurvival μ f 0 1 (1 / 2)
    let intFactor :=
      ∫ u in (0 : ℝ)..(1 / 2),
        (f u / (survivalFun μ 0 - survivalFun μ 1)) /
          survivalFun (truncIntervalMeasure μ 0 1) u
    S_rel ≠ S_rel + S_rel * intFactor := by
  dsimp only
  have _ := isProbabilityMeasure_uniformMeasure zero_lt_one
  have hdom := mem_intervalDomain_uniformMeasure' (a := 0) (b := 1) le_rfl zero_lt_one le_rfl
  set μ := uniformMeasure 0 1
  set f := TauCeti.Probability.uniformPDFReal 0 1
  have hS01 : survivalFun μ 0 - survivalFun μ 1 = 1 := by
    rw [survivalFun_def, survivalFun_def,
      TauCeti.Probability.cdf_uniformMeasure zero_lt_one 0,
      TauCeti.Probability.cdf_uniformMeasure zero_lt_one 1]
    simp
  have hSurv : ∀ u ∈ Set.Ioo (0 : ℝ) (1 / 2),
      (f u / (survivalFun μ 0 - survivalFun μ 1)) / survivalFun (truncIntervalMeasure μ 0 1) u =
        (1 - u)⁻¹ := by
    intro u hu
    dsimp only [f]
    rw [hS01, div_one,
      TauCeti.Probability.uniformPDFReal_of_mem (a := 0) (b := 1)
        ⟨hu.1, hu.2.le.trans (by norm_num)⟩,
      sub_zero, inv_one, survivalFun_truncIntervalMeasure_of_mem_Icc hdom
        ⟨hu.1.le, hu.2.le.trans (by norm_num)⟩, hS01, div_one, survivalFun_def,
      survivalFun_def, show μ = uniformMeasure 0 1 from rfl,
      TauCeti.Probability.cdf_uniformMeasure zero_lt_one u,
      TauCeti.Probability.cdf_uniformMeasure zero_lt_one 1]
    simp [not_le.mpr hu.1, not_le.mpr (by linarith [hu.2] : u < 1), not_le.mpr zero_lt_one]
  have hi_inv : IntervalIntegrable (fun u : ℝ ↦ (1 - u)⁻¹) volume 0 (1 / 2) :=
    ((continuousOn_const.sub continuousOn_id).inv₀ fun u hu ↦ by
      rw [uIcc_of_le (by norm_num)] at hu
      intro h
      dsimp only [Pi.sub_apply, id_eq] at h
      linarith [hu.2]).intervalIntegrable
  have hint_pos : 0 < ∫ u in (0 : ℝ)..(1 / 2),
      (f u / (survivalFun μ 0 - survivalFun μ 1)) /
        survivalFun (truncIntervalMeasure μ 0 1) u := by
    have hcongr : ∫ u in (0 : ℝ)..(1 / 2),
        (f u / (survivalFun μ 0 - survivalFun μ 1)) /
          survivalFun (truncIntervalMeasure μ 0 1) u =
        ∫ u in (0 : ℝ)..(1 / 2), (1 - u)⁻¹ := by
      rw [intervalIntegral.integral_of_le (by norm_num),
        ← setIntegral_congr_set Ioo_ae_eq_Ioc, setIntegral_congr_fun measurableSet_Ioo hSurv,
        setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
    rw [hcongr]
    have hle : ∫ _ in (0 : ℝ)..(1 / 2), (1 : ℝ) ≤ ∫ u in (0 : ℝ)..(1 / 2), (1 - u)⁻¹ :=
      intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const hi_inv fun u hu ↦ by
        rw [one_le_inv₀ (by linarith [hu.2])]; linarith [hu.1]
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one] at hle
    linarith
  have hSrel_pos : 0 < relevationSurvival μ f 0 1 (1 / 2) := by
    rw [relevationSurvival_def]
    have hSt : 0 < survivalFun (truncIntervalMeasure μ 0 1) (1 / 2) := by
      rw [survivalFun_truncIntervalMeasure_of_mem_Icc hdom ⟨by norm_num, by norm_num⟩, hS01,
        div_one, survivalFun_def, survivalFun_def,
        TauCeti.Probability.cdf_uniformMeasure zero_lt_one (1 / 2),
        TauCeti.Probability.cdf_uniformMeasure zero_lt_one 1]
      norm_num
    nlinarith [mul_pos hSt hint_pos]
  linarith [mul_pos hSrel_pos hint_pos]

/-- Theorem 4 (`ArXiv.tex` L659) literal denominator misprint check: for `uniformMeasure 0 1` and
`φ(x) = 2x` on `(0, 2)`, the true value `crie (μ.map φ) 0 2 = 1/2` differs strictly from the
literal eq on `ArXiv.tex` L659 printing `F̄_X(x) - F̄_X(φ⁻¹(τ₂))` in the denominator. -/
theorem erratum_thm4_literal_denom_ne :
    let μ := uniformMeasure 0 1
    let φ : ℝ → ℝ := fun x ↦ 2 * x
    let litIntegrand : ℝ → ℝ := fun x ↦
      2 * ((survivalFun μ x - survivalFun μ 1) / (survivalFun μ x - survivalFun μ 1)) *
        (-Real.log ((survivalFun μ x - survivalFun μ 1) / (survivalFun μ 0 - survivalFun μ 1)))
    crie (μ.map φ) 0 2 ≠ ∫ x in Set.Ioc (0 : ℝ) 1, litIntegrand x := by
  dsimp only
  have _ := isProbabilityMeasure_uniformMeasure zero_lt_one
  have htrue : crie ((uniformMeasure 0 1).map (fun x : ℝ ↦ 2 * x)) 0 2 = 1 / 2 := by
    rw [show (fun x : ℝ ↦ 2 * x) = fun x ↦ 2 * x + 0 from by ext x; ring,
      crie_map_affine two_pos (b := 0) (μ := uniformMeasure 0 1)]
    simp only [sub_zero, zero_div]
    rw [show (2 : ℝ) / 2 = 1 by norm_num, crie_uniformMeasure le_rfl zero_lt_one le_rfl]
    norm_num
  have hcongr : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      (2 : ℝ) * ((survivalFun (uniformMeasure 0 1) x - survivalFun (uniformMeasure 0 1) 1) /
          (survivalFun (uniformMeasure 0 1) x - survivalFun (uniformMeasure 0 1) 1)) *
        (-Real.log ((survivalFun (uniformMeasure 0 1) x - survivalFun (uniformMeasure 0 1) 1) /
          (survivalFun (uniformMeasure 0 1) 0 - survivalFun (uniformMeasure 0 1) 1))) =
      2 * (-Real.log (1 - x)) := by
    intro x hx
    have hSx : survivalFun (uniformMeasure 0 1) x = 1 - x := by
      simp [survivalFun_def, TauCeti.Probability.cdf_uniformMeasure zero_lt_one x,
        not_le.mpr hx.1, not_le.mpr hx.2]
    have hS0 : survivalFun (uniformMeasure 0 1) 0 = 1 := by
      rw [survivalFun_def, TauCeti.Probability.cdf_uniformMeasure zero_lt_one 0,
        ite_eq_left le_rfl, sub_zero]
    have hS1 : survivalFun (uniformMeasure 0 1) 1 = 0 := by
      rw [survivalFun_def, TauCeti.Probability.cdf_uniformMeasure zero_lt_one 1,
        ite_eq_right (not_le.mpr zero_lt_one), ite_eq_left le_rfl, sub_self]
    rw [hSx, hS0, hS1, sub_zero, sub_zero, div_one, div_self (sub_pos.mpr hx.2).ne', mul_one]
  have hi_log : IntervalIntegrable (fun x : ℝ ↦ -Real.log (1 - x)) volume 0 1 := by
    have hi1 : IntervalIntegrable Real.log volume 0 1 :=
      intervalIntegral.intervalIntegrable_log' (a := 0) (b := 1)
    have hsub : IntervalIntegrable (fun x ↦ Real.log (1 - x)) volume 0 1 := by
      simpa only [sub_zero, sub_self] using (hi1.comp_sub_left 1).symm
    exact hsub.neg
  have hge1 : 1 ≤ ∫ x in Set.Ioc (0 : ℝ) 1,
      2 * ((survivalFun (uniformMeasure 0 1) x - survivalFun (uniformMeasure 0 1) 1) /
          (survivalFun (uniformMeasure 0 1) x - survivalFun (uniformMeasure 0 1) 1)) *
        (-Real.log ((survivalFun (uniformMeasure 0 1) x - survivalFun (uniformMeasure 0 1) 1) /
          (survivalFun (uniformMeasure 0 1) 0 - survivalFun (uniformMeasure 0 1) 1))) := by
    rw [← setIntegral_congr_set Ioo_ae_eq_Ioc, setIntegral_congr_fun measurableSet_Ioo hcongr,
      setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    have hmono : ∫ x in (0 : ℝ)..1, (2 : ℝ) * x ≤ ∫ x in (0 : ℝ)..1, 2 * (-Real.log (1 - x)) := by
      refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
        ((continuous_const.mul continuous_id).intervalIntegrable 0 1) (hi_log.const_mul 2)
        fun x hx ↦ ?_
      have hlog : Real.log (1 - x) ≤ -x := by
        linarith [Real.log_le_sub_one_of_pos (sub_pos.mpr hx.2)]
      linarith
    have hid_val : ∫ x in (0 : ℝ)..1, (2 : ℝ) * x = 1 := by
      rw [intervalIntegral.integral_const_mul, integral_id]; norm_num
    linarith
  linarith

/-- Remark 7(ii) (`ArXiv.tex` L964) counterexample: `crikl (uniformMeasure 0 1)
(uniformMeasure 0 2) 0 1 = 0`, yet `uniformMeasure 0 1` and `uniformMeasure 0 2` have distinct
survival functions (`0 ≠ 1/2` at `x = 1`). -/
theorem erratum_remark7_crikl_eq_zero_not_global :
    crikl (uniformMeasure 0 1) (uniformMeasure 0 2) 0 1 = 0 ∧
      survivalFun (uniformMeasure 0 1) 1 ≠ survivalFun (uniformMeasure 0 2) 1 := by
  have _ := isProbabilityMeasure_uniformMeasure (a := 0) (b := 1) zero_lt_one
  have _ := isProbabilityMeasure_uniformMeasure (a := 0) (b := 2) two_pos
  have _ : NullSingletonClass (uniformMeasure 0 1) := ⟨fun x ↦ by
    rw [TauCeti.Probability.uniformMeasure_eq_withDensity,
      withDensity_apply _ (measurableSet_singleton x)]
    simp⟩
  have _ : NullSingletonClass (uniformMeasure 0 2) := ⟨fun x ↦ by
    rw [TauCeti.Probability.uniformMeasure_eq_withDensity,
      withDensity_apply _ (measurableSet_singleton x)]
    simp⟩
  have h1 : (0, 1) ∈ intervalDomain (uniformMeasure 0 1) :=
    mem_intervalDomain_uniformMeasure' le_rfl zero_lt_one le_rfl
  have h2 : (0, 1) ∈ intervalDomain (uniformMeasure 0 2) :=
    mem_intervalDomain_uniformMeasure' le_rfl zero_lt_one (by norm_num)
  have ht1 : truncIntervalMeasure (uniformMeasure 0 1) 0 1 = uniformMeasure 0 1 :=
    truncIntervalMeasure_uniformMeasure le_rfl zero_lt_one le_rfl
  have ht2 : truncIntervalMeasure (uniformMeasure 0 2) 0 1 = uniformMeasure 0 1 :=
    truncIntervalMeasure_uniformMeasure le_rfl zero_lt_one (by norm_num)
  have hcrikl : crikl (uniformMeasure 0 1) (uniformMeasure 0 2) 0 1 = 0 := by
    rw [crikl_def, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    have hrat : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        (survivalFun (uniformMeasure 0 1) x - survivalFun (uniformMeasure 0 1) 1) /
            (survivalFun (uniformMeasure 0 1) 0 - survivalFun (uniformMeasure 0 1) 1) =
          (survivalFun (uniformMeasure 0 2) x - survivalFun (uniformMeasure 0 2) 1) /
            (survivalFun (uniformMeasure 0 2) 0 - survivalFun (uniformMeasure 0 2) 1) := by
      intro x hx
      rw [← survivalFun_truncIntervalMeasure_of_mem_Icc h1 ⟨hx.1.le, hx.2.le⟩,
        ← survivalFun_truncIntervalMeasure_of_mem_Icc h2 ⟨hx.1.le, hx.2.le⟩, ht1, ht2]
    have hdt : dtMrl (uniformMeasure 0 1) 0 1 = dtMrl (uniformMeasure 0 2) 0 1 := by
      rw [dtMrl_uniformMeasure le_rfl zero_lt_one le_rfl,
        dtMrl_uniformMeasure le_rfl zero_lt_one (by norm_num)]
    have hne : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        (survivalFun (uniformMeasure 0 2) x - survivalFun (uniformMeasure 0 2) 1) /
          (survivalFun (uniformMeasure 0 2) 0 - survivalFun (uniformMeasure 0 2) 1) ≠ 0 := by
      intro x hx
      rw [← survivalFun_truncIntervalMeasure_of_mem_Icc h2 ⟨hx.1.le, hx.2.le⟩, ht2, survivalFun_def,
        TauCeti.Probability.cdf_uniformMeasure zero_lt_one x]
      simp [not_le.mpr hx.1, not_le.mpr hx.2]
      linarith [hx.2]
    rw [setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
      rw [hrat x hx, div_self (hne x hx), Real.log_one, mul_zero], hdt, sub_self, integral_zero,
      sub_zero]
  refine ⟨hcrikl, ?_⟩
  rw [survivalFun_def, survivalFun_def,
    TauCeti.Probability.cdf_uniformMeasure zero_lt_one 1,
    TauCeti.Probability.cdf_uniformMeasure two_pos 1]
  norm_num

end Sections2And3Errata

/-! ### 3. Remark 6(i), Remark 8, Proposition 7, Theorem 7 -/

section Section4BoundsErrata

/-- Remark 6(i) (`ArXiv.tex` L872) global comparison counterexample: `μ = lomaxMeasure 1 2` is
`IsDFR` with `μ (Set.Iio 0) = 0` and unique median `x_m = √2 - 1 > 0`, yet globally
`L_C = ∫_{Ioi 0} (S x)^2 = 1 / 3 < 2 / 3 = ∫_{Ioi 0} S x * cdf μ x = L_R`. -/
theorem erratum_remark6_global_comparison :
    let μ := lomaxMeasure 1 2
    let x_m := Real.sqrt 2 - 1
    IsDFR μ ∧ μ (Set.Iio 0) = 0 ∧ 0 < x_m ∧
      cdf μ x_m = 1 / 2 ∧ survivalFun μ x_m = 1 / 2 ∧
      (∫ x in Set.Ioi 0, (survivalFun μ x) ^ 2) <
        ∫ x in Set.Ioi 0, survivalFun μ x * cdf μ x := by
  dsimp only
  set μ := lomaxMeasure 1 2
  set x_m := Real.sqrt 2 - 1
  have hdfr : IsDFR μ := isDFR_lomaxMeasure zero_lt_one two_pos
  have h0 : μ (Set.Iio 0) = 0 := lomaxMeasure_Iio_zero zero_lt_one two_pos
  have hx_m : 0 < x_m := by
    dsimp only [x_m]
    have : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
    linarith
  have hSm : survivalFun μ x_m = 1 / 2 := by
    rw [survivalFun_lomaxMeasure zero_lt_one two_pos hx_m.le]
    have h1x : 1 + x_m = Real.sqrt 2 := by dsimp only [x_m]; ring
    rw [h1x, Real.rpow_two, div_pow, one_pow, Real.sq_sqrt zero_le_two]
  have hcm : cdf μ x_m = 1 / 2 := by
    rw [survivalFun_def] at hSm
    linarith
  have hshift : ∀ a : ℝ, a < -1 →
      IntegrableOn (fun x : ℝ ↦ (1 + x) ^ a) (Set.Ioi 0) ∧
        ∫ x in Set.Ioi (0 : ℝ), (1 + x) ^ a = -(1 : ℝ) / (a + 1) := by
    intro a ha
    have hi_Ioi1 : IntegrableOn (fun y : ℝ ↦ y ^ a) (Set.Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt ha zero_lt_one
    have hmp := (measurePreserving_add_right volume (1 : ℝ)).integrableOn_comp_preimage
      (measurableEmbedding_addRight 1) (f := fun y : ℝ ↦ y ^ a) (s := Set.Ioi 1)
    have hpre : (fun x : ℝ ↦ x + 1) ⁻¹' Set.Ioi 1 = Set.Ioi 0 := by ext x; simp
    rw [hpre] at hmp
    have hi0 : IntegrableOn (fun x : ℝ ↦ (1 + x) ^ a) (Set.Ioi 0) :=
      (hmp.mpr hi_Ioi1).congr_fun (fun x _ ↦ by dsimp only [Function.comp_def]; rw [add_comm])
        measurableSet_Ioi
    have hval := (measurePreserving_add_right volume (1 : ℝ)).setIntegral_preimage_emb
      (measurableEmbedding_addRight 1) (fun y : ℝ ↦ y ^ a) (Set.Ioi 1)
    rw [hpre, integral_Ioi_rpow_of_lt ha zero_lt_one, Real.one_rpow] at hval
    have heq : ∫ x in Set.Ioi (0 : ℝ), (1 + x) ^ a = ∫ x in Set.Ioi (0 : ℝ), (x + 1) ^ a :=
      setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by rw [add_comm]
    refine ⟨hi0, ?_⟩
    linarith
  obtain ⟨hi2, hval2⟩ := hshift (-2) (by norm_num)
  obtain ⟨hi4, hval4⟩ := hshift (-4) (by norm_num)
  have hS_eq : ∀ x ∈ Set.Ioi (0 : ℝ), survivalFun μ x = (1 + x) ^ (-2 : ℝ) := fun x hx ↦ by
    rw [survivalFun_lomaxMeasure zero_lt_one two_pos (mem_Ioi.mp hx).le, one_div,
      Real.inv_rpow (by linarith [mem_Ioi.mp hx]), ← Real.rpow_neg (by linarith [mem_Ioi.mp hx])]
  have hS2_eq : ∀ x ∈ Set.Ioi (0 : ℝ), (survivalFun μ x) ^ 2 = (1 + x) ^ (-4 : ℝ) := fun x hx ↦ by
    rw [hS_eq x hx, ← Real.rpow_natCast ((1 + x) ^ (-2 : ℝ)) 2,
      ← Real.rpow_mul (by linarith [mem_Ioi.mp hx])]
    norm_num
  have hSR_eq : ∀ x ∈ Set.Ioi (0 : ℝ),
      survivalFun μ x * cdf μ x = (1 + x) ^ (-2 : ℝ) - (1 + x) ^ (-4 : ℝ) := fun x hx ↦ by
    have h1 := hS_eq x hx
    have h2 := hS2_eq x hx
    rw [survivalFun_def] at h1 h2 ⊢
    nlinarith
  have hLC : ∫ x in Set.Ioi 0, (survivalFun μ x) ^ 2 = 1 / 3 := by
    rw [setIntegral_congr_fun measurableSet_Ioi hS2_eq, hval4]
    norm_num
  have hLR : ∫ x in Set.Ioi 0, survivalFun μ x * cdf μ x = 2 / 3 := by
    rw [setIntegral_congr_fun measurableSet_Ioi hSR_eq, integral_sub hi2 hi4, hval2, hval4]
    norm_num
  exact ⟨hdfr, h0, hx_m, hcm, hSm, by linarith⟩

/-- Remark 8 (`ArXiv.tex` L1002) counterexample: `ArXiv.tex` L1002 drops the `m_X(t)` factor from
L1000 and prints denominator `2 * m_X^2(t)` instead of `2 * m_X(t)`. For `expMeasure (1/2)` at
`t = 0`, `dcre μ 0 = 2`, whereas `E[(X - 0)^2 | X > 0] / (2 * m_X(0)^2) = 8 / (2 * 4) = 1 < 2`. -/
theorem erratum_remark8_sq_denom :
    (∫ x, (x - 0) ^ 2 ∂(ProbabilityTheory.cond (expMeasure (1 / 2)) (Set.Ioi 0))) /
        (2 * (meanResidualLife (expMeasure (1 / 2)) 0) ^ 2) <
      dcre (expMeasure (1 / 2)) 0 := by
  have hr : (0 : ℝ) < 1 / 2 := by norm_num
  have h10 := remark9_expMeasure hr le_rfl
  have h2 := integral_sub_sq_cond_expMeasure hr le_rfl
  rw [h2, ← h10.2.2.1, h10.1]
  norm_num

/-- Proposition 7(i) (`ArXiv.tex` L1010–1011) counterexample: for `uniformMeasure 0 1` and
`φ(x) = 2x` (`φ'(x) = 2 ≥ 1`), `crie (μ.map φ) 0 2 = 1/2 > 1/4 = crie μ 0 1`, refuting the
printed `≤`. -/
theorem erratum_prop7_ge_one :
    let μ := uniformMeasure 0 1
    let φ : ℝ → ℝ := fun x ↦ 2 * x
    let φ_inv : ℝ → ℝ := fun y ↦ y / 2
    StrictMono φ ∧ LeftInverse φ_inv φ ∧ RightInverse φ_inv φ ∧
      (∀ x : ℝ, HasDerivAt φ 2 x) ∧ (1 : ℝ) ≤ 2 ∧
      crie μ (φ_inv 0) (φ_inv 2) < crie (μ.map φ) 0 2 := by
  have _ := isProbabilityMeasure_uniformMeasure zero_lt_one
  refine ⟨fun _ _ h ↦ by linarith, fun x ↦ by ring, fun y ↦ by ring, fun x ↦ ?_, by norm_num,
    ?_⟩
  · exact (((hasDerivAt_id' x).const_mul (2 : ℝ))).congr_deriv (by ring)
  · have htrue : crie ((uniformMeasure 0 1).map (fun x : ℝ ↦ 2 * x)) 0 2 = 1 / 2 := by
      rw [show (fun x : ℝ ↦ 2 * x) = fun x ↦ 2 * x + 0 from by ext x; ring,
        crie_map_affine two_pos (b := 0) (μ := uniformMeasure 0 1)]
      simp only [sub_zero, zero_div]
      rw [show (2 : ℝ) / 2 = 1 by norm_num, crie_uniformMeasure le_rfl zero_lt_one le_rfl]
      norm_num
    have hbase : crie (uniformMeasure 0 1) ((0 : ℝ) / 2) (2 / 2) = 1 / 4 := by
      rw [zero_div, show (2 : ℝ) / 2 = 1 by norm_num,
        crie_uniformMeasure le_rfl zero_lt_one le_rfl]
      norm_num
    linarith

/-- Proposition 7(ii) (`ArXiv.tex` L1010–1011) counterexample: for `uniformMeasure 0 1` and
`φ(x) = x / 2` (`φ'(x) = 1/2 ≤ 1`), `crie (μ.map φ) 0 (1/2) = 1/8 < 1/4 = crie μ 0 1`, refuting
the printed `≥`. -/
theorem erratum_prop7_le_one :
    let μ := uniformMeasure 0 1
    let φ : ℝ → ℝ := fun x ↦ x / 2
    let φ_inv : ℝ → ℝ := fun y ↦ 2 * y
    StrictMono φ ∧ LeftInverse φ_inv φ ∧ RightInverse φ_inv φ ∧
      (∀ x : ℝ, HasDerivAt φ (1 / 2) x) ∧ (1 / 2 : ℝ) ≤ 1 ∧
      crie (μ.map φ) 0 (1 / 2) < crie μ (φ_inv 0) (φ_inv (1 / 2)) := by
  have _ := isProbabilityMeasure_uniformMeasure zero_lt_one
  refine ⟨fun _ _ h ↦ by linarith, fun x ↦ by ring, fun y ↦ by ring, fun x ↦ ?_, by norm_num,
    ?_⟩
  · exact (((hasDerivAt_id' x).div_const (2 : ℝ))).congr_deriv (by ring)
  · have htrue : crie ((uniformMeasure 0 1).map (fun x : ℝ ↦ x / 2)) 0 (1 / 2) = 1 / 8 := by
      rw [show (fun x : ℝ ↦ x / 2) = fun x ↦ (1 / 2 : ℝ) * x + 0 from by ext x; ring,
        crie_map_affine (by norm_num : (0 : ℝ) < 1 / 2) (b := 0) (μ := uniformMeasure 0 1)]
      simp only [sub_zero, zero_div]
      rw [show (1 / 2 : ℝ) / (1 / 2) = 1 by norm_num,
        crie_uniformMeasure le_rfl zero_lt_one le_rfl]
      norm_num
    have hbase : crie (uniformMeasure 0 1) (2 * (0 : ℝ)) (2 * (1 / 2)) = 1 / 4 := by
      rw [mul_zero, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
        crie_uniformMeasure le_rfl zero_lt_one le_rfl]
      norm_num
    linarith

/-- Theorem 7 (`ArXiv.tex` L1019) counterexample: printing unconditional `E[X]` instead of
conditional mean `dtMean μ τ₁ τ₂` falsifies both inequalities. For `μ = expMeasure 1` on
`(10, 11)`, `E[X] = 1` so `E[|X - E[X]| | 10 ≤ X ≤ 11] ≥ 9`, whereas both
`E[|X - Y| | 10 ≤ X ≤ 11, 10 ≤ Y ≤ 11] ≤ 1` and `2 * H(X; 10, 11) ≤ 2`. -/
theorem erratum_thm7_uncond_mean :
    let μ := expMeasure 1
    let μ' := truncIntervalMeasure μ 10 11
    ∫ p : ℝ × ℝ, |p.1 - p.2| ∂(μ'.prod μ') <
        ∫ x, |x - ∫ y, y ∂μ| ∂μ' ∧
      2 * crie μ 10 11 < ∫ x, |x - ∫ y, y ∂μ| ∂μ' := by
  dsimp only
  have _ := isProbabilityMeasure_expMeasure zero_lt_one
  have hdom := mem_intervalDomain_expMeasure' zero_lt_one (by norm_num : (0 : ℝ) ≤ 10)
    (by norm_num : (10 : ℝ) < 11)
  set μ' := truncIntervalMeasure (expMeasure 1) 10 11
  have _ : IsProbabilityMeasure μ' := isProbabilityMeasure_truncIntervalMeasure hdom
  have hmean : ∫ y, y ∂(expMeasure 1) = 1 := by
    simpa only [inv_one] using TauCeti.Probability.integral_id_expMeasure zero_lt_one
  have hae : ∀ᵐ x ∂μ', x ∈ Set.Ioc (10 : ℝ) 11 := by
    dsimp only [μ']
    rw [ae_iff, show {a : ℝ | a ∉ Set.Ioc (10 : ℝ) 11} = (Set.Ioc (10 : ℝ) 11)ᶜ from rfl,
      truncIntervalMeasure_def, ProbabilityTheory.cond_apply measurableSet_Ioc,
      inter_compl_self, measure_empty, mul_zero]
  have hint1 : Integrable (fun x : ℝ ↦ |x - 1|) μ' := by
    refine (integrable_const (10 : ℝ)).mono' (continuous_abs.comp
      (continuous_id.sub continuous_const)).measurable.aestronglyMeasurable ?_
    filter_upwards [hae] with x hx
    rw [Real.norm_eq_abs, abs_abs, abs_le]
    constructor <;> linarith [hx.1, hx.2]
  have hge9 : (9 : ℝ) ≤ ∫ x, |x - ∫ y, y ∂(expMeasure 1)| ∂μ' := by
    rw [hmean]
    calc (9 : ℝ) = ∫ _ : ℝ, (9 : ℝ) ∂μ' := by rw [integral_const, probReal_univ, smul_eq_mul,
          one_mul]
      _ ≤ ∫ x, |x - 1| ∂μ' := by
        refine integral_mono_ae (integrable_const 9) hint1 ?_
        filter_upwards [hae] with x hx
        exact le_abs.mpr (Or.inl (by linarith [hx.1]))
  have hae_prod : ∀ᵐ p : ℝ × ℝ ∂(μ'.prod μ'),
      p.1 ∈ Set.Ioc (10 : ℝ) 11 ∧ p.2 ∈ Set.Ioc (10 : ℝ) 11 :=
    (Measure.quasiMeasurePreserving_fst.ae hae).and
      (Measure.quasiMeasurePreserving_snd.ae hae)
  have hint_prod : Integrable (fun p : ℝ × ℝ ↦ |p.1 - p.2|) (μ'.prod μ') := by
    refine (integrable_const (1 : ℝ)).mono' (continuous_abs.comp
      (continuous_fst.sub continuous_snd)).measurable.aestronglyMeasurable ?_
    filter_upwards [hae_prod] with p hp
    rw [Real.norm_eq_abs, abs_abs, abs_le]
    constructor <;> linarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2]
  have hle1 : ∫ p : ℝ × ℝ, |p.1 - p.2| ∂(μ'.prod μ') ≤ 1 := by
    calc ∫ p : ℝ × ℝ, |p.1 - p.2| ∂(μ'.prod μ')
        ≤ ∫ _ : ℝ × ℝ, (1 : ℝ) ∂(μ'.prod μ') := by
          refine integral_mono_ae hint_prod (integrable_const 1) ?_
          filter_upwards [hae_prod] with p hp
          exact abs_le.mpr ⟨by linarith [hp.1.1, hp.2.2], by linarith [hp.1.2, hp.2.1]⟩
      _ = 1 := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hcrie2 : 2 * crie (expMeasure 1) 10 11 ≤ 2 := by
    linarith [crie_le_sub (μ := expMeasure 1) (by norm_num : (10 : ℝ) ≤ 11)]
  exact ⟨by linarith, by linarith⟩

end Section4BoundsErrata

end Papers.arxiv_2603_16037
