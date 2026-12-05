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

public import PaperLib.Statistics.Survival.LikelihoodRatio
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import TauCeti.Probability.Distributions.Truncation

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.Probability.Cdf
import TauCeti.Probability.Cdf.Density
import TauCeti.Probability.Density

/-!
# Cumulative Residual Interval Entropy: Core Definitions and Reliability Measures

Core definitions and foundational identities from Sections 1 and 2 of
Chadjiconstantinidis and Bozikas (`arXiv:2603.16037`), built on `Mathlib`, `TauCeti`, and
`PaperLib.Statistics.Survival`:

- `intervalDomain`: the positivity locus $D_X = \{(\tau_1, \tau_2) : F_X(\tau_1) < F_X(\tau_2)\}$.
- `truncIntervalMeasure` and `residualIntervalMeasure`: the doubly truncated law
  $X_{\tau_1,\tau_2} = (X \mid \tau_1 < X \le \tau_2)$ and doubly truncated residual lifetime
  $X_{(\tau_1,\tau_2)} = (X - \tau_1 \mid \tau_1 < X \le \tau_2)$.
- `cre`, `dcre`, and `crie`: cumulative residual entropy $\mathcal{E}(X)$, dynamic cumulative
  residual entropy $\mathcal{E}(X; t)$, and cumulative residual interval entropy
  $H(X; \tau_1, \tau_2)$, together with `modifiedCrie` and `cumulativePastIntervalEntropy`.
- `IsNBUE` and `IsNWUE`: new better/worse than used in expectation classes and the aging
  hierarchy `IFR (DFR) ⇒ DMRL (IMRL) ⇒ NBUE (NWUE)`.
- `hazardRate`, `genFailureRate`, `genFailureRateRight`, `dtMrl`, `dtMpl`, and `dtMean`:
  hazard rate, generalized failure rates $h_{X,1}, h_{X,2}$, doubly truncated mean residual and
  past lifetimes $m_{X,1}, m_{X,2}$, doubly truncated mean $\mu_X$, and the derivative identity
  connecting $h_{X,1}$ and $m_{X,1}$.

## Main declarations

- `Papers.«arxiv-2603.16037».intervalDomain`
- `Papers.«arxiv-2603.16037».truncIntervalMeasure`
- `Papers.«arxiv-2603.16037».residualIntervalMeasure`
- `Papers.«arxiv-2603.16037».cre`, `Papers.«arxiv-2603.16037».dcre`,
  `Papers.«arxiv-2603.16037».crie`
- `Papers.«arxiv-2603.16037».IsNBUE`, `Papers.«arxiv-2603.16037».IsNWUE`
- `Papers.«arxiv-2603.16037».genFailureRate`, `Papers.«arxiv-2603.16037».dtMrl`,
  `Papers.«arxiv-2603.16037».dtMpl`, `Papers.«arxiv-2603.16037».dtMean`

## Source correspondence

- Section 1 (`arXiv:2603.16037`, Definitions 1–3, Remarks 1–2, aging and stochastic-order
  hierarchies).
- Section 2 (`arXiv:2603.16037`, generalized failure rates $h_{X,1}, h_{X,2}$, doubly truncated
  mean residual and past lifetimes $m_{X,1}, m_{X,2}$, and differential relation).

## Formalization notes

None in this module (see `README.md` `## Formalization Notes` for discrepancies in later sections).
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Topology

namespace Papers.arxiv_2603_16037

/-! ### Doubly truncated domain and interval-conditioned laws -/

section IntervalTruncation

/-- The interval truncation domain $D_\mu = \{(\tau_1, \tau_2) : F_\mu(\tau_1) < F_\mu(\tau_2)\}$.
-/
def intervalDomain (μ : Measure ℝ) : Set (ℝ × ℝ) :=
  {p | cdf μ p.1 < cdf μ p.2}

/-- Definitional expansion of `intervalDomain`. -/
theorem intervalDomain_def (μ : Measure ℝ) :
    intervalDomain μ = {p | cdf μ p.1 < cdf μ p.2} := by rfl

/-- Membership characterization for `intervalDomain`. -/
@[simp, grind =]
theorem mem_intervalDomain_iff {μ : Measure ℝ} {τ₁ τ₂ : ℝ} :
    (τ₁, τ₂) ∈ intervalDomain μ ↔ cdf μ τ₁ < cdf μ τ₂ := by rfl

/-- Membership in `intervalDomain μ` forces `τ₁ < τ₂` by monotonicity of `cdf μ`. -/
theorem lt_of_mem_intervalDomain {μ : Measure ℝ} {τ₁ τ₂ : ℝ}
    (h : (τ₁, τ₂) ∈ intervalDomain μ) : τ₁ < τ₂ := by
  by_contra hle
  exact (not_lt.mpr (monotone_cdf μ (not_lt.mp hle))) h

/-- Membership in `intervalDomain μ` in terms of `survivalFun`. -/
theorem survivalFun_lt_of_mem_intervalDomain {μ : Measure ℝ} {τ₁ τ₂ : ℝ}
    (h : (τ₁, τ₂) ∈ intervalDomain μ) : survivalFun μ τ₂ < survivalFun μ τ₁ := by
  rw [survivalFun_def, survivalFun_def]
  linarith [mem_intervalDomain_iff.mp h]

/-- Positivity of `survivalFun μ τ₁ - survivalFun μ τ₂` on `intervalDomain μ`. -/
theorem survivalFun_sub_pos_of_mem_intervalDomain {μ : Measure ℝ} {τ₁ τ₂ : ℝ}
    (h : (τ₁, τ₂) ∈ intervalDomain μ) : 0 < survivalFun μ τ₁ - survivalFun μ τ₂ :=
  sub_pos.mpr (survivalFun_lt_of_mem_intervalDomain h)

/-- The doubly truncated probability law of `μ` on `(τ₁, τ₂]`:
$X_{\tau_1,\tau_2} = (X \mid \tau_1 < X \le \tau_2)$. -/
noncomputable def truncIntervalMeasure (μ : Measure ℝ) (τ₁ τ₂ : ℝ) : Measure ℝ :=
  ProbabilityTheory.cond μ (Set.Ioc τ₁ τ₂)

/-- Definitional expansion of `truncIntervalMeasure`. -/
theorem truncIntervalMeasure_def (μ : Measure ℝ) (τ₁ τ₂ : ℝ) :
    truncIntervalMeasure μ τ₁ τ₂ = ProbabilityTheory.cond μ (Set.Ioc τ₁ τ₂) := by rfl

/-- On `intervalDomain μ`, `truncIntervalMeasure μ τ₁ τ₂` is a probability measure. -/
theorem isProbabilityMeasure_truncIntervalMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {τ₁ τ₂ : ℝ} (h : (τ₁, τ₂) ∈ intervalDomain μ) :
    IsProbabilityMeasure (truncIntervalMeasure μ τ₁ τ₂) := by
  rw [truncIntervalMeasure_def]
  exact cond_isProbabilityMeasure (Measure.measure_Ioc_pos_iff_cdf_lt μ |>.mpr h).ne'

/-- When `μ` is atomless, `truncIntervalMeasure μ τ₁ τ₂` agrees with conditioning on
`Set.Icc τ₁ τ₂`. -/
theorem truncIntervalMeasure_eq_cond_Icc {μ : Measure ℝ} [NullSingletonClass μ]
    (τ₁ τ₂ : ℝ) : truncIntervalMeasure μ τ₁ τ₂ = ProbabilityTheory.cond μ (Set.Icc τ₁ τ₂) := by
  rw [truncIntervalMeasure_def, ProbabilityTheory.cond, ProbabilityTheory.cond]
  have hae : Set.Ioc τ₁ τ₂ =ᵐ[μ] Set.Icc τ₁ τ₂ := by
    refine ae_iff.mpr (measure_mono_null (fun x hx ↦ ?_) (measure_singleton τ₁))
    by_contra hne
    exact hx ⟨fun h ↦ Set.Ioc_subset_Icc_self h,
      fun h ↦ ⟨lt_of_le_of_ne h.1 (Ne.symm hne), h.2⟩⟩
  rw [measure_congr hae, Measure.restrict_congr_set hae]

/-- Survival function of `truncIntervalMeasure μ τ₁ τ₂` on `intervalDomain μ`. -/
theorem survivalFun_truncIntervalMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {τ₁ τ₂ : ℝ} (h : (τ₁, τ₂) ∈ intervalDomain μ) (x : ℝ) :
    survivalFun (truncIntervalMeasure μ τ₁ τ₂) x =
      if x ≤ τ₁ then 1 else if τ₂ ≤ x then 0
      else (survivalFun μ x - survivalFun μ τ₂) / (survivalFun μ τ₁ - survivalFun μ τ₂) := by
  have hcdf := Measure.cdf_cond_Ioc (μ := μ) (mem_intervalDomain_iff.mp h) x
  have hden : 0 < cdf μ τ₂ - cdf μ τ₁ := sub_pos.mpr (mem_intervalDomain_iff.mp h)
  rw [survivalFun_def, truncIntervalMeasure_def, hcdf]
  by_cases h1 : x ≤ τ₁
  · have hc1 : cdf μ x ≤ cdf μ τ₁ := monotone_cdf μ h1
    rw [ite_eq_left h1, max_eq_left hc1, min_eq_right (mem_intervalDomain_iff.mp h).le, sub_self,
      zero_div, sub_zero]
  · rw [ite_eq_right h1]
    have hc1 : cdf μ τ₁ ≤ cdf μ x := monotone_cdf μ (not_le.mp h1).le
    by_cases h2 : τ₂ ≤ x
    · have hc2 : cdf μ τ₂ ≤ cdf μ x := monotone_cdf μ h2
      rw [ite_eq_left h2, max_eq_right hc1, min_eq_left hc2, div_self hden.ne', sub_self]
    · rw [ite_eq_right h2]
      have hc2 : cdf μ x ≤ cdf μ τ₂ := monotone_cdf μ (not_le.mp h2).le
      rw [max_eq_right hc1, min_eq_right hc2, one_sub_div hden.ne',
        survivalFun_def, survivalFun_def, survivalFun_def]
      ring_nf

/-- Survival function of `truncIntervalMeasure μ τ₁ τ₂` for `x ∈ [τ₁, τ₂]`. -/
theorem survivalFun_truncIntervalMeasure_of_mem_Icc {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {τ₁ τ₂ x : ℝ} (h : (τ₁, τ₂) ∈ intervalDomain μ) (hx : x ∈ Set.Icc τ₁ τ₂) :
    survivalFun (truncIntervalMeasure μ τ₁ τ₂) x =
      (survivalFun μ x - survivalFun μ τ₂) / (survivalFun μ τ₁ - survivalFun μ τ₂) := by
  have hden := (survivalFun_sub_pos_of_mem_intervalDomain h).ne'
  rw [survivalFun_truncIntervalMeasure h x]
  split_ifs with h1 h2
  · have heq : x = τ₁ := le_antisymm h1 hx.1
    rw [heq, div_self hden]
  · rw [le_antisymm h2 hx.2, sub_self, zero_div]
  · rfl

/-- The doubly truncated residual lifetime law $X_{(\tau_1,\tau_2)} = X - \tau_1 \mid
\tau_1 < X \le \tau_2$. -/
noncomputable def residualIntervalMeasure (μ : Measure ℝ) (τ₁ τ₂ : ℝ) : Measure ℝ :=
  (truncIntervalMeasure μ τ₁ τ₂).map (fun x ↦ x - τ₁)

/-- Definitional expansion of `residualIntervalMeasure`. -/
theorem residualIntervalMeasure_def (μ : Measure ℝ) (τ₁ τ₂ : ℝ) :
    residualIntervalMeasure μ τ₁ τ₂ = (truncIntervalMeasure μ τ₁ τ₂).map (fun x ↦ x - τ₁) := by rfl

/-- On `intervalDomain μ`, `residualIntervalMeasure μ τ₁ τ₂` is a probability measure. -/
theorem isProbabilityMeasure_residualIntervalMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {τ₁ τ₂ : ℝ} (h : (τ₁, τ₂) ∈ intervalDomain μ) :
    IsProbabilityMeasure (residualIntervalMeasure μ τ₁ τ₂) := by
  let _ : IsProbabilityMeasure (truncIntervalMeasure μ τ₁ τ₂) :=
    isProbabilityMeasure_truncIntervalMeasure h
  rw [residualIntervalMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

/-- Survival function of `residualIntervalMeasure μ τ₁ τ₂` equals shifted
`survivalFun (truncIntervalMeasure μ τ₁ τ₂) (x + τ₁)`. -/
theorem survivalFun_residualIntervalMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {τ₁ τ₂ : ℝ} (h : (τ₁, τ₂) ∈ intervalDomain μ) (x : ℝ) :
    survivalFun (residualIntervalMeasure μ τ₁ τ₂) x =
      survivalFun (truncIntervalMeasure μ τ₁ τ₂) (x + τ₁) := by
  let _ : IsProbabilityMeasure (truncIntervalMeasure μ τ₁ τ₂) :=
    isProbabilityMeasure_truncIntervalMeasure h
  let _ : IsProbabilityMeasure (residualIntervalMeasure μ τ₁ τ₂) :=
    isProbabilityMeasure_residualIntervalMeasure h
  rw [survivalFun_eq_measureReal_Ioi, survivalFun_eq_measureReal_Ioi, residualIntervalMeasure_def,
    measureReal_def, measureReal_def,
    Measure.map_apply (measurable_id'.sub_const τ₁) measurableSet_Ioi]
  congr 2; ext y; simp

/-- On `0 ≤ x ≤ τ₂ - τ₁`, `survivalFun (residualIntervalMeasure μ τ₁ τ₂) x` matches eq (6). -/
theorem survivalFun_residualIntervalMeasure_of_mem_Icc {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {τ₁ τ₂ x : ℝ} (h : (τ₁, τ₂) ∈ intervalDomain μ) (hx : x ∈ Set.Icc 0 (τ₂ - τ₁)) :
    survivalFun (residualIntervalMeasure μ τ₁ τ₂) x =
      (survivalFun μ (x + τ₁) - survivalFun μ τ₂) /
        (survivalFun μ τ₁ - survivalFun μ τ₂) := by
  rw [survivalFun_residualIntervalMeasure h x]
  exact survivalFun_truncIntervalMeasure_of_mem_Icc h ⟨by linarith [hx.1], by linarith [hx.2]⟩

end IntervalTruncation

/-! ### Cumulative residual, dynamic, and interval entropy (Definition 1, Remarks 1–2) -/

section EntropyMeasures

/-- Cumulative residual entropy $\mathcal{E}(X) = -\int_0^\infty \overline{F}_X(x)\ln
\overline{F}_X(x)\,dx$. -/
noncomputable def cre (μ : Measure ℝ) : ℝ :=
  ∫ x in Set.Ioi 0, Real.negMulLog (survivalFun μ x)

/-- Definitional expansion of `cre`. -/
theorem cre_def (μ : Measure ℝ) :
    cre μ = ∫ x in Set.Ioi 0, Real.negMulLog (survivalFun μ x) := by rfl

/-- `cre μ` is always nonnegative. -/
theorem cre_nonneg (μ : Measure ℝ) : 0 ≤ cre μ :=
  setIntegral_nonneg measurableSet_Ioi fun x _ ↦
    Real.negMulLog_nonneg (survivalFun_nonneg μ x) (survivalFun_le_one μ x)

/-- Dynamic cumulative residual entropy $\mathcal{E}(X; t)$ at age `t`. -/
noncomputable def dcre (μ : Measure ℝ) (t : ℝ) : ℝ :=
  ∫ x in Set.Ioi t, Real.negMulLog (survivalFun μ x / survivalFun μ t)

/-- Definitional expansion of `dcre`. -/
theorem dcre_def (μ : Measure ℝ) (t : ℝ) :
    dcre μ t = ∫ x in Set.Ioi t, Real.negMulLog (survivalFun μ x / survivalFun μ t) := by rfl

/-- `dcre μ t` is always nonnegative. -/
theorem dcre_nonneg (μ : Measure ℝ) (t : ℝ) : 0 ≤ dcre μ t := by
  rw [dcre_def]
  refine setIntegral_nonneg measurableSet_Ioi fun x hx ↦ ?_
  rcases (survivalFun_nonneg μ t).eq_or_lt with ht0 | ht_pos
  · simp [← ht0]
  · refine Real.negMulLog_nonneg ?_ ?_
    · exact div_nonneg (survivalFun_nonneg μ x) ht_pos.le
    · exact (div_le_one ht_pos).mpr (antitone_survivalFun μ (mem_Ioi.mp hx).le)

/-- When `survivalFun μ 0 = 1`, `dcre μ 0 = cre μ`. -/
theorem dcre_zero_eq_cre {μ : Measure ℝ} (h0 : survivalFun μ 0 = 1) : dcre μ 0 = cre μ := by
  simp [dcre_def, cre_def, h0]

/-- Dynamic cumulative residual entropy agrees with `cre (cond μ (Ioi t))` for `t ≥ 0`. -/
theorem dcre_eq_cre_cond {μ : Measure ℝ} [IsProbabilityMeasure μ] {t : ℝ}
    (ht : 0 ≤ t) (hSt : 0 < survivalFun μ t) :
    dcre μ t = cre (ProbabilityTheory.cond μ (Set.Ioi t)) := by
  have hpos : μ (Set.Ioi t) ≠ 0 := by
    rw [← measureReal_ne_zero_iff, ← survivalFun_eq_measureReal_Ioi]
    exact hSt.ne'
  let _ : IsProbabilityMeasure (ProbabilityTheory.cond μ (Set.Ioi t)) :=
    cond_isProbabilityMeasure hpos
  have hS : ∀ x ∈ Set.Ioi t,
      survivalFun (ProbabilityTheory.cond μ (Set.Ioi t)) x =
        survivalFun μ x / survivalFun μ t := fun x hx ↦ by
    rw [survivalFun_eq_measureReal_Ioi, survivalFun_eq_measureReal_Ioi, measureReal_def,
      ProbabilityTheory.cond_apply measurableSet_Ioi, ENNReal.toReal_mul,
      ENNReal.toReal_inv, Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi (mem_Ioi.mp hx).le),
      ← measureReal_def, ← measureReal_def, ← survivalFun_eq_measureReal_Ioi, div_eq_inv_mul]
  have hzero : ∀ x ∈ Set.Ioc 0 t,
      survivalFun (ProbabilityTheory.cond μ (Set.Ioi t)) x = 1 := fun x hx ↦ by
    rw [survivalFun_eq_measureReal_Ioi, measureReal_def,
      ProbabilityTheory.cond_apply measurableSet_Ioi,
      Set.inter_eq_left.mpr (Set.Ioi_subset_Ioi hx.2), ENNReal.inv_mul_cancel hpos
        (measure_ne_top μ _), ENNReal.toReal_one]
  rw [cre_def, ← Set.Ioc_union_Ioi_eq_Ioi ht]
  have hIoc : ∫ x in Set.Ioc 0 t, Real.negMulLog
      (survivalFun (ProbabilityTheory.cond μ (Set.Ioi t)) x) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by rw [hzero x hx, Real.negMulLog_one]
  by_cases hi : IntegrableOn (fun x ↦ Real.negMulLog
      (survivalFun (ProbabilityTheory.cond μ (Set.Ioi t)) x)) (Set.Ioi t)
  · have hi_loc : IntegrableOn (fun x ↦ Real.negMulLog
        (survivalFun (ProbabilityTheory.cond μ (Set.Ioi t)) x)) (Set.Ioc 0 t) := by
      refine (integrableOn_zero (μ := volume) (s := Set.Ioc 0 t)).congr_fun
        (fun x hx ↦ by rw [hzero x hx, Real.negMulLog_one]) measurableSet_Ioc
    rw [setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hi_loc hi, hIoc, zero_add,
      dcre_def]
    exact setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by rw [hS x hx]
  · have hnot : ¬ IntegrableOn (fun x ↦ Real.negMulLog
        (survivalFun (ProbabilityTheory.cond μ (Set.Ioi t)) x)) (Set.Ioc 0 t ∪ Set.Ioi t) :=
      fun hu ↦ hi (hu.mono_set Set.subset_union_right)
    have hi' : ¬ IntegrableOn (fun x ↦ Real.negMulLog (survivalFun μ x / survivalFun μ t))
        (Set.Ioi t) := fun h ↦ hi (h.congr_fun (fun x hx ↦ by rw [hS x hx]) measurableSet_Ioi)
    rw [integral_undef hnot, dcre_def, integral_undef hi']

/-- Cumulative residual interval entropy (Definition 1, eq (5)):
$H(X; \tau_1, \tau_2) = -\int_{\tau_1}^{\tau_2}
  \frac{\overline{F}_X(x) - \overline{F}_X(\tau_2)}{\overline{F}_X(\tau_1) - \overline{F}_X(\tau_2)}
  \ln\!\left(\frac{\overline{F}_X(x) - \overline{F}_X(\tau_2)}{
  \overline{F}_X(\tau_1) - \overline{F}_X(\tau_2)}\right) dx$. -/
noncomputable def crie (μ : Measure ℝ) (τ₁ τ₂ : ℝ) : ℝ :=
  ∫ x in Set.Ioc τ₁ τ₂,
    Real.negMulLog ((survivalFun μ x - survivalFun μ τ₂) /
      (survivalFun μ τ₁ - survivalFun μ τ₂))

/-- Definitional expansion of `crie`. -/
theorem crie_def (μ : Measure ℝ) (τ₁ τ₂ : ℝ) :
    crie μ τ₁ τ₂ = ∫ x in Set.Ioc τ₁ τ₂,
      Real.negMulLog ((survivalFun μ x - survivalFun μ τ₂) /
        (survivalFun μ τ₁ - survivalFun μ τ₂)) := by rfl

/-- On `intervalDomain μ`, `crie μ τ₁ τ₂` is nonnegative. -/
theorem crie_nonneg {μ : Measure ℝ} {τ₁ τ₂ : ℝ} (h : (τ₁, τ₂) ∈ intervalDomain μ) :
    0 ≤ crie μ τ₁ τ₂ := by
  rw [crie_def]
  have hden := survivalFun_sub_pos_of_mem_intervalDomain h
  refine setIntegral_nonneg measurableSet_Ioc fun x hx ↦ Real.negMulLog_nonneg ?_ ?_
  · exact div_nonneg (sub_nonneg.mpr (antitone_survivalFun μ hx.2)) hden.le
  · exact (div_le_one hden).mpr (sub_le_sub_right (antitone_survivalFun μ hx.1.le) _)

/-- On `intervalDomain μ`, `crie μ τ₁ τ₂` equals the Lebesgue integral over
`Set.Ioc τ₁ τ₂` of `Real.negMulLog (survivalFun (truncIntervalMeasure μ τ₁ τ₂) x)`. -/
theorem crie_eq_integral_truncIntervalMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {τ₁ τ₂ : ℝ} (h : (τ₁, τ₂) ∈ intervalDomain μ) :
    crie μ τ₁ τ₂ = ∫ x in Set.Ioc τ₁ τ₂,
      Real.negMulLog (survivalFun (truncIntervalMeasure μ τ₁ τ₂) x) := by
  rw [crie_def]
  exact setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ by
    rw [survivalFun_truncIntervalMeasure_of_mem_Icc h ⟨hx.1.le, hx.2⟩]

/-- Integrability of the CRIE integrand on `(τ₁, τ₂]` for any measure on `intervalDomain`. -/
theorem integrableOn_crie_integrand {μ : Measure ℝ} {τ₁ τ₂ : ℝ}
    (h : (τ₁, τ₂) ∈ intervalDomain μ) :
    IntegrableOn (fun x ↦ Real.negMulLog ((survivalFun μ x - survivalFun μ τ₂) /
      (survivalFun μ τ₁ - survivalFun μ τ₂))) (Set.Ioc τ₁ τ₂) := by
  have hden := survivalFun_sub_pos_of_mem_intervalDomain h
  have hmeas : Measurable fun x ↦ Real.negMulLog ((survivalFun μ x - survivalFun μ τ₂) /
      (survivalFun μ τ₁ - survivalFun μ τ₂)) :=
    Real.continuous_negMulLog.measurable.comp
      (((measurable_survivalFun μ).sub_const _).div_const _)
  refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (1 : ℝ))).mono'
    hmeas.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ ?_)
  have h0 : 0 ≤ (survivalFun μ x - survivalFun μ τ₂) / (survivalFun μ τ₁ - survivalFun μ τ₂) :=
    div_nonneg (sub_nonneg.mpr (antitone_survivalFun μ hx.2)) hden.le
  have h1 : (survivalFun μ x - survivalFun μ τ₂) / (survivalFun μ τ₁ - survivalFun μ τ₂) ≤ 1 :=
    (div_le_one hden).mpr (sub_le_sub_right (antitone_survivalFun μ hx.1.le) _)
  rw [Real.norm_of_nonneg (Real.negMulLog_nonneg h0 h1)]
  exact (Real.negMulLog_le_one_sub_self h0).trans (by linarith)

/-- For `0 ≤ τ₁`, `crie μ τ₁ τ₂ = cre (truncIntervalMeasure μ τ₁ τ₂)`. -/
theorem crie_eq_cre_truncIntervalMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {τ₁ τ₂ : ℝ} (h : (τ₁, τ₂) ∈ intervalDomain μ) (hτ₁ : 0 ≤ τ₁) :
    crie μ τ₁ τ₂ = cre (truncIntervalMeasure μ τ₁ τ₂) := by
  have hlt : τ₁ < τ₂ := lt_of_mem_intervalDomain h
  have hsub1 : Set.Ioi (0 : ℝ) = Set.Ioc 0 τ₁ ∪ Set.Ioc τ₁ τ₂ ∪ Set.Ioi τ₂ := by
    ext x; simp only [mem_union, mem_Ioi, mem_Ioc]; constructor <;> intro hx
    · by_cases h1 : x ≤ τ₁
      · exact Or.inl (Or.inl ⟨hx, h1⟩)
      · by_cases h2 : x ≤ τ₂
        · exact Or.inl (Or.inr ⟨not_le.mp h1, h2⟩)
        · exact Or.inr (not_le.mp h2)
    · rcases hx with (⟨hx, _⟩ | ⟨hx, _⟩) | hx
      · exact hx
      · exact hτ₁.trans_lt hx
      · exact (hτ₁.trans hlt.le).trans_lt hx
  have hzero1 : IntegrableOn (fun x ↦ Real.negMulLog
      (survivalFun (truncIntervalMeasure μ τ₁ τ₂) x)) (Set.Ioc 0 τ₁) ∧
      ∫ x in Set.Ioc 0 τ₁, Real.negMulLog
        (survivalFun (truncIntervalMeasure μ τ₁ τ₂) x) = 0 := by
    have h0 : ∀ x ∈ Set.Ioc 0 τ₁,
        Real.negMulLog (survivalFun (truncIntervalMeasure μ τ₁ τ₂) x) = 0 := fun x hx ↦ by
      rw [survivalFun_truncIntervalMeasure h x, ite_eq_left hx.2, Real.negMulLog_one]
    exact ⟨(integrableOn_zero (μ := volume) (s := Set.Ioc 0 τ₁)).congr_fun
      (fun x hx ↦ (h0 x hx).symm) measurableSet_Ioc, setIntegral_eq_zero_of_forall_eq_zero h0⟩
  have hzero2 : IntegrableOn (fun x ↦ Real.negMulLog
      (survivalFun (truncIntervalMeasure μ τ₁ τ₂) x)) (Set.Ioi τ₂) ∧
      ∫ x in Set.Ioi τ₂, Real.negMulLog
        (survivalFun (truncIntervalMeasure μ τ₁ τ₂) x) = 0 := by
    have h0 : ∀ x ∈ Set.Ioi τ₂,
        Real.negMulLog (survivalFun (truncIntervalMeasure μ τ₁ τ₂) x) = 0 := fun x hx ↦ by
      rw [survivalFun_truncIntervalMeasure h x,
        ite_eq_right (not_le.mpr (hlt.trans (mem_Ioi.mp hx))),
        ite_eq_left (mem_Ioi.mp hx).le, Real.negMulLog_zero]
    exact ⟨(integrableOn_zero (μ := volume) (s := Set.Ioi τ₂)).congr_fun
      (fun x hx ↦ (h0 x hx).symm) measurableSet_Ioi, setIntegral_eq_zero_of_forall_eq_zero h0⟩
  have hint_mid : IntegrableOn (fun x ↦ Real.negMulLog
      (survivalFun (truncIntervalMeasure μ τ₁ τ₂) x)) (Set.Ioc τ₁ τ₂) :=
    (integrableOn_crie_integrand h).congr_fun (fun x hx ↦ by
      rw [survivalFun_truncIntervalMeasure_of_mem_Icc h ⟨hx.1.le, hx.2⟩]) measurableSet_Ioc
  have hdisj1 : Disjoint (Set.Ioc 0 τ₁) (Set.Ioc τ₁ τ₂) :=
    Set.disjoint_left.mpr fun _ hx1 hx2 ↦ hx2.1.not_ge hx1.2
  have hdisj2 : Disjoint (Set.Ioc 0 τ₁ ∪ Set.Ioc τ₁ τ₂) (Set.Ioi τ₂) :=
    Set.disjoint_union_left.mpr
      ⟨Set.disjoint_left.mpr fun _ hx1 hx2 ↦ (hx1.2.trans hlt.le).not_gt hx2,
       Set.Ioc_disjoint_Ioi_same⟩
  rw [cre_def, hsub1, setIntegral_union hdisj2 measurableSet_Ioi
      (hzero1.1.union hint_mid) hzero2.1,
    setIntegral_union hdisj1 measurableSet_Ioc hzero1.1 hint_mid,
    hzero1.2, hzero2.2, zero_add, add_zero, crie_eq_integral_truncIntervalMeasure h]

/-- Unconditionally on `intervalDomain μ`,
`crie μ τ₁ τ₂ = cre (residualIntervalMeasure μ τ₁ τ₂)`. -/
theorem crie_eq_cre_residualIntervalMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {τ₁ τ₂ : ℝ} (h : (τ₁, τ₂) ∈ intervalDomain μ) :
    crie μ τ₁ τ₂ = cre (residualIntervalMeasure μ τ₁ τ₂) := by
  have hlt : τ₁ < τ₂ := lt_of_mem_intervalDomain h
  have hlen : 0 < τ₂ - τ₁ := sub_pos.mpr hlt
  have hsub : Set.Ioi (0 : ℝ) = Set.Ioc 0 (τ₂ - τ₁) ∪ Set.Ioi (τ₂ - τ₁) :=
    (Set.Ioc_union_Ioi_eq_Ioi hlen.le).symm
  have hzero : IntegrableOn (fun x ↦ Real.negMulLog
      (survivalFun (residualIntervalMeasure μ τ₁ τ₂) x)) (Set.Ioi (τ₂ - τ₁)) ∧
      ∫ x in Set.Ioi (τ₂ - τ₁), Real.negMulLog
        (survivalFun (residualIntervalMeasure μ τ₁ τ₂) x) = 0 := by
    have h0 : ∀ x ∈ Set.Ioi (τ₂ - τ₁),
        Real.negMulLog (survivalFun (residualIntervalMeasure μ τ₁ τ₂) x) = 0 := fun x hx ↦ by
      rw [survivalFun_residualIntervalMeasure h x, survivalFun_truncIntervalMeasure h (x + τ₁),
        ite_eq_right (not_le.mpr (by linarith [mem_Ioi.mp hx])),
        ite_eq_left (by linarith [mem_Ioi.mp hx]), Real.negMulLog_zero]
    exact ⟨(integrableOn_zero (μ := volume) (s := Set.Ioi (τ₂ - τ₁))).congr_fun
      (fun x hx ↦ (h0 x hx).symm) measurableSet_Ioi, setIntegral_eq_zero_of_forall_eq_zero h0⟩
  have hshift : ∫ x in Set.Ioc 0 (τ₂ - τ₁), Real.negMulLog
      (survivalFun (residualIntervalMeasure μ τ₁ τ₂) x) = crie μ τ₁ τ₂ := by
    rw [crie_def, ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc,
      ← integral_add_right_eq_self _ (-τ₁)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    by_cases hx : x ∈ Set.Ioc τ₁ τ₂
    · have hx' : x - τ₁ ∈ Set.Ioc 0 (τ₂ - τ₁) := ⟨sub_pos.mpr hx.1, sub_le_sub_right hx.2 τ₁⟩
      rw [show x + -τ₁ = x - τ₁ by ring, Set.indicator_of_mem hx', Set.indicator_of_mem hx,
        survivalFun_residualIntervalMeasure_of_mem_Icc h ⟨hx'.1.le, hx'.2⟩, sub_add_cancel]
    · have hx' : x - τ₁ ∉ Set.Ioc 0 (τ₂ - τ₁) := fun hmem ↦ hx
        ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
      rw [show x + -τ₁ = x - τ₁ by ring, Set.indicator_of_notMem hx', Set.indicator_of_notMem hx]
  have hint_mid : IntegrableOn (fun x ↦ Real.negMulLog
      (survivalFun (residualIntervalMeasure μ τ₁ τ₂) x)) (Set.Ioc 0 (τ₂ - τ₁)) := by
    have hmeas : Measurable fun x ↦ Real.negMulLog
        (survivalFun (residualIntervalMeasure μ τ₁ τ₂) x) :=
      Real.continuous_negMulLog.measurable.comp (measurable_survivalFun _)
    refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (1 : ℝ))).mono'
      hmeas.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Ioc fun x _ ↦ ?_)
    have h0 := survivalFun_nonneg (residualIntervalMeasure μ τ₁ τ₂) x
    have h1 := survivalFun_le_one (residualIntervalMeasure μ τ₁ τ₂) x
    rw [Real.norm_of_nonneg (Real.negMulLog_nonneg h0 h1)]
    exact (Real.negMulLog_le_one_sub_self h0).trans (by linarith)
  rw [cre_def, hsub, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hint_mid hzero.1,
    hzero.2, add_zero, hshift]

/-- Modified cumulative residual interval entropy $H_1(X; \tau_1, \tau_2)$ from Remark 1. -/
noncomputable def modifiedCrie (μ : Measure ℝ) (τ₁ τ₂ : ℝ) : ℝ :=
  ∫ x in Set.Ioc τ₁ τ₂,
    Real.negMulLog (survivalFun μ x / (survivalFun μ τ₁ - survivalFun μ τ₂))

/-- Definitional expansion of `modifiedCrie`. -/
theorem modifiedCrie_def (μ : Measure ℝ) (τ₁ τ₂ : ℝ) :
    modifiedCrie μ τ₁ τ₂ = ∫ x in Set.Ioc τ₁ τ₂,
      Real.negMulLog (survivalFun μ x / (survivalFun μ τ₁ - survivalFun μ τ₂)) := by rfl

/-- Remark 1 observation: whenever `0 < survivalFun μ τ₂` on `intervalDomain μ`, the ratio
`survivalFun μ τ₁ / (survivalFun μ τ₁ - survivalFun μ τ₂)` strictly exceeds `1`, so it is not
a valid survival function. -/
theorem one_lt_survivalFun_div_of_survivalFun_pos {μ : Measure ℝ} {τ₁ τ₂ : ℝ}
    (h : (τ₁, τ₂) ∈ intervalDomain μ) (hS₂ : 0 < survivalFun μ τ₂) :
    1 < survivalFun μ τ₁ / (survivalFun μ τ₁ - survivalFun μ τ₂) :=
  (one_lt_div (survivalFun_sub_pos_of_mem_intervalDomain h)).mpr (by linarith)

/-- Cumulative past entropy $\mathscr{CE}(X) = -\int_0^\infty F_X(x)\ln F_X(x)\,dx$
(Remark 2). -/
noncomputable def cumulativePastEntropy (μ : Measure ℝ) : ℝ :=
  ∫ x in Set.Ioi 0, Real.negMulLog (cdf μ x)

/-- Definitional expansion of `cumulativePastEntropy`. -/
theorem cumulativePastEntropy_def (μ : Measure ℝ) :
    cumulativePastEntropy μ = ∫ x in Set.Ioi 0, Real.negMulLog (cdf μ x) := by rfl

/-- Dynamic cumulative past entropy $\mathscr{CE}(X; t) = -\int_0^t (F_X(x)/F_X(t)) \ln
(F_X(x)/F_X(t))\,dx$ (Remark 2). -/
noncomputable def dynamicCumulativePastEntropy (μ : Measure ℝ) (t : ℝ) : ℝ :=
  ∫ x in Set.Ioc 0 t, Real.negMulLog (cdf μ x / cdf μ t)

/-- Definitional expansion of `dynamicCumulativePastEntropy`. -/
theorem dynamicCumulativePastEntropy_def (μ : Measure ℝ) (t : ℝ) :
    dynamicCumulativePastEntropy μ t = ∫ x in Set.Ioc 0 t, Real.negMulLog (cdf μ x / cdf μ t) := by
  rfl

/-- Cumulative past interval entropy $\overline{H}(X; \tau_1, \tau_2)$ (Remark 2). -/
noncomputable def cumulativePastIntervalEntropy (μ : Measure ℝ) (τ₁ τ₂ : ℝ) : ℝ :=
  ∫ x in Set.Ioc τ₁ τ₂,
    Real.negMulLog ((cdf μ x - cdf μ τ₁) / (cdf μ τ₂ - cdf μ τ₁))

/-- Definitional expansion of `cumulativePastIntervalEntropy`. -/
theorem cumulativePastIntervalEntropy_def (μ : Measure ℝ) (τ₁ τ₂ : ℝ) :
    cumulativePastIntervalEntropy μ τ₁ τ₂ =
      ∫ x in Set.Ioc τ₁ τ₂, Real.negMulLog ((cdf μ x - cdf μ τ₁) / (cdf μ τ₂ - cdf μ τ₁)) := by
  rfl

/-- Remark 2 identity: for `ν = (ProbabilityTheory.cond μ (Set.Ioi τ₁)).map (· - τ₁)`,
the cumulative past interval entropy `cumulativePastIntervalEntropy μ τ₁ τ₂` coincides with the
dynamic cumulative past entropy `dynamicCumulativePastEntropy ν (τ₂ - τ₁)`. -/
theorem cumulativePastIntervalEntropy_eq_dynamicCumulativePastEntropy {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {τ₁ τ₂ : ℝ} (h : (τ₁, τ₂) ∈ intervalDomain μ) :
    cumulativePastIntervalEntropy μ τ₁ τ₂ =
      dynamicCumulativePastEntropy ((ProbabilityTheory.cond μ (Set.Ioi τ₁)).map (· - τ₁))
        (τ₂ - τ₁) := by
  have hS₁ : 0 < survivalFun μ τ₁ :=
    (survivalFun_nonneg μ τ₂).trans_lt (survivalFun_lt_of_mem_intervalDomain h)
  have hpos : μ (Set.Ioi τ₁) ≠ 0 := by
    rw [← measureReal_ne_zero_iff, ← survivalFun_eq_measureReal_Ioi]; exact hS₁.ne'
  let μ' := ProbabilityTheory.cond μ (Set.Ioi τ₁)
  let _ : IsProbabilityMeasure μ' := cond_isProbabilityMeasure hpos
  let ν := μ'.map (· - τ₁)
  let _ : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have hcdf_ν : ∀ u ≥ 0, cdf ν u = (cdf μ (u + τ₁) - cdf μ τ₁) / (1 - cdf μ τ₁) := fun u hu ↦ by
    rw [cdf_eq_real, measureReal_def,
      Measure.map_apply (measurable_id'.sub_const τ₁) measurableSet_Iic]
    have hpre : (fun x ↦ x - τ₁) ⁻¹' Set.Iic u = Set.Iic (u + τ₁) := by
      ext x; simp
    rw [hpre, ProbabilityTheory.cond_apply measurableSet_Ioi, ENNReal.toReal_mul,
      ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def, ← survivalFun_eq_measureReal_Ioi,
      survivalFun_def]
    have hinter : Set.Ioi τ₁ ∩ Set.Iic (u + τ₁) = Set.Ioc τ₁ (u + τ₁) := by
      ext x; simp [and_comm]
    rw [hinter, Measure.measureReal_Ioc_eq_cdf_sub μ (by linarith), div_eq_inv_mul]
  have hcdf_end : cdf ν (τ₂ - τ₁) = (cdf μ τ₂ - cdf μ τ₁) / (1 - cdf μ τ₁) := by
    have hle : 0 ≤ τ₂ - τ₁ := sub_nonneg.mpr (lt_of_mem_intervalDomain h).le
    have := hcdf_ν (τ₂ - τ₁) hle
    rwa [sub_add_cancel] at this
  have hratio : ∀ u ∈ Set.Ioc 0 (τ₂ - τ₁),
      cdf ν u / cdf ν (τ₂ - τ₁) = (cdf μ (u + τ₁) - cdf μ τ₁) / (cdf μ τ₂ - cdf μ τ₁) := by
    intro u hu
    rw [hcdf_ν u hu.1.le, hcdf_end]
    have h1mc : 1 - cdf μ τ₁ ≠ 0 := by rw [← survivalFun_def]; exact hS₁.ne'
    field_simp
  rw [dynamicCumulativePastEntropy_def,
    setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by rw [hratio u hu],
    cumulativePastIntervalEntropy_def, ← integral_indicator measurableSet_Ioc,
    ← integral_indicator measurableSet_Ioc, ← integral_add_right_eq_self _ τ₁]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  dsimp only
  by_cases hu : u ∈ Set.Ioc 0 (τ₂ - τ₁)
  · have hu' : u + τ₁ ∈ Set.Ioc τ₁ τ₂ := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    rw [Set.indicator_of_mem hu', Set.indicator_of_mem hu]
  · have hu' : u + τ₁ ∉ Set.Ioc τ₁ τ₂ := fun hmem ↦ hu
      ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    rw [Set.indicator_of_notMem hu', Set.indicator_of_notMem hu]

end EntropyMeasures

/-! ### Aging classes and stochastic order hierarchies (Definitions 2–3) -/

section AgingClassesAndOrders

/-- New better than used in expectation (NBUE, Definition 2(iii)):
$m_\mu(t) \le m_\mu(0)$ for all $t \ge 0$ with $S_\mu(t) > 0$. -/
class IsNBUE (μ : Measure ℝ) : Prop where
  /-- Mean residual life at positive survival ages `t ≥ 0` is at most `meanResidualLife μ 0`. -/
  meanResidualLife_le_zero :
    ∀ ⦃t : ℝ⦄, 0 ≤ t → 0 < survivalFun μ t → meanResidualLife μ t ≤ meanResidualLife μ 0

/-- New worse than used in expectation (NWUE, Definition 2(iii)):
$m_\mu(0) \le m_\mu(t)$ for all $t \ge 0$ with $S_\mu(t) > 0$. -/
class IsNWUE (μ : Measure ℝ) : Prop where
  /-- Mean residual life at positive survival ages `t ≥ 0` is at least `meanResidualLife μ 0`. -/
  zero_le_meanResidualLife :
    ∀ ⦃t : ℝ⦄, 0 ≤ t → 0 < survivalFun μ t → meanResidualLife μ 0 ≤ meanResidualLife μ t

/-- Definitional expansion of `IsNBUE`. -/
theorem isNBUE_def (μ : Measure ℝ) :
    IsNBUE μ ↔ ∀ ⦃t : ℝ⦄, 0 ≤ t → 0 < survivalFun μ t →
      meanResidualLife μ t ≤ meanResidualLife μ 0 :=
  ⟨fun h ↦ h.meanResidualLife_le_zero, fun h ↦ ⟨h⟩⟩

/-- Characterization of `IsNBUE μ`. -/
@[grind =]
theorem isNBUE_iff {μ : Measure ℝ} :
    IsNBUE μ ↔ ∀ ⦃t : ℝ⦄, 0 ≤ t → 0 < survivalFun μ t →
      meanResidualLife μ t ≤ meanResidualLife μ 0 :=
  isNBUE_def μ

/-- Definitional expansion of `IsNWUE`. -/
theorem isNWUE_def (μ : Measure ℝ) :
    IsNWUE μ ↔ ∀ ⦃t : ℝ⦄, 0 ≤ t → 0 < survivalFun μ t →
      meanResidualLife μ 0 ≤ meanResidualLife μ t :=
  ⟨fun h ↦ h.zero_le_meanResidualLife, fun h ↦ ⟨h⟩⟩

/-- Characterization of `IsNWUE μ`. -/
@[grind =]
theorem isNWUE_iff {μ : Measure ℝ} :
    IsNWUE μ ↔ ∀ ⦃t : ℝ⦄, 0 ≤ t → 0 < survivalFun μ t →
      meanResidualLife μ 0 ≤ meanResidualLife μ t :=
  isNWUE_def μ

/-- Every `IsDMRL` measure is `IsNBUE`. -/
theorem isNBUE_of_isDMRL (μ : Measure ℝ) [IsDMRL μ] : IsNBUE μ :=
  ⟨fun _ ht hpos ↦ meanResidualLife_le_of_isDMRL μ le_rfl ht hpos⟩

/-- Every `IsIMRL` measure is `IsNWUE`. -/
theorem isNWUE_of_isIMRL (μ : Measure ℝ) [IsIMRL μ] : IsNWUE μ :=
  ⟨fun _ ht hpos ↦ meanResidualLife_le_of_isIMRL μ le_rfl ht hpos⟩

/-- Every integrable `IsIFR` probability measure is `IsNBUE`. -/
theorem isNBUE_of_isIFR {μ : Measure ℝ} [IsProbabilityMeasure μ] [IsIFR μ]
    (hint : Integrable id μ) : IsNBUE μ :=
  let _ : IsDMRL μ := isDMRL_of_isIFR hint
  isNBUE_of_isDMRL μ

/-- Every integrable `IsDFR` probability measure with `0 < survivalFun μ 0` is `IsNWUE`. -/
theorem isNWUE_of_isDFR {μ : Measure ℝ} [IsProbabilityMeasure μ] [IsDFR μ]
    (hint : Integrable id μ) (h0 : 0 < survivalFun μ 0) : IsNWUE μ :=
  let _ : IsIMRL μ := isIMRL_of_isDFR hint h0
  isNWUE_of_isIMRL μ

/-- Every integrable `IsNBU` probability measure is `IsNBUE`. -/
theorem isNBUE_of_isNBU {μ : Measure ℝ} [IsProbabilityMeasure μ] [IsNBU μ]
    (hint : Integrable id μ) : IsNBUE μ :=
  ⟨fun _ ht _ ↦ meanResidualLife_le_zero_of_isNBU hint ht⟩

/-- Every integrable `IsNWU` probability measure with `survivalFun μ 0 = 1` is `IsNWUE`. -/
theorem isNWUE_of_isNWU {μ : Measure ℝ} [IsProbabilityMeasure μ] [IsNWU μ]
    (hS0 : survivalFun μ 0 = 1) (hint : Integrable id μ) : IsNWUE μ :=
  ⟨fun _ ht _ ↦ meanResidualLife_zero_le_of_isNWU hS0 hint ht⟩

/-- Definition 3 hierarchy (`X ≤_lr Y ⇒ X ≤_hr Y ⇒ X ≤_st Y`) for absolutely continuous laws on
`[0, ∞)`. -/
theorem stochasticOrder_hierarchy_withDensity {f g : ℝ → ℝ}
    (hlr : IsLikelihoodRatioDominated f g) (hf : Measurable f) (hg : Measurable g)
    [IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (f x))]
    [IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (g x))] :
    HazardRateLe (volume.withDensity fun x ↦ ENNReal.ofReal (f x))
        (volume.withDensity fun x ↦ ENNReal.ofReal (g x)) ∧
      StochOrderLe (volume.withDensity fun x ↦ ENNReal.ofReal (f x))
        (volume.withDensity fun x ↦ ENNReal.ofReal (g x)) :=
  ⟨hlr.hazardRateLe_withDensity hf hg, hlr.stochOrderLe_withDensity hf hg⟩

end AgingClassesAndOrders

/-! ### Generalized failure rates and doubly truncated lifetime measures (Section 2) -/

section Section2Measures

/-- Ordinary hazard (failure) rate $h_X(t) = f_X(t) / \overline{F}_X(t)$. -/
noncomputable def hazardRate (μ : Measure ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  f t / survivalFun μ t

/-- Definitional expansion of `hazardRate`. -/
theorem hazardRate_def (μ : Measure ℝ) (f : ℝ → ℝ) (t : ℝ) :
    hazardRate μ f t = f t / survivalFun μ t := by rfl

/-- Left generalized failure rate (GFR, eq (6)):
$h_{X,1}(\tau_1, \tau_2) = f_X(\tau_1) / (\overline{F}_X(\tau_1) - \overline{F}_X(\tau_2))$. -/
noncomputable def genFailureRate (μ : Measure ℝ) (f : ℝ → ℝ) (τ₁ τ₂ : ℝ) : ℝ :=
  f τ₁ / (survivalFun μ τ₁ - survivalFun μ τ₂)

/-- Definitional expansion of `genFailureRate`. -/
theorem genFailureRate_def (μ : Measure ℝ) (f : ℝ → ℝ) (τ₁ τ₂ : ℝ) :
    genFailureRate μ f τ₁ τ₂ = f τ₁ / (survivalFun μ τ₁ - survivalFun μ τ₂) := by rfl

/-- Nonnegativity of `genFailureRate` on `intervalDomain μ` when `0 ≤ f τ₁`. -/
theorem genFailureRate_nonneg {μ : Measure ℝ} {f : ℝ → ℝ} {τ₁ τ₂ : ℝ}
    (h : (τ₁, τ₂) ∈ intervalDomain μ) (hf : 0 ≤ f τ₁) :
    0 ≤ genFailureRate μ f τ₁ τ₂ :=
  div_nonneg hf (survivalFun_sub_pos_of_mem_intervalDomain h).le

/-- Right generalized failure rate:
$h_{X,2}(\tau_1, \tau_2) = f_X(\tau_2) / (\overline{F}_X(\tau_1) - \overline{F}_X(\tau_2))$. -/
noncomputable def genFailureRateRight (μ : Measure ℝ) (f : ℝ → ℝ) (τ₁ τ₂ : ℝ) : ℝ :=
  f τ₂ / (survivalFun μ τ₁ - survivalFun μ τ₂)

/-- Definitional expansion of `genFailureRateRight`. -/
theorem genFailureRateRight_def (μ : Measure ℝ) (f : ℝ → ℝ) (τ₁ τ₂ : ℝ) :
    genFailureRateRight μ f τ₁ τ₂ = f τ₂ / (survivalFun μ τ₁ - survivalFun μ τ₂) := by rfl

/-- As `τ₂ → +∞`, `genFailureRate μ f t τ₂` converges to `hazardRate μ f t`. -/
theorem tendsto_genFailureRate_atTop {μ : Measure ℝ} (f : ℝ → ℝ) {t : ℝ}
    (hSt : 0 < survivalFun μ t) :
    Tendsto (fun τ₂ ↦ genFailureRate μ f t τ₂) atTop (𝓝 (hazardRate μ f t)) := by
  simp_rw [genFailureRate_def, hazardRate_def]
  have hden : Tendsto (fun τ₂ ↦ survivalFun μ t - survivalFun μ τ₂) atTop
      (𝓝 (survivalFun μ t - 0)) :=
    tendsto_const_nhds.sub (tendsto_survivalFun_atTop μ)
  rw [sub_zero] at hden
  exact tendsto_const_nhds.div hden hSt.ne'

/-- Doubly truncated mean residual lifetime $m_{X,1}(\tau_1, \tau_2) =
\mathbb{E}[X - \tau_1 \mid \tau_1 < X \le \tau_2]$. -/
noncomputable def dtMrl (μ : Measure ℝ) (τ₁ τ₂ : ℝ) : ℝ :=
  ∫ x, x ∂(residualIntervalMeasure μ τ₁ τ₂)

/-- Definitional expansion of `dtMrl`. -/
theorem dtMrl_def (μ : Measure ℝ) (τ₁ τ₂ : ℝ) :
    dtMrl μ τ₁ τ₂ = ∫ x, x ∂(residualIntervalMeasure μ τ₁ τ₂) := by rfl

/-- Doubly truncated mean past lifetime $m_{X,2}(\tau_1, \tau_2) =
\mathbb{E}[\tau_2 - X \mid \tau_1 < X \le \tau_2]$. -/
noncomputable def dtMpl (μ : Measure ℝ) (τ₁ τ₂ : ℝ) : ℝ :=
  ∫ x, (τ₂ - x) ∂(truncIntervalMeasure μ τ₁ τ₂)

/-- Definitional expansion of `dtMpl`. -/
theorem dtMpl_def (μ : Measure ℝ) (τ₁ τ₂ : ℝ) :
    dtMpl μ τ₁ τ₂ = ∫ x, (τ₂ - x) ∂(truncIntervalMeasure μ τ₁ τ₂) := by rfl

/-- Doubly truncated mean $\mu_X(\tau_1, \tau_2) =
\mathbb{E}[X \mid \tau_1 < X \le \tau_2]$. -/
noncomputable def dtMean (μ : Measure ℝ) (τ₁ τ₂ : ℝ) : ℝ :=
  ∫ x, x ∂(truncIntervalMeasure μ τ₁ τ₂)

/-- Definitional expansion of `dtMean`. -/
theorem dtMean_def (μ : Measure ℝ) (τ₁ τ₂ : ℝ) :
    dtMean μ τ₁ τ₂ = ∫ x, x ∂(truncIntervalMeasure μ τ₁ τ₂) := by rfl

/-- On `intervalDomain μ`, the identity function is integrable under `truncIntervalMeasure`. -/
theorem integrable_id_truncIntervalMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {τ₁ τ₂ : ℝ} (h : (τ₁, τ₂) ∈ intervalDomain μ) :
    Integrable (id : ℝ → ℝ) (truncIntervalMeasure μ τ₁ τ₂) := by
  let _ : IsProbabilityMeasure (truncIntervalMeasure μ τ₁ τ₂) :=
    isProbabilityMeasure_truncIntervalMeasure h
  have hcompl : {a : ℝ | a ∉ Set.Ioc τ₁ τ₂} = (Set.Ioc τ₁ τ₂)ᶜ := rfl
  have hae : ∀ᵐ x ∂(truncIntervalMeasure μ τ₁ τ₂), x ∈ Set.Ioc τ₁ τ₂ := by
    rw [ae_iff, hcompl, truncIntervalMeasure_def, ProbabilityTheory.cond_apply measurableSet_Ioc,
      Set.inter_compl_self, measure_empty, mul_zero]
  refine (integrable_const (max |τ₁| |τ₂|)).mono' measurable_id.aestronglyMeasurable ?_
  filter_upwards [hae] with x hx
  rw [id_eq, Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [neg_abs_le τ₁, le_max_left |τ₁| |τ₂|, hx.1],
    by linarith [le_abs_self τ₂, le_max_right |τ₁| |τ₂|, hx.2]⟩

/-- On `intervalDomain μ`, the identity function is integrable under `residualIntervalMeasure`. -/
theorem integrable_id_residualIntervalMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {τ₁ τ₂ : ℝ} (h : (τ₁, τ₂) ∈ intervalDomain μ) :
    Integrable (id : ℝ → ℝ) (residualIntervalMeasure μ τ₁ τ₂) := by
  let _ : IsProbabilityMeasure (truncIntervalMeasure μ τ₁ τ₂) :=
    isProbabilityMeasure_truncIntervalMeasure h
  rw [residualIntervalMeasure_def]
  exact (integrable_map_measure measurable_id.aestronglyMeasurable
    (measurable_id'.sub_const τ₁).aemeasurable).mpr
    ((integrable_id_truncIntervalMeasure h).sub (integrable_const τ₁))

/-- Eq (8): $m_{X,1}(\tau_1, \tau_2) = \int_{\tau_1}^{\tau_2}
\frac{\overline{F}_X(x) - \overline{F}_X(\tau_2)}{\overline{F}_X(\tau_1) - \overline{F}_X(\tau_2)}
\,dx$. -/
theorem dtMrl_eq_integral_ratio {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {τ₁ τ₂ : ℝ} (h : (τ₁, τ₂) ∈ intervalDomain μ) :
    dtMrl μ τ₁ τ₂ = ∫ x in Set.Ioc τ₁ τ₂,
      (survivalFun μ x - survivalFun μ τ₂) / (survivalFun μ τ₁ - survivalFun μ τ₂) := by
  let ν := residualIntervalMeasure μ τ₁ τ₂
  let _ : IsProbabilityMeasure ν := isProbabilityMeasure_residualIntervalMeasure h
  have hlt : τ₁ < τ₂ := lt_of_mem_intervalDomain h
  have hIio : ν (Set.Iio 0) = 0 := by
    dsimp only [ν]
    rw [residualIntervalMeasure_def, Measure.map_apply (measurable_id'.sub_const τ₁)
      measurableSet_Iio, truncIntervalMeasure_def, ProbabilityTheory.cond_apply measurableSet_Ioc]
    have hemp : Set.Ioc τ₁ τ₂ ∩ (fun x ↦ x - τ₁) ⁻¹' Set.Iio 0 = ∅ := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_preimage, Set.mem_Iio,
        Set.mem_empty_iff_false, iff_false, not_and]; intro hx hsub; linarith
    rw [hemp, measure_empty, mul_zero]
  have hzero : IntegrableOn (survivalFun ν) (Set.Ioi (τ₂ - τ₁)) ∧
      ∫ x in Set.Ioi (τ₂ - τ₁), survivalFun ν x = 0 := by
    have h0 : ∀ x ∈ Set.Ioi (τ₂ - τ₁), survivalFun ν x = 0 := fun x hx ↦ by
      rw [survivalFun_residualIntervalMeasure h x, survivalFun_truncIntervalMeasure h (x + τ₁),
        ite_eq_right (not_le.mpr (by linarith [mem_Ioi.mp hx])),
        ite_eq_left (by linarith [mem_Ioi.mp hx])]
    exact ⟨(integrableOn_zero (μ := volume) (s := Set.Ioi (τ₂ - τ₁))).congr_fun
      (fun x hx ↦ (h0 x hx).symm) measurableSet_Ioi, setIntegral_eq_zero_of_forall_eq_zero h0⟩
  have hsub : Set.Ioi (0 : ℝ) = Set.Ioc 0 (τ₂ - τ₁) ∪ Set.Ioi (τ₂ - τ₁) :=
    (Set.Ioc_union_Ioi_eq_Ioi (sub_nonneg.mpr hlt.le)).symm
  rw [dtMrl_def, ← integral_survivalFun_Ioi_zero_eq_integral hIio
      (integrable_id_residualIntervalMeasure h),
    hsub, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (integrableOn_survivalFun_Ioc ν 0 (τ₂ - τ₁)) hzero.1, hzero.2, add_zero,
    ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc,
    ← integral_add_right_eq_self _ (-τ₁)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  by_cases hx : x ∈ Set.Ioc τ₁ τ₂
  · have hx' : x - τ₁ ∈ Set.Ioc 0 (τ₂ - τ₁) := ⟨sub_pos.mpr hx.1, sub_le_sub_right hx.2 τ₁⟩
    rw [show x + -τ₁ = x - τ₁ by ring, Set.indicator_of_mem hx', Set.indicator_of_mem hx,
      survivalFun_residualIntervalMeasure_of_mem_Icc h ⟨hx'.1.le, hx'.2⟩, sub_add_cancel]
  · have hx' : x - τ₁ ∉ Set.Ioc 0 (τ₂ - τ₁) := fun hm ↦ hx ⟨by linarith [hm.1], by linarith [hm.2]⟩
    rw [show x + -τ₁ = x - τ₁ by ring, Set.indicator_of_notMem hx', Set.indicator_of_notMem hx]

/-- Eq (7): $m_{X,1}(\tau_1, \tau_2) = (\int_{\tau_1}^{\tau_2} \overline{F}_X(x)\,dx -
(\tau_2 - \tau_1)\overline{F}_X(\tau_2)) / (\overline{F}_X(\tau_1) - \overline{F}_X(\tau_2))$. -/
theorem dtMrl_eq_integral_survivalFun_sub {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {τ₁ τ₂ : ℝ} (h : (τ₁, τ₂) ∈ intervalDomain μ) :
    dtMrl μ τ₁ τ₂ =
      ((∫ x in Set.Ioc τ₁ τ₂, survivalFun μ x) - (τ₂ - τ₁) * survivalFun μ τ₂) /
        (survivalFun μ τ₁ - survivalFun μ τ₂) := by
  have hlt := (lt_of_mem_intervalDomain h).le
  rw [dtMrl_eq_integral_ratio h, integral_div,
    integral_sub (integrableOn_survivalFun_Ioc μ τ₁ τ₂)
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))]
  simp [Real.volume_real_Ioc_of_le hlt]

/-- On `intervalDomain μ`, `dtMrl μ τ₁ τ₂` is strictly positive for any probability measure. -/
theorem dtMrl_pos {μ : Measure ℝ} [IsProbabilityMeasure μ] {τ₁ τ₂ : ℝ}
    (h : (τ₁, τ₂) ∈ intervalDomain μ) : 0 < dtMrl μ τ₁ τ₂ := by
  have hden := survivalFun_sub_pos_of_mem_intervalDomain h
  have hlt := lt_of_mem_intervalDomain h
  obtain ⟨b₀, hb₀, hb₀Icc⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp
    (rightContinuous_survivalFun μ τ₁ (Ioi_mem_nhds (survivalFun_lt_of_mem_intervalDomain h)))
  set b := min τ₂ b₀
  have hτ₁b : τ₁ < b := lt_min hlt hb₀
  let g : ℝ → ℝ := fun x ↦
    (survivalFun μ x - survivalFun μ τ₂) / (survivalFun μ τ₁ - survivalFun μ τ₂)
  have hg_int : IntegrableOn g (Set.Ioc τ₁ τ₂) :=
    ((integrableOn_survivalFun_Ioc μ τ₁ τ₂).sub
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))).div_const _
  have hIoc_sub : Set.Ioc τ₁ b ⊆ Set.Ioc τ₁ τ₂ := Set.Ioc_subset_Ioc_right (min_le_left _ _)
  have hpos_int : 0 < ∫ x in Set.Ioc τ₁ b, g x := by
    have hconst_int : 0 < ∫ x in Set.Ioc τ₁ b,
        ((survivalFun μ b - survivalFun μ τ₂) / (survivalFun μ τ₁ - survivalFun μ τ₂)) := by
      have hb_mem : b ∈ Set.Icc τ₁ b₀ := ⟨hτ₁b.le, min_le_right _ _⟩
      have hb_gt : survivalFun μ τ₂ < survivalFun μ b := hb₀Icc hb_mem
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hτ₁b.le]
      exact mul_pos (sub_pos.mpr hτ₁b) (div_pos (sub_pos.mpr hb_gt) hden)
    refine hconst_int.trans_le (setIntegral_mono_on
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) (hg_int.mono_set hIoc_sub)
      measurableSet_Ioc fun x hx ↦ ?_)
    exact div_le_div_of_nonneg_right (sub_le_sub_right (antitone_survivalFun μ hx.2) _) hden.le
  rw [dtMrl_eq_integral_ratio h]
  change 0 < ∫ x in Set.Ioc τ₁ τ₂, g x
  exact hpos_int.trans_le (setIntegral_mono_set hg_int
    (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦
      div_nonneg (sub_nonneg.mpr (antitone_survivalFun μ hx.2)) hden.le)
    (Eventually.of_forall hIoc_sub))

/-- Eq (10), first part: $\mu_X(\tau_1, \tau_2) = \tau_1 + m_{X,1}(\tau_1, \tau_2)$. -/
theorem dtMean_eq_add_dtMrl {μ : Measure ℝ} [IsProbabilityMeasure μ] {τ₁ τ₂ : ℝ}
    (h : (τ₁, τ₂) ∈ intervalDomain μ) : dtMean μ τ₁ τ₂ = τ₁ + dtMrl μ τ₁ τ₂ := by
  let _ : IsProbabilityMeasure (truncIntervalMeasure μ τ₁ τ₂) :=
    isProbabilityMeasure_truncIntervalMeasure h
  have hid : (fun x : ℝ ↦ x) = id := rfl
  rw [dtMean_def, dtMrl_def, residualIntervalMeasure_def,
    integral_map (measurable_id'.sub_const τ₁).aemeasurable measurable_id'.aestronglyMeasurable,
    show (fun x : ℝ ↦ x - τ₁) = fun x ↦ id x - τ₁ by rfl,
    integral_sub (integrable_id_truncIntervalMeasure h) (integrable_const τ₁)]
  simp [hid]

/-- Eq (10), second part: $\mu_X(\tau_1, \tau_2) = \tau_2 - m_{X,2}(\tau_1, \tau_2)$. -/
theorem dtMean_eq_sub_dtMpl {μ : Measure ℝ} [IsProbabilityMeasure μ] {τ₁ τ₂ : ℝ}
    (h : (τ₁, τ₂) ∈ intervalDomain μ) : dtMean μ τ₁ τ₂ = τ₂ - dtMpl μ τ₁ τ₂ := by
  let _ : IsProbabilityMeasure (truncIntervalMeasure μ τ₁ τ₂) :=
    isProbabilityMeasure_truncIntervalMeasure h
  have hid : (fun x : ℝ ↦ x) = id := rfl
  rw [dtMean_def, dtMpl_def, show (fun x : ℝ ↦ τ₂ - x) = fun x ↦ τ₂ - id x by rfl,
    integral_sub (integrable_const τ₂) (integrable_id_truncIntervalMeasure h)]
  simp [hid]

/-- Density integral formula for conditional expectation under `truncIntervalMeasure`. -/
theorem integral_truncIntervalMeasure_eq_density {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f φ : ℝ → ℝ} (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hfm : AEMeasurable f) (hnn : 0 ≤ᵐ[volume] f) {τ₁ τ₂ : ℝ}
    (h : (τ₁, τ₂) ∈ intervalDomain μ) :
    ∫ x, φ x ∂(truncIntervalMeasure μ τ₁ τ₂) =
      (∫ x in Set.Ioc τ₁ τ₂, φ x * f x) / (survivalFun μ τ₁ - survivalFun μ τ₂) := by
  have hden : μ.real (Set.Ioc τ₁ τ₂) = survivalFun μ τ₁ - survivalFun μ τ₂ := by
    rw [Measure.measureReal_Ioc_eq_cdf_sub μ (lt_of_mem_intervalDomain h).le,
      survivalFun_def, survivalFun_def]
    ring
  have hI : ∫ x in Set.Ioc τ₁ τ₂, φ x ∂μ = ∫ x in Set.Ioc τ₁ τ₂, φ x * f x := by
    rw [hμ, restrict_withDensity measurableSet_Ioc,
      TauCeti.Probability.integral_withDensity_ofReal hfm.restrict (ae_restrict_of_ae hnn)]
    exact setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ by rw [smul_eq_mul, mul_comm]
  rw [truncIntervalMeasure_def, ProbabilityTheory.cond, integral_smul_measure,
    show ((μ (Set.Ioc τ₁ τ₂))⁻¹).toReal = (μ.real (Set.Ioc τ₁ τ₂))⁻¹ by simp [measureReal_def],
    hden, hI, smul_eq_mul, inv_mul_eq_div]

/-- Density representation of `dtMrl` (Section 2). -/
theorem dtMrl_eq_density_integral {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hfm : AEMeasurable f) (hnn : 0 ≤ᵐ[volume] f) {τ₁ τ₂ : ℝ}
    (h : (τ₁, τ₂) ∈ intervalDomain μ) :
    dtMrl μ τ₁ τ₂ =
      (∫ x in Set.Ioc τ₁ τ₂, (x - τ₁) * f x) / (survivalFun μ τ₁ - survivalFun μ τ₂) := by
  let _ : IsProbabilityMeasure (truncIntervalMeasure μ τ₁ τ₂) :=
    isProbabilityMeasure_truncIntervalMeasure h
  have h1 := dtMean_eq_add_dtMrl h
  have h2 := integral_truncIntervalMeasure_eq_density (φ := fun x ↦ x - τ₁) hμ hfm hnn h
  rw [show (fun x : ℝ ↦ x - τ₁) = fun x ↦ id x - τ₁ by rfl,
    integral_sub (integrable_id_truncIntervalMeasure h) (integrable_const τ₁),
    integral_const, probReal_univ, one_smul] at h2
  rw [dtMean_def, show (fun x : ℝ ↦ x) = id by rfl] at h1
  linarith [h1, h2]

/-- Relation $m_{X,1}(\tau_1, \tau_2) + m_{X,2}(\tau_1, \tau_2) = \tau_2 - \tau_1$. -/
theorem dtMrl_add_dtMpl {μ : Measure ℝ} [IsProbabilityMeasure μ] {τ₁ τ₂ : ℝ}
    (h : (τ₁, τ₂) ∈ intervalDomain μ) : dtMrl μ τ₁ τ₂ + dtMpl μ τ₁ τ₂ = τ₂ - τ₁ := by
  linarith [dtMean_eq_add_dtMrl h, dtMean_eq_sub_dtMpl h]

/-- Derivative relation for $m_{X,1}(\cdot, \tau_2)$ at `t`:
$\frac{\partial}{\partial t} m_{X,1}(t, \tau_2) = h_{X,1}(t, \tau_2) m_{X,1}(t, \tau_2) - 1$. -/
theorem hasDerivAt_dtMrl_left {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ} {t τ₂ : ℝ}
    (h : (t, τ₂) ∈ intervalDomain μ) (hcont : ContinuousAt (cdf μ) t)
    (hderiv : HasDerivAt (cdf μ) (f t) t) :
    HasDerivAt (fun s ↦ dtMrl μ s τ₂) (genFailureRate μ f t τ₂ * dtMrl μ t τ₂ - 1) t := by
  have hden_ne : survivalFun μ t - survivalFun μ τ₂ ≠ 0 :=
    (survivalFun_sub_pos_of_mem_intervalDomain h).ne'
  have hev_dom : ∀ᶠ s in 𝓝 t, (s, τ₂) ∈ intervalDomain μ :=
    (hcont.eventually (Iio_mem_nhds (mem_intervalDomain_iff.mp h))).mono
      fun _ hs ↦ mem_intervalDomain_iff.mpr hs
  have hdt_eq : (fun s ↦ dtMrl μ s τ₂) =ᶠ[𝓝 t]
      fun s ↦ (∫ x in s..τ₂, (survivalFun μ x - survivalFun μ τ₂)) /
        (survivalFun μ s - survivalFun μ τ₂) := by
    refine hev_dom.mono fun s hs ↦ ?_
    dsimp only
    rw [dtMrl_eq_integral_ratio hs, integral_div,
      ← intervalIntegral.integral_of_le (lt_of_mem_intervalDomain hs).le]
  let g : ℝ → ℝ := fun x ↦ survivalFun μ x - survivalFun μ τ₂
  have hS_eq : (survivalFun μ : ℝ → ℝ) = fun s ↦ 1 - cdf μ s := funext (survivalFun_def μ)
  have hI_deriv : HasDerivAt (fun s ↦ ∫ x in s..τ₂, g x) (-g t) t := by
    have hg_meas : StronglyMeasurableAtFilter g (𝓝 t) volume :=
      ((measurable_survivalFun μ).sub_const _).stronglyMeasurable.stronglyMeasurableAtFilter
    have hg_cont : ContinuousAt g t := by
      dsimp only [g]; rw [hS_eq]
      exact (continuousAt_const.sub hcont).sub continuousAt_const
    have hg_int : IntervalIntegrable g volume t τ₂ :=
      ⟨(integrableOn_survivalFun_Ioc μ t τ₂).sub
          (integrableOn_const (hs := measure_Ioc_lt_top.ne)),
        (integrableOn_survivalFun_Ioc μ τ₂ t).sub
          (integrableOn_const (hs := measure_Ioc_lt_top.ne))⟩
    exact intervalIntegral.integral_hasDerivAt_left hg_int hg_meas hg_cont
  have hD_deriv : HasDerivAt (fun s ↦ survivalFun μ s - survivalFun μ τ₂) (-f t) t := by
    have heq : (fun s ↦ survivalFun μ s - survivalFun μ τ₂) =
        fun s ↦ (1 - cdf μ s) - survivalFun μ τ₂ := by rw [hS_eq]
    rw [heq]
    exact ((hasDerivAt_const t (1 : ℝ)).sub hderiv).sub_const _ |>.congr_deriv (by ring)
  have hdiv := hI_deriv.div hD_deriv hden_ne
  refine (hdiv.congr_of_eventuallyEq hdt_eq).congr_deriv ?_
  have hval : (∫ x in t..τ₂, g x) / (survivalFun μ t - survivalFun μ τ₂) = dtMrl μ t τ₂ := by
    rw [intervalIntegral.integral_of_le (lt_of_mem_intervalDomain h).le,
      dtMrl_eq_integral_ratio h, integral_div]
  rw [genFailureRate_def, ← hval]
  dsimp only [g]
  field_simp [hden_ne]
  ring

/-- Eq (9): $h_{X,1}(\tau_1, \tau_2) =
(1 + \frac{\partial m_{X,1}(\tau_1, \tau_2)}{\partial \tau_1}) / m_{X,1}(\tau_1, \tau_2)$. -/
theorem genFailureRate_eq_one_add_deriv_dtMrl_div {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} {τ₁ τ₂ : ℝ} (h : (τ₁, τ₂) ∈ intervalDomain μ)
    (hcont : ContinuousAt (cdf μ) τ₁) (hderiv : HasDerivAt (cdf μ) (f τ₁) τ₁) :
    genFailureRate μ f τ₁ τ₂ =
      (1 + deriv (fun s ↦ dtMrl μ s τ₂) τ₁) / dtMrl μ τ₁ τ₂ := by
  rw [(hasDerivAt_dtMrl_left h hcont hderiv).deriv]
  have hm_ne : dtMrl μ τ₁ τ₂ ≠ 0 := (dtMrl_pos h).ne'
  field_simp [hm_ne]
  ring

end Section2Measures

end Papers.arxiv_2603_16037
