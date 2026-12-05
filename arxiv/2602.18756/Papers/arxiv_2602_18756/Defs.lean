module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jieming Kong, Karthyek Murthy, "Multiunit
   I.I.D. Prophet Inequalities via Extreme Value Asymptotics", arXiv:2602.18756v2,
   https://arxiv.org/abs/2602.18756v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.ExtremeValue.MaxStability
public import PaperLib.Statistics.Survival.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.CDF
public import TauCeti.Data.Fin.Tuple.OrderStatistic
public import TauCeti.Probability.Distributions.GeneralizedExtremeValue.Basic
public import TauCeti.Probability.Quantile

import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Core Definitions for Multiunit I.I.D. Prophet Inequalities

Core mathematical objects for the multiunit i.i.d. prophet inequality and its comparison against
the certainty-equivalent (CE) heuristic in the extreme-value regime (`arXiv:2602.18756v2`).

## Main declarations

- `Papers.arxiv_2602_18756.dpValue`, `Papers.arxiv_2602_18756.dpThreshold`,
  `Papers.arxiv_2602_18756.dpStepObj`: optimal dynamic-programming value function `V^{dp}(t, j)`
  and threshold `τ_{t, j} = V^{dp}(t - 1, j) - V^{dp}(t - 1, j - 1)`.
- `Papers.arxiv_2602_18756.ceValue`, `Papers.arxiv_2602_18756.ceThreshold`: certainty-equivalent
  value function `V^{ce}(t, j)` and quantile threshold `F^←(1 - j / t)`.
- `Papers.arxiv_2602_18756.prophetSampleSum`, `Papers.arxiv_2602_18756.prophetValue`: sum of
  the top `k` order statistics and prophet expected reward `μ_{n, k}`.
- `Papers.arxiv_2602_18756.dpStep`, `Papers.arxiv_2602_18756.dpSeq`,
  `Papers.arxiv_2602_18756.dpScaleSeq`, `Papers.arxiv_2602_18756.ceSeq`: recursive limit
  sequences `{v_k}` and `{w_k}`.
- `Papers.arxiv_2602_18756.dpFormula`, `Papers.arxiv_2602_18756.ceFormula`,
  `Papers.arxiv_2602_18756.dpACR`, `Papers.arxiv_2602_18756.ceACR`: asymptotic competitive
  ratios for the optimal dynamic program and CE heuristic.
- `Papers.arxiv_2602_18756.evtQuantile`, `Papers.arxiv_2602_18756.gumbelScale`: upper
  quantile `U(t) = F^←(1 - 1/t)` and Gumbel scale `a(t) = U(e t) - U(t)`.
- `Papers.arxiv_2602_18756.competitionComplexity`,
  `Papers.arxiv_2602_18756.quantileCompetitionComplexity`: large-market competition complexity
  `C^π_k(F)` and its quantile formulation.

## Source correspondence

Corresponds to `Main.tex` (`arXiv:2602.18756v2`):
- Section 2: extreme-value condition via
  `ProbabilityTheory.InMaxDomainOfAttraction μ`
  `(TauCeti.Probability.generalizedExtremeValueMeasure 0 1 γ)`.
- Section 3: `dpValue`,
  `dpThreshold`, `prophetSampleSum`, `prophetValue`, `dpSeq`, `dpACR`.
- Section 4: `ceThreshold`, `ceValue`, `ceACR`.
- Section 6: `dpScaleSeq`, `ceSeq`, `evtQuantile`, `gumbelScale`.
- Section 7: `competitionComplexity`,
  `quantileCompetitionComplexity`.
-/

public section

namespace Papers.arxiv_2602_18756

open MeasureTheory ProbabilityTheory Filter Topology

/-! ### 1. Dynamic Program, CE Heuristic, and Prophet Value Functions -/

/-- One-step Bellman objective of a threshold `τ` given continuation values `vSame` (on reject)
and `vDec` (on accept), corresponding to
`(E[X | X ≥ τ] + vDec) P(X ≥ τ) + vSame P(X < τ)`. -/
noncomputable def dpStepObj (μ : Measure ℝ) (vSame vDec τ : ℝ) : ℝ :=
  (∫ x in Set.Ici τ, x ∂μ) + μ.real (Set.Ici τ) * vDec + μ.real (Set.Iio τ) * vSame

theorem dpStepObj_def (μ : Measure ℝ) (vSame vDec τ : ℝ) :
    dpStepObj μ vSame vDec τ =
      (∫ x in Set.Ici τ, x ∂μ) + μ.real (Set.Ici τ) * vDec + μ.real (Set.Iio τ) * vSame := by
  rfl

/-- Optimal dynamic-programming value function `V^{dp}(t, j)` for `t` remaining i.i.d. arrivals
from `μ` and `j` remaining selections. -/
noncomputable def dpValue (μ : Measure ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | _, 0 => 0
  | t + 1, j + 1 =>
      dpValue μ t (j + 1) + ∫ x, max (x - (dpValue μ t (j + 1) - dpValue μ t j)) 0 ∂μ

@[simp]
theorem dpValue_zero_left (μ : Measure ℝ) (j : ℕ) : dpValue μ 0 j = 0 := by
  cases j <;> rfl

@[simp]
theorem dpValue_zero_right (μ : Measure ℝ) (t : ℕ) : dpValue μ t 0 = 0 := by
  cases t <;> rfl

theorem dpValue_succ_succ (μ : Measure ℝ) (t j : ℕ) :
    dpValue μ (t + 1) (j + 1) =
      dpValue μ t (j + 1) + ∫ x, max (x - (dpValue μ t (j + 1) - dpValue μ t j)) 0 ∂μ := by
  rfl

/-- Optimal dynamic-programming acceptance threshold `τ_{t, j} = V^{dp}(t-1, j) - V^{dp}(t-1, j-1)`.
-/
noncomputable def dpThreshold (μ : Measure ℝ) (t j : ℕ) : ℝ :=
  dpValue μ (t - 1) j - dpValue μ (t - 1) (j - 1)

theorem dpThreshold_def (μ : Measure ℝ) (t j : ℕ) :
    dpThreshold μ t j = dpValue μ (t - 1) j - dpValue μ (t - 1) (j - 1) := by
  rfl

@[simp]
theorem dpThreshold_zero_left (μ : Measure ℝ) (j : ℕ) : dpThreshold μ 0 j = 0 := by
  simp [dpThreshold]

@[simp]
theorem dpThreshold_zero_right (μ : Measure ℝ) (t : ℕ) : dpThreshold μ t 0 = 0 := by
  simp [dpThreshold]

theorem dpThreshold_succ_succ (μ : Measure ℝ) (t j : ℕ) :
    dpThreshold μ (t + 1) (j + 1) = dpValue μ t (j + 1) - dpValue μ t j := by
  rfl

/-- Certainty-equivalent (CE) acceptance threshold `τ^{CE}_{t, j} = F^←(1 - j / t)`. -/
noncomputable def ceThreshold (μ : Measure ℝ) (t j : ℕ) : ℝ :=
  μ.quantile (1 - (j : ℝ) / (t : ℝ))

theorem ceThreshold_def (μ : Measure ℝ) (t j : ℕ) :
    ceThreshold μ t j = μ.quantile (1 - (j : ℝ) / (t : ℝ)) := by
  rfl

/-- Expected reward `V^{ce}(t, j)` of the certainty-equivalent (CE) heuristic with `t` remaining
arrivals and `j` remaining selections. -/
noncomputable def ceValue (μ : Measure ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | _, 0 => 0
  | t + 1, j + 1 =>
      let q := ceThreshold μ (t + 1) (j + 1)
      (∫ x in Set.Ici q, x ∂μ) + μ.real (Set.Ici q) * ceValue μ t j +
        μ.real (Set.Iio q) * ceValue μ t (j + 1)

@[simp]
theorem ceValue_zero_left (μ : Measure ℝ) (j : ℕ) : ceValue μ 0 j = 0 := by
  cases j <;> rfl

@[simp]
theorem ceValue_zero_right (μ : Measure ℝ) (t : ℕ) : ceValue μ t 0 = 0 := by
  cases t <;> rfl

theorem ceValue_succ_succ (μ : Measure ℝ) (t j : ℕ) :
    ceValue μ (t + 1) (j + 1) =
      let q := ceThreshold μ (t + 1) (j + 1)
      (∫ x in Set.Ici q, x ∂μ) + μ.real (Set.Ici q) * ceValue μ t j +
        μ.real (Set.Iio q) * ceValue μ t (j + 1) := by
  rfl

/-- Sum of the top `min k n` order statistics of a sample `x : Fin n → ℝ`. -/
noncomputable def prophetSampleSum (n k : ℕ) (x : Fin n → ℝ) : ℝ :=
  ∑ j : Fin (min k n),
    TauCeti.orderStatistic ⟨n - 1 - j, by have := j.isLt; omega⟩ x

theorem prophetSampleSum_def (n k : ℕ) (x : Fin n → ℝ) :
    prophetSampleSum n k x =
      ∑ j : Fin (min k n),
        TauCeti.orderStatistic ⟨n - 1 - j, by have := j.isLt; omega⟩ x := by
  rfl

@[simp]
theorem prophetSampleSum_zero_left (k : ℕ) (x : Fin 0 → ℝ) : prophetSampleSum 0 k x = 0 := by
  simp [prophetSampleSum]

@[simp]
theorem prophetSampleSum_zero_right (n : ℕ) (x : Fin n → ℝ) : prophetSampleSum n 0 x = 0 := by
  simp [prophetSampleSum]

/-- Prophet's expected reward `μ_{n, k}` for `n` i.i.d. draws from `μ` and budget `k`. -/
noncomputable def prophetValue (μ : Measure ℝ) (n k : ℕ) : ℝ :=
  ∫ x, prophetSampleSum n k x ∂(Measure.pi fun _ : Fin n ↦ μ)

theorem prophetValue_def (μ : Measure ℝ) (n k : ℕ) :
    prophetValue μ n k = ∫ x, prophetSampleSum n k x ∂(Measure.pi fun _ : Fin n ↦ μ) := by
  rfl

@[simp]
theorem prophetValue_zero_left (μ : Measure ℝ) (k : ℕ) : prophetValue μ 0 k = 0 := by
  simp [prophetValue]

@[simp]
theorem prophetValue_zero_right (μ : Measure ℝ) (n : ℕ) : prophetValue μ n 0 = 0 := by
  simp [prophetValue]

/-! ### 2. Basic Nonnegativity and Monotonicity Between DP and CE -/

theorem dpValue_nonneg (μ : Measure ℝ) (t j : ℕ) : 0 ≤ dpValue μ t j := by
  induction t generalizing j with
  | zero => simp
  | succ t ih =>
      cases j with
      | zero => simp
      | succ j =>
          rw [dpValue_succ_succ]
          exact add_nonneg (ih (j + 1)) (integral_nonneg fun _ ↦ le_max_right _ _)

theorem ceValue_nonneg (μ : Measure ℝ) (hμ0 : μ (Set.Iio 0) = 0) (t j : ℕ) :
    0 ≤ ceValue μ t j := by
  induction t generalizing j with
  | zero => simp
  | succ t ih =>
      cases j with
      | zero => simp
      | succ j =>
          rw [ceValue_succ_succ]
          dsimp only
          have hnn : 0 ≤ᵐ[μ] (fun x : ℝ ↦ x) := by
            rw [EventuallyLE, ae_iff]
            convert hμ0 using 2
            ext x; simp
          have hI : 0 ≤ ∫ x in Set.Ici (ceThreshold μ (t + 1) (j + 1)), x ∂μ :=
            setIntegral_nonneg_of_ae hnn
          exact add_nonneg (add_nonneg hI (mul_nonneg measureReal_nonneg (ih j)))
            (mul_nonneg measureReal_nonneg (ih (j + 1)))

theorem dpStepObj_eq_add_setIntegral (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable id μ) (vSame vDec τ : ℝ) :
    dpStepObj μ vSame vDec τ = vSame + ∫ x in Set.Ici τ, (x - (vSame - vDec)) ∂μ := by
  rw [dpStepObj_def]
  have hpart : μ.real (Set.Ici τ) + μ.real (Set.Iio τ) = 1 := by
    have hdisj : Disjoint (Set.Ici τ) (Set.Iio τ) :=
      Set.disjoint_iff.mpr fun _ ⟨hx1, hx2⟩ ↦ not_lt_of_ge hx1 hx2
    have hunion : Set.Ici τ ∪ Set.Iio τ = Set.univ := by ext x; simp
    rw [← measureReal_union hdisj measurableSet_Iio, hunion, probReal_univ]
  have hint_set : IntegrableOn (fun x : ℝ ↦ x) (Set.Ici τ) μ := hint.integrableOn
  have hconst : IntegrableOn (fun _ : ℝ ↦ vSame - vDec) (Set.Ici τ) μ := integrableOn_const
  rw [integral_sub hint_set hconst, setIntegral_const, smul_eq_mul]
  have hs : μ.real (Set.Iio τ) = 1 - μ.real (Set.Ici τ) := by linarith
  rw [hs]
  ring

theorem dpStepObj_le_dpValue_step (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable id μ) (vSame vDec τ : ℝ) :
    dpStepObj μ vSame vDec τ ≤ vSame + ∫ x, max (x - (vSame - vDec)) 0 ∂μ := by
  rw [dpStepObj_eq_add_setIntegral μ hint vSame vDec τ]
  gcongr
  have hint_pos : Integrable (fun x : ℝ ↦ max (x - (vSame - vDec)) 0) μ :=
    (hint.sub (integrable_const (vSame - vDec))).sup (integrable_const 0)
  calc
    ∫ x in Set.Ici τ, (x - (vSame - vDec)) ∂μ
      ≤ ∫ x in Set.Ici τ, max (x - (vSame - vDec)) 0 ∂μ := by
        refine setIntegral_mono_on (hint.integrableOn.sub integrableOn_const)
          hint_pos.integrableOn measurableSet_Ici fun x _ ↦ le_max_left _ _
    _ ≤ ∫ x, max (x - (vSame - vDec)) 0 ∂μ :=
        setIntegral_le_integral hint_pos (ae_of_all _ fun _ ↦ le_max_right _ _)

theorem ceValue_le_dpValue (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable id μ) (t j : ℕ) : ceValue μ t j ≤ dpValue μ t j := by
  induction t generalizing j with
  | zero => simp
  | succ t ih =>
      cases j with
      | zero => simp
      | succ j =>
          rw [ceValue_succ_succ, dpValue_succ_succ]
          dsimp only
          have h1 :
              (∫ x in Set.Ici (ceThreshold μ (t + 1) (j + 1)), x ∂μ) +
                μ.real (Set.Ici (ceThreshold μ (t + 1) (j + 1))) * ceValue μ t j +
                μ.real (Set.Iio (ceThreshold μ (t + 1) (j + 1))) * ceValue μ t (j + 1) ≤
              dpStepObj μ (dpValue μ t (j + 1)) (dpValue μ t j)
                (ceThreshold μ (t + 1) (j + 1)) := by
            rw [dpStepObj_def]
            gcongr
            · exact ih j
            · exact ih (j + 1)
          exact h1.trans (dpStepObj_le_dpValue_step μ hint _ _ _)

/-! ### 3. Limit Sequences `{v_k}`, `{w_k}`, and Asymptotic Competitive Ratios -/

private noncomputable def dpStepPoly (γ v x : ℝ) : ℝ :=
  x ^ (1 / γ) + v * x ^ (1 / γ - 1) - 1

private theorem exists_unique_dpStep_frechet {γ v : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hv : 0 < v) : ∃! x : ℝ, 0 < x ∧ dpStepPoly γ v x = 0 := by
  have hexp1 : 1 < 1 / γ := one_lt_one_div hγ0 hγ1
  have hexp2 : 0 < 1 / γ - 1 := sub_pos.mpr hexp1
  have hcont : ContinuousOn (dpStepPoly γ v) (Set.Ici 0) := by
    refine ContinuousOn.sub (ContinuousOn.add ?_ ?_) continuousOn_const
    · exact ContinuousOn.rpow_const continuousOn_id (fun _ _ ↦ Or.inr (zero_lt_one.trans hexp1).le)
    · exact continuousOn_const.mul
        (ContinuousOn.rpow_const continuousOn_id (fun _ _ ↦ Or.inr hexp2.le))
  have hf0 : dpStepPoly γ v 0 = -1 := by
    have h01 : (1 / γ) ≠ 0 := (zero_lt_one.trans hexp1).ne'
    rw [dpStepPoly, Real.zero_rpow h01, Real.zero_rpow hexp2.ne', mul_zero, add_zero, zero_sub]
  have hf1 : dpStepPoly γ v 1 = v := by
    simp [dpStepPoly]
  have hmem : (0 : ℝ) ∈ Set.Icc (dpStepPoly γ v 0) (dpStepPoly γ v 1) := by
    rw [hf0, hf1]; exact ⟨by linarith, hv.le⟩
  obtain ⟨x, hx_mem, hfx⟩ :=
    intermediate_value_Icc zero_le_one (hcont.mono (Set.Icc_subset_Ici_self)) hmem
  have hx_pos : 0 < x := by
    rcases eq_or_lt_of_le hx_mem.1 with h0 | hpos
    · rw [← h0, hf0] at hfx; linarith
    · exact hpos
  have hstrict : StrictMonoOn (dpStepPoly γ v) (Set.Ioi 0) := by
    intro a ha b hb hab
    dsimp only [dpStepPoly]
    have ha' : 0 ≤ a := ha.le
    have h1 : a ^ (1 / γ) < b ^ (1 / γ) :=
      Real.rpow_lt_rpow ha' hab (zero_lt_one.trans hexp1)
    have h2 : a ^ (1 / γ - 1) < b ^ (1 / γ - 1) := Real.rpow_lt_rpow ha' hab hexp2
    linarith [mul_lt_mul_of_pos_left h2 hv]
  refine ⟨x, ⟨hx_pos, hfx⟩, fun y ⟨hy_pos, hfy⟩ ↦ ?_⟩
  rcases lt_trichotomy y x with hlt | heq | hgt
  · exact absurd (hfy.trans hfx.symm) (hstrict hy_pos hx_pos hlt).ne
  · exact heq
  · exact absurd (hfx.trans hfy.symm) (hstrict hx_pos hy_pos hgt).ne

private theorem exists_unique_dpStep_weibull {γ v : ℝ} (hγ : γ < 0) (hv : 0 < v) :
    ∃! x : ℝ, 0 < x ∧ dpStepPoly γ v x = 0 := by
  have hexp1 : 1 / γ < 0 := div_neg_of_pos_of_neg one_pos hγ
  have hexp2 : 1 / γ - 1 < 0 := by linarith
  have hcont : ContinuousOn (dpStepPoly γ v) (Set.Ioi 0) := by
    refine ContinuousOn.sub (ContinuousOn.add ?_ ?_) continuousOn_const
    · exact ContinuousOn.rpow_const continuousOn_id (fun _ hx ↦ Or.inl (ne_of_gt hx))
    · exact continuousOn_const.mul
        (ContinuousOn.rpow_const continuousOn_id (fun _ hx ↦ Or.inl (ne_of_gt hx)))
  have hlim : Tendsto (dpStepPoly γ v) atTop (𝓝 (-1)) := by
    have h1 : Tendsto (fun x : ℝ ↦ x ^ (1 / γ)) atTop (𝓝 0) := by
      simpa using tendsto_rpow_neg_atTop (neg_pos.mpr hexp1)
    have h2 : Tendsto (fun x : ℝ ↦ x ^ (1 / γ - 1)) atTop (𝓝 0) := by
      simpa using tendsto_rpow_neg_atTop (neg_pos.mpr hexp2)
    have h3 : Tendsto (fun x : ℝ ↦ x ^ (1 / γ) + v * x ^ (1 / γ - 1) - 1) atTop (𝓝 (-1)) := by
      simpa only [mul_zero, add_zero, zero_sub] using (h1.add (h2.const_mul v)).sub_const 1
    exact h3
  obtain ⟨M, hM1, hM⟩ : ∃ M : ℝ, 1 ≤ M ∧ dpStepPoly γ v M < 0 := by
    obtain ⟨N, hN⟩ :=
      eventually_atTop.mp (hlim.eventually (gt_mem_nhds (by norm_num : (-1 : ℝ) < 0)))
    exact ⟨max N 1, le_max_right _ _, hN _ (le_max_left _ _)⟩
  have hf1 : dpStepPoly γ v 1 = v := by simp [dpStepPoly]
  have hmem : (0 : ℝ) ∈ Set.Icc (dpStepPoly γ v M) (dpStepPoly γ v 1) :=
    ⟨hM.le, by rw [hf1]; exact hv.le⟩
  obtain ⟨x, hx_mem, hfx⟩ := intermediate_value_Icc' hM1
    (hcont.mono (fun _ hz ↦ zero_lt_one.trans_le hz.1)) hmem
  have hx_pos : 0 < x := zero_lt_one.trans_le hx_mem.1
  have hstrict : StrictAntiOn (dpStepPoly γ v) (Set.Ioi 0) := by
    intro a ha b hb hab
    dsimp only [dpStepPoly]
    have h1 : b ^ (1 / γ) < a ^ (1 / γ) :=
      Real.rpow_lt_rpow_of_neg ha hab hexp1
    have h2 : b ^ (1 / γ - 1) < a ^ (1 / γ - 1) :=
      Real.rpow_lt_rpow_of_neg ha hab hexp2
    linarith [mul_lt_mul_of_pos_left h2 hv]
  refine ⟨x, ⟨hx_pos, hfx⟩, fun y ⟨hy_pos, hfy⟩ ↦ ?_⟩
  rcases lt_trichotomy y x with hlt | heq | hgt
  · exact absurd (hfy.trans hfx.symm) (hstrict hy_pos hx_pos hlt).ne'
  · exact heq
  · exact absurd (hfx.trans hfy.symm) (hstrict hx_pos hy_pos hgt).ne'

theorem exists_unique_dpStep {γ v : ℝ} (hγ_lt : γ < 1) (hγ_ne : γ ≠ 0) (hv : 0 < v) :
    ∃! x : ℝ, 0 < x ∧ x ^ (1 / γ) + v * x ^ (1 / γ - 1) - 1 = 0 := by
  rcases lt_or_gt_of_ne hγ_ne with hneg | hpos
  · exact exists_unique_dpStep_weibull hneg hv
  · exact exists_unique_dpStep_frechet hpos hγ_lt hv

/-- Increment `x = v_k - v_{k-1}` solving `x^{1/γ} + v_{k-1} x^{1/γ - 1} - 1 = 0` for `γ < 1`,
`γ ≠ 0`, and `0 < v_{k-1}` (and `0` outside this domain). -/
noncomputable def dpStep (γ v : ℝ) : ℝ :=
  if h : γ < 1 ∧ γ ≠ 0 ∧ 0 < v then
    Classical.choose (exists_unique_dpStep h.1 h.2.1 h.2.2).exists
  else 0

theorem dpStep_pos {γ v : ℝ} (hγ_lt : γ < 1) (hγ_ne : γ ≠ 0) (hv : 0 < v) :
    0 < dpStep γ v := by
  have h : γ < 1 ∧ γ ≠ 0 ∧ 0 < v := ⟨hγ_lt, hγ_ne, hv⟩
  rw [dpStep, dite_eq_left h]
  exact (Classical.choose_spec (exists_unique_dpStep h.1 h.2.1 h.2.2).exists).1

theorem dpStep_eq {γ v : ℝ} (hγ_lt : γ < 1) (hγ_ne : γ ≠ 0) (hv : 0 < v) :
    dpStep γ v ^ (1 / γ) + v * dpStep γ v ^ (1 / γ - 1) - 1 = 0 := by
  have h : γ < 1 ∧ γ ≠ 0 ∧ 0 < v := ⟨hγ_lt, hγ_ne, hv⟩
  rw [dpStep, dite_eq_left h]
  exact (Classical.choose_spec (exists_unique_dpStep h.1 h.2.1 h.2.2).exists).2

theorem dpStep_unique {γ v x : ℝ} (hγ_lt : γ < 1) (hγ_ne : γ ≠ 0) (hv : 0 < v)
    (hx : 0 < x) (heq : x ^ (1 / γ) + v * x ^ (1 / γ - 1) - 1 = 0) :
    x = dpStep γ v := by
  have h : γ < 1 ∧ γ ≠ 0 ∧ 0 < v := ⟨hγ_lt, hγ_ne, hv⟩
  rw [dpStep, dite_eq_left h]
  exact (exists_unique_dpStep h.1 h.2.1 h.2.2).unique ⟨hx, heq⟩
    (Classical.choose_spec (exists_unique_dpStep h.1 h.2.1 h.2.2).exists)

theorem dpStep_rpow_mul_add {γ v : ℝ} (hγ_lt : γ < 1) (hγ_ne : γ ≠ 0) (hv : 0 < v) :
    dpStep γ v ^ (1 / γ - 1) * (v + dpStep γ v) = 1 := by
  have hx : 0 < dpStep γ v := dpStep_pos hγ_lt hγ_ne hv
  have heq := dpStep_eq hγ_lt hγ_ne hv
  have hsplit : dpStep γ v ^ (1 / γ) = dpStep γ v * dpStep γ v ^ (1 / γ - 1) := by
    rw [← Real.rpow_one_add' hx.le (by ring_nf; exact inv_ne_zero hγ_ne)]
    congr 1; ring
  linarith

theorem dpStep_eq_add_rpow_neg {γ v : ℝ} (hγ_lt : γ < 1) (hγ_ne : γ ≠ 0) (hv : 0 < v) :
    dpStep γ v = (v + dpStep γ v) ^ (-γ / (1 - γ)) := by
  have hx : 0 < dpStep γ v := dpStep_pos hγ_lt hγ_ne hv
  have hsum : 0 < v + dpStep γ v := add_pos hv hx
  have hmul := dpStep_rpow_mul_add hγ_lt hγ_ne hv
  have h1γ : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ_lt.ne'
  have hpow : dpStep γ v ^ ((1 - γ) / γ) = (v + dpStep γ v)⁻¹ := by
    rw [show (1 - γ) / γ = 1 / γ - 1 by field_simp]
    exact eq_inv_of_mul_eq_one_left hmul
  calc
    dpStep γ v = (dpStep γ v ^ ((1 - γ) / γ)) ^ (γ / (1 - γ)) := by
      rw [← Real.rpow_mul hx.le,
        show ((1 - γ) / γ) * (γ / (1 - γ)) = 1 by field_simp [h1γ, hγ_ne], Real.rpow_one]
    _ = ((v + dpStep γ v)⁻¹) ^ (γ / (1 - γ)) := by rw [hpow]
    _ = (v + dpStep γ v) ^ (-γ / (1 - γ)) := by
      rw [Real.inv_rpow hsum.le, ← Real.rpow_neg hsum.le, neg_div]

/-- Recursive sequence `{v_k}` appearing in `thm:acr-dp`, `prop:dp-value-gamma-ge-0`, and
`prop:dp-value-gamma-le-0`, with `v_0 = 0`, `v_1 = 1`, and `v_k - v_{k-1} = dpStep γ v_{k-1}`
for `k ≥ 2`. -/
noncomputable def dpSeq (γ : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | k + 2 => dpSeq γ (k + 1) + dpStep γ (dpSeq γ (k + 1))

@[simp]
theorem dpSeq_zero (γ : ℝ) : dpSeq γ 0 = 0 := by rfl

@[simp]
theorem dpSeq_one (γ : ℝ) : dpSeq γ 1 = 1 := by rfl

theorem dpSeq_succ_succ (γ : ℝ) (k : ℕ) :
    dpSeq γ (k + 2) = dpSeq γ (k + 1) + dpStep γ (dpSeq γ (k + 1)) := by
  rfl

theorem dpSeq_pos {γ : ℝ} (hγ_lt : γ < 1) (hγ_ne : γ ≠ 0) :
    ∀ {k : ℕ}, 1 ≤ k → 0 < dpSeq γ k
  | 0, hk => absurd hk (by omega)
  | 1, _ => by simp
  | k + 2, _ => by
      have ih := dpSeq_pos hγ_lt hγ_ne (by omega : 1 ≤ k + 1)
      rw [dpSeq_succ_succ]
      exact add_pos ih (dpStep_pos hγ_lt hγ_ne ih)

theorem dpSeq_strictMono {γ : ℝ} (hγ_lt : γ < 1) (hγ_ne : γ ≠ 0) : StrictMono (dpSeq γ) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  cases k with
  | zero => simp
  | succ k =>
      rw [dpSeq_succ_succ]
      exact lt_add_of_pos_right _
        (dpStep_pos hγ_lt hγ_ne (dpSeq_pos hγ_lt hγ_ne (by omega)))

theorem dpSeq_diff_eq {γ : ℝ} (hγ_lt : γ < 1) (hγ_ne : γ ≠ 0) {k : ℕ} (hk : 1 ≤ k) :
    (dpSeq γ (k + 1) - dpSeq γ k) ^ (1 / γ) +
      dpSeq γ k * (dpSeq γ (k + 1) - dpSeq γ k) ^ (1 / γ - 1) - 1 = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [dpSeq_succ_succ, add_sub_cancel_left]
  exact dpStep_eq hγ_lt hγ_ne (dpSeq_pos hγ_lt hγ_ne (by omega))

theorem dpSeq_diff_eq_rpow_neg {γ : ℝ} (hγ_lt : γ < 1) (hγ_ne : γ ≠ 0) {k : ℕ} (hk : 1 ≤ k) :
    dpSeq γ (k + 1) - dpSeq γ k = dpSeq γ (k + 1) ^ (-γ / (1 - γ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [dpSeq_succ_succ, add_sub_cancel_left]
  exact dpStep_eq_add_rpow_neg hγ_lt hγ_ne (dpSeq_pos hγ_lt hγ_ne (by omega))

/-- Scaled DP limit sequence `g_k = v_k / (1 - γ)^γ` (`γ ∈ (0, 1)`) and
`h_k = v_k / (1 - γ)^γ` (`γ < 0`). -/
noncomputable def dpScaleSeq (γ : ℝ) (k : ℕ) : ℝ :=
  dpSeq γ k / (1 - γ) ^ γ

theorem dpScaleSeq_def (γ : ℝ) (k : ℕ) : dpScaleSeq γ k = dpSeq γ k / (1 - γ) ^ γ := by rfl

@[simp]
theorem dpScaleSeq_zero (γ : ℝ) : dpScaleSeq γ 0 = 0 := by
  simp [dpScaleSeq]

theorem dpScaleSeq_succ_eq {γ : ℝ} (hγ_lt : γ < 1) (hγ_ne : γ ≠ 0) {k : ℕ} (hk : 1 ≤ k) :
    dpScaleSeq γ (k + 1) =
      (1 - γ)⁻¹ * (dpScaleSeq γ (k + 1) - dpScaleSeq γ k) ^ (-(1 - γ) / γ) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ_lt
  have hvk : 0 < dpSeq γ (k + 1) := dpSeq_pos hγ_lt hγ_ne (by omega)
  have hdiff : 0 < dpSeq γ (k + 1) - dpSeq γ k :=
    sub_pos.mpr (dpSeq_strictMono hγ_lt hγ_ne (Nat.lt_succ_self k))
  have hpow := dpSeq_diff_eq_rpow_neg hγ_lt hγ_ne hk
  have hvk_eq : dpSeq γ (k + 1) = (dpSeq γ (k + 1) - dpSeq γ k) ^ (-(1 - γ) / γ) := by
    rw [hpow, ← Real.rpow_mul hvk.le]
    have hexp : (-γ / (1 - γ)) * (-(1 - γ) / γ) = 1 := by
      field_simp [h1γ.ne', hγ_ne]
    rw [hexp, Real.rpow_one]
  have h1pow : ((1 - γ) ^ γ) ^ (-(1 - γ) / γ) = ((1 - γ) ^ (1 - γ))⁻¹ := by
    rw [← Real.rpow_mul h1γ.le, mul_div_cancel₀ _ hγ_ne, Real.rpow_neg h1γ.le]
  have hrhs :
      (1 - γ)⁻¹ * ((dpSeq γ (k + 1) - dpSeq γ k) / (1 - γ) ^ γ) ^ (-(1 - γ) / γ) =
        dpSeq γ (k + 1) / (1 - γ) ^ γ := by
    rw [Real.div_rpow hdiff.le (Real.rpow_nonneg h1γ.le _), h1pow, div_inv_eq_mul, ← hvk_eq,
      Real.rpow_sub h1γ, Real.rpow_one]
    field_simp [h1γ.ne', (Real.rpow_pos_of_pos h1γ γ).ne']
  simpa only [dpScaleSeq_def, ← sub_div] using hrhs.symm

/-- Recursive sequence `{w_k}` for the certainty-equivalent (CE) heuristic with `w_0 = 0`,
`w_1 = (1 - γ^2)⁻¹`, and `w_k = k/(k+γ) w_{k-1} + 1/(k+γ) · k^{1-γ}/(1-γ)` for `k ≥ 2`. -/
noncomputable def ceSeq (γ : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 =>
      let r : ℝ := k + 1
      (r / (r + γ)) * ceSeq γ k + (1 / (r + γ)) * (r ^ (1 - γ) / (1 - γ))

@[simp]
theorem ceSeq_zero (γ : ℝ) : ceSeq γ 0 = 0 := by rfl

theorem ceSeq_succ (γ : ℝ) (k : ℕ) :
    ceSeq γ (k + 1) =
      (((k : ℝ) + 1) / ((k : ℝ) + 1 + γ)) * ceSeq γ k +
        (1 / ((k : ℝ) + 1 + γ)) * (((k : ℝ) + 1) ^ (1 - γ) / (1 - γ)) := by
  rfl

theorem ceSeq_one (γ : ℝ) : ceSeq γ 1 = (1 - γ ^ 2)⁻¹ := by
  rw [ceSeq_succ, ceSeq_zero]
  simp only [CharP.cast_eq_zero, zero_add, mul_zero, Real.one_rpow, one_div]
  rw [← mul_inv]
  congr 1
  ring

theorem ceSeq_pos {γ : ℝ} (hγ_lo : -1 < γ) (hγ_hi : γ < 1) :
    ∀ {k : ℕ}, 1 ≤ k → 0 < ceSeq γ k
  | 0, hk => absurd hk (by omega)
  | 1, _ => by
      rw [ceSeq_one, inv_pos]
      nlinarith
  | k + 2, _ => by
      have ih := ceSeq_pos hγ_lo hγ_hi (by omega : 1 ≤ k + 1)
      rw [ceSeq_succ]
      have h1 : (0 : ℝ) < (k + 1 : ℕ) + 1 := by positivity
      have h2 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) + 1 + γ := by push_cast; linarith
      have h3 : (0 : ℝ) < 1 - γ := sub_pos.mpr hγ_hi
      positivity

/-- Closed-form DP asymptotic competitive ratio expression on `γ ∈ (0, 1)`. -/
noncomputable def dpFormula (γ : ℝ) (k : ℕ) : ℝ :=
  (1 - γ) ^ (1 - γ) * dpSeq γ k * Real.Gamma k / Real.Gamma (k + 1 - γ)

theorem dpFormula_def (γ : ℝ) (k : ℕ) :
    dpFormula γ k = (1 - γ) ^ (1 - γ) * dpSeq γ k * Real.Gamma k / Real.Gamma (k + 1 - γ) := by
  rfl

/-- Closed-form CE asymptotic competitive ratio expression on `γ ∈ (0, 1)`. -/
noncomputable def ceFormula (γ : ℝ) (k : ℕ) : ℝ :=
  (Real.Gamma k * Real.Gamma (k + 1)) / (Real.Gamma (k + 1 - γ) * Real.Gamma (k + 1 + γ)) *
    ∑ r ∈ Finset.Icc 1 k, (Real.Gamma (r + γ) / Real.Gamma (r + 1)) * (r : ℝ) ^ (1 - γ)

theorem ceFormula_def (γ : ℝ) (k : ℕ) :
    ceFormula γ k =
      (Real.Gamma k * Real.Gamma (k + 1)) / (Real.Gamma (k + 1 - γ) * Real.Gamma (k + 1 + γ)) *
        ∑ r ∈ Finset.Icc 1 k, (Real.Gamma (r + γ) / Real.Gamma (r + 1)) * (r : ℝ) ^ (1 - γ) := by
  rfl

/-- Optimal DP asymptotic competitive ratio `ACR_k(F)` as a function of extreme-value index `γ`. -/
noncomputable def dpACR (γ : ℝ) (k : ℕ) : ℝ :=
  if 0 < γ ∧ γ < 1 then dpFormula γ k else 1

theorem dpACR_def (γ : ℝ) (k : ℕ) :
    dpACR γ k = if 0 < γ ∧ γ < 1 then dpFormula γ k else 1 := by
  rfl

/-- CE heuristic asymptotic competitive ratio `apx_k(F)` as a function of extreme-value index `γ`.
-/
noncomputable def ceACR (γ : ℝ) (k : ℕ) : ℝ :=
  if 0 < γ ∧ γ < 1 then ceFormula γ k else 1

theorem ceACR_def (γ : ℝ) (k : ℕ) :
    ceACR γ k = if 0 < γ ∧ γ < 1 then ceFormula γ k else 1 := by
  rfl

theorem dpACR_pos {γ : ℝ} (k : ℕ) (hk : 1 ≤ k) : 0 < dpACR γ k := by
  rw [dpACR_def]
  split_ifs with h
  · rw [dpFormula_def]
    have hk_pos : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have h1 : 0 < (1 - γ) ^ (1 - γ) := Real.rpow_pos_of_pos (sub_pos.mpr h.2) _
    have h2 : 0 < dpSeq γ k := dpSeq_pos h.2 h.1.ne' hk
    have h3 : 0 < Real.Gamma k := Real.Gamma_pos_of_pos (by positivity)
    have h4 : 0 < Real.Gamma (k + 1 - γ) := Real.Gamma_pos_of_pos (by linarith [h.2])
    positivity
  · exact one_pos

theorem ceACR_pos {γ : ℝ} (k : ℕ) (hk : 1 ≤ k) : 0 < ceACR γ k := by
  rw [ceACR_def]
  split_ifs with h
  · rw [ceFormula_def]
    have hk_pos : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hγ0 : 0 < γ := h.1
    have h1 : 0 < Real.Gamma k := Real.Gamma_pos_of_pos (by positivity)
    have h2 : 0 < Real.Gamma (k + 1) := Real.Gamma_pos_of_pos (by positivity)
    have h3 : 0 < Real.Gamma (k + 1 - γ) := Real.Gamma_pos_of_pos (by linarith [h.2])
    have h4 : 0 < Real.Gamma (k + 1 + γ) := Real.Gamma_pos_of_pos (by positivity)
    have hsum : 0 < ∑ r ∈ Finset.Icc 1 k,
        (Real.Gamma (r + γ) / Real.Gamma (r + 1)) * (r : ℝ) ^ (1 - γ) := by
      refine Finset.sum_pos (fun r hr ↦ ?_) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk⟩⟩
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      have hrpos : (0 : ℝ) < r := by exact_mod_cast hr1
      have hg1 : 0 < Real.Gamma (r + γ) := Real.Gamma_pos_of_pos (by linarith [h.1])
      have hg2 : 0 < Real.Gamma (r + 1) := Real.Gamma_pos_of_pos (by positivity)
      positivity
    positivity
  · exact one_pos

/-! ### 4. EVT Quantile Scaling and Competition Complexity -/

/-- Tail quantile function `U(t) = F^←(1 - 1 / t)`. -/
noncomputable def evtQuantile (μ : Measure ℝ) (t : ℝ) : ℝ :=
  μ.quantile (1 - 1 / t)

theorem evtQuantile_def (μ : Measure ℝ) (t : ℝ) :
    evtQuantile μ t = μ.quantile (1 - 1 / t) := by
  rfl

/-- Canonical Gumbel scale function `a(t) = U(e * t) - U(t)`. -/
noncomputable def gumbelScale (μ : Measure ℝ) (t : ℝ) : ℝ :=
  evtQuantile μ (Real.exp 1 * t) - evtQuantile μ t

theorem gumbelScale_def (μ : Measure ℝ) (t : ℝ) :
    gumbelScale μ t = evtQuantile μ (Real.exp 1 * t) - evtQuantile μ t := by
  rfl

/-- Large-market competition complexity `C^π_k(F)` from `def:cc`:
`liminf_{n → ∞} inf {m / n | m ≥ n, V^π(m, k) ≥ μ_{n, k}}`. -/
noncomputable def competitionComplexity (V : ℕ → ℕ → ℝ) (μ : Measure ℝ) (k : ℕ) : ℝ :=
  Filter.liminf
    (fun n : ℕ ↦ sInf {q : ℝ | ∃ m ≥ n, V m k ≥ prophetValue μ n k ∧ q = (m : ℝ) / (n : ℝ)})
    Filter.atTop

theorem competitionComplexity_def (V : ℕ → ℕ → ℝ) (μ : Measure ℝ) (k : ℕ) :
    competitionComplexity V μ k =
      Filter.liminf
        (fun n : ℕ ↦ sInf {q : ℝ | ∃ m ≥ n, V m k ≥ prophetValue μ n k ∧ q = (m : ℝ) / (n : ℝ)})
        Filter.atTop := by
  rfl

/-- Quantile-level large-market competition complexity from `eq:cc-def`:
`liminf_{n → ∞} inf {m / n | m ≥ n, ρ * U(m) ≥ U(n)}`. -/
noncomputable def quantileCompetitionComplexity (μ : Measure ℝ) (ρ : ℝ) : ℝ :=
  Filter.liminf
    (fun n : ℕ ↦
      sInf {q : ℝ | ∃ m ≥ n, ρ * evtQuantile μ m ≥ evtQuantile μ n ∧ q = (m : ℝ) / (n : ℝ)})
    Filter.atTop

theorem quantileCompetitionComplexity_def (μ : Measure ℝ) (ρ : ℝ) :
    quantileCompetitionComplexity μ ρ =
      Filter.liminf
        (fun n : ℕ ↦
          sInf {q : ℝ | ∃ m ≥ n, ρ * evtQuantile μ m ≥ evtQuantile μ n ∧ q = (m : ℝ) / (n : ℝ)})
        Filter.atTop := by
  rfl

end Papers.arxiv_2602_18756
