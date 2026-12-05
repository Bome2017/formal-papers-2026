module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marek Gałązka and Hanna Wdowicka, "Robust and Learned Online Matching in Growing Trees",
arXiv:2609.40077 (v1), https://arxiv.org/abs/2609.40077v1. Original paper copyright (c) 2026
Marek Gałązka and Hanna Wdowicka, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2609_40077.LeafEstimation
public import Papers.arxiv_2609_40077.Stability

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Positivity

/-!
# Calibration and Worst-Case Regret in the Uniform--Preferential Family

This module formalizes Section 5 of Gałązka and Wdowicka, *Robust and Learned Online Matching in
Growing Trees* (`arXiv:2609.40077v1`), and provides the shared worst-case mixture regret functional
`worstCaseMixtureRegret` used in the learning and minimax analyses:

1. **Constant-parameter calibration**: `mixtureRegret`, `cumTVError_mixtureLaw_eq`, the harmonic
   sum identity `sum_sub_two_div_eq_sub_two_mul_harmonic`, and the regret upper bounds
   `mixtureRegret_le_sum_expectedLeafCount`, `mixtureRegret_le_sub_two_mul_harmonic`, and
   `mixtureRegret_le_sub_two`.
2. **Time-varying schedules and conditional suffix loss**: stepwise total-variation distance
   `tvDist_mixtureScheduleForecast_parentProb`, schedule regret bounds
   `onlineRegret_mixtureScheduleForecast_le_sum_expect_leafCount`,
   `onlineRegret_mixtureScheduleForecast_le_sum_div`, and
   `onlineRegret_mixtureScheduleForecast_le_sum`, and the uniform conditional suffix loss bound
   `optContValue_sub_policyContValue_mixture_le`.
3. **Worst-case mixture regret**: `worstCaseMixtureRegret`, `worstCaseMixtureRegret_nonneg`,
   `worstCaseMixtureRegret_le`, and `sub_le_worstCaseMixtureRegret`.

## Main declarations

* `Papers.arxiv_2609_40077.mixtureRegret`, `Papers.arxiv_2609_40077.mixtureRegret_def`,
  `Papers.arxiv_2609_40077.mixtureRegret_nonneg`: expected online regret
  `\mathrm{Reg}_n(\theta, \widehat{\theta})` of a constant-parameter plug-in threshold policy
  under `mixtureLaw θ hθ0 hθ1`.
* `Papers.arxiv_2609_40077.cumTVError_mixtureLaw_eq`: exact identity expressing cumulative
  expected conditional `ProbabilityTheory.finTvDist` error in terms of `expectedLeafCount`.
* `Papers.arxiv_2609_40077.one_le_harmonic_real`,
  `Papers.arxiv_2609_40077.sum_sub_two_div_eq_sub_two_mul_harmonic`: harmonic lower bound
  `1 ≤ (harmonic m : ℝ)` for `1 ≤ m` and sum identity
  `\sum_{t=2}^{n-1} (t - 2) / t = n - 2 H_{n-1}`.
* `Papers.arxiv_2609_40077.mixtureRegret_le_sum_expectedLeafCount`,
  `Papers.arxiv_2609_40077.sum_expectedLeafCount_mul_le_sub_two_mul_harmonic`,
  `Papers.arxiv_2609_40077.sub_two_mul_harmonic_le_sub_two`,
  `Papers.arxiv_2609_40077.mixtureRegret_le_sub_two_mul_harmonic`,
  `Papers.arxiv_2609_40077.mixtureRegret_le_sub_two`: calibration regret bounds in the
  constant-parameter uniform--preferential attachment family.
* `Papers.arxiv_2609_40077.tvDist_mixtureScheduleForecast_parentProb`,
  `Papers.arxiv_2609_40077.onlineRegret_mixtureScheduleForecast_le_sum_expect_leafCount`,
  `Papers.arxiv_2609_40077.onlineRegret_mixtureScheduleForecast_le_sum_div`,
  `Papers.arxiv_2609_40077.onlineRegret_mixtureScheduleForecast_le_sum`: stepwise total-variation
  identity and regret bounds for deterministic time-varying parameter schedules.
* `Papers.arxiv_2609_40077.optContValue_sub_policyContValue_mixture_le`: uniform conditional
  suffix continuation loss bound `(n - k) |\theta - \widehat{\theta}|`.
* `Papers.arxiv_2609_40077.worstCaseMixtureRegret`,
  `Papers.arxiv_2609_40077.worstCaseMixtureRegret_def`,
  `Papers.arxiv_2609_40077.worstCaseMixtureRegret_nonneg`,
  `Papers.arxiv_2609_40077.worstCaseMixtureRegret_le`,
  `Papers.arxiv_2609_40077.sub_le_worstCaseMixtureRegret`: worst-case regret of an online policy
  across `θ ∈ [0, 1]`.

## Source correspondence

* `\label{sec:calibration}` (Section 5): `mixtureRegret`, `cumTVError_mixtureLaw_eq`,
  `sum_sub_two_div_eq_sub_two_mul_harmonic`,
  `tvDist_mixtureScheduleForecast_parentProb`,
  `onlineRegret_mixtureScheduleForecast_le_sum_expect_leafCount`,
  `onlineRegret_mixtureScheduleForecast_le_sum_div`,
  `onlineRegret_mixtureScheduleForecast_le_sum`.
* `\label{prop:tv}` (Proposition 5.1): `cumTVError_mixtureLaw_eq`,
  `mixtureRegret_le_sum_expectedLeafCount`,
  `sum_expectedLeafCount_mul_le_sub_two_mul_harmonic`, `sub_two_mul_harmonic_le_sub_two`,
  `mixtureRegret_le_sub_two_mul_harmonic`, `mixtureRegret_le_sub_two`.
* `\label{eq:leaf-regret}`: `mixtureRegret_le_sum_expectedLeafCount`.
* `\label{eq:param-regret}`: `sum_expectedLeafCount_mul_le_sub_two_mul_harmonic`,
  `sub_two_mul_harmonic_le_sub_two`, `mixtureRegret_le_sub_two_mul_harmonic`,
  `mixtureRegret_le_sub_two`.
* `\label{eq:suffix-param}`: `optContValue_sub_policyContValue_mixture_le`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2609_40077

/-! ### 1. Constant-parameter mixture regret and harmonic calibration bounds -/

/-- Expected online regret `\mathrm{Reg}_n(\theta, \widehat{\theta})` of the threshold policy
for a constant forecast parameter `θhat ∈ [0, 1]` evaluated under the true uniform--preferential
attachment mixture law with constant parameter `θ ∈ [0, 1]`. -/
noncomputable def mixtureRegret (n : ℕ) (θ θhat : ℝ)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hθhat0 : 0 ≤ θhat) (hθhat1 : θhat ≤ 1) : ℝ :=
  onlineRegret n (mixtureLaw θ hθ0 hθ1) (mixtureForecast n θhat hθhat0 hθhat1)

/-- Definitional expansion of `mixtureRegret`. -/
theorem mixtureRegret_def (n : ℕ) (θ θhat : ℝ)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hθhat0 : 0 ≤ θhat) (hθhat1 : θhat ≤ 1) :
    mixtureRegret n θ θhat hθ0 hθ1 hθhat0 hθhat1 =
      onlineRegret n (mixtureLaw θ hθ0 hθ1) (mixtureForecast n θhat hθhat0 hθhat1) := by
  unfold mixtureRegret
  rfl

/-- The expected online regret `mixtureRegret` in the constant-parameter mixture family is
nonnegative. -/
theorem mixtureRegret_nonneg (n : ℕ) (θ θhat : ℝ)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hθhat0 : 0 ≤ θhat) (hθhat1 : θhat ≤ 1) :
    0 ≤ mixtureRegret n θ θhat hθ0 hθ1 hθhat0 hθhat1 := by
  rw [mixtureRegret_def]
  exact onlineRegret_nonneg n (mixtureLaw θ hθ0 hθ1) (mixtureForecast n θhat hθhat0 hθhat1)

/-- Exact cumulative expected conditional total-variation error identity in the constant-parameter
uniform--preferential attachment family:
`\mathcal{E}_n(P_\theta, P_{\widehat{\theta}}) = |\theta - \widehat{\theta}| \sum_{t=2}^{n-1}
\ell_t(\theta) \frac{t - 2}{2 t (t - 1)}`. -/
theorem cumTVError_mixtureLaw_eq {n : ℕ} (θ θhat : ℝ)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hθhat0 : 0 ≤ θhat) (hθhat1 : θhat ≤ 1) :
    cumTVError n (mixtureLaw θ hθ0 hθ1)
        (mixtureForecast n θhat hθhat0 hθhat1).toGrowthLaw =
      |θ - θhat| * ∑ t ∈ Finset.Ico 2 n,
        expectedLeafCount t θ * ((t : ℝ) - 2) / (2 * (t : ℝ) * ((t : ℝ) - 1)) := by
  rw [cumTVError_def, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun t ht ↦ ?_)
  have ht2 : 2 ≤ t := (Finset.mem_Ico.mp ht).1
  have htn : t < n := (Finset.mem_Ico.mp ht).2
  have hpoint :
      (fun h : TreeHistory t ↦
        ProbabilityTheory.finTvDist ((mixtureLaw θ hθ0 hθ1).parentProb t h)
          ((mixtureForecast n θhat hθhat0 hθhat1).toGrowthLaw.parentProb t h)) =
      fun h : TreeHistory t ↦
        |θ - θhat| *
          ((leafCount h : ℝ) * (((t : ℝ) - 2) / (2 * (t : ℝ) * ((t : ℝ) - 1)))) := by
    ext h
    have hparent :
        (mixtureForecast n θhat hθhat0 hθhat1).toGrowthLaw.parentProb t h =
          (mixtureLaw θhat hθhat0 hθhat1).parentProb t h :=
      funext (mixtureForecast_toGrowthLaw_parentProb θhat hθhat0 hθhat1 ht2 htn h)
    rw [hparent, tvDist_mixtureLaw_parentProb ht2 θ θhat hθ0 hθ1 hθhat0 hθhat1 h,
      mul_div_assoc]
  rw [hpoint, expect_const_mul, expect_mul_const, expect_leafCount ht2 θ hθ0 hθ1, mul_div_assoc]

/-- For every `m ≥ 1`, the `m`-th harmonic number cast to `ℝ` is at least `1`. -/
theorem one_le_harmonic_real {m : ℕ} (hm : 1 ≤ m) : 1 ≤ (harmonic m : ℝ) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hm with hEq | hlt
    · have hm0 : m = 0 := by omega
      subst hm0
      rw [harmonic_succ, harmonic_zero]
      norm_num
    · have hm1 : 1 ≤ m := Nat.le_of_lt_succ hlt
      rw [harmonic_succ]
      push_cast
      have hpos : (0 : ℝ) ≤ ((m : ℝ) + 1)⁻¹ := by positivity
      linarith [ih hm1]

/-- Harmonic sum identity `\sum_{t=2}^{n-1} (t - 2) / t = n - 2 H_{n - 1}` for `n ≥ 2`. -/
theorem sum_sub_two_div_eq_sub_two_mul_harmonic {n : ℕ} (hn : 2 ≤ n) :
    ∑ t ∈ Finset.Ico 2 n, ((t : ℝ) - 2) / (t : ℝ) =
      (n : ℝ) - 2 * (harmonic (n - 1) : ℝ) := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hn with hEq | hlt
    · have hm1 : m = 1 := by omega
      subst hm1
      simp [harmonic_succ]
    · have hm2 : 2 ≤ m := Nat.le_of_lt_succ hlt
      have hIco : Finset.Ico 2 (m + 1) = insert m (Finset.Ico 2 m) := by
        ext x
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      have hnotMem : m ∉ Finset.Ico 2 m := by simp
      rw [hIco, Finset.sum_insert hnotMem, ih hm2]
      have hsub : m + 1 - 1 = (m - 1) + 1 := by omega
      have hm_eq : m - 1 + 1 = m := by omega
      rw [hsub, harmonic_succ (m - 1), hm_eq]
      have hm_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      have hm_ne : (m : ℝ) ≠ 0 := by linarith
      push_cast
      field_simp
      ring

/-- Expected leaf-count regret bound in the constant-parameter uniform--preferential attachment
family: for `n ≥ 2` and `θ, θhat ∈ [0, 1]`,
`\mathrm{Reg}_n(\theta, \widehat{\theta}) \le |\theta - \widehat{\theta}| \sum_{t=2}^{n-1}
\ell_t(\theta) \frac{t - 2}{t (t - 1)}`. -/
theorem mixtureRegret_le_sum_expectedLeafCount {n : ℕ} (hn : 2 ≤ n) (θ θhat : ℝ)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hθhat0 : 0 ≤ θhat) (hθhat1 : θhat ≤ 1) :
    mixtureRegret n θ θhat hθ0 hθ1 hθhat0 hθhat1 ≤
      |θ - θhat| * ∑ t ∈ Finset.Ico 2 n,
        expectedLeafCount t θ * (((t : ℝ) - 2) / ((t : ℝ) * ((t : ℝ) - 1))) := by
  rw [mixtureRegret_def]
  refine le_trans (onlineRegret_le_two_mul_cumTVError hn
    (mixtureLaw θ hθ0 hθ1) (mixtureForecast n θhat hθhat0 hθhat1)) ?_
  rw [cumTVError_mixtureLaw_eq θ θhat hθ0 hθ1 hθhat0 hθhat1]
  have hsum :
      2 * (|θ - θhat| * ∑ t ∈ Finset.Ico 2 n,
        expectedLeafCount t θ * ((t : ℝ) - 2) / (2 * (t : ℝ) * ((t : ℝ) - 1))) =
      |θ - θhat| * ∑ t ∈ Finset.Ico 2 n,
        expectedLeafCount t θ * (((t : ℝ) - 2) / ((t : ℝ) * ((t : ℝ) - 1))) := by
    rw [← mul_left_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl (fun t _ ↦ ?_)
    rw [mul_assoc (2 : ℝ) (t : ℝ) ((t : ℝ) - 1), ← div_div]
    ring
  linarith

/-- Upper bound on the leaf-weighted calibration sum by
`(n - 2 H_{n - 1}) |\theta - \widehat{\theta}|` for `n ≥ 2` and `θ ∈ [0, 1]`. -/
theorem sum_expectedLeafCount_mul_le_sub_two_mul_harmonic {n : ℕ} (hn : 2 ≤ n) (θ θhat : ℝ)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    |θ - θhat| * ∑ t ∈ Finset.Ico 2 n,
        expectedLeafCount t θ * (((t : ℝ) - 2) / ((t : ℝ) * ((t : ℝ) - 1))) ≤
      ((n : ℝ) - 2 * (harmonic (n - 1) : ℝ)) * |θ - θhat| := by
  rw [mul_comm ((n : ℝ) - 2 * (harmonic (n - 1) : ℝ)),
    ← sum_sub_two_div_eq_sub_two_mul_harmonic hn]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun t ht ↦ ?_)) (abs_nonneg _)
  have ht2 : 2 ≤ t := (Finset.mem_Ico.mp ht).1
  rcases eq_or_lt_of_le ht2 with rfl | ht3
  · norm_num
  · have ht_real : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht3
    have hell := expectedLeafCount_le ht3 hθ0 hθ1
    have hcoef_nonneg : 0 ≤ ((t : ℝ) - 2) / ((t : ℝ) * ((t : ℝ) - 1)) :=
      div_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
    have hmul := mul_le_mul_of_nonneg_right hell hcoef_nonneg
    have hcancel :
        ((t : ℝ) - 1) * (((t : ℝ) - 2) / ((t : ℝ) * ((t : ℝ) - 1))) =
          ((t : ℝ) - 2) / (t : ℝ) := by
      have ht1_ne : (t : ℝ) - 1 ≠ 0 := by linarith
      have ht0_ne : (t : ℝ) ≠ 0 := by linarith
      field_simp
    linarith

/-- For `n ≥ 2`, `n - 2 H_{n - 1} ≤ n - 2`. -/
theorem sub_two_mul_harmonic_le_sub_two {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) - 2 * (harmonic (n - 1) : ℝ) ≤ (n : ℝ) - 2 := by
  have h1 : 1 ≤ (harmonic (n - 1) : ℝ) := one_le_harmonic_real (by omega)
  linarith

/-- Harmonic calibration regret bound in the constant-parameter mixture family: for `n ≥ 2` and
`θ, θhat ∈ [0, 1]`,
`\mathrm{Reg}_n(\theta, \widehat{\theta}) \le (n - 2 H_{n - 1}) |\theta - \widehat{\theta}|`. -/
theorem mixtureRegret_le_sub_two_mul_harmonic {n : ℕ} (hn : 2 ≤ n) (θ θhat : ℝ)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hθhat0 : 0 ≤ θhat) (hθhat1 : θhat ≤ 1) :
    mixtureRegret n θ θhat hθ0 hθ1 hθhat0 hθhat1 ≤
      ((n : ℝ) - 2 * (harmonic (n - 1) : ℝ)) * |θ - θhat| :=
  le_trans (mixtureRegret_le_sum_expectedLeafCount hn θ θhat hθ0 hθ1 hθhat0 hθhat1)
    (sum_expectedLeafCount_mul_le_sub_two_mul_harmonic hn θ θhat hθ0 hθ1)

/-- Linear calibration regret bound in the constant-parameter mixture family: for `n ≥ 2` and
`θ, θhat ∈ [0, 1]`,
`\mathrm{Reg}_n(\theta, \widehat{\theta}) \le (n - 2) |\theta - \widehat{\theta}|`. -/
theorem mixtureRegret_le_sub_two {n : ℕ} (hn : 2 ≤ n) (θ θhat : ℝ)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hθhat0 : 0 ≤ θhat) (hθhat1 : θhat ≤ 1) :
    mixtureRegret n θ θhat hθ0 hθ1 hθhat0 hθhat1 ≤ ((n : ℝ) - 2) * |θ - θhat| :=
  le_trans (mixtureRegret_le_sub_two_mul_harmonic hn θ θhat hθ0 hθ1 hθhat0 hθhat1)
    (mul_le_mul_of_nonneg_right (sub_two_mul_harmonic_le_sub_two hn) (abs_nonneg _))

/-! ### 2. Time-varying parameter schedules and uniform conditional suffix regret -/

/-- Stepwise conditional total-variation distance between two deterministic time-varying parameter
schedules `θ, θhat : ℕ → ℝ` in the uniform--preferential attachment family. -/
theorem tvDist_mixtureScheduleForecast_parentProb {n t : ℕ} (ht2 : 2 ≤ t) (htn : t < n)
    (θ θhat : ℕ → ℝ)
    (hθ0 : ∀ s, 2 ≤ s → s < n → 0 ≤ θ s) (hθ1 : ∀ s, 2 ≤ s → s < n → θ s ≤ 1)
    (hθhat0 : ∀ s, 2 ≤ s → s < n → 0 ≤ θhat s) (hθhat1 : ∀ s, 2 ≤ s → s < n → θhat s ≤ 1)
    (h : TreeHistory t) :
    ProbabilityTheory.finTvDist
        ((mixtureScheduleForecast n θ hθ0 hθ1).toGrowthLaw.parentProb t h)
        ((mixtureScheduleForecast n θhat hθhat0 hθhat1).toGrowthLaw.parentProb t h) =
      |θ t - θhat t| *
        ((leafCount h : ℝ) * ((t : ℝ) - 2) / (2 * (t : ℝ) * ((t : ℝ) - 1))) := by
  have h1 :
      (mixtureScheduleForecast n θ hθ0 hθ1).toGrowthLaw.parentProb t h =
        (mixtureLaw (θ t) (hθ0 t ht2 htn) (hθ1 t ht2 htn)).parentProb t h := by
    ext v
    rw [AffineForecast.toGrowthLaw_parentProb _ ht2 htn, AffineForecast.kernel_def,
      mixtureScheduleForecast_a, mixtureScheduleForecast_β, div_mul_eq_mul_div,
      mixtureLaw_parentProb]
  have h2 :
      (mixtureScheduleForecast n θhat hθhat0 hθhat1).toGrowthLaw.parentProb t h =
        (mixtureLaw (θhat t) (hθhat0 t ht2 htn) (hθhat1 t ht2 htn)).parentProb t h := by
    ext v
    rw [AffineForecast.toGrowthLaw_parentProb _ ht2 htn, AffineForecast.kernel_def,
      mixtureScheduleForecast_a, mixtureScheduleForecast_β, div_mul_eq_mul_div,
      mixtureLaw_parentProb]
  rw [h1, h2]
  exact tvDist_mixtureLaw_parentProb ht2 (θ t) (θhat t)
    (hθ0 t ht2 htn) (hθ1 t ht2 htn) (hθhat0 t ht2 htn) (hθhat1 t ht2 htn) h

/-- Expected leaf-count regret bound for distinct deterministic true and forecast parameter
schedules `θ, θhat : ℕ → ℝ` in `[0, 1]`. -/
theorem onlineRegret_mixtureScheduleForecast_le_sum_expect_leafCount {n : ℕ} (hn : 2 ≤ n)
    (θ θhat : ℕ → ℝ)
    (hθ0 : ∀ t, 2 ≤ t → t < n → 0 ≤ θ t) (hθ1 : ∀ t, 2 ≤ t → t < n → θ t ≤ 1)
    (hθhat0 : ∀ t, 2 ≤ t → t < n → 0 ≤ θhat t) (hθhat1 : ∀ t, 2 ≤ t → t < n → θhat t ≤ 1) :
    onlineRegret n (mixtureScheduleForecast n θ hθ0 hθ1).toGrowthLaw
        (mixtureScheduleForecast n θhat hθhat0 hθhat1) ≤
      ∑ t ∈ Finset.Ico 2 n,
        |θ t - θhat t| *
          ((mixtureScheduleForecast n θ hθ0 hθ1).toGrowthLaw.expect
            (fun h : TreeHistory t ↦ (leafCount h : ℝ)) *
            (((t : ℝ) - 2) / ((t : ℝ) * ((t : ℝ) - 1)))) := by
  let P := (mixtureScheduleForecast n θ hθ0 hθ1).toGrowthLaw
  let Q := mixtureScheduleForecast n θhat hθhat0 hθhat1
  refine le_trans (onlineRegret_le_two_mul_cumTVError hn P Q) ?_
  rw [cumTVError_def, Finset.mul_sum]
  refine Finset.sum_le_sum (fun t ht ↦ ?_)
  have ht2 : 2 ≤ t := (Finset.mem_Ico.mp ht).1
  have htn : t < n := (Finset.mem_Ico.mp ht).2
  have hpoint :
      (fun h : TreeHistory t ↦
        ProbabilityTheory.finTvDist (P.parentProb t h) (Q.toGrowthLaw.parentProb t h)) =
        fun h : TreeHistory t ↦
          |θ t - θhat t| *
            ((leafCount h : ℝ) * (((t : ℝ) - 2) / (2 * (t : ℝ) * ((t : ℝ) - 1)))) := by
    ext h
    rw [tvDist_mixtureScheduleForecast_parentProb ht2 htn θ θhat hθ0 hθ1 hθhat0 hθhat1 h,
      mul_div_assoc]
  rw [hpoint, expect_const_mul, expect_mul_const]
  refine le_of_eq ?_
  rw [mul_assoc (2 : ℝ) (t : ℝ) ((t : ℝ) - 1), ← div_div]
  ring

/-- Weighted parameter-difference regret bound
`\sum_{t=2}^{n-1} |\theta_t - \widehat{\theta}_t| (t - 2) / t` for distinct deterministic true
and forecast parameter schedules `θ, θhat : ℕ → ℝ` in `[0, 1]`. -/
theorem onlineRegret_mixtureScheduleForecast_le_sum_div {n : ℕ} (hn : 2 ≤ n)
    (θ θhat : ℕ → ℝ)
    (hθ0 : ∀ t, 2 ≤ t → t < n → 0 ≤ θ t) (hθ1 : ∀ t, 2 ≤ t → t < n → θ t ≤ 1)
    (hθhat0 : ∀ t, 2 ≤ t → t < n → 0 ≤ θhat t) (hθhat1 : ∀ t, 2 ≤ t → t < n → θhat t ≤ 1) :
    onlineRegret n (mixtureScheduleForecast n θ hθ0 hθ1).toGrowthLaw
        (mixtureScheduleForecast n θhat hθhat0 hθhat1) ≤
      ∑ t ∈ Finset.Ico 2 n, |θ t - θhat t| * (((t : ℝ) - 2) / (t : ℝ)) := by
  refine le_trans
    (onlineRegret_mixtureScheduleForecast_le_sum_expect_leafCount
      hn θ θhat hθ0 hθ1 hθhat0 hθhat1) ?_
  refine Finset.sum_le_sum (fun t ht ↦ ?_)
  have ht2 : 2 ≤ t := (Finset.mem_Ico.mp ht).1
  rcases eq_or_lt_of_le ht2 with rfl | ht3
  · norm_num
  · refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have ht_real : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht3
    have hL :
        (mixtureScheduleForecast n θ hθ0 hθ1).toGrowthLaw.expect
            (fun h : TreeHistory t ↦ (leafCount h : ℝ)) ≤
          (t : ℝ) - 1 := by
      refine le_trans
        (expect_mono (mixtureScheduleForecast n θ hθ0 hθ1).toGrowthLaw
          (g := fun _ ↦ (t : ℝ) - 1) (fun h ↦ ?_)) (by simp)
      have hcast : (leafCount h : ℝ) ≤ ((t - 1 : ℕ) : ℝ) := by
        exact_mod_cast leafCount_le ht3 h
      rwa [Nat.cast_sub (by omega), Nat.cast_one] at hcast
    have hcoef_nonneg : 0 ≤ ((t : ℝ) - 2) / ((t : ℝ) * ((t : ℝ) - 1)) :=
      div_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
    have hmul := mul_le_mul_of_nonneg_right hL hcoef_nonneg
    have hcancel :
        ((t : ℝ) - 1) * (((t : ℝ) - 2) / ((t : ℝ) * ((t : ℝ) - 1))) =
          ((t : ℝ) - 2) / (t : ℝ) := by
      have ht1_ne : (t : ℝ) - 1 ≠ 0 := by linarith
      have ht0_ne : (t : ℝ) ≠ 0 := by linarith
      field_simp
    linarith

/-- Cumulative parameter-difference regret bound
`\sum_{t=2}^{n-1} |\theta_t - \widehat{\theta}_t|` for distinct deterministic true and forecast
parameter schedules `θ, θhat : ℕ → ℝ` in `[0, 1]`. -/
theorem onlineRegret_mixtureScheduleForecast_le_sum {n : ℕ} (hn : 2 ≤ n)
    (θ θhat : ℕ → ℝ)
    (hθ0 : ∀ t, 2 ≤ t → t < n → 0 ≤ θ t) (hθ1 : ∀ t, 2 ≤ t → t < n → θ t ≤ 1)
    (hθhat0 : ∀ t, 2 ≤ t → t < n → 0 ≤ θhat t) (hθhat1 : ∀ t, 2 ≤ t → t < n → θhat t ≤ 1) :
    onlineRegret n (mixtureScheduleForecast n θ hθ0 hθ1).toGrowthLaw
        (mixtureScheduleForecast n θhat hθhat0 hθhat1) ≤
      ∑ t ∈ Finset.Ico 2 n, |θ t - θhat t| := by
  refine le_trans
    (onlineRegret_mixtureScheduleForecast_le_sum_div hn θ θhat hθ0 hθ1 hθhat0 hθhat1) ?_
  refine Finset.sum_le_sum (fun t ht ↦ ?_)
  have ht2 : 2 ≤ t := (Finset.mem_Ico.mp ht).1
  have ht_real : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht2
  have hdiv : ((t : ℝ) - 2) / (t : ℝ) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  exact mul_le_of_le_one_right (abs_nonneg _) hdiv

/-- Uniform conditional suffix continuation loss bound in the uniform--preferential attachment
family: for any time `2 ≤ k ≤ n`, history `h : TreeHistory k`, and unmatched vertex set
`U : Finset (Fin k)`, the continuation loss of the threshold policy for parameter `θhat ∈ [0, 1]`
under `mixtureLaw θ hθ0 hθ1` is at most `(n - k) |\theta - \widehat{\theta}|`. -/
theorem optContValue_sub_policyContValue_mixture_le {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n)
    (θ θhat : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hθhat0 : 0 ≤ θhat) (hθhat1 : θhat ≤ 1)
    (h : TreeHistory k) (U : Finset (Fin k)) :
    optContValue (mixtureLaw θ hθ0 hθ1) n k h U -
        policyContValue (mixtureLaw θ hθ0 hθ1)
          (thresholdPolicy (mixtureForecast n θhat hθhat0 hθhat1)) n k h U ≤
      ((n - k : ℕ) : ℝ) * |θ - θhat| := by
  have hbound :=
    optContValue_sub_policyContValue_thresholdPolicy_le_of_tvDist_le
      (mixtureLaw θ hθ0 hθ1) (mixtureForecast n θhat hθhat0 hθhat1) hk2 hkn
      (ε := |θ - θhat| / 2)
      (fun t hkt htn h' ↦ by
        have ht2 : 2 ≤ t := le_trans hk2 hkt
        have hparent :
            (mixtureForecast n θhat hθhat0 hθhat1).toGrowthLaw.parentProb t h' =
              (mixtureLaw θhat hθhat0 hθhat1).parentProb t h' :=
          funext (mixtureForecast_toGrowthLaw_parentProb θhat hθhat0 hθhat1 ht2 htn h')
        rw [hparent]
        have htv :=
          two_mul_tvDist_mixtureLaw_parentProb_le ht2 θ θhat hθ0 hθ1 hθhat0 hθhat1 h'
        linarith)
      h U
  linarith

/-! ### 3. Worst-case mixture regret over unknown constant parameter `θ ∈ [0, 1]` -/

/-- Worst-case mixture regret
`\sup_{\theta \in [0, 1]} (\mathrm{OPT}_{\mathrm{on}}(P_\theta) - \mathbb{E}_\theta |M_n^\pi|)`
of an online matching policy `π : OnlinePolicy` over the constant-parameter uniform--preferential
attachment mixture family. -/
noncomputable def worstCaseMixtureRegret (n : ℕ) (π : OnlinePolicy) : ℝ :=
  sSup {r : ℝ | ∃ (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1),
    r = optOn (mixtureLaw θ hθ0 hθ1) n - expectedMatchingCard (mixtureLaw θ hθ0 hθ1) π n}

/-- Definitional expansion of `worstCaseMixtureRegret`. -/
theorem worstCaseMixtureRegret_def (n : ℕ) (π : OnlinePolicy) :
    worstCaseMixtureRegret n π =
      sSup {r : ℝ | ∃ (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1),
        r = optOn (mixtureLaw θ hθ0 hθ1) n -
          expectedMatchingCard (mixtureLaw θ hθ0 hθ1) π n} := by
  unfold worstCaseMixtureRegret
  rfl

/-- The worst-case mixture regret `worstCaseMixtureRegret n π` is nonnegative. -/
theorem worstCaseMixtureRegret_nonneg (n : ℕ) (π : OnlinePolicy) :
    0 ≤ worstCaseMixtureRegret n π := by
  rw [worstCaseMixtureRegret_def]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨θ, hθ0, hθ1, rfl⟩
  exact sub_nonneg.mpr (expectedMatchingCard_le_optOn (mixtureLaw θ hθ0 hθ1) π n)

/-- If the regret of `π` under `mixtureLaw θ hθ0 hθ1` is bounded above by `B` uniformly for all
`θ ∈ [0, 1]`, then `worstCaseMixtureRegret n π ≤ B`. -/
theorem worstCaseMixtureRegret_le {n : ℕ} {π : OnlinePolicy} {B : ℝ}
    (hB : ∀ (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1),
      optOn (mixtureLaw θ hθ0 hθ1) n - expectedMatchingCard (mixtureLaw θ hθ0 hθ1) π n ≤ B) :
    worstCaseMixtureRegret n π ≤ B := by
  rw [worstCaseMixtureRegret_def]
  refine csSup_le ⟨_, 0, le_rfl, zero_le_one, rfl⟩ ?_
  rintro _ ⟨θ, hθ0, hθ1, rfl⟩
  exact hB θ hθ0 hθ1

private lemma expectedMatchingCard_nonneg_aux (P : GrowthLaw) (π : OnlinePolicy) (n : ℕ) :
    0 ≤ expectedMatchingCard P π n := by
  by_cases hn : 2 ≤ n
  · rw [expectedMatchingCard_def P π hn]
    have h0 := policyContValue_nonneg P π n le_rfl initHistory ∅
    have h1 := policyContValue_nonneg P π n le_rfl initHistory Finset.univ
    exact add_nonneg (mul_nonneg π.seedProb_nonneg (by linarith))
      (mul_nonneg (sub_nonneg.mpr π.seedProb_le_one) h1)
  · rw [expectedMatchingCard_of_lt P π (lt_of_not_ge hn)]

private lemma optOn_le_natCast_aux (P : GrowthLaw) (n : ℕ) : optOn P n ≤ (n : ℝ) := by
  rw [optOn_eq_optInitValue']
  by_cases hn : 2 ≤ n
  · rw [optInitValue_def P hn]
    have h0 := optContValue_le_sub P n le_rfl initHistory ∅
    have h1 := optContValue_le_sub P n le_rfl initHistory Finset.univ
    have hcast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
      rw [Nat.cast_sub hn]
      norm_num
    exact max_le (by linarith) (by linarith)
  · rw [optInitValue_of_lt P (lt_of_not_ge hn)]
    exact Nat.cast_nonneg n

/-- For every `θ ∈ [0, 1]`, the regret of `π` under `mixtureLaw θ hθ0 hθ1` is bounded above by
`worstCaseMixtureRegret n π`. -/
theorem sub_le_worstCaseMixtureRegret {n : ℕ} {π : OnlinePolicy}
    (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    optOn (mixtureLaw θ hθ0 hθ1) n - expectedMatchingCard (mixtureLaw θ hθ0 hθ1) π n ≤
      worstCaseMixtureRegret n π := by
  rw [worstCaseMixtureRegret_def]
  refine le_csSup ?_ ⟨θ, hθ0, hθ1, rfl⟩
  refine ⟨(n : ℝ), ?_⟩
  rintro _ ⟨θ', hθ'0, hθ'1, rfl⟩
  have hopt := optOn_le_natCast_aux (mixtureLaw θ' hθ'0 hθ'1) n
  have hexp := expectedMatchingCard_nonneg_aux (mixtureLaw θ' hθ'0 hθ'1) π n
  linarith

end Papers.arxiv_2609_40077

end
