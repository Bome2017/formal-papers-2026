module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boon Suan Ho, "A generalization of
   Boppana's entropy inequality", arXiv:2601.19327, https://arxiv.org/abs/2601.19327. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.NumberTheory.Real.GoldenRatio

import PaperLib.Analysis.SpecialFunctions.LogarithmicMean
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Generalized Boppana Entropy Inequality

This module formalizes the main analytic results of Boon Suan Ho's paper
"A generalization of Boppana's entropy inequality" (`arXiv:2601.19327`), together with
the multivariable Boppana–Yuster inequality needed for approximate $k$-union closed set systems.

For every real $k > 1$, there is a unique positive solution $\alpha_k \in (0, 1)$ to
$\alpha (1 + \alpha)^{k - 1} = 1$, and for all $x \in [0, 1]$,
$$x^{k - 1} h(x) \le \alpha_k h(x^k),$$
with equality if and only if $x \in \{0, 1 / (1 + \alpha_k), 1\}$.

## Main declarations

* `Papers.arxiv_2601_19327.alphaParam`: the unique positive root $\alpha_k$ of
  $\alpha (1 + \alpha)^{k - 1} = 1$ for $k > 1$, with `existsUnique_alphaParam`,
  `alphaParam_pos`, `alphaParam_lt_one`, `alphaParam_spec`, `alphaParam_eq_of_eq`, and
  `alphaParam_two`.
* `Papers.arxiv_2601_19327.qFun`: the ratio $q(x) = x^{k - 1} h(x) / h(x^k)$ extended to
  $[0, 1]$ by $q(0) = q(1) = 1 / k$, with boundary limits `tendsto_qFun_nhdsGT_zero`,
  `tendsto_qFun_nhdsLT_one`, and `continuousOn_qFun_Icc`.
* `Papers.arxiv_2601_19327.one_div_lt_alphaParam`: strict lower bound $1 / k < \alpha_k$.
* `Papers.arxiv_2601_19327.le_and_eq_iff_of_deriv_eq_iff`: interior-extremum criterion on
  $[0, 1]$.
* `Papers.arxiv_2601_19327.uFun`, `Papers.arxiv_2601_19327.strictAntiOn_uFun`: strict
  antitonicity of $U(x) = \log(x) \log(1 - x) / h(x)$ on $(0, 1 / 2]$.
* `Papers.arxiv_2601_19327.eq_one_div_one_add_alphaParam_of_rpow_eq`: characterization of
  $x^k = 1 - x$ on $[0, \infty)$.
* `Papers.arxiv_2601_19327.generalizedBoppana_ineq`,
  `Papers.arxiv_2601_19327.generalizedBoppana_eq_iff`: the generalized Boppana entropy
  inequality and its equality cases.
* `Papers.arxiv_2601_19327.boppana_ineq`, `Papers.arxiv_2601_19327.boppana_eq_iff`:
  Boppana's classical inequality ($k = 2$).
* `Papers.arxiv_2601_19327.alphaParam_mul_binEntropy_prod_ge`: the multivariable
  Boppana–Yuster product-entropy inequality for $k \ge 2$ variables in $[0, 1]$.

## Source correspondence

* `entropy.tex`:
  - Proposition 1 (Section 1): `boppana_ineq`, `boppana_eq_iff`.
  - Theorem 1 (Section 1 & Section 2): `generalizedBoppana_ineq`, `generalizedBoppana_eq_iff`.
  - Lemma 1: `tendsto_qFun_nhdsGT_zero`, `tendsto_qFun_nhdsLT_one`,
    `continuousOn_qFun_Icc`.
  - Lemma 2: `one_div_lt_alphaParam`.
  - Lemma 3: `le_and_eq_iff_of_deriv_eq_iff`.
  - Lemma 4: `uFun`, `strictAntiOn_uFun`.
  - Lemma 5: `eq_one_div_one_add_alphaParam_of_rpow_eq`.
  - Multivariable extension (for Corollary 1): `alphaParam_mul_binEntropy_prod_ge`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2601_19327

/-! ### The parameter `alphaParam` -/

private lemma alphaFn_strictMonoOn {k : ℝ} (hk : 1 < k) :
    StrictMonoOn (fun α : ℝ ↦ α * (1 + α) ^ (k - 1)) (Set.Ici 0) := by
  intro a ha b hb hab
  dsimp only
  have hb0 : 0 ≤ b := hb
  rcases ha.eq_or_lt with rfl | _
  · rw [zero_mul]
    exact mul_pos hab (Real.rpow_pos_of_pos (by linarith) _)
  · have h1 : (1 + a) ^ (k - 1) < (1 + b) ^ (k - 1) :=
      Real.rpow_lt_rpow (by linarith) (by linarith) (sub_pos.mpr hk)
    exact mul_lt_mul hab h1.le (Real.rpow_pos_of_pos (by linarith) _) hb0

/-- Existence and uniqueness of the positive solution `α` to `α * (1 + α) ^ (k - 1) = 1` for
`1 < k`. -/
theorem existsUnique_alphaParam {k : ℝ} (hk : 1 < k) :
    ∃! α : ℝ, 0 < α ∧ α * (1 + α) ^ (k - 1) = 1 := by
  let f : ℝ → ℝ := fun α ↦ α * (1 + α) ^ (k - 1)
  have hcont : ContinuousOn f (Set.Icc 0 1) := by
    refine continuousOn_id.mul ?_
    refine ContinuousOn.rpow_const (by fun_prop) ?_
    intro x hx
    left
    linarith [hx.1]
  have hf0 : f 0 = 0 := by simp [f]
  have hf1 : 1 < f 1 := by
    have h2 : (1 : ℝ) < (2 : ℝ) ^ (k - 1) :=
      Real.one_lt_rpow one_lt_two (sub_pos.mpr hk)
    simpa [f, one_add_one_eq_two] using h2
  have hmem : (1 : ℝ) ∈ Set.Icc (f 0) (f 1) := ⟨by linarith, hf1.le⟩
  obtain ⟨α, hαIcc, hαeq⟩ := intermediate_value_Icc zero_le_one hcont hmem
  have hαpos : 0 < α := by
    rcases hαIcc.1.eq_or_lt with rfl | hlt
    · linarith [hf0, hαeq]
    · exact hlt
  refine ⟨α, ⟨hαpos, hαeq⟩, ?_⟩
  intro β ⟨hβpos, hβeq⟩
  exact (alphaFn_strictMonoOn hk).injOn hβpos.le hαpos.le (hβeq.trans hαeq.symm)

/-- The unique positive solution `α_k` to `α * (1 + α) ^ (k - 1) = 1` for `k > 1`,
and `0` outside `1 < k`. -/
noncomputable def alphaParam (k : ℝ) : ℝ :=
  if hk : 1 < k then Classical.choose (existsUnique_alphaParam hk).exists else 0

/-- Definitional unfolding of `alphaParam`. -/
theorem alphaParam_def (k : ℝ) :
    alphaParam k =
      if hk : 1 < k then Classical.choose (existsUnique_alphaParam hk).exists else 0 :=
  rfl

/-- Strict positivity `0 < alphaParam k` for `1 < k`. -/
theorem alphaParam_pos {k : ℝ} (hk : 1 < k) : 0 < alphaParam k := by
  rw [alphaParam_def, dite_eq_left_of_eq_true (eq_true hk)]
  exact (Classical.choose_spec (existsUnique_alphaParam hk).exists).1

/-- Defining equation `alphaParam k * (1 + alphaParam k) ^ (k - 1) = 1` for `1 < k`. -/
theorem alphaParam_spec {k : ℝ} (hk : 1 < k) :
    alphaParam k * (1 + alphaParam k) ^ (k - 1) = 1 := by
  rw [alphaParam_def, dite_eq_left_of_eq_true (eq_true hk)]
  exact (Classical.choose_spec (existsUnique_alphaParam hk).exists).2

/-- Upper bound `alphaParam k < 1` for `1 < k`. -/
theorem alphaParam_lt_one {k : ℝ} (hk : 1 < k) : alphaParam k < 1 := by
  by_contra! hle
  have h1 : (1 : ℝ) < 1 * (1 + 1 : ℝ) ^ (k - 1) := by
    simpa [one_add_one_eq_two] using Real.one_lt_rpow one_lt_two (sub_pos.mpr hk)
  have hmono : 1 * (1 + 1 : ℝ) ^ (k - 1) ≤
      alphaParam k * (1 + alphaParam k) ^ (k - 1) :=
    (alphaFn_strictMonoOn hk).monotoneOn (Set.mem_Ici.mpr zero_le_one)
      (Set.mem_Ici.mpr (zero_le_one.trans hle)) hle
  rw [alphaParam_spec hk] at hmono
  exact absurd (lt_of_lt_of_le h1 hmono) (lt_irrefl 1)

/-- Uniqueness characterization of `alphaParam k`: any positive `α` satisfying
`α * (1 + α) ^ (k - 1) = 1` equals `alphaParam k`. -/
theorem alphaParam_eq_of_eq {k α : ℝ} (hk : 1 < k) (hα : 0 < α)
    (heq : α * (1 + α) ^ (k - 1) = 1) : α = alphaParam k :=
  (alphaFn_strictMonoOn hk).injOn hα.le (alphaParam_pos hk).le
    (heq.trans (alphaParam_spec hk).symm)

/-- For `k = 2`, `alphaParam 2 = Real.goldenRatio⁻¹`. -/
theorem alphaParam_two : alphaParam 2 = Real.goldenRatio⁻¹ := by
  refine (alphaParam_eq_of_eq (by norm_num) (inv_pos.mpr Real.goldenRatio_pos) ?_).symm
  have hφ : Real.goldenRatio ≠ 0 := Real.goldenRatio_ne_zero
  have hsq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
  have heq : Real.goldenRatio⁻¹ * (1 + Real.goldenRatio⁻¹) ^ ((2 : ℝ) - 1) =
      Real.goldenRatio⁻¹ * (1 + Real.goldenRatio⁻¹) := by norm_num
  rw [heq]
  have hmul : Real.goldenRatio⁻¹ * (1 + Real.goldenRatio⁻¹) =
      (Real.goldenRatio + 1) / Real.goldenRatio ^ 2 := by
    field_simp
  rw [hmul, ← hsq, div_self (pow_ne_zero 2 hφ)]

private lemma one_div_one_add_alphaParam_pos {k : ℝ} (hk : 1 < k) :
    0 < 1 / (1 + alphaParam k) :=
  div_pos zero_lt_one (by linarith [alphaParam_pos hk])

private lemma one_div_one_add_alphaParam_lt_one {k : ℝ} (hk : 1 < k) :
    1 / (1 + alphaParam k) < 1 :=
  (div_lt_one (by linarith [alphaParam_pos hk])).mpr (by linarith [alphaParam_pos hk])

private lemma rpow_sub_one_at_crit {k : ℝ} (hk : 1 < k) :
    (1 / (1 + alphaParam k)) ^ (k - 1) = alphaParam k := by
  set α : ℝ := alphaParam k
  have h1α : 0 < 1 + α := by linarith [alphaParam_pos hk]
  rw [one_div, Real.inv_rpow h1α.le]
  exact inv_eq_of_mul_eq_one_right (by linarith [alphaParam_spec hk])

private lemma rpow_eq_one_sub_at_crit {k : ℝ} (hk : 1 < k) :
    (1 / (1 + alphaParam k)) ^ k = 1 - 1 / (1 + alphaParam k) := by
  set α : ℝ := alphaParam k
  have h1α : 0 < 1 + α := by linarith [alphaParam_pos hk]
  set a : ℝ := 1 / (1 + α)
  have ha0 : 0 < a := div_pos zero_lt_one h1α
  calc
    a ^ k = a ^ ((k - 1) + 1) := by ring_nf
    _ = a ^ (k - 1) * a ^ (1 : ℝ) := Real.rpow_add ha0 (k - 1) 1
    _ = α * a := by rw [rpow_sub_one_at_crit hk, Real.rpow_one]
    _ = 1 - a := by
      dsimp [a]
      field_simp
      ring

/-! ### The ratio function `qFun` and its boundary limits -/

/-- The quotient `x ^ (k - 1) * Real.binEntropy x / Real.binEntropy (x ^ k)` on `(0, 1)`,
extended to `1 / k` at the endpoints `0` and `1`. -/
noncomputable def qFun (k x : ℝ) : ℝ :=
  if x = 0 ∨ x = 1 then 1 / k else x ^ (k - 1) * Real.binEntropy x / Real.binEntropy (x ^ k)

/-- Definitional unfolding of `qFun`. -/
theorem qFun_def (k x : ℝ) :
    qFun k x =
      if x = 0 ∨ x = 1 then 1 / k
      else x ^ (k - 1) * Real.binEntropy x / Real.binEntropy (x ^ k) :=
  rfl

/-- Endpoint value `qFun k 0 = 1 / k`. -/
@[simp, grind =]
theorem qFun_zero (k : ℝ) : qFun k 0 = 1 / k := by
  simp [qFun]

/-- Endpoint value `qFun k 1 = 1 / k`. -/
@[simp, grind =]
theorem qFun_one (k : ℝ) : qFun k 1 = 1 / k := by
  simp [qFun]

/-- Interior formula for `qFun k x` when `x ∈ Set.Ioo 0 1`. -/
theorem qFun_of_mem_Ioo {k x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    qFun k x = x ^ (k - 1) * Real.binEntropy x / Real.binEntropy (x ^ k) := by
  simp [qFun, hx.1.ne', hx.2.ne]

/-- Value at the critical point: `qFun k (1 / (1 + alphaParam k)) = alphaParam k` for `1 < k`. -/
theorem qFun_crit {k : ℝ} (hk : 1 < k) :
    qFun k (1 / (1 + alphaParam k)) = alphaParam k := by
  set a : ℝ := 1 / (1 + alphaParam k)
  have ha0 : 0 < a := one_div_one_add_alphaParam_pos hk
  have ha1 : a < 1 := one_div_one_add_alphaParam_lt_one hk
  have hb_pos : 0 < Real.binEntropy a := Real.binEntropy_pos ha0 ha1
  rw [qFun_of_mem_Ioo ⟨ha0, ha1⟩, rpow_sub_one_at_crit hk, rpow_eq_one_sub_at_crit hk,
    Real.binEntropy_one_sub a]
  exact mul_div_cancel_right₀ (alphaParam k) hb_pos.ne'

private lemma binEntropy_eq_neg_mul_log (p : ℝ) :
    Real.binEntropy p = -p * Real.log p - (1 - p) * Real.log (1 - p) := by
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]
  ring

private lemma tendsto_log_one_sub_div_nhdsGT_zero :
    Tendsto (fun t : ℝ ↦ Real.log (1 - t) / t) (𝓝[>] 0) (𝓝 (-1)) := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).const_sub 1
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.log (1 - t)) (-1) 0 := by
    have hlog := (Real.hasDerivAt_log (by norm_num : (1 : ℝ) - 0 ≠ 0)).comp 0 h1
    simpa [Function.comp_def] using hlog
  have hsl := hasDerivAt_iff_tendsto_slope.mp h2
  have hsl' : Tendsto (slope (fun t : ℝ ↦ Real.log (1 - t)) 0) (𝓝[>] 0) (𝓝 (-1)) :=
    hsl.mono_left (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)
  refine hsl'.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t _
  simp [slope, div_eq_inv_mul]

private lemma tendsto_binEntropy_div_neg_mul_log_nhdsGT_zero :
    Tendsto (fun t : ℝ ↦ Real.binEntropy t / (-t * Real.log t)) (𝓝[>] 0) (𝓝 1) := by
  have heq : (fun t : ℝ ↦ 1 + (1 - t) * (Real.log (1 - t) / t) * (Real.log t)⁻¹) =ᶠ[𝓝[>] 0]
      fun t : ℝ ↦ Real.binEntropy t / (-t * Real.log t) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have ht0 : t ≠ 0 := ht.1.ne'
    have hlogt : Real.log t ≠ 0 := (Real.log_neg ht.1 ht.2).ne
    rw [binEntropy_eq_neg_mul_log t]
    field_simp
    ring
  have htend1 : Tendsto (fun t : ℝ ↦ 1 - t) (𝓝[>] 0) (𝓝 1) := by
    have hcont : Continuous (fun t : ℝ ↦ 1 - t) := by fun_prop
    simpa using (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have htend2 : Tendsto (fun t : ℝ ↦ (Real.log t)⁻¹) (𝓝[>] 0) (𝓝 0) :=
    Filter.Tendsto.inv_tendsto_atBot Real.tendsto_log_nhdsGT_zero
  have hprod : Tendsto (fun t : ℝ ↦ 1 + (1 - t) * (Real.log (1 - t) / t) * (Real.log t)⁻¹)
      (𝓝[>] 0) (𝓝 (1 + 1 * (-1) * 0)) :=
    tendsto_const_nhds.add ((htend1.mul tendsto_log_one_sub_div_nhdsGT_zero).mul htend2)
  simpa using hprod.congr' heq

private lemma tendsto_rpow_nhdsGT_zero {k : ℝ} (hk : 0 < k) :
    Tendsto (fun x : ℝ ↦ x ^ k) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hcont : ContinuousAt (fun x : ℝ ↦ x ^ k) 0 :=
      continuousAt_id.rpow_const (Or.inr hk.le)
    simpa [Real.zero_rpow hk.ne'] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact Real.rpow_pos_of_pos hx k

/-- Right-hand limit at `0`: `qFun k x → 1 / k` as `x → 0⁺` for `1 < k`. -/
theorem tendsto_qFun_nhdsGT_zero {k : ℝ} (hk : 1 < k) :
    Tendsto (qFun k) (𝓝[>] 0) (𝓝 (1 / k)) := by
  have hk0 : 0 < k := zero_lt_one.trans hk
  let f : ℝ → ℝ := fun t ↦ Real.binEntropy t / (-t * Real.log t)
  have hf : Tendsto f (𝓝[>] 0) (𝓝 1) := tendsto_binEntropy_div_neg_mul_log_nhdsGT_zero
  have hfk : Tendsto (fun x : ℝ ↦ f (x ^ k)) (𝓝[>] 0) (𝓝 1) :=
    hf.comp (tendsto_rpow_nhdsGT_zero hk0)
  have hdiv : Tendsto (fun x : ℝ ↦ f x / (k * f (x ^ k))) (𝓝[>] 0) (𝓝 (1 / (k * 1))) :=
    hf.div (tendsto_const_nhds.mul hfk) (by positivity)
  rw [mul_one] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
  have hx0 : 0 < x := hx.1
  have hx1 : x < 1 := hx.2
  have hxk0 : 0 < x ^ k := Real.rpow_pos_of_pos hx0 k
  have hxk1 : x ^ k < 1 := Real.rpow_lt_one hx0.le hx1 hk0
  have hlogx : Real.log x ≠ 0 := (Real.log_neg hx0 hx1).ne
  have hlogxk : Real.log (x ^ k) = k * Real.log x := Real.log_rpow hx0 k
  have hbxk : Real.binEntropy (x ^ k) ≠ 0 := (Real.binEntropy_pos hxk0 hxk1).ne'
  have hpow : x ^ (k - 1) * x = x ^ k := by
    calc
      x ^ (k - 1) * x = x ^ (k - 1) * x ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = x ^ ((k - 1) + 1) := (Real.rpow_add hx0 _ _).symm
      _ = x ^ k := by ring_nf
  rw [qFun_of_mem_Ioo hx]
  dsimp only [f]
  rw [hlogxk]
  have hxk_ne : x ^ k ≠ 0 := hxk0.ne'
  have hk_ne : k ≠ 0 := hk0.ne'
  have hx_ne : x ≠ 0 := hx0.ne'
  field_simp
  rw [← hpow]
  ring

private lemma tendsto_one_sub_rpow_div_nhdsLT_one {k : ℝ} :
    Tendsto (fun x : ℝ ↦ (1 - x ^ k) / (1 - x)) (𝓝[<] 1) (𝓝 k) := by
  have hd : HasDerivAt (fun x : ℝ ↦ x ^ k) (k * (1 : ℝ) ^ (k - 1)) 1 :=
    Real.hasDerivAt_rpow_const (Or.inl one_ne_zero)
  rw [Real.one_rpow, mul_one] at hd
  have hsl : Tendsto (slope (fun x : ℝ ↦ x ^ k) 1) (𝓝[<] 1) (𝓝 k) :=
    (hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsWithin_mono 1 fun _ hx ↦ ne_of_lt hx)
  refine hsl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx1 : x ≠ 1 := ne_of_lt hx
  simp only [slope, Real.one_rpow, vsub_eq_sub, smul_eq_mul]
  field_simp
  ring

/-- Left-hand limit at `1`: `qFun k x → 1 / k` as `x → 1⁻` for `1 < k`. -/
theorem tendsto_qFun_nhdsLT_one {k : ℝ} (hk : 1 < k) :
    Tendsto (qFun k) (𝓝[<] 1) (𝓝 (1 / k)) := by
  have hk0 : 0 < k := zero_lt_one.trans hk
  let f : ℝ → ℝ := fun t ↦ Real.binEntropy t / (-t * Real.log t)
  have h1sub : Tendsto (fun x : ℝ ↦ 1 - x) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : Continuous (fun x : ℝ ↦ 1 - x) := by fun_prop
      simpa using (hcont.continuousAt (x := 1)).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact sub_pos.mpr hx
  have h1subk : Tendsto (fun x : ℝ ↦ 1 - x ^ k) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : ContinuousAt (fun x : ℝ ↦ 1 - x ^ k) 1 :=
        continuousAt_const.sub (continuousAt_id.rpow_const (Or.inl one_ne_zero))
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
      exact sub_pos.mpr (Real.rpow_lt_one hx.1.le hx.2 hk0)
  have hf1 : Tendsto (fun x : ℝ ↦ f (1 - x)) (𝓝[<] 1) (𝓝 1) :=
    tendsto_binEntropy_div_neg_mul_log_nhdsGT_zero.comp h1sub
  have hf2 : Tendsto (fun x : ℝ ↦ f (1 - x ^ k)) (𝓝[<] 1) (𝓝 1) :=
    tendsto_binEntropy_div_neg_mul_log_nhdsGT_zero.comp h1subk
  have hpow : Tendsto (fun x : ℝ ↦ x ^ (k - 1)) (𝓝[<] 1) (𝓝 1) := by
    have hcont : ContinuousAt (fun x : ℝ ↦ x ^ (k - 1)) 1 :=
      continuousAt_id.rpow_const (Or.inl one_ne_zero)
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hratio : Tendsto (fun x : ℝ ↦ (1 - x ^ k) / (1 - x)) (𝓝[<] 1) (𝓝 k) :=
    tendsto_one_sub_rpow_div_nhdsLT_one
  have hlogratio :
      Tendsto (fun x : ℝ ↦ Real.log (1 - x ^ k) / Real.log (1 - x)) (𝓝[<] 1) (𝓝 1) := by
    have hlog1 : Tendsto (fun x : ℝ ↦ Real.log ((1 - x ^ k) / (1 - x))) (𝓝[<] 1) (𝓝 (Real.log k)) :=
      (Real.continuousAt_log hk0.ne').tendsto.comp hratio
    have hlog2 : Tendsto (fun x : ℝ ↦ Real.log (1 - x)) (𝓝[<] 1) atBot :=
      Real.tendsto_log_nhdsGT_zero.comp h1sub
    have hdiv0 :
        Tendsto (fun x : ℝ ↦ Real.log ((1 - x ^ k) / (1 - x)) / Real.log (1 - x) + 1)
          (𝓝[<] 1) (𝓝 (0 + 1)) :=
      (hlog1.div_atBot hlog2).add tendsto_const_nhds
    rw [zero_add] at hdiv0
    refine hdiv0.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
    have hux : 0 < 1 - x := sub_pos.mpr hx.2
    have hux1 : 1 - x < 1 := sub_lt_self 1 hx.1
    have hvx : 0 < 1 - x ^ k := sub_pos.mpr (Real.rpow_lt_one hx.1.le hx.2 hk0)
    have hlogux : Real.log (1 - x) ≠ 0 := (Real.log_neg hux hux1).ne
    rw [Real.log_div hvx.ne' hux.ne']
    field_simp
    ring
  have hcomb :
      Tendsto (fun x : ℝ ↦
        x ^ (k - 1) * f (1 - x) / (f (1 - x ^ k) * ((1 - x ^ k) / (1 - x)) *
          (Real.log (1 - x ^ k) / Real.log (1 - x))))
        (𝓝[<] 1) (𝓝 (1 * 1 / (1 * k * 1))) := by
    refine (hpow.mul hf1).div ((hf2.mul hratio).mul hlogratio) ?_
    positivity
  rw [one_mul, one_mul, mul_one] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
  have hx0 : 0 < x := hx.1
  have hx1 : x < 1 := hx.2
  have hux : 0 < 1 - x := sub_pos.mpr hx1
  have hux1 : 1 - x < 1 := sub_lt_self 1 hx0
  have hxk0 : 0 < x ^ k := Real.rpow_pos_of_pos hx0 k
  have hxk1 : x ^ k < 1 := Real.rpow_lt_one hx0.le hx1 hk0
  have hvx : 0 < 1 - x ^ k := sub_pos.mpr hxk1
  have hvx1 : 1 - x ^ k < 1 := sub_lt_self 1 hxk0
  have hlogux : Real.log (1 - x) ≠ 0 := (Real.log_neg hux hux1).ne
  have hlogvx : Real.log (1 - x ^ k) ≠ 0 := (Real.log_neg hvx hvx1).ne
  have hbxk : Real.binEntropy (x ^ k) ≠ 0 := (Real.binEntropy_pos hxk0 hxk1).ne'
  rw [qFun_of_mem_Ioo hx]
  dsimp only [f]
  rw [Real.binEntropy_one_sub x, Real.binEntropy_one_sub (x ^ k)]
  have hux_ne : 1 - x ≠ 0 := hux.ne'
  have hvx_ne : 1 - x ^ k ≠ 0 := hvx.ne'
  have hbxk' : Real.binEntropy (1 - x ^ k) ≠ 0 := by rwa [Real.binEntropy_one_sub]
  field_simp

/-- Continuity of `qFun k` on the closed unit interval `[0, 1]` for `1 < k`. -/
theorem continuousOn_qFun_Icc {k : ℝ} (hk : 1 < k) : ContinuousOn (qFun k) (Set.Icc 0 1) := by
  have hk0 : 0 < k := zero_lt_one.trans hk
  intro x hx
  rcases hx.1.eq_or_lt with rfl | hx0
  · rw [ContinuousWithinAt, qFun_zero]
    have hsplit : 𝓝[Set.Icc (0 : ℝ) 1] 0 = 𝓝[({0} : Set ℝ)] 0 ⊔ 𝓝[Set.Ioc (0 : ℝ) 1] 0 := by
      have hset : Set.Icc (0 : ℝ) 1 = {0} ∪ Set.Ioc 0 1 := by
        ext y
        simp [le_iff_eq_or_lt]
      rw [hset, nhdsWithin_union]
    rw [hsplit, tendsto_sup]
    refine ⟨?_, ?_⟩
    · rw [nhdsWithin_singleton, tendsto_pure_left]
      intro s hs
      simpa [qFun_zero] using mem_of_mem_nhds hs
    · exact (tendsto_qFun_nhdsGT_zero hk).mono_left (nhdsWithin_mono 0 fun y hy ↦ hy.1)
  · rcases hx.2.eq_or_lt with rfl | hx1
    · rw [ContinuousWithinAt, qFun_one]
      have hsplit : 𝓝[Set.Icc (0 : ℝ) 1] 1 = 𝓝[({1} : Set ℝ)] 1 ⊔ 𝓝[Set.Ico (0 : ℝ) 1] 1 := by
        have hset : Set.Icc (0 : ℝ) 1 = {1} ∪ Set.Ico 0 1 := by
          ext y
          simp [le_iff_eq_or_lt, eq_comm]
        rw [hset, nhdsWithin_union]
      rw [hsplit, tendsto_sup]
      refine ⟨?_, ?_⟩
      · rw [nhdsWithin_singleton, tendsto_pure_left]
        intro s hs
        simpa [qFun_one] using mem_of_mem_nhds hs
      · exact (tendsto_qFun_nhdsLT_one hk).mono_left (nhdsWithin_mono 1 fun y hy ↦ hy.2)
    · have hcont : ContinuousAt (fun y : ℝ ↦ y ^ (k - 1) * Real.binEntropy y /
          Real.binEntropy (y ^ k)) x := by
        refine ((continuousAt_id.rpow_const (Or.inl hx0.ne')).mul
          Real.binEntropy_continuous.continuousAt).div
          (Real.binEntropy_continuous.continuousAt.comp
            (continuousAt_id.rpow_const (Or.inl hx0.ne'))) ?_
        exact (Real.binEntropy_pos (Real.rpow_pos_of_pos hx0 k)
          (Real.rpow_lt_one hx0.le hx1 hk0)).ne'
      have heq : (fun y : ℝ ↦ y ^ (k - 1) * Real.binEntropy y / Real.binEntropy (y ^ k)) =ᶠ[𝓝 x]
          qFun k := by
        filter_upwards [isOpen_Ioo.mem_nhds ⟨hx0, hx1⟩] with y hy
        exact (qFun_of_mem_Ioo hy).symm
      exact (hcont.congr heq).continuousWithinAt

/-! ### Auxiliary calculus and algebraic lemmas -/

/-- Strict lower bound `1 / k < alphaParam k` for `1 < k`. -/
theorem one_div_lt_alphaParam {k : ℝ} (hk : 1 < k) : 1 / k < alphaParam k := by
  have hk0 : 0 < k := zero_lt_one.trans hk
  have hlog : (k - 1) * Real.log (1 + 1 / k) < Real.log k := by
    have hstep : Real.log (1 + 1 / k) < 1 / k := by
      have hne : (1 + 1 / k : ℝ) ≠ 1 := by linarith [one_div_pos.mpr hk0]
      simpa using Real.log_lt_sub_one_of_pos (by positivity : 0 < 1 + 1 / k) hne
    have hlogk : (k - 1) / k < Real.log k := by
      have h1 : 1 - 1 / k < Real.log k := by
        have hk_inv : k⁻¹ ≠ 1 := by
          intro heq
          have : k = 1 := inv_eq_one.mp heq
          linarith
        have := Real.log_lt_sub_one_of_pos (inv_pos.mpr hk0) hk_inv
        rw [Real.log_inv] at this
        linarith [one_div k]
      have h2 : (k - 1) / k = 1 - 1 / k := by
        field_simp
      linarith
    have hmul : (k - 1) * Real.log (1 + 1 / k) < (k - 1) * (1 / k) :=
      mul_lt_mul_of_pos_left hstep (sub_pos.mpr hk)
    have hmul_eq : (k - 1) * (1 / k) = (k - 1) / k := by ring
    linarith
  have hpow : (1 + 1 / k : ℝ) ^ (k - 1) < k := by
    have h1 : Real.exp ((k - 1) * Real.log (1 + 1 / k)) < Real.exp (Real.log k) :=
      Real.exp_lt_exp.mpr hlog
    rw [Real.exp_log hk0] at h1
    rwa [Real.rpow_def_of_pos (by positivity), mul_comm]
  have hf : (1 / k) * (1 + 1 / k) ^ (k - 1) < alphaParam k * (1 + alphaParam k) ^ (k - 1) := by
    calc
      (1 / k) * (1 + 1 / k) ^ (k - 1) < (1 / k) * k :=
        mul_lt_mul_of_pos_left hpow (one_div_pos.mpr hk0)
      _ = 1 := one_div_mul_cancel hk0.ne'
      _ = alphaParam k * (1 + alphaParam k) ^ (k - 1) := (alphaParam_spec hk).symm
  exact ((alphaFn_strictMonoOn hk).lt_iff_lt (one_div_pos.mpr hk0).le
    (alphaParam_pos hk).le).mp hf

/-- Interior-extremum criterion: a continuous function on `[0, 1]` with `f 0 < M`, `f a = M`,
`f 1 < M` for `a ∈ (0, 1)` and `deriv f x = 0 ↔ x = a` on `(0, 1)` attains its strict global
maximum on `[0, 1]` uniquely at `a`. -/
theorem le_and_eq_iff_of_deriv_eq_iff {f : ℝ → ℝ} {M a : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hcont : ContinuousOn f (Set.Icc 0 1))
    (hf0 : f 0 < M) (hfa : f a = M) (hf1 : f 1 < M)
    (hderiv : ∀ x ∈ Set.Ioo 0 1, deriv f x = 0 ↔ x = a) :
    ∀ x ∈ Set.Icc 0 1, f x ≤ M ∧ (f x = M ↔ x = a) := by
  obtain ⟨xm, hxm_mem, hxm_max⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one) hcont
  have hM_le : M ≤ f xm := hfa ▸ hxm_max ⟨ha0.le, ha1.le⟩
  have hxm0 : xm ≠ 0 := by
    intro h0
    subst h0
    linarith
  have hxm1 : xm ≠ 1 := by
    intro h1
    subst h1
    linarith
  have hxm_Ioo : xm ∈ Set.Ioo 0 1 :=
    ⟨lt_of_le_of_ne hxm_mem.1 (Ne.symm hxm0), lt_of_le_of_ne hxm_mem.2 hxm1⟩
  have hloc : IsLocalMax f xm := by
    rw [IsLocalMax, IsMaxFilter, eventually_iff_exists_mem]
    refine ⟨Set.Ioo 0 1, isOpen_Ioo.mem_nhds hxm_Ioo, fun y hy ↦ ?_⟩
    exact hxm_max (Set.Ioo_subset_Icc_self hy)
  have hderiv0 : deriv f xm = 0 := hloc.deriv_eq_zero
  have hxm_eq : xm = a := (hderiv xm hxm_Ioo).mp hderiv0
  subst hxm_eq
  intro x hx
  have hle : f x ≤ M := hfa ▸ hxm_max hx
  refine ⟨hle, ⟨?_, ?_⟩⟩
  · intro hfx
    by_contra hne
    have hx0 : x ≠ 0 := by
      intro h0
      subst h0
      linarith
    have hx1 : x ≠ 1 := by
      intro h1
      subst h1
      linarith
    have hx_Ioo : x ∈ Set.Ioo 0 1 :=
      ⟨lt_of_le_of_ne hx.1 (Ne.symm hx0), lt_of_le_of_ne hx.2 hx1⟩
    have hx_loc : IsLocalMax f x := by
      rw [IsLocalMax, IsMaxFilter, eventually_iff_exists_mem]
      refine ⟨Set.Ioo 0 1, isOpen_Ioo.mem_nhds hx_Ioo, fun y hy ↦ ?_⟩
      rw [hfx]
      exact hfa ▸ hxm_max (Set.Ioo_subset_Icc_self hy)
    exact hne ((hderiv x hx_Ioo).mp hx_loc.deriv_eq_zero)
  · rintro rfl
    exact hfa

/-- Auxiliary function `U(x) = log x * log (1 - x) / h(x)`. -/
noncomputable def uFun (x : ℝ) : ℝ :=
  Real.log x * Real.log (1 - x) / Real.binEntropy x

/-- Definitional unfolding of `uFun`. -/
theorem uFun_def (x : ℝ) :
    uFun x = Real.log x * Real.log (1 - x) / Real.binEntropy x :=
  rfl

/-- Symmetry `uFun (1 - x) = uFun x`. -/
@[simp, grind =]
theorem uFun_one_sub (x : ℝ) : uFun (1 - x) = uFun x := by
  simp only [uFun, sub_sub_cancel, Real.binEntropy_one_sub]
  ring

private lemma uFun_pos_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo 0 1) : 0 < uFun x := by
  have hlog1 : Real.log x < 0 := Real.log_neg hx.1 hx.2
  have hlog2 : Real.log (1 - x) < 0 := Real.log_neg (sub_pos.mpr hx.2) (sub_lt_self 1 hx.1)
  have hbx : 0 < Real.binEntropy x := Real.binEntropy_pos hx.1 hx.2
  exact div_pos (mul_pos_of_neg_of_neg hlog1 hlog2) hbx

private lemma one_div_uFun_eq_logMean {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    1 / uFun x = Real.logMean 1 (1 - x) + Real.logMean 1 x := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  have hx_ne : x ≠ 1 := hx1.ne
  have h1x_ne : 1 - x ≠ 1 := by linarith
  have hlogx : Real.log x ≠ 0 := (Real.log_neg hx0 hx1).ne
  have hlog1x : Real.log (1 - x) ≠ 0 := (Real.log_neg h1x (sub_lt_self 1 hx0)).ne
  have hbx : Real.binEntropy x ≠ 0 := (Real.binEntropy_pos hx0 hx1).ne'
  rw [uFun_def, one_div_div, Real.logMean_one_right h1x_ne, Real.logMean_one_right hx_ne,
    binEntropy_eq_neg_mul_log]
  field_simp
  ring

private lemma hasDerivAt_logMean_one_right {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u ↦ Real.logMean 1 u) (∫ s in (0 : ℝ)..1, s * t ^ (s - 1)) t := by
  have h := Real.hasDerivAt_logMean_right zero_lt_one ht
  rw [one_div, div_one] at h
  rw [Real.deriv_expDivSubOne, ← intervalIntegral.integral_const_mul] at h
  refine h.congr_deriv ?_
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  have hexp : Real.exp (s * Real.log t) = t ^ s := by
    rw [Real.rpow_def_of_pos ht, mul_comm]
  calc
    t⁻¹ * (s * Real.exp (s * Real.log t)) = s * (t ^ s / t) := by rw [hexp, div_eq_mul_inv]; ring
    _ = s * t ^ (s - 1) := by rw [← Real.rpow_sub_one ht.ne' s]

private lemma strictAntiOn_deriv_logMean_one_right :
    StrictAntiOn (fun t ↦ ∫ s in (0 : ℝ)..1, s * t ^ (s - 1)) (Set.Ioi 0) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  dsimp only
  have hcont (t : ℝ) (ht : 0 < t) :
      ContinuousOn (fun s : ℝ ↦ s * t ^ (s - 1)) (Set.Icc 0 1) := by
    have hfun : (fun s : ℝ ↦ s * t ^ (s - 1)) =
        fun s : ℝ ↦ s * Real.exp (Real.log t * (s - 1)) := by
      ext s
      rw [Real.rpow_def_of_pos ht]
    rw [hfun]
    exact Continuous.continuousOn (by fun_prop)
  have hle : ∀ s ∈ Set.Icc (0 : ℝ) 1, s * t₂ ^ (s - 1) ≤ s * t₁ ^ (s - 1) := by
    intro s hs
    rcases hs.2.eq_or_lt with rfl | hs1
    · simp
    · exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos ht₁ hlt.le (sub_nonpos.mpr hs1.le)) hs.1
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
    (hcont t₂ ht₂) (hcont t₁ ht₁) (fun s hs ↦ hle s ⟨hs.1.le, hs.2⟩) ?_
  refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
  exact mul_lt_mul_of_pos_left
    (Real.rpow_lt_rpow_of_neg ht₁ hlt (by norm_num : (1 / 2 : ℝ) - 1 < 0)) (by norm_num)

/-- Strict antitonicity of `uFun` on `(0, 1 / 2]`. -/
theorem strictAntiOn_uFun : StrictAntiOn uFun (Set.Ioc 0 (1 / 2)) := by
  let invU : ℝ → ℝ := fun x ↦ Real.logMean 1 (1 - x) + Real.logMean 1 x
  have hinv_eq : ∀ x ∈ Set.Ioc (0 : ℝ) (1 / 2), 1 / uFun x = invU x := by
    intro x hx
    exact one_div_uFun_eq_logMean hx.1 (hx.2.trans_lt (by norm_num))
  have hcont : ContinuousOn invU (Set.Ioc 0 (1 / 2)) := by
    intro x hx
    have hx1 : x < 1 := hx.2.trans_lt (by norm_num)
    have h1 : ContinuousAt (fun y ↦ Real.logMean 1 (1 - y)) x := by
      have hc := ((Real.hasDerivAt_logMean_right zero_lt_one (sub_pos.mpr hx1)).comp x
        ((hasDerivAt_id' x).const_sub 1)).continuousAt
      simpa [Function.comp_def] using hc
    have h2 : ContinuousAt (fun y ↦ Real.logMean 1 y) x :=
      (Real.hasDerivAt_logMean_right zero_lt_one hx.1).continuousAt
    exact (h1.add h2).continuousWithinAt
  have hmono_invU : StrictMonoOn invU (Set.Ioc 0 (1 / 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioc 0 (1 / 2)) hcont ?_
    intro x hx
    rw [interior_Ioc] at hx
    have hx0 : 0 < x := hx.1
    have hxhalf : x < 1 / 2 := hx.2
    have hx_lt_1x : x < 1 - x := by linarith
    have h1x_pos : 0 < 1 - x := sub_pos.mpr (hxhalf.trans (by norm_num))
    have hd1 : HasDerivAt (fun y ↦ Real.logMean 1 (1 - y))
        (-(∫ s in (0 : ℝ)..1, s * (1 - x) ^ (s - 1))) x := by
      have hc := (hasDerivAt_logMean_one_right h1x_pos).comp x ((hasDerivAt_id' x).const_sub 1)
      simpa [Function.comp_def] using hc
    have hd2 : HasDerivAt (fun y ↦ Real.logMean 1 y)
        (∫ s in (0 : ℝ)..1, s * x ^ (s - 1)) x :=
      hasDerivAt_logMean_one_right hx0
    have hd_sum : HasDerivAt invU
        (-(∫ s in (0 : ℝ)..1, s * (1 - x) ^ (s - 1)) + ∫ s in (0 : ℝ)..1, s * x ^ (s - 1)) x :=
      hd1.add hd2
    rw [hd_sum.deriv]
    have hlt := strictAntiOn_deriv_logMean_one_right hx0 h1x_pos hx_lt_1x
    linarith
  intro x₁ hx₁ x₂ hx₂ hlt
  have hlt_inv : 1 / uFun x₁ < 1 / uFun x₂ := by
    rw [hinv_eq x₁ hx₁, hinv_eq x₂ hx₂]
    exact hmono_invU hx₁ hx₂ hlt
  have hx₁_Ioo : x₁ ∈ Set.Ioo 0 1 := ⟨hx₁.1, hx₁.2.trans_lt (by norm_num)⟩
  have hx₂_Ioo : x₂ ∈ Set.Ioo 0 1 := ⟨hx₂.1, hx₂.2.trans_lt (by norm_num)⟩
  exact (one_div_lt_one_div (uFun_pos_of_mem_Ioo hx₁_Ioo) (uFun_pos_of_mem_Ioo hx₂_Ioo)).mp hlt_inv

private lemma uFun_eq_iff {x y : ℝ} (hx : x ∈ Set.Ioo 0 1) (hy : y ∈ Set.Ioo 0 1) :
    uFun x = uFun y ↔ y = x ∨ y = 1 - x := by
  constructor
  · intro heq
    let fold : ℝ → ℝ := fun t ↦ if t ≤ 1 / 2 then t else 1 - t
    have hfold_mem : ∀ t ∈ Set.Ioo (0 : ℝ) 1, fold t ∈ Set.Ioc (0 : ℝ) (1 / 2) := by
      intro t ht
      dsimp only [fold]
      split_ifs with h
      · exact ⟨ht.1, h⟩
      · exact ⟨sub_pos.mpr ht.2, by linarith⟩
    have hfold_uFun : ∀ t : ℝ, uFun (fold t) = uFun t := by
      intro t
      dsimp only [fold]
      split_ifs with h
      · rfl
      · exact uFun_one_sub t
    have hfeq : fold x = fold y :=
      strictAntiOn_uFun.injOn (hfold_mem x hx) (hfold_mem y hy)
        (by rw [hfold_uFun, hfold_uFun, heq])
    dsimp only [fold] at hfeq
    split_ifs at hfeq with hx' hy' hy'
    · left; exact hfeq.symm
    · right; linarith
    · right; linarith
    · left; linarith
  · rintro (rfl | rfl)
    · rfl
    · exact (uFun_one_sub x).symm

/-- Uniqueness of the nonnegative solution to `x ^ k = 1 - x`: for `1 < k` and `0 ≤ x`,
if `x ^ k = 1 - x`, then `x = 1 / (1 + alphaParam k)`. -/
theorem eq_one_div_one_add_alphaParam_of_rpow_eq {k x : ℝ} (hk : 1 < k) (hx0 : 0 ≤ x)
    (hx : x ^ k = 1 - x) : x = 1 / (1 + alphaParam k) := by
  have hk0 : 0 < k := zero_lt_one.trans hk
  rcases hx0.eq_or_lt with rfl | hx_pos
  · rw [Real.zero_rpow hk0.ne', sub_zero] at hx
    linarith
  have hx1 : x < 1 := by
    have hxk : 0 < x ^ k := Real.rpow_pos_of_pos hx_pos k
    linarith
  set α : ℝ := (1 - x) / x
  have hα : 0 < α := div_pos (sub_pos.mpr hx1) hx_pos
  have h1α : 1 + α = x⁻¹ := by
    dsimp [α]
    field_simp [hx_pos.ne']
    ring
  have hα_pow : α = x ^ (k - 1) := by
    calc
      α = x ^ k / x := by rw [hx]
      _ = x ^ (k - 1) := (Real.rpow_sub_one hx_pos.ne' k).symm
  have heq : α * (1 + α) ^ (k - 1) = 1 := by
    calc
      α * (1 + α) ^ (k - 1) = x ^ (k - 1) * (x⁻¹) ^ (k - 1) := by rw [← hα_pow, h1α]
      _ = (x * x⁻¹) ^ (k - 1) := (Real.mul_rpow hx_pos.le (inv_pos.mpr hx_pos).le).symm
      _ = 1 := by rw [mul_inv_cancel₀ hx_pos.ne', Real.one_rpow]
  have hα_eq : α = alphaParam k := alphaParam_eq_of_eq hk hα heq
  rw [← hα_eq, h1α, one_div, inv_inv]

/-! ### Derivative of `qFun` and main entropy inequalities -/

private lemma mul_deriv_binEntropy_eq (x : ℝ) :
    x * (Real.log (1 - x) - Real.log x) = Real.binEntropy x + Real.log (1 - x) := by
  rw [binEntropy_eq_neg_mul_log]
  ring

private lemma hasDerivAt_qFun {k x : ℝ} (hk : 1 < k) (hx : x ∈ Set.Ioo 0 1) :
    HasDerivAt (qFun k)
      ((x ^ (k - 2) * (Real.log (1 - x) * Real.binEntropy (x ^ k) -
          k * Real.binEntropy x * Real.log (1 - x ^ k))) /
        Real.binEntropy (x ^ k) ^ 2) x := by
  have hk0 : 0 < k := zero_lt_one.trans hk
  have hx0 : 0 < x := hx.1
  have hx1 : x < 1 := hx.2
  have hxk0 : 0 < x ^ k := Real.rpow_pos_of_pos hx0 k
  have hxk1 : x ^ k < 1 := Real.rpow_lt_one hx0.le hx1 hk0
  have hbxk : Real.binEntropy (x ^ k) ≠ 0 := (Real.binEntropy_pos hxk0 hxk1).ne'
  have hd_pow1 : HasDerivAt (fun y : ℝ ↦ y ^ (k - 1)) ((k - 1) * x ^ (k - 2)) x := by
    have h := Real.hasDerivAt_rpow_const (p := k - 1) (Or.inl hx0.ne')
    rwa [show k - 1 - 1 = k - 2 by ring] at h
  have hd_ent : HasDerivAt Real.binEntropy (Real.log (1 - x) - Real.log x) x :=
    Real.hasDerivAt_binEntropy hx0.ne' hx1.ne
  have hd_num : HasDerivAt (fun y : ℝ ↦ y ^ (k - 1) * Real.binEntropy y)
      ((k - 1) * x ^ (k - 2) * Real.binEntropy x +
        x ^ (k - 1) * (Real.log (1 - x) - Real.log x)) x :=
    hd_pow1.mul hd_ent
  have hd_powk : HasDerivAt (fun y : ℝ ↦ y ^ k) (k * x ^ (k - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx0.ne')
  have hd_den : HasDerivAt (fun y : ℝ ↦ Real.binEntropy (y ^ k))
      ((Real.log (1 - x ^ k) - Real.log (x ^ k)) * (k * x ^ (k - 1))) x :=
    (Real.hasDerivAt_binEntropy hxk0.ne' hxk1.ne).comp x hd_powk
  have hquot := hd_num.div hd_den hbxk
  have heq : (fun y : ℝ ↦ y ^ (k - 1) * Real.binEntropy y / Real.binEntropy (y ^ k)) =ᶠ[𝓝 x]
      qFun k := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact (qFun_of_mem_Ioo hy).symm
  refine (hquot.congr_of_eventuallyEq heq.symm).congr_deriv ?_
  have hp1 : x ^ (k - 1) = x ^ (k - 2) * x := by
    calc
      x ^ (k - 1) = x ^ ((k - 2) + 1) := by ring_nf
      _ = x ^ (k - 2) * x ^ (1 : ℝ) := Real.rpow_add hx0 _ _
      _ = x ^ (k - 2) * x := by rw [Real.rpow_one]
  have hp2 : x ^ (k - 1) * x ^ (k - 1) = x ^ (k - 2) * x ^ k := by
    have hadd1 : (k - 1) + (k - 1) = (k - 2) + k := by ring
    rw [← Real.rpow_add hx0, ← Real.rpow_add hx0, hadd1]
  have hident1 : x * (Real.log (1 - x) - Real.log x) = Real.binEntropy x + Real.log (1 - x) :=
    mul_deriv_binEntropy_eq x
  have hident2 : x ^ k * (Real.log (1 - x ^ k) - Real.log (x ^ k)) =
      Real.binEntropy (x ^ k) + Real.log (1 - x ^ k) :=
    mul_deriv_binEntropy_eq (x ^ k)
  congr 1
  have hnum_eq :
      ((k - 1) * x ^ (k - 2) * Real.binEntropy x +
          x ^ (k - 1) * (Real.log (1 - x) - Real.log x)) * Real.binEntropy (x ^ k) -
        x ^ (k - 1) * Real.binEntropy x *
          ((Real.log (1 - x ^ k) - Real.log (x ^ k)) * (k * x ^ (k - 1))) =
      x ^ (k - 2) * ((k - 1) * Real.binEntropy x + x * (Real.log (1 - x) - Real.log x)) *
          Real.binEntropy (x ^ k) -
        x ^ (k - 2) * (k * Real.binEntropy x *
          (x ^ k * (Real.log (1 - x ^ k) - Real.log (x ^ k)))) := by
    calc
      ((k - 1) * x ^ (k - 2) * Real.binEntropy x +
            x ^ (k - 1) * (Real.log (1 - x) - Real.log x)) * Real.binEntropy (x ^ k) -
          x ^ (k - 1) * Real.binEntropy x *
            ((Real.log (1 - x ^ k) - Real.log (x ^ k)) * (k * x ^ (k - 1)))
        = ((k - 1) * x ^ (k - 2) * Real.binEntropy x +
              (x ^ (k - 2) * x) * (Real.log (1 - x) - Real.log x)) * Real.binEntropy (x ^ k) -
            k * Real.binEntropy x * (x ^ (k - 1) * x ^ (k - 1)) *
              (Real.log (1 - x ^ k) - Real.log (x ^ k)) := by
            nth_rw 1 [hp1]
            ring
      _ = x ^ (k - 2) * ((k - 1) * Real.binEntropy x + x * (Real.log (1 - x) - Real.log x)) *
            Real.binEntropy (x ^ k) -
          x ^ (k - 2) * (k * Real.binEntropy x *
            (x ^ k * (Real.log (1 - x ^ k) - Real.log (x ^ k)))) := by
            rw [hp2]
            ring
  rw [hnum_eq, hident1, hident2]
  ring

private lemma deriv_qFun_eq_zero_iff {k x : ℝ} (hk : 1 < k) (hx : x ∈ Set.Ioo 0 1) :
    deriv (qFun k) x = 0 ↔ x = 1 / (1 + alphaParam k) := by
  have hk0 : 0 < k := zero_lt_one.trans hk
  have hx0 : 0 < x := hx.1
  have hx1 : x < 1 := hx.2
  have hxk0 : 0 < x ^ k := Real.rpow_pos_of_pos hx0 k
  have hxk1 : x ^ k < 1 := Real.rpow_lt_one hx0.le hx1 hk0
  have hbx : 0 < Real.binEntropy x := Real.binEntropy_pos hx0 hx1
  have hbxk : 0 < Real.binEntropy (x ^ k) := Real.binEntropy_pos hxk0 hxk1
  have hxpow : x ^ (k - 2) ≠ 0 := (Real.rpow_pos_of_pos hx0 (k - 2)).ne'
  have hlogx : Real.log x ≠ 0 := (Real.log_neg hx0 hx1).ne
  rw [(hasDerivAt_qFun hk hx).deriv, div_eq_zero_iff]
  have hden : Real.binEntropy (x ^ k) ^ 2 ≠ 0 := pow_ne_zero 2 hbxk.ne'
  simp only [hden, or_false, mul_eq_zero, hxpow, false_or, sub_eq_zero]
  have hu : Real.log (1 - x) * Real.binEntropy (x ^ k) =
      k * Real.binEntropy x * Real.log (1 - x ^ k) ↔ uFun x = uFun (x ^ k) := by
    rw [uFun_def, uFun_def, Real.log_rpow hx0 k]
    constructor
    · intro h
      have h1 : Real.log x * Real.log (1 - x) * Real.binEntropy (x ^ k) =
          (k * Real.log x * Real.log (1 - x ^ k)) * Real.binEntropy x := by
        calc
          Real.log x * Real.log (1 - x) * Real.binEntropy (x ^ k)
            = Real.log x * (Real.log (1 - x) * Real.binEntropy (x ^ k)) := by ring
          _ = Real.log x * (k * Real.binEntropy x * Real.log (1 - x ^ k)) := by rw [h]
          _ = (k * Real.log x * Real.log (1 - x ^ k)) * Real.binEntropy x := by ring
      exact (div_eq_div_iff hbx.ne' hbxk.ne').mpr h1
    · intro h
      have h1 := (div_eq_div_iff hbx.ne' hbxk.ne').mp h
      apply mul_left_cancel₀ hlogx
      linarith
  rw [hu, uFun_eq_iff hx ⟨hxk0, hxk1⟩]
  have hne : x ^ k ≠ x := by
    have hlt : x ^ k < x ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_gt hx0 hx1 hk
    rw [Real.rpow_one] at hlt
    exact hlt.ne
  simp only [hne, false_or]
  refine ⟨fun h ↦ eq_one_div_one_add_alphaParam_of_rpow_eq hk hx0.le h, ?_⟩
  rintro rfl
  exact rpow_eq_one_sub_at_crit hk

/-- Generalized Boppana entropy inequality: for real `k > 1` and `x ∈ [0, 1]`,
`x ^ (k - 1) * Real.binEntropy x ≤ alphaParam k * Real.binEntropy (x ^ k)`. -/
theorem generalizedBoppana_ineq {k x : ℝ} (hk : 1 < k) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x ^ (k - 1) * Real.binEntropy x ≤ alphaParam k * Real.binEntropy (x ^ k) := by
  have hk0 : 0 < k := zero_lt_one.trans hk
  rcases hx0.eq_or_lt with rfl | hx_pos
  · simp [(sub_pos.mpr hk).ne', hk0.ne']
  rcases hx1.eq_or_lt with rfl | hx_lt
  · simp
  have hxk0 : 0 < x ^ k := Real.rpow_pos_of_pos hx_pos k
  have hxk1 : x ^ k < 1 := Real.rpow_lt_one hx_pos.le hx_lt hk0
  have hbxk : 0 < Real.binEntropy (x ^ k) := Real.binEntropy_pos hxk0 hxk1
  have hcrit := le_and_eq_iff_of_deriv_eq_iff
    (one_div_one_add_alphaParam_pos hk) (one_div_one_add_alphaParam_lt_one hk)
    (continuousOn_qFun_Icc hk)
    (by rw [qFun_zero]; exact one_div_lt_alphaParam hk)
    (qFun_crit hk)
    (by rw [qFun_one]; exact one_div_lt_alphaParam hk)
    (fun y hy ↦ deriv_qFun_eq_zero_iff hk hy)
    x ⟨hx_pos.le, hx_lt.le⟩
  have hq : qFun k x ≤ alphaParam k := hcrit.1
  rw [qFun_of_mem_Ioo ⟨hx_pos, hx_lt⟩, div_le_iff₀ hbxk] at hq
  exact hq

/-- Equality characterization in the generalized Boppana entropy inequality: for `k > 1` and
`x ∈ [0, 1]`, `alphaParam k * Real.binEntropy (x ^ k) = x ^ (k - 1) * Real.binEntropy x` iff
`x = 0 ∨ x = 1 / (1 + alphaParam k) ∨ x = 1`. -/
theorem generalizedBoppana_eq_iff {k x : ℝ} (hk : 1 < k) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    alphaParam k * Real.binEntropy (x ^ k) = x ^ (k - 1) * Real.binEntropy x ↔
      x = 0 ∨ x = 1 / (1 + alphaParam k) ∨ x = 1 := by
  have hk0 : 0 < k := zero_lt_one.trans hk
  rcases hx0.eq_or_lt with rfl | hx_pos
  · simp [(sub_pos.mpr hk).ne', hk0.ne']
  rcases hx1.eq_or_lt with rfl | hx_lt
  · simp
  have hxk0 : 0 < x ^ k := Real.rpow_pos_of_pos hx_pos k
  have hxk1 : x ^ k < 1 := Real.rpow_lt_one hx_pos.le hx_lt hk0
  have hbxk : 0 < Real.binEntropy (x ^ k) := Real.binEntropy_pos hxk0 hxk1
  have hcrit := le_and_eq_iff_of_deriv_eq_iff
    (one_div_one_add_alphaParam_pos hk) (one_div_one_add_alphaParam_lt_one hk)
    (continuousOn_qFun_Icc hk)
    (by rw [qFun_zero]; exact one_div_lt_alphaParam hk)
    (qFun_crit hk)
    (by rw [qFun_one]; exact one_div_lt_alphaParam hk)
    (fun y hy ↦ deriv_qFun_eq_zero_iff hk hy)
    x ⟨hx_pos.le, hx_lt.le⟩
  have heq : qFun k x = alphaParam k ↔ x = 1 / (1 + alphaParam k) := hcrit.2
  rw [qFun_of_mem_Ioo ⟨hx_pos, hx_lt⟩, div_eq_iff hbxk.ne'] at heq
  have hx0_ne : x ≠ 0 := hx_pos.ne'
  have hx1_ne : x ≠ 1 := hx_lt.ne
  simp only [hx0_ne, hx1_ne, false_or, or_false]
  rw [eq_comm]
  exact heq

/-- Boppana's binary entropy inequality: for `x ∈ [0, 1]`,
`Real.goldenRatio * x * Real.binEntropy x ≤ Real.binEntropy (x ^ 2)`. -/
theorem boppana_ineq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.goldenRatio * x * Real.binEntropy x ≤ Real.binEntropy (x ^ 2) := by
  have h := generalizedBoppana_ineq (k := 2) (by norm_num) hx0 hx1
  rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_two, alphaParam_two] at h
  have hmul := mul_le_mul_of_nonneg_left h Real.goldenRatio_pos.le
  calc
    Real.goldenRatio * x * Real.binEntropy x
      = Real.goldenRatio * (x * Real.binEntropy x) := by ring
    _ ≤ Real.goldenRatio * (Real.goldenRatio⁻¹ * Real.binEntropy (x ^ 2)) := hmul
    _ = (Real.goldenRatio * Real.goldenRatio⁻¹) * Real.binEntropy (x ^ 2) := by ring
    _ = Real.binEntropy (x ^ 2) := by
        rw [mul_inv_cancel₀ Real.goldenRatio_ne_zero, one_mul]

/-- Equality characterization in Boppana's binary entropy inequality: for `x ∈ [0, 1]`,
`Real.binEntropy (x ^ 2) = Real.goldenRatio * x * Real.binEntropy x` iff
`x = 0 ∨ x = 1 / Real.goldenRatio ∨ x = 1`. -/
theorem boppana_eq_iff {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.binEntropy (x ^ 2) = Real.goldenRatio * x * Real.binEntropy x ↔
      x = 0 ∨ x = 1 / Real.goldenRatio ∨ x = 1 := by
  have h := generalizedBoppana_eq_iff (k := 2) (by norm_num) hx0 hx1
  rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_two, alphaParam_two] at h
  have hφ : Real.goldenRatio ≠ 0 := Real.goldenRatio_ne_zero
  have hcrit : 1 / (1 + Real.goldenRatio⁻¹) = 1 / Real.goldenRatio := by
    have hsq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
    have h1 : 1 + Real.goldenRatio⁻¹ = Real.goldenRatio := by
      have hmul : (1 + Real.goldenRatio⁻¹) * Real.goldenRatio = Real.goldenRatio + 1 := by
        field_simp
      rw [← hsq] at hmul
      exact mul_right_cancel₀ hφ (by linarith [hmul])
    rw [h1]
  rw [hcrit] at h
  rw [← h]
  constructor
  · intro heq
    calc
      Real.goldenRatio⁻¹ * Real.binEntropy (x ^ 2)
        = Real.goldenRatio⁻¹ * (Real.goldenRatio * x * Real.binEntropy x) := by rw [heq]
      _ = (Real.goldenRatio⁻¹ * Real.goldenRatio) * (x * Real.binEntropy x) := by ring
      _ = x * Real.binEntropy x := by rw [inv_mul_cancel₀ hφ, one_mul]
  · intro heq
    calc
      Real.binEntropy (x ^ 2)
        = Real.goldenRatio * (Real.goldenRatio⁻¹ * Real.binEntropy (x ^ 2)) := by
            rw [← mul_assoc, mul_inv_cancel₀ hφ, one_mul]
      _ = Real.goldenRatio * (x * Real.binEntropy x) := by rw [heq]
      _ = Real.goldenRatio * x * Real.binEntropy x := by ring

/-! ### Multivariable Boppana–Yuster inequality -/

private noncomputable def boppanaJensenFn (t : ℝ) : ℝ :=
  Real.exp t * Real.binEntropy (Real.exp (-t))

private lemma hasDerivAt_boppanaJensenFn {t : ℝ} (ht : 0 < t) :
    HasDerivAt boppanaJensenFn (-Real.exp t * Real.log (1 - Real.exp (-t))) t := by
  have hp0 : 0 < Real.exp (-t) := Real.exp_pos (-t)
  have hp1 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
  have hd_exp : HasDerivAt Real.exp (Real.exp t) t := Real.hasDerivAt_exp t
  have hd_negexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-t)) t := by
    simpa [Function.comp_def] using (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
  have hd_ent : HasDerivAt (fun u : ℝ ↦ Real.binEntropy (Real.exp (-u)))
      ((Real.log (1 - Real.exp (-t)) - Real.log (Real.exp (-t))) * (-Real.exp (-t))) t :=
    (Real.hasDerivAt_binEntropy hp0.ne' hp1.ne).comp t hd_negexp
  have hprod := hd_exp.mul hd_ent
  refine hprod.congr_deriv ?_
  rw [Real.log_exp, binEntropy_eq_neg_mul_log, Real.log_exp]
  have hcancel : Real.exp t * Real.exp (-t) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc
    Real.exp t * (-Real.exp (-t) * -t - (1 - Real.exp (-t)) * Real.log (1 - Real.exp (-t))) +
        Real.exp t * ((Real.log (1 - Real.exp (-t)) - -t) * -Real.exp (-t))
      = Real.exp t * Real.exp (-t) * t -
          (Real.exp t - Real.exp t * Real.exp (-t)) * Real.log (1 - Real.exp (-t)) -
          Real.exp t * Real.exp (-t) * (Real.log (1 - Real.exp (-t)) + t) := by ring
    _ = 1 * t - (Real.exp t - 1) * Real.log (1 - Real.exp (-t)) -
          1 * (Real.log (1 - Real.exp (-t)) + t) := by rw [hcancel]
    _ = -Real.exp t * Real.log (1 - Real.exp (-t)) := by ring

private lemma strictAntiOn_deriv_boppanaJensenFn :
    StrictAntiOn (fun t : ℝ ↦ -Real.exp t * Real.log (1 - Real.exp (-t))) (Set.Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) ?_ ?_
  · intro t ht
    have ht0 : 0 < t := ht
    have hy0 : 0 < 1 - Real.exp (-t) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht0))
    have hsub_cont : ContinuousAt (fun u : ℝ ↦ 1 - Real.exp (-u)) t := by fun_prop
    have hd_log : ContinuousAt (fun u : ℝ ↦ Real.log (1 - Real.exp (-u))) t :=
      (Real.continuousAt_log hy0.ne').comp_of_eq hsub_cont rfl
    exact (Real.continuous_exp.continuousAt.neg.mul hd_log).continuousWithinAt
  · intro t ht
    rw [interior_Ioi] at ht
    have ht0 : 0 < t := ht
    have hy0 : 0 < 1 - Real.exp (-t) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht0))
    have hy1 : 1 - Real.exp (-t) < 1 := sub_lt_self 1 (Real.exp_pos (-t))
    have hd_sub : HasDerivAt (fun u : ℝ ↦ 1 - Real.exp (-u)) (Real.exp (-t)) t := by
      have hneg : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-t)) t := by
        simpa [Function.comp_def] using (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
      simpa using hneg.const_sub 1
    have hd_log : HasDerivAt (fun u : ℝ ↦ Real.log (1 - Real.exp (-u)))
        ((1 - Real.exp (-t))⁻¹ * Real.exp (-t)) t := by
      simpa [Function.comp_def, mul_comm] using (Real.hasDerivAt_log hy0.ne').comp t hd_sub
    have hd_g : HasDerivAt (fun u : ℝ ↦ -Real.exp u * Real.log (1 - Real.exp (-u)))
        ((-Real.exp t) * Real.log (1 - Real.exp (-t)) +
          (-Real.exp t) * ((1 - Real.exp (-t))⁻¹ * Real.exp (-t))) t :=
      (Real.hasDerivAt_exp t).neg.mul hd_log
    rw [hd_g.deriv]
    set y : ℝ := 1 - Real.exp (-t)
    have h1y : 1 - y = Real.exp (-t) := by dsimp [y]; ring
    have hexpt : Real.exp t = (1 - y)⁻¹ := by
      rw [h1y, Real.exp_neg, inv_inv]
    have hcancel : Real.exp t * Real.exp (-t) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hrew : (-Real.exp t) * Real.log y + (-Real.exp t) * (y⁻¹ * Real.exp (-t)) =
        -(y * Real.log y - (y - 1)) / (y * (1 - y)) := by
      have hy_ne : y ≠ 0 := hy0.ne'
      have h1y_ne : 1 - y ≠ 0 := by rw [h1y]; exact (Real.exp_pos (-t)).ne'
      calc
        (-Real.exp t) * Real.log y + (-Real.exp t) * (y⁻¹ * Real.exp (-t))
          = -(1 - y)⁻¹ * Real.log y - y⁻¹ * (Real.exp t * Real.exp (-t)) := by
              rw [hexpt]; ring
        _ = -(1 - y)⁻¹ * Real.log y - y⁻¹ := by rw [hcancel, mul_one]
        _ = -(y * Real.log y - (y - 1)) / (y * (1 - y)) := by
              field_simp
              ring
    rw [hrew]
    have hlog_ineq : y - 1 < y * Real.log y :=
      Real.self_sub_one_lt_mul_log hy0.le hy1.ne
    have h1y_pos : 0 < 1 - y := by rw [h1y]; exact Real.exp_pos (-t)
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (sub_pos.mpr hlog_ineq)) (mul_pos hy0 h1y_pos)

private lemma concaveOn_boppanaJensenFn : ConcaveOn ℝ (Set.Ici 0) boppanaJensenFn := by
  have hcont : ContinuousOn boppanaJensenFn (Set.Ici 0) :=
    (Real.continuous_exp.mul (Real.binEntropy_continuous.comp
      (Real.continuous_exp.comp continuous_neg))).continuousOn
  have hdiff : DifferentiableOn ℝ boppanaJensenFn (interior (Set.Ici 0)) := by
    intro t ht
    rw [interior_Ici] at ht
    exact (hasDerivAt_boppanaJensenFn ht).differentiableAt.differentiableWithinAt
  have hanti : AntitoneOn (deriv boppanaJensenFn) (interior (Set.Ici 0)) := by
    rw [interior_Ici]
    intro t₁ ht₁ t₂ ht₂ hle
    rw [(hasDerivAt_boppanaJensenFn ht₁).deriv, (hasDerivAt_boppanaJensenFn ht₂).deriv]
    exact strictAntiOn_deriv_boppanaJensenFn.antitoneOn ht₁ ht₂ hle
  exact hanti.concaveOn_of_deriv (convex_Ici 0) hcont hdiff

/-- Multivariable Boppana–Yuster inequality: for an integer `k ≥ 2` and `x j ∈ [0, 1]`,
`((1 : ℝ) / k) * ∑ j, (∏ l ≠ j, x l) * binEntropy (x j) ≤ alphaParam k * binEntropy (∏ j, x j)`. -/
theorem alphaParam_mul_binEntropy_prod_ge {k : ℕ} (hk : 2 ≤ k) (x : Fin k → ℝ)
    (hx : ∀ j, x j ∈ Set.Icc (0 : ℝ) 1) :
    ((1 : ℝ) / k) * ∑ j : Fin k, (∏ l ∈ Finset.univ.erase j, x l) * Real.binEntropy (x j) ≤
      alphaParam k * Real.binEntropy (∏ j : Fin k, x j) := by
  by_cases hzero : ∃ j₀ : Fin k, x j₀ = 0
  · obtain ⟨j₀, hj₀⟩ := hzero
    have hprod_zero : ∏ j : Fin k, x j = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j₀) hj₀
    have hsum_zero :
        ∑ j : Fin k, (∏ l ∈ Finset.univ.erase j, x l) * Real.binEntropy (x j) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hjj : j = j₀
      · subst hjj
        simp [hj₀]
      · have hmem : j₀ ∈ Finset.univ.erase j :=
          Finset.mem_erase.mpr ⟨Ne.symm hjj, Finset.mem_univ j₀⟩
        simp [Finset.prod_eq_zero hmem hj₀]
    rw [hsum_zero, hprod_zero, Real.binEntropy_zero, mul_zero, mul_zero]
  push Not at hzero
  have hx_pos : ∀ j : Fin k, 0 < x j := fun j ↦ lt_of_le_of_ne (hx j).1 (Ne.symm (hzero j))
  have hk_real : 1 < (k : ℝ) := by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hk_pos : 0 < (k : ℝ) := zero_lt_one.trans hk_real
  let P : ℝ := ∏ j : Fin k, x j
  have hP_pos : 0 < P := Finset.prod_pos fun j _ ↦ hx_pos j
  have hP_le : P ≤ 1 := Finset.prod_le_one₀ (fun j _ ↦ (hx j).1) (fun j _ ↦ (hx j).2)
  let t : Fin k → ℝ := fun j ↦ -Real.log (x j)
  have ht_nonneg : ∀ j ∈ (Finset.univ : Finset (Fin k)), t j ∈ Set.Ici (0 : ℝ) := by
    intro j _
    exact neg_nonneg.mpr (Real.log_nonpos (hx j).1 (hx j).2)
  let w : Fin k → ℝ := fun _ ↦ (1 : ℝ) / k
  have hw_nonneg : ∀ j ∈ (Finset.univ : Finset (Fin k)), 0 ≤ w j := fun _ _ ↦ by positivity
  have hw_sum : ∑ j ∈ (Finset.univ : Finset (Fin k)), w j = 1 := by
    simp only [w, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_one_div_cancel hk_pos.ne'
  have hjensen := concaveOn_boppanaJensenFn.le_map_sum hw_nonneg hw_sum ht_nonneg
  have hterm : ∀ j : Fin k,
      (∏ l ∈ Finset.univ.erase j, x l) * Real.binEntropy (x j) =
        P * boppanaJensenFn (t j) := by
    intro j
    have hprod_erase : x j * (∏ l ∈ Finset.univ.erase j, x l) = P :=
      Finset.mul_prod_erase Finset.univ x (Finset.mem_univ j)
    have herase_eq : ∏ l ∈ Finset.univ.erase j, x l = P * (x j)⁻¹ := by
      have hxne : x j ≠ 0 := (hx_pos j).ne'
      calc
        ∏ l ∈ Finset.univ.erase j, x l = (x j * ∏ l ∈ Finset.univ.erase j, x l) * (x j)⁻¹ := by
          field_simp
        _ = P * (x j)⁻¹ := by rw [hprod_erase]
    rw [herase_eq]
    dsimp only [boppanaJensenFn, t]
    rw [neg_neg, Real.exp_log (hx_pos j), Real.exp_neg, Real.exp_log (hx_pos j), mul_assoc]
  have hLHS :
      ((1 : ℝ) / k) * ∑ j : Fin k, (∏ l ∈ Finset.univ.erase j, x l) * Real.binEntropy (x j) =
        P * ∑ j ∈ (Finset.univ : Finset (Fin k)), w j • boppanaJensenFn (t j) := by
    simp_rw [hterm, smul_eq_mul, w, ← Finset.mul_sum]
    ring
  let tbar : ℝ := ∑ j ∈ (Finset.univ : Finset (Fin k)), w j • t j
  let p : ℝ := P ^ ((1 : ℝ) / k)
  have hp_pos : 0 < p := Real.rpow_pos_of_pos hP_pos _
  have hp_le : p ≤ 1 := Real.rpow_le_one hP_pos.le hP_le (by positivity)
  have htbar_eq : tbar = -Real.log p := by
    dsimp only [tbar, w, t, p]
    simp_rw [smul_eq_mul, mul_neg, Finset.sum_neg_distrib, ← Finset.mul_sum]
    rw [Real.log_rpow hP_pos]
    congr 1
    dsimp only [P]
    rw [Real.log_prod (fun j _ ↦ (hx_pos j).ne')]
  have hp_pow : p ^ (k : ℝ) = P := by
    dsimp only [p]
    rw [← Real.rpow_mul hP_pos.le, one_div_mul_cancel hk_pos.ne', Real.rpow_one]
  have hRHS_jensen : P * boppanaJensenFn tbar = p ^ ((k : ℝ) - 1) * Real.binEntropy p := by
    dsimp only [boppanaJensenFn]
    rw [htbar_eq, neg_neg, Real.exp_log hp_pos, Real.exp_neg, Real.exp_log hp_pos, ← hp_pow]
    have hp_sub : p ^ (k : ℝ) * p⁻¹ = p ^ ((k : ℝ) - 1) :=
      (Real.rpow_sub_one hp_pos.ne' (k : ℝ)).symm
    rw [← mul_assoc, hp_sub]
  have hstep1 :
      ((1 : ℝ) / k) * ∑ j : Fin k, (∏ l ∈ Finset.univ.erase j, x l) * Real.binEntropy (x j) ≤
        p ^ ((k : ℝ) - 1) * Real.binEntropy p := by
    rw [hLHS, ← hRHS_jensen]
    exact mul_le_mul_of_nonneg_left hjensen hP_pos.le
  have hstep2 := generalizedBoppana_ineq hk_real hp_pos.le hp_le
  rw [hp_pow] at hstep2
  exact hstep1.trans hstep2

end Papers.arxiv_2601_19327
