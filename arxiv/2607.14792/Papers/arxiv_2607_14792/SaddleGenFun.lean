module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vanessa Dan, "On the degree distribution of
   large tentacular Bienaymé-Galton-Watson trees", arXiv:2607.14792,
   https://arxiv.org/abs/2607.14792v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_14792.Defs
public import PaperLib.Probability.RandomWalk.TiltedGenFun
import Mathlib.Analysis.Calculus.Taylor

/-!
# Generating Functions, Inverse Tilt Factors, and Order-$d$ Taylor Comparison

This module defines the generating functions, exponential tilt ratios, and inverse tilt factors of
the nonnegative step law $\xi = \mathrm{nonnegStepLaw}\;\mu$ and the $d$-truncated step law
$\xi_d = \mathrm{truncStepLaw}\;\mu\;d$, establishes their analyticity and Taylor comparison up to
order $d - 1$, and links them to `ProbabilityTheory.natGenFun` and
`ProbabilityTheory.natTiltLogDeriv` for `arXiv:2607.14792v1`.

## Main declarations

- `Papers.arxiv_2607_14792.nonnegGenFun`, `Papers.arxiv_2607_14792.truncGenFun`:
  probability generating functions $G$ and $G_d$.
- `Papers.arxiv_2607_14792.nonnegTiltRatio`, `Papers.arxiv_2607_14792.truncTiltRatio`,
  `Papers.arxiv_2607_14792.nonnegInvTilt`, `Papers.arxiv_2607_14792.truncInvTilt`,
  `Papers.arxiv_2607_14792.truncNormFactor`: tilt ratios and inverse tilt factors.
- `Papers.arxiv_2607_14792.taylor_zero_isLittleO`,
  `Papers.arxiv_2607_14792.taylor_zero_isBigO`,
  `Papers.arxiv_2607_14792.taylorCoeff_eq_of_isLittleO`: local Taylor uniqueness around $0$.
- `Papers.arxiv_2607_14792.nonnegInvTilt_sub_truncInvTilt_isBigO`,
  `Papers.arxiv_2607_14792.iteratedDeriv_nonnegInvTilt_eq_truncInvTilt`,
  `Papers.arxiv_2607_14792.iteratedDeriv_truncInvTilt_sub_nonnegInvTilt`: order-$d$ Taylor
  perturbation between $\Phi$ and $\Phi_d$.
- `Papers.arxiv_2607_14792.nonnegTiltRatio_eq_natTiltLogDeriv`,
  `Papers.arxiv_2607_14792.truncTiltRatio_eq_natTiltLogDeriv`,
  `Papers.arxiv_2607_14792.exists_nonneg_and_trunc_saddlepoint`: bridge to
  `ProbabilityTheory.exists_eventually_saddlepoint`.

## Source correspondence

- `main.tex` (`arXiv:2607.14792v1`): Sections 4.1.1 and 4.1.2
  (`\label{secW'}`, `\eqref{formule_b}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_14792

open MeasureTheory ProbabilityTheory Filter Topology Finset Asymptotics
open scoped Nat

/-! ### 1. Generating functions and inverse tilt factors -/

section GeneratingFunctions

/-- Probability generating function $G(x) = \sum_{i=0}^\infty \xi(i) x^i$ of the conditioned
positive-offspring step distribution $\xi = \mathrm{nonnegStepLaw}\;\mu$. -/
noncomputable def nonnegGenFun (μ : Measure ℕ) (x : ℝ) : ℝ :=
  ∑' i : ℕ, (nonnegStepLaw μ).real {i} * x ^ i

/-- Definitional unfolding of `Papers.arxiv_2607_14792.nonnegGenFun`. -/
theorem nonnegGenFun_def (μ : Measure ℕ) (x : ℝ) :
    nonnegGenFun μ x = ∑' i : ℕ, (nonnegStepLaw μ).real {i} * x ^ i := by rfl

/-- Probability generating function $G_d(x) = \sum_{i=0}^{d-1} \xi_d(i) x^i$ of the
$d$-truncated step distribution $\xi_d = \mathrm{truncStepLaw}\;\mu\;d$. -/
noncomputable def truncGenFun (μ : Measure ℕ) (d : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range d, (truncStepLaw μ d).real {i} * x ^ i

/-- Definitional unfolding of `Papers.arxiv_2607_14792.truncGenFun`. -/
theorem truncGenFun_def (μ : Measure ℕ) (d : ℕ) (x : ℝ) :
    truncGenFun μ d x = ∑ i ∈ Finset.range d, (truncStepLaw μ d).real {i} * x ^ i := by rfl

/-- Exponential tilt ratio $x G'(x) / G(x)$ associated with `nonnegGenFun`. -/
noncomputable def nonnegTiltRatio (μ : Measure ℕ) (x : ℝ) : ℝ :=
  x * deriv (nonnegGenFun μ) x / nonnegGenFun μ x

/-- Definitional unfolding of `Papers.arxiv_2607_14792.nonnegTiltRatio`. -/
theorem nonnegTiltRatio_def (μ : Measure ℕ) (x : ℝ) :
    nonnegTiltRatio μ x = x * deriv (nonnegGenFun μ) x / nonnegGenFun μ x := by rfl

/-- Exponential tilt ratio $x G_d'(x) / G_d(x)$ associated with `truncGenFun`. -/
noncomputable def truncTiltRatio (μ : Measure ℕ) (d : ℕ) (x : ℝ) : ℝ :=
  x * deriv (truncGenFun μ d) x / truncGenFun μ d x

/-- Definitional unfolding of `Papers.arxiv_2607_14792.truncTiltRatio`. -/
theorem truncTiltRatio_def (μ : Measure ℕ) (d : ℕ) (x : ℝ) :
    truncTiltRatio μ d x = x * deriv (truncGenFun μ d) x / truncGenFun μ d x := by rfl

/-- Inverse tilt factor $\Phi(x) = G(x) / G'(x)$ associated with `nonnegGenFun`. -/
noncomputable def nonnegInvTilt (μ : Measure ℕ) (x : ℝ) : ℝ :=
  nonnegGenFun μ x / deriv (nonnegGenFun μ) x

/-- Definitional unfolding of `Papers.arxiv_2607_14792.nonnegInvTilt`. -/
theorem nonnegInvTilt_def (μ : Measure ℕ) (x : ℝ) :
    nonnegInvTilt μ x = nonnegGenFun μ x / deriv (nonnegGenFun μ) x := by rfl

/-- Inverse tilt factor $\Phi_d(x) = G_d(x) / G_d'(x)$ associated with `truncGenFun`. -/
noncomputable def truncInvTilt (μ : Measure ℕ) (d : ℕ) (x : ℝ) : ℝ :=
  truncGenFun μ d x / deriv (truncGenFun μ d) x

/-- Definitional unfolding of `Papers.arxiv_2607_14792.truncInvTilt`. -/
theorem truncInvTilt_def (μ : Measure ℕ) (d : ℕ) (x : ℝ) :
    truncInvTilt μ d x = truncGenFun μ d x / deriv (truncGenFun μ d) x := by rfl

/-- Normalization constant $c_\mu = (1 - \mu_{\mathbb{R}}(\{0\})) / \sum_{j=0}^{d-1}
\mu_{\mathbb{R}}(\{j+1\})$ relating `truncStepLaw` and `nonnegStepLaw`. -/
noncomputable def truncNormFactor (μ : Measure ℕ) (d : ℕ) : ℝ :=
  (1 - μ.real {0}) / ∑ j ∈ Finset.range d, μ.real {j + 1}

/-- Definitional unfolding of `Papers.arxiv_2607_14792.truncNormFactor`. -/
theorem truncNormFactor_def (μ : Measure ℕ) (d : ℕ) :
    truncNormFactor μ d = (1 - μ.real {0}) / ∑ j ∈ Finset.range d, μ.real {j + 1} := by rfl

/-- Positivity of `(nonnegStepLaw μ).real {k}` when `μ.real {0} < 1` and `0 < μ.real {k + 1}`. -/
theorem nonnegStepLaw_pos_of_pos {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (h0 : μ.real {0} < 1) {k : ℕ} (hk : 0 < μ.real {k + 1}) :
    0 < (nonnegStepLaw μ).real {k} := by
  rw [nonnegStepLaw_real_singleton]; exact div_pos hk (sub_pos.mpr h0)

/-- On $[-1, 1]$, `nonnegGenFun μ x` agrees with `TauCeti.Probability.pgf id (nonnegStepLaw μ) x`.
-/
theorem nonnegGenFun_eq_pgf (μ : Measure ℕ) [IsProbabilityMeasure μ] (h0 : μ.real {0} < 1)
    {x : ℝ} (hx : |x| ≤ 1) :
    nonnegGenFun μ x = TauCeti.Probability.pgf id (nonnegStepLaw μ) x := by
  have := isProbabilityMeasure_nonnegStepLaw μ h0
  exact (TauCeti.Probability.pgf_eq_tsum (nonnegStepLaw μ) hx).symm

/-- Near $0$, `nonnegGenFun μ` agrees eventually with
`TauCeti.Probability.pgf id (nonnegStepLaw μ)`. -/
theorem nonnegGenFun_eventuallyEq_pgf (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (h0 : μ.real {0} < 1) :
    nonnegGenFun μ =ᶠ[𝓝 0] TauCeti.Probability.pgf id (nonnegStepLaw μ) :=
  Filter.eventuallyEq_of_mem (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1))
    fun _ hx ↦ nonnegGenFun_eq_pgf μ h0 (abs_le.mpr ⟨hx.1.le, hx.2.le⟩)

/-- `nonnegGenFun μ` is real-analytic on $(-1, 1)$. -/
theorem analyticOnNhd_nonnegGenFun (μ : Measure ℕ) [IsProbabilityMeasure μ] (h0 : μ.real {0} < 1) :
    AnalyticOnNhd ℝ (nonnegGenFun μ) (Set.Ioo (-1) 1) := by
  have := isProbabilityMeasure_nonnegStepLaw μ h0
  exact (TauCeti.Probability.analyticOnNhd_pgf (nonnegStepLaw μ)).congr isOpen_Ioo
    fun _ hx ↦ (nonnegGenFun_eq_pgf μ h0 (abs_le.mpr ⟨hx.1.le, hx.2.le⟩)).symm

/-- `nonnegGenFun μ` is $C^m$ at every point of $(-1, 1)$. -/
theorem contDiffAt_nonnegGenFun (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (h0 : μ.real {0} < 1) (m : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo (-1) 1) :
    ContDiffAt ℝ m (nonnegGenFun μ) x :=
  (analyticOnNhd_nonnegGenFun μ h0 x hx).contDiffAt.of_le le_top

/-- The $i$-th derivative of `nonnegGenFun μ` at $0$ equals $i!\,\xi(\{i\})$. -/
theorem iteratedDeriv_nonnegGenFun_zero (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (h0 : μ.real {0} < 1) (i : ℕ) :
    iteratedDeriv i (nonnegGenFun μ) 0 = (i.factorial : ℝ) * (nonnegStepLaw μ).real {i} := by
  have := isProbabilityMeasure_nonnegStepLaw μ h0
  rw [(nonnegGenFun_eventuallyEq_pgf μ h0).iteratedDeriv_eq i,
    TauCeti.Probability.iteratedDeriv_pgf_zero]

/-- Evaluation of `nonnegGenFun μ` at $0$. -/
theorem nonnegGenFun_zero (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    nonnegGenFun μ 0 = μ.real {1} / (1 - μ.real {0}) := by
  rw [nonnegGenFun_def, tsum_eq_single 0] <;> simp_all [zero_pow]

/-- First derivative of `nonnegGenFun μ` at $0$. -/
theorem deriv_nonnegGenFun_zero (μ : Measure ℕ) [IsProbabilityMeasure μ] (h0 : μ.real {0} < 1) :
    deriv (nonnegGenFun μ) 0 = μ.real {2} / (1 - μ.real {0}) := by
  simpa [iteratedDeriv_one, nonnegStepLaw_real_singleton] using
    iteratedDeriv_nonnegGenFun_zero μ h0 1

/-- Evaluation of `nonnegInvTilt μ` at $0$. -/
theorem nonnegInvTilt_zero (μ : Measure ℕ) [IsProbabilityMeasure μ] (h0 : μ.real {0} < 1)
    (h2 : μ.real {2} ≠ 0) : nonnegInvTilt μ 0 = μ.real {1} / μ.real {2} := by
  rw [nonnegInvTilt_def, nonnegGenFun_zero, deriv_nonnegGenFun_zero μ h0]
  field_simp [(sub_pos.mpr h0).ne', h2]

/-- On $[0, 1]$, `nonnegGenFun μ x` is bounded above by $1$. -/
theorem nonnegGenFun_le_one (μ : Measure ℕ) [IsProbabilityMeasure μ] (h0 : μ.real {0} < 1)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : nonnegGenFun μ x ≤ 1 := by
  have := isProbabilityMeasure_nonnegStepLaw μ h0
  have hsum := (TauCeti.Probability.hasSum_pgf (nonnegStepLaw μ)
    (abs_le.mpr ⟨by linarith, hx1⟩)).summable
  have hsum1 := (TauCeti.Probability.hasSum_pgf (nonnegStepLaw μ) (t := 1) (by norm_num)).summable
  have hle : nonnegGenFun μ x ≤ nonnegGenFun μ 1 := hsum.tsum_le_tsum (fun _ ↦
    mul_le_mul_of_nonneg_left (by simpa using pow_le_one₀ hx0 hx1) measureReal_nonneg) hsum1
  have hone : nonnegGenFun μ 1 = 1 := by
    rw [nonnegGenFun_eq_pgf μ h0 (by norm_num), TauCeti.Probability.pgf_one]; simp [Measure.real]
  linarith

/-- On $[0, 1]$, `nonnegGenFun μ x` is strictly positive whenever $\mu_{\mathbb{R}}(\{1\}) > 0$.
-/
theorem nonnegGenFun_pos (μ : Measure ℕ) [IsProbabilityMeasure μ] (h0 : μ.real {0} < 1)
    (h1 : 0 < μ.real {1}) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : 0 < nonnegGenFun μ x := by
  have := isProbabilityMeasure_nonnegStepLaw μ h0
  have hsum := (TauCeti.Probability.hasSum_pgf (nonnegStepLaw μ)
    (abs_le.mpr ⟨by linarith, hx1⟩)).summable
  have hle : (nonnegStepLaw μ).real {0} ≤ nonnegGenFun μ x := by
    rw [nonnegGenFun_def]
    simpa using hsum.le_tsum 0 fun i _ ↦ mul_nonneg measureReal_nonneg (pow_nonneg hx0 i)
  exact lt_of_lt_of_le (nonnegStepLaw_pos_of_pos h0 h1) hle

private lemma summable_mul_nonnegStepLaw_pow (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (h0 : μ.real {0} < 1) {x : ℝ} (hx : |x| < 1) :
    Summable (fun k : ℕ ↦ (k : ℝ) * (nonnegStepLaw μ).real {k} * x ^ (k - 1)) := by
  have := isProbabilityMeasure_nonnegStepLaw μ h0
  have hgeom : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * |x| ^ k) := by
    have hnorm : ‖|x|‖ < 1 := by simpa [Real.norm_eq_abs, abs_abs] using hx
    convert (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).summable.add
      (hasSum_geometric_of_norm_lt_one hnorm).summable using 1
    ext k; push_cast; ring
  have hshift : Summable (fun k : ℕ ↦ (k : ℝ) * |x| ^ (k - 1)) := by
    rw [← summable_nat_add_iff 1]; simpa [Nat.add_sub_cancel] using hgeom
  refine hshift.of_norm_bounded fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg k),
    abs_of_nonneg measureReal_nonneg]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (Nat.cast_nonneg k) measureReal_le_one) (pow_nonneg (abs_nonneg x) _)

/-- On $(-1, 1)$, `deriv (nonnegGenFun μ) x` equals the termwise differentiated series. -/
theorem deriv_nonnegGenFun_eq_tsum (μ : Measure ℕ) [IsProbabilityMeasure μ] (h0 : μ.real {0} < 1)
    {x : ℝ} (hx : x ∈ Set.Ioo (-1) 1) :
    deriv (nonnegGenFun μ) x = ∑' k : ℕ, (k : ℝ) * (nonnegStepLaw μ).real {k} * x ^ (k - 1) := by
  have := isProbabilityMeasure_nonnegStepLaw μ h0
  have heq : nonnegGenFun μ =ᶠ[𝓝 x] TauCeti.Probability.pgf id (nonnegStepLaw μ) :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx) fun _ hy ↦
      nonnegGenFun_eq_pgf μ h0 (abs_le.mpr ⟨hy.1.le, hy.2.le⟩)
  have hball : ‖x‖ₑ < (1 : ENNReal) := by
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
    exact abs_lt.mpr hx
  rw [heq.deriv_eq, ← iteratedDeriv_one]
  simpa [Nat.descFactorial_one] using (TauCeti.Probability.hasFPowerSeriesOnBall_pgf
    (nonnegStepLaw μ)).iteratedDeriv_eq_tsum_descFactorial_mul_pow hball 1

/-- On $[0, 1)$, `deriv (nonnegGenFun μ) x` is strictly positive whenever
$\mu_{\mathbb{R}}(\{2\}) > 0$. -/
theorem deriv_nonnegGenFun_pos (μ : Measure ℕ) [IsProbabilityMeasure μ] (h0 : μ.real {0} < 1)
    (h2 : 0 < μ.real {2}) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    0 < deriv (nonnegGenFun μ) x := by
  have hx : x ∈ Set.Ioo (-1) 1 := ⟨by linarith, hx1⟩
  rw [deriv_nonnegGenFun_eq_tsum μ h0 hx]
  have hle : (nonnegStepLaw μ).real {1} ≤
      ∑' k : ℕ, (k : ℝ) * (nonnegStepLaw μ).real {k} * x ^ (k - 1) := by
    simpa using (summable_mul_nonnegStepLaw_pow μ h0 (abs_lt.mpr hx)).le_tsum 1 fun k _ ↦
      mul_nonneg (mul_nonneg (Nat.cast_nonneg k) measureReal_nonneg) (pow_nonneg hx0 _)
  exact lt_of_lt_of_le (nonnegStepLaw_pos_of_pos h0 h2) hle

/-- On $[0, 1)$, `nonnegInvTilt μ x` is strictly positive. -/
theorem nonnegInvTilt_pos (μ : Measure ℕ) [IsProbabilityMeasure μ] (h0 : μ.real {0} < 1)
    (h1 : 0 < μ.real {1}) (h2 : 0 < μ.real {2}) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    0 < nonnegInvTilt μ x :=
  div_pos (nonnegGenFun_pos μ h0 h1 hx0 hx1.le) (deriv_nonnegGenFun_pos μ h0 h2 hx0 hx1)

/-- `nonnegInvTilt μ` is real-analytic at $0$ when $\mu_{\mathbb{R}}(\{0\}) < 1$ and
$\mu_{\mathbb{R}}(\{2\}) > 0$. -/
theorem analyticAt_nonnegInvTilt_zero (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (h0 : μ.real {0} < 1) (h2 : 0 < μ.real {2}) : AnalyticAt ℝ (nonnegInvTilt μ) 0 := by
  have hG := analyticOnNhd_nonnegGenFun μ h0 0 (by simp)
  exact hG.div hG.deriv
    (by rw [deriv_nonnegGenFun_zero μ h0]; exact div_ne_zero h2.ne' (sub_pos.mpr h0).ne')

/-- The saddlepoint equation `nonnegTiltRatio μ x = q` implies
$x = q \cdot \mathrm{nonnegInvTilt}\;\mu\;x$ on $[0, 1)$. -/
theorem eq_mul_nonnegInvTilt_of_nonnegTiltRatio_eq (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (h0 : μ.real {0} < 1) (h1 : 0 < μ.real {1}) (h2 : 0 < μ.real {2})
    {x q : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (hq : nonnegTiltRatio μ x = q) :
    x = q * nonnegInvTilt μ x := by
  have hGne : nonnegGenFun μ x ≠ 0 := (nonnegGenFun_pos μ h0 h1 hx0 hx1.le).ne'
  have hdne : deriv (nonnegGenFun μ) x ≠ 0 := (deriv_nonnegGenFun_pos μ h0 h2 hx0 hx1).ne'
  rw [← hq, nonnegTiltRatio_def, nonnegInvTilt_def]; field_simp [hGne, hdne]

/-- Any sequence $b_n \in [0, 1)$ solving `nonnegTiltRatio μ (b n) = q n` with $q_n \to 0$
automatically satisfies $b_n \to 0$. -/
theorem tendsto_of_nonnegTiltRatio_eq (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (h0 : μ.real {0} < 1) (h1 : 0 < μ.real {1}) (h2 : 0 < μ.real {2}) {b q : ℕ → ℝ}
    (hb : ∀ᶠ n in atTop, b n ∈ Set.Ico 0 1) (heq : ∀ᶠ n in atTop, nonnegTiltRatio μ (b n) = q n)
    (hq : Tendsto q atTop (𝓝 0)) : Tendsto b atTop (𝓝 0) := by
  have hlim0 : Tendsto (fun n ↦ q n / (nonnegStepLaw μ).real {1}) atTop (𝓝 0) := by
    simpa using hq.div_const ((nonnegStepLaw μ).real {1})
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim0
    (hb.mono fun _ h ↦ h.1) ?_
  filter_upwards [hb, heq] with n hn hqn
  have hG1 := nonnegGenFun_le_one μ h0 hn.1 hn.2.le
  have hGpos := nonnegGenFun_pos μ h0 h1 hn.1 hn.2.le
  have hd_ge : (nonnegStepLaw μ).real {1} ≤ deriv (nonnegGenFun μ) (b n) := by
    rw [deriv_nonnegGenFun_eq_tsum μ h0 ⟨by linarith [hn.1], hn.2⟩]
    have hsum := summable_mul_nonnegStepLaw_pow μ h0 (abs_lt.mpr ⟨by linarith [hn.1], hn.2⟩)
    simpa using hsum.le_tsum 1 fun (k : ℕ) _ ↦
      mul_nonneg (mul_nonneg (Nat.cast_nonneg k) measureReal_nonneg) (pow_nonneg hn.1 _)
  have hle : b n * (nonnegStepLaw μ).real {1} ≤ q n := by
    rw [← hqn, nonnegTiltRatio_def, le_div_iff₀ hGpos]
    nlinarith [mul_le_mul_of_nonneg_left hd_ge hn.1,
      mul_nonneg hn.1 (deriv_nonnegGenFun_pos μ h0 h2 hn.1 hn.2).le]
  exact (le_div_iff₀ (nonnegStepLaw_pos_of_pos h0 h2)).mpr hle

private lemma measureReal_succ_eq_zero_of_one {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (h1 : 1 - μ.real {0} = 0) (k : ℕ) : μ.real {k + 1} = 0 := by
  have hle : μ.real ({0} ∪ {k + 1}) ≤ 1 := by simp
  rw [measureReal_union (by simp) (measurableSet_singleton (k + 1))] at hle
  linarith [measureReal_nonneg (μ := μ) (s := {k + 1})]

/-- Positivity of the partial sum $\sum_{j=0}^{d-1} \mu(\{j+1\})$ when $d \ge 1$ and
$\mu_{\mathbb{R}}(\{1\}) > 0$. -/
theorem trunc_sum_pos {μ : Measure ℕ} (h1 : 0 < μ.real {1}) (d : ℕ) (hd : 1 ≤ d) :
    0 < ∑ j ∈ Finset.range d, μ.real {j + 1} :=
  lt_of_lt_of_le h1 (Finset.single_le_sum (f := fun j : ℕ ↦ μ.real {j + 1})
    (fun _ _ ↦ measureReal_nonneg) (Finset.mem_range.mpr hd))

/-- `truncGenFun μ d x` equals `truncNormFactor μ d` times the truncated sum of `nonnegStepLaw μ`.
-/
theorem truncGenFun_eq_mul_sum (μ : Measure ℕ) [IsProbabilityMeasure μ] (d : ℕ) (x : ℝ) :
    truncGenFun μ d x =
      truncNormFactor μ d * ∑ i ∈ Finset.range d, (nonnegStepLaw μ).real {i} * x ^ i := by
  rw [truncGenFun_def, truncNormFactor_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hid : i < d := Finset.mem_range.mp hi
  simp only [truncStepLaw_real_singleton, hid, ↓reduceIte, nonnegStepLaw_real_singleton]
  by_cases h1 : 1 - μ.real {0} = 0
  · simp [h1, measureReal_succ_eq_zero_of_one h1 i]
  · field_simp [h1]

/-- `truncGenFun μ d` is real-analytic everywhere on $\mathbb{R}$. -/
theorem analyticOnNhd_truncGenFun (μ : Measure ℕ) (d : ℕ) :
    AnalyticOnNhd ℝ (truncGenFun μ d) Set.univ := by
  rw [show truncGenFun μ d = ∑ i ∈ Finset.range d, fun x : ℝ ↦ (truncStepLaw μ d).real {i} * x ^ i
    from funext fun x ↦ by simp [truncGenFun_def]]
  exact Finset.analyticOnNhd_sum (Finset.range d) fun i _ ↦
    analyticOnNhd_const.mul (AnalyticOnNhd.pow analyticOnNhd_id i)

/-- `truncGenFun μ d` is $C^m$ at every real point. -/
theorem contDiffAt_truncGenFun (μ : Measure ℕ) (d m : ℕ) (x : ℝ) :
    ContDiffAt ℝ m (truncGenFun μ d) x :=
  (analyticOnNhd_truncGenFun μ d x (Set.mem_univ x)).contDiffAt.of_le le_top

/-- Exact formula for `deriv (truncGenFun μ d) x` as a finite polynomial sum. -/
theorem deriv_truncGenFun_eq (μ : Measure ℕ) (d : ℕ) (x : ℝ) : deriv (truncGenFun μ d) x =
      ∑ i ∈ Finset.range (d - 1), ((i + 1 : ℝ) * (truncStepLaw μ d).real {i + 1}) * x ^ i := by
  have hderiv : HasDerivAt (truncGenFun μ d)
      (∑ i ∈ Finset.range d, (truncStepLaw μ d).real {i} * ((i : ℝ) * x ^ (i - 1))) x := by
    rw [show truncGenFun μ d = fun y ↦ ∑ i ∈ Finset.range d, (truncStepLaw μ d).real {i} * y ^ i
      from funext (truncGenFun_def μ d)]
    exact HasDerivAt.fun_sum fun i _ ↦ by
      simpa [mul_assoc] using (hasDerivAt_pow i x).const_mul ((truncStepLaw μ d).real {i})
  rw [hderiv.deriv]; cases d with
  | zero => simp
  | succ d' =>
    rw [Nat.add_sub_cancel, Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
    exact Finset.sum_congr rfl fun (i : ℕ) _ ↦ by rw [Nat.add_sub_cancel]; push_cast; ring

/-- `deriv (truncGenFun μ d) x` equals `truncNormFactor μ d` times the truncated derivative sum of
`nonnegStepLaw μ`. -/
theorem deriv_truncGenFun_eq_mul_sum (μ : Measure ℕ) [IsProbabilityMeasure μ] (d : ℕ) (x : ℝ) :
    deriv (truncGenFun μ d) x = truncNormFactor μ d *
        ∑ i ∈ Finset.range (d - 1), ((i + 1 : ℝ) * (nonnegStepLaw μ).real {i + 1}) * x ^ i := by
  rw [deriv_truncGenFun_eq, truncNormFactor_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hid : i + 1 < d := by have := Finset.mem_range.mp hi; omega
  simp only [truncStepLaw_real_singleton, hid, ↓reduceIte, nonnegStepLaw_real_singleton]
  by_cases h1 : 1 - μ.real {0} = 0
  · simp [h1, measureReal_succ_eq_zero_of_one h1 (i + 1)]
  · field_simp [h1]

/-- On $[0, \infty)$, `truncGenFun μ d x` is strictly positive when $d \ge 1$ and
$\mu_{\mathbb{R}}(\{1\}) > 0$. -/
theorem truncGenFun_pos (μ : Measure ℕ) {d : ℕ} (hd : 1 ≤ d) (h1 : 0 < μ.real {1})
    {x : ℝ} (hx0 : 0 ≤ x) : 0 < truncGenFun μ d x := by
  have hp0 : 0 < (truncStepLaw μ d).real {0} := by
    simp only [truncStepLaw_real_singleton, show 0 < d by omega, ↓reduceIte, zero_add]
    exact div_pos h1 (trunc_sum_pos h1 d hd)
  have hle : (truncStepLaw μ d).real {0} ≤ truncGenFun μ d x := by
    rw [truncGenFun_def]
    simpa using Finset.single_le_sum
      (f := fun i : ℕ ↦ (truncStepLaw μ d).real {i} * x ^ i)
      (fun i _ ↦ mul_nonneg measureReal_nonneg (pow_nonneg hx0 i))
      (Finset.mem_range.mpr (by omega : 0 < d))
  exact lt_of_lt_of_le hp0 hle

/-- On $[0, 1]$, `truncGenFun μ d x` is bounded above by $1$ when $d \ge 2$,
$\mu_{\mathbb{R}}(\{1\}) > 0$, and $\mu_{\mathbb{R}}(\{2\}) > 0$. -/
theorem truncGenFun_le_one (μ : Measure ℕ) {d : ℕ} (hd : 2 ≤ d) (h1 : 0 < μ.real {1})
    (h2 : 0 < μ.real {2}) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : truncGenFun μ d x ≤ 1 := by
  have := isProbabilityMeasure_truncStepLaw μ hd h1 h2
  rw [truncGenFun_def]; have hle : ∑ i ∈ Finset.range d, (truncStepLaw μ d).real {i} * x ^ i ≤
      ∑ i ∈ Finset.range d, (truncStepLaw μ d).real {i} :=
    Finset.sum_le_sum fun i _ ↦ mul_le_of_le_one_right measureReal_nonneg (pow_le_one₀ hx0 hx1)
  have hsum : ∑ i ∈ Finset.range d, (truncStepLaw μ d).real {i} = 1 := by
    have hcongr : ∑ i ∈ Finset.range d, (truncStepLaw μ d).real {i} =
        (∑ i ∈ Finset.range d, μ.real {i + 1}) / ∑ j ∈ Finset.range d, μ.real {j + 1} := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i hi ↦ by
        simp [truncStepLaw_real_singleton, Finset.mem_range.mp hi]
    rw [hcongr, div_self (trunc_sum_pos h1 d (by omega)).ne']
  linarith

/-- On $[0, \infty)$, `deriv (truncGenFun μ d) x` is strictly positive when $d \ge 2$,
$\mu_{\mathbb{R}}(\{1\}) > 0$, and $\mu_{\mathbb{R}}(\{2\}) > 0$. -/
theorem deriv_truncGenFun_pos (μ : Measure ℕ) {d : ℕ} (hd : 2 ≤ d) (h1 : 0 < μ.real {1})
    (h2 : 0 < μ.real {2}) {x : ℝ} (hx0 : 0 ≤ x) : 0 < deriv (truncGenFun μ d) x := by
  have hp1 : 0 < (truncStepLaw μ d).real {1} := by
    simp only [truncStepLaw_real_singleton, show 1 < d by omega, ↓reduceIte]
    exact div_pos h2 (trunc_sum_pos h1 d (by omega))
  have hle : (truncStepLaw μ d).real {1} ≤ deriv (truncGenFun μ d) x := by
    rw [deriv_truncGenFun_eq]
    simpa using Finset.single_le_sum
      (f := fun i : ℕ ↦ ((i + 1 : ℝ) * (truncStepLaw μ d).real {i + 1}) * x ^ i)
      (fun (i : ℕ) _ ↦ mul_nonneg (mul_nonneg (by positivity) measureReal_nonneg)
        (pow_nonneg hx0 i))
      (Finset.mem_range.mpr (by omega : 0 < d - 1))
  exact lt_of_lt_of_le hp1 hle

/-- `truncTiltRatio μ d x` expressed in terms of `nonnegStepLaw μ` (independent of
`truncNormFactor`). -/
theorem truncTiltRatio_eq (μ : Measure ℕ) [IsProbabilityMeasure μ] (h0 : μ.real {0} < 1)
    (h1 : 0 < μ.real {1}) {d : ℕ} (hd : 1 ≤ d) (x : ℝ) :
    truncTiltRatio μ d x = (x * ∑ i ∈ Finset.range (d - 1),
          ((i + 1 : ℝ) * (nonnegStepLaw μ).real {i + 1}) * x ^ i) /
        (∑ i ∈ Finset.range d, (nonnegStepLaw μ).real {i} * x ^ i) := by
  rw [truncTiltRatio_def, truncGenFun_eq_mul_sum, deriv_truncGenFun_eq_mul_sum, mul_left_comm]
  exact mul_div_mul_left _ _ (div_ne_zero (sub_pos.mpr h0).ne' (trunc_sum_pos h1 d hd).ne')

/-- `truncInvTilt μ d x` expressed in terms of `nonnegStepLaw μ` (independent of
`truncNormFactor`). -/
theorem truncInvTilt_eq (μ : Measure ℕ) [IsProbabilityMeasure μ] (h0 : μ.real {0} < 1)
    (h1 : 0 < μ.real {1}) {d : ℕ} (hd : 1 ≤ d) (x : ℝ) :
    truncInvTilt μ d x = (∑ i ∈ Finset.range d, (nonnegStepLaw μ).real {i} * x ^ i) /
        (∑ i ∈ Finset.range (d - 1), ((i + 1 : ℝ) * (nonnegStepLaw μ).real {i + 1}) * x ^ i) := by
  rw [truncInvTilt_def, truncGenFun_eq_mul_sum, deriv_truncGenFun_eq_mul_sum]
  exact mul_div_mul_left _ _ (div_ne_zero (sub_pos.mpr h0).ne' (trunc_sum_pos h1 d hd).ne')

/-- On $[0, \infty)$, `truncInvTilt μ d x` is strictly positive when $d \ge 2$,
$\mu_{\mathbb{R}}(\{1\}) > 0$, and $\mu_{\mathbb{R}}(\{2\}) > 0$. -/
theorem truncInvTilt_pos (μ : Measure ℕ) {d : ℕ} (hd : 2 ≤ d) (h1 : 0 < μ.real {1})
    (h2 : 0 < μ.real {2}) {x : ℝ} (hx0 : 0 ≤ x) : 0 < truncInvTilt μ d x :=
  div_pos (truncGenFun_pos μ (by omega) h1 hx0) (deriv_truncGenFun_pos μ hd h1 h2 hx0)

/-- `truncInvTilt μ d` is real-analytic at $0$ when $d \ge 2$, $\mu_{\mathbb{R}}(\{1\}) > 0$, and
$\mu_{\mathbb{R}}(\{2\}) > 0$. -/
theorem analyticAt_truncInvTilt_zero (μ : Measure ℕ) {d : ℕ} (hd : 2 ≤ d)
    (h1 : 0 < μ.real {1}) (h2 : 0 < μ.real {2}) : AnalyticAt ℝ (truncInvTilt μ d) 0 := by
  have hGd := analyticOnNhd_truncGenFun μ d 0 (Set.mem_univ 0)
  exact hGd.div hGd.deriv (deriv_truncGenFun_pos μ hd h1 h2 le_rfl).ne'

/-- The truncated saddlepoint equation `truncTiltRatio μ d x = q` implies
$x = q \cdot \mathrm{truncInvTilt}\;\mu\;d\;x$ for $x \ge 0$. -/
theorem eq_mul_truncInvTilt_of_truncTiltRatio_eq (μ : Measure ℕ) {d : ℕ} (hd : 2 ≤ d)
    (h1 : 0 < μ.real {1}) (h2 : 0 < μ.real {2}) {x q : ℝ} (hx0 : 0 ≤ x)
    (hq : truncTiltRatio μ d x = q) : x = q * truncInvTilt μ d x := by
  have hGne : truncGenFun μ d x ≠ 0 := (truncGenFun_pos μ (by omega) h1 hx0).ne'
  have hdne : deriv (truncGenFun μ d) x ≠ 0 := (deriv_truncGenFun_pos μ hd h1 h2 hx0).ne'
  rw [← hq, truncTiltRatio_def, truncInvTilt_def]; field_simp [hGne, hdne]

/-- Any sequence $b_{d,n} \in [0, 1]$ solving `truncTiltRatio μ d (b_d n) = q n` with $q_n \to 0$
automatically satisfies $b_{d,n} \to 0$. -/
theorem tendsto_of_truncTiltRatio_eq (μ : Measure ℕ) {d : ℕ} (hd : 2 ≤ d)
    (h1 : 0 < μ.real {1}) (h2 : 0 < μ.real {2}) {b q : ℕ → ℝ}
    (hb : ∀ᶠ n in atTop, b n ∈ Set.Icc 0 1) (heq : ∀ᶠ n in atTop, truncTiltRatio μ d (b n) = q n)
    (hq : Tendsto q atTop (𝓝 0)) : Tendsto b atTop (𝓝 0) := by
  have hp1 : 0 < (truncStepLaw μ d).real {1} := by
    simp only [truncStepLaw_real_singleton, show 1 < d by omega, ↓reduceIte]
    exact div_pos h2 (trunc_sum_pos h1 d (by omega))
  have hlim0 : Tendsto (fun n ↦ q n / (truncStepLaw μ d).real {1}) atTop (𝓝 0) := by
    simpa using hq.div_const ((truncStepLaw μ d).real {1})
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim0
    (hb.mono fun _ h ↦ h.1) ?_
  filter_upwards [hb, heq] with n hn hqn
  have hG1 := truncGenFun_le_one μ hd h1 h2 hn.1 hn.2
  have hGpos := truncGenFun_pos μ (d := d) (by omega) h1 hn.1
  have hd_ge : (truncStepLaw μ d).real {1} ≤ deriv (truncGenFun μ d) (b n) := by
    rw [deriv_truncGenFun_eq]; simpa using Finset.single_le_sum
      (f := fun i : ℕ ↦ ((i + 1 : ℝ) * (truncStepLaw μ d).real {i + 1}) * b n ^ i)
      (fun (i : ℕ) _ ↦ mul_nonneg (mul_nonneg (by positivity) measureReal_nonneg)
        (pow_nonneg hn.1 i)) (Finset.mem_range.mpr (by omega : 0 < d - 1))
  have hle : b n * (truncStepLaw μ d).real {1} ≤ q n := by
    rw [← hqn, truncTiltRatio_def, le_div_iff₀ hGpos]
    nlinarith [mul_le_mul_of_nonneg_left hd_ge hn.1,
      mul_nonneg hn.1 (deriv_truncGenFun_pos μ hd h1 h2 hn.1).le]
  exact (le_div_iff₀ hp1).mpr hle

/-- The inverse of `truncNormFactor μ d` equals $\sum_{i=0}^{d-1} (nonnegStepLaw\;\mu)(\{i\})$.
-/
theorem inv_truncNormFactor_eq_sum (μ : Measure ℕ) [IsProbabilityMeasure μ] (d : ℕ) :
    (truncNormFactor μ d)⁻¹ = ∑ i ∈ Finset.range d, (nonnegStepLaw μ).real {i} := by
  rw [truncNormFactor_def, inv_div]; simp_rw [nonnegStepLaw_real_singleton, ← Finset.sum_div]

private lemma taylorWithinEval_ball_eq {f : ℝ → ℝ} (n : ℕ) {r : ℝ} (hr : 0 < r) (x : ℝ) :
    taylorWithinEval f n (Metric.ball 0 r) 0 x =
      ∑ k ∈ Finset.range (n + 1), (iteratedDeriv k f 0 / (k ! : ℝ)) * x ^ k := by
  rw [taylor_within_apply]; exact Finset.sum_congr rfl fun k _ ↦ by
    rw [iteratedDerivWithin_of_isOpen Metric.isOpen_ball (Metric.mem_ball_self hr),
      smul_eq_mul, sub_zero, div_eq_inv_mul]; ring

/-- Taylor little-$o$ expansion around $0$ for a $C^n$ function $f : \mathbb{R} \to \mathbb{R}$. -/
theorem taylor_zero_isLittleO {f : ℝ → ℝ} {n : ℕ} (hf : ContDiffAt ℝ (n : ℕ) f 0) :
    (fun x ↦ f x - ∑ k ∈ Finset.range (n + 1), (iteratedDeriv k f 0 / (k ! : ℝ)) * x ^ k)
      =o[𝓝 0] fun x ↦ x ^ n := by
  obtain ⟨u, hu, hcu⟩ := hf.contDiffOn le_rfl (by simp)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hu
  have hto := taylor_isLittleO (convex_ball (0 : ℝ) r) (Metric.mem_ball_self hr) (hcu.mono hball)
  rw [Metric.isOpen_ball.nhdsWithin_eq (Metric.mem_ball_self hr)] at hto
  simpa only [taylorWithinEval_ball_eq n hr, sub_zero] using hto

/-- Taylor big-$O$ expansion around $0$ for a $C^{n+1}$ function $f : \mathbb{R} \to \mathbb{R}$. -/
theorem taylor_zero_isBigO {f : ℝ → ℝ} {n : ℕ} (hf : ContDiffAt ℝ ((n + 1 : ℕ) : ℕ) f 0) :
    (fun x ↦ f x - ∑ k ∈ Finset.range (n + 1), (iteratedDeriv k f 0 / (k ! : ℝ)) * x ^ k)
      =O[𝓝 0] fun x ↦ x ^ (n + 1) := by
  have h2 : (fun x : ℝ ↦ (iteratedDeriv (n + 1) f 0 / ((n + 1)! : ℝ)) * x ^ (n + 1)) =O[𝓝 0]
      fun x ↦ x ^ (n + 1) := (isBigO_refl _ _).const_mul_left _
  refine ((taylor_zero_isLittleO hf).isBigO.add h2).congr'
    (Eventually.of_forall fun _ ↦ by dsimp only; rw [Finset.sum_range_succ]; ring)
    (Eventually.of_forall fun _ ↦ rfl)

private lemma isLittleO_pow_nhds_zero {j k : ℕ} (h : k < j) :
    (fun x : ℝ ↦ x ^ j) =o[𝓝 0] fun x ↦ x ^ k := by
  have htend : Tendsto (fun x : ℝ ↦ x ^ (j - k)) (𝓝 0) (𝓝 0) := by
    simpa [zero_pow (by omega : j - k ≠ 0)] using
      ((continuous_pow (j - k)).continuousAt (x := (0 : ℝ))).tendsto
  have ho1 : (fun x : ℝ ↦ x ^ (j - k)) =o[𝓝 0] fun _ : ℝ ↦ (1 : ℝ) :=
    (isLittleO_iff_tendsto fun _ h1 ↦ absurd h1 one_ne_zero).mpr (by simpa using htend)
  refine ((isBigO_refl (fun x : ℝ ↦ x ^ k) (𝓝 0)).mul_isLittleO ho1).congr'
    (Eventually.of_forall fun _ ↦ by dsimp only; rw [← pow_add, Nat.add_sub_cancel' h.le])
    (Eventually.of_forall fun _ ↦ by dsimp only; ring)

private lemma isBigO_pow_nhds_zero {j k : ℕ} (h : k ≤ j) :
    (fun x : ℝ ↦ x ^ j) =O[𝓝 0] fun x ↦ x ^ k := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · exact isBigO_refl _ _
  · exact (isLittleO_pow_nhds_zero hlt).isBigO

private lemma poly_coeff_eq_zero_of_isLittleO {n : ℕ} {d : ℕ → ℝ}
    (hd : (fun x : ℝ ↦ ∑ k ∈ Finset.range (n + 1), d k * x ^ k) =o[𝓝 0] fun x ↦ x ^ n) :
    ∀ k ≤ n, d k = 0 := by
  intro k; induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk
    have hprefix : ∀ x : ℝ, ∑ j ∈ Finset.range k, d j * x ^ j = 0 := fun x ↦
      Finset.sum_eq_zero fun j hj ↦ by
        rw [ih j (Finset.mem_range.mp hj) ((Finset.mem_range.mp hj).le.trans hk), zero_mul]
    have htail : (fun x : ℝ ↦ ∑ j ∈ Finset.Ico (k + 1) (n + 1), d j * x ^ j)
        =o[𝓝 0] fun x ↦ x ^ k := (IsLittleO.sum (s := Finset.Ico (k + 1) (n + 1)) fun j hj ↦
        (isLittleO_pow_nhds_zero (Finset.mem_Ico.mp hj).1).const_mul_left (d j)).congr'
        (Eventually.of_forall fun _ ↦ by simp only [Finset.sum_apply])
        (Eventually.of_forall fun _ ↦ rfl)
    have ho_pow : (fun x : ℝ ↦ d k * x ^ k) =o[𝓝 0] fun x ↦ x ^ k := by
      refine ((hd.trans_isBigO (isBigO_pow_nhds_zero hk)).sub htail).congr'
        (Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
      dsimp only; rw [← Finset.sum_range_add_sum_Ico _ (by omega : k ≤ n + 1), hprefix x, zero_add,
        Finset.sum_eq_sum_Ico_succ_bot (by omega : k < n + 1)]; ring
    have htend := (ho_pow.mono (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))).tendsto_div_nhds_zero
    exact tendsto_const_nhds_iff.mp (htend.congr' (by
      filter_upwards [self_mem_nhdsWithin] with x hx
      rw [mul_div_cancel_right₀ _ (pow_ne_zero k hx)]))

/-- Uniqueness of Taylor coefficients around $0$ for a $C^n$ function. -/
theorem taylorCoeff_eq_of_isLittleO {f : ℝ → ℝ} {n : ℕ} {c : ℕ → ℝ} (hf : ContDiffAt ℝ (n : ℕ) f 0)
    (ho : (fun x ↦ f x - ∑ k ∈ Finset.range (n + 1), c k * x ^ k) =o[𝓝 0] fun x ↦ x ^ n) :
    ∀ k ≤ n, iteratedDeriv k f 0 / (k ! : ℝ) = c k := by
  have hdiff : (fun x : ℝ ↦
      ∑ k ∈ Finset.range (n + 1), (iteratedDeriv k f 0 / (k ! : ℝ) - c k) * x ^ k)
      =o[𝓝 0] fun x ↦ x ^ n :=
    (ho.sub (taylor_zero_isLittleO hf)).congr'
      (Eventually.of_forall fun _ ↦ by
        dsimp only; simp only [sub_mul, Finset.sum_sub_distrib]; ring)
      (Eventually.of_forall fun _ ↦ rfl)
  intro k hk; exact sub_eq_zero.mp (poly_coeff_eq_zero_of_isLittleO hdiff k hk)

/-- Exact order-$d$ Taylor remainder of `nonnegInvTilt μ x - truncInvTilt μ d x`: its Taylor
expansion at $0$ starts with $-\frac{d\,p(0)\,p(d)}{p(1)^2} x^{d-1}$ with remainder $O(x^d)$. -/
theorem nonnegInvTilt_sub_truncInvTilt_isBigO (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (h0 : μ.real {0} < 1) (h1 : 0 < μ.real {1}) (h2 : 0 < μ.real {2}) {d : ℕ} (hd : 2 ≤ d) :
    (fun x ↦ nonnegInvTilt μ x - truncInvTilt μ d x +
      ((d : ℝ) * (nonnegStepLaw μ).real {0} * (nonnegStepLaw μ).real {d} /
        ((nonnegStepLaw μ).real {1}) ^ 2) * x ^ (d - 1)) =O[𝓝 0] fun x ↦ x ^ d := by
  let p := fun i : ℕ ↦ (nonnegStepLaw μ).real {i}
  let N := nonnegGenFun μ; let D := deriv (nonnegGenFun μ)
  let Nd : ℝ → ℝ := fun x ↦ ∑ i ∈ Finset.range d, p i * x ^ i
  let Dd : ℝ → ℝ := fun x ↦ ∑ i ∈ Finset.range (d - 1), ((i + 1 : ℝ) * p (i + 1)) * x ^ i
  have hNd_eq : ∀ k : ℕ, iteratedDeriv k N 0 / (k ! : ℝ) = p k := fun k ↦ by
    rw [iteratedDeriv_nonnegGenFun_zero μ h0 k,
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]
  have hAN : AnalyticAt ℝ N 0 := analyticOnNhd_nonnegGenFun μ h0 0 (by simp)
  have hAD : AnalyticAt ℝ D 0 := hAN.deriv
  have hN_ord : (fun x ↦ N x - Nd x - p d * x ^ d) =O[𝓝 0] fun x ↦ x ^ (d + 1) := by
    refine (taylor_zero_isBigO (n := d) (hAN.contDiffAt (n := ((d + 1 : ℕ) : ℕ)))).congr'
      (Eventually.of_forall fun _ ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
    dsimp only; rw [Finset.sum_range_succ, hNd_eq d,
      Finset.sum_congr rfl fun k _ ↦ by rw [hNd_eq k]]; ring
  have hN_bigO : (fun x ↦ N x - Nd x) =O[𝓝 0] fun x ↦ x ^ d :=
    ((hN_ord.trans (isBigO_pow_nhds_zero (by omega : d ≤ d + 1))).add
      ((isBigO_refl _ _).const_mul_left (p d))).congr'
      (Eventually.of_forall fun _ ↦ by dsimp only; ring) (Eventually.of_forall fun _ ↦ rfl)
  have hDd_eq : ∀ k : ℕ, iteratedDeriv k D 0 / (k ! : ℝ) = (k + 1 : ℝ) * p (k + 1) := fun k ↦ by
    change iteratedDeriv k (deriv N) 0 / (k ! : ℝ) = _
    rw [← iteratedDeriv_succ', iteratedDeriv_nonnegGenFun_zero μ h0 (k + 1), Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]; rfl
  have hD_ord : (fun x ↦ D x - Dd x - (d : ℝ) * p d * x ^ (d - 1)) =O[𝓝 0] fun x ↦ x ^ d := by
    have hd1 : d - 1 + 1 = d := by omega
    refine (taylor_zero_isBigO (n := d - 1) (hAD.contDiffAt (n := ((d - 1 + 1 : ℕ) : ℕ)))).congr'
      (Eventually.of_forall fun _ ↦ ?_) (Eventually.of_forall fun _ ↦ by dsimp only; rw [hd1])
    dsimp only; rw [Finset.sum_range_succ, hDd_eq (d - 1), hd1,
      Finset.sum_congr rfl fun k _ ↦ by rw [hDd_eq k], Nat.cast_sub (by omega), Nat.cast_one]; ring
  have hD_bigO : (fun x ↦ D x - Dd x) =O[𝓝 0] fun x ↦ x ^ (d - 1) :=
    ((hD_ord.trans (isBigO_pow_nhds_zero (by omega : d - 1 ≤ d))).add
      ((isBigO_refl _ _).const_mul_left ((d : ℝ) * p d))).congr'
      (Eventually.of_forall fun _ ↦ by dsimp only; ring) (Eventually.of_forall fun _ ↦ rfl)
  have hANd : AnalyticAt ℝ Nd 0 := by
    rw [show Nd = ∑ i ∈ Finset.range d, fun x : ℝ ↦ p i * x ^ i from funext fun _ ↦ by simp [Nd]]
    exact (Finset.analyticOnNhd_sum (Finset.range d) fun i _ ↦
      analyticOnNhd_const.mul (AnalyticOnNhd.pow analyticOnNhd_id i)) 0 (Set.mem_univ 0)
  have hNd_sub_p0 : (fun x ↦ Nd x - p 0) =O[𝓝 0] fun x ↦ x := by
    have hNd0 : Nd 0 = p 0 := by
      dsimp [Nd]
      rw [Finset.sum_eq_single 0 (fun i _ hi0 ↦ by simp [zero_pow hi0])
        (fun hnot ↦ absurd (Finset.mem_range.mpr (by omega)) hnot)]
      simp
    simpa [hNd0, sub_zero] using hANd.differentiableAt.hasDerivAt.isBigO_sub
  have hADd : AnalyticAt ℝ Dd 0 := by
    rw [show Dd = ∑ i ∈ Finset.range (d - 1), fun x : ℝ ↦ ((i + 1 : ℝ) * p (i + 1)) * x ^ i
      from funext fun _ ↦ by simp [Dd]]
    exact (Finset.analyticOnNhd_sum (Finset.range (d - 1)) fun i _ ↦
      analyticOnNhd_const.mul (AnalyticOnNhd.pow analyticOnNhd_id i)) 0 (Set.mem_univ 0)
  have hnum : (fun x ↦ N x * Dd x - Nd x * D x + (d : ℝ) * p 0 * p d * x ^ (d - 1))
      =O[𝓝 0] fun x ↦ x ^ d := by
    have h1_term : (fun x ↦ (N x - Nd x) * Dd x) =O[𝓝 0] fun x ↦ x ^ d := by
      simpa using hN_bigO.mul (hADd.continuousAt.isBigO_one ℝ)
    have h2_term : (fun x ↦ (Nd x - p 0) * (D x - Dd x)) =O[𝓝 0] fun x ↦ x ^ d :=
      (hNd_sub_p0.mul hD_bigO).congr' (Eventually.of_forall fun _ ↦ rfl)
        (Eventually.of_forall fun _ ↦ by
          dsimp only; rw [← pow_succ', show (d - 1) + 1 = d by omega])
    refine ((h1_term.sub h2_term).sub (hD_ord.const_mul_left (p 0))).congr'
      (Eventually.of_forall fun _ ↦ by dsimp only; ring) (Eventually.of_forall fun _ ↦ rfl)
  have hp1_pos : 0 < p 1 := nonnegStepLaw_pos_of_pos h0 h2
  have hD0 : D 0 = p 1 := by
    dsimp [D, p]; simpa [iteratedDeriv_one] using iteratedDeriv_nonnegGenFun_zero μ h0 1
  have hDd0 : Dd 0 = p 1 := by
    dsimp [Dd]
    rw [Finset.sum_eq_single 0 (fun i _ hi0 ↦ by simp [zero_pow hi0])
      (fun hnot ↦ absurd (Finset.mem_range.mpr (by omega)) hnot)]
    simp
  have hprod_ev : ∀ᶠ x in 𝓝 0, D x ≠ 0 ∧ Dd x ≠ 0 :=
    (hAD.continuousAt.eventually_ne (by rw [hD0]; exact hp1_pos.ne')).and
      (hADd.continuousAt.eventually_ne (by rw [hDd0]; exact hp1_pos.ne'))
  have hinv_O1 : (fun x ↦ (D x * Dd x)⁻¹) =O[𝓝 0] (1 : ℝ → ℝ) :=
    ((hAD.continuousAt.mul hADd.continuousAt).inv₀
      (show D 0 * Dd 0 ≠ 0 by rw [hD0, hDd0]; positivity)).isBigO_one ℝ
  have hinv_diff : (fun x ↦ (p 1)⁻¹ ^ 2 - (D x * Dd x)⁻¹) =O[𝓝 0] fun x ↦ x := by
    have hdiff_prod : (fun x ↦ D x * Dd x - p 1 ^ 2) =O[𝓝 0] fun x ↦ x := by
      simpa [hD0, hDd0, sq] using
        (hAD.differentiableAt.mul hADd.differentiableAt).hasDerivAt.isBigO_sub
    refine ((hdiff_prod.mul hinv_O1).const_mul_left (p 1 ^ 2)⁻¹).congr' ?_
      (Eventually.of_forall fun _ ↦ by simp)
    filter_upwards [hprod_ev] with x hx
    field_simp [pow_ne_zero 2 hp1_pos.ne', hx.1, hx.2, mul_ne_zero hx.1 hx.2]
  have hterm1 : (fun x ↦ (N x * Dd x - Nd x * D x + (d : ℝ) * p 0 * p d * x ^ (d - 1)) *
      (D x * Dd x)⁻¹) =O[𝓝 0] fun x ↦ x ^ d := by simpa using hnum.mul hinv_O1
  have hterm2 : (fun x ↦ ((d : ℝ) * p 0 * p d * x ^ (d - 1)) *
      ((p 1)⁻¹ ^ 2 - (D x * Dd x)⁻¹)) =O[𝓝 0] fun x ↦ x ^ d :=
    (((isBigO_refl (fun x : ℝ ↦ x ^ (d - 1)) (𝓝 0)).const_mul_left
      ((d : ℝ) * p 0 * p d)).mul hinv_diff).congr' (Eventually.of_forall fun _ ↦ rfl)
      (Eventually.of_forall fun _ ↦ by dsimp only; rw [← pow_succ, Nat.sub_add_cancel (by omega)])
  refine (hterm1.add hterm2).congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [hprod_ev] with x hx
  rw [nonnegInvTilt_def, truncInvTilt_eq μ h0 h1 (by omega) x]
  change _ = N x / D x - Nd x / Dd x + ((d : ℝ) * p 0 * p d / p 1 ^ 2) * x ^ (d - 1)
  field_simp [hx.1, hx.2, hp1_pos.ne', mul_ne_zero hx.1 hx.2]; ring

/-- Taylor little-$o$ expansion of `nonnegInvTilt μ x - truncInvTilt μ d x` up to order $d - 1$ at
$0$. -/
theorem nonnegInvTilt_sub_truncInvTilt_isLittleO (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (h0 : μ.real {0} < 1) (h1 : 0 < μ.real {1}) (h2 : 0 < μ.real {2}) {d : ℕ} (hd : 2 ≤ d) :
    (fun x ↦ nonnegInvTilt μ x - truncInvTilt μ d x +
      ((d : ℝ) * (nonnegStepLaw μ).real {0} * (nonnegStepLaw μ).real {d} /
        ((nonnegStepLaw μ).real {1}) ^ 2) * x ^ (d - 1)) =o[𝓝 0] fun x ↦ x ^ (d - 1) :=
  (nonnegInvTilt_sub_truncInvTilt_isBigO μ h0 h1 h2 hd).trans_isLittleO
    (isLittleO_pow_nhds_zero (by omega : d - 1 < d))

private lemma nonnegInvTilt_sub_truncInvTilt_coeff (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (h0 : μ.real {0} < 1) (h1 : 0 < μ.real {1}) (h2 : 0 < μ.real {2})
    {d : ℕ} (hd : 2 ≤ d) {k : ℕ} (hk : k ≤ d - 1) :
    (iteratedDeriv k (nonnegInvTilt μ) 0 - iteratedDeriv k (truncInvTilt μ d) 0) / (k ! : ℝ) =
      if k = d - 1 then -((d : ℝ) * (nonnegStepLaw μ).real {0} * (nonnegStepLaw μ).real {d} /
          ((nonnegStepLaw μ).real {1}) ^ 2) else 0 := by
  have hA1 := analyticAt_nonnegInvTilt_zero μ h0 h2
  have hA2 := analyticAt_truncInvTilt_zero μ hd h1 h2
  let c : ℕ → ℝ := fun j ↦ if j = d - 1 then
    -((d : ℝ) * (nonnegStepLaw μ).real {0} * (nonnegStepLaw μ).real {d} /
      ((nonnegStepLaw μ).real {1}) ^ 2) else 0
  have ho : (fun x ↦ (nonnegInvTilt μ x - truncInvTilt μ d x) -
      ∑ j ∈ Finset.range ((d - 1) + 1), c j * x ^ j) =o[𝓝 0] fun x ↦ x ^ (d - 1) := by
    refine (nonnegInvTilt_sub_truncInvTilt_isLittleO μ h0 h1 h2 hd).congr'
      (Eventually.of_forall fun _ ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
    dsimp only; rw [Finset.sum_eq_single (d - 1)] <;> simp_all [c]
  have hsub : iteratedDeriv k (nonnegInvTilt μ - truncInvTilt μ d) 0 =
      iteratedDeriv k (nonnegInvTilt μ) 0 - iteratedDeriv k (truncInvTilt μ d) 0 := by
    rw [← iteratedDerivWithin_univ, ← iteratedDerivWithin_univ, ← iteratedDerivWithin_univ]
    exact iteratedDerivWithin_sub (Set.mem_univ 0) uniqueDiffOn_univ
      hA1.contDiffAt.contDiffWithinAt hA2.contDiffAt.contDiffWithinAt
  have htay := taylorCoeff_eq_of_isLittleO (hA1.sub hA2).contDiffAt ho k hk
  rw [hsub] at htay
  exact htay

/-- The Taylor coefficients of `nonnegInvTilt μ` and `truncInvTilt μ d` at $0$ agree strictly
below order $d - 1$. -/
theorem iteratedDeriv_nonnegInvTilt_eq_truncInvTilt (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (h0 : μ.real {0} < 1) (h1 : 0 < μ.real {1}) (h2 : 0 < μ.real {2})
    {d : ℕ} (hd : 2 ≤ d) {k : ℕ} (hk : k < d - 1) :
    iteratedDeriv k (nonnegInvTilt μ) 0 = iteratedDeriv k (truncInvTilt μ d) 0 := by
  have hc := nonnegInvTilt_sub_truncInvTilt_coeff μ h0 h1 h2 hd hk.le
  simp only [hk.ne, ↓reduceIte] at hc
  linarith [(div_eq_zero_iff.mp hc).resolve_right (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]

/-- The $(d - 1)$-th Taylor coefficients of `truncInvTilt μ d` and `nonnegInvTilt μ` at $0$
differ by $\frac{d\,p(0)\,p(d)}{p(1)^2}$. -/
theorem iteratedDeriv_truncInvTilt_sub_nonnegInvTilt (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (h0 : μ.real {0} < 1) (h1 : 0 < μ.real {1}) (h2 : 0 < μ.real {2}) {d : ℕ} (hd : 2 ≤ d) :
    iteratedDeriv (d - 1) (truncInvTilt μ d) 0 / ((d - 1)! : ℝ) -
      iteratedDeriv (d - 1) (nonnegInvTilt μ) 0 / ((d - 1)! : ℝ) =
      (d : ℝ) * (nonnegStepLaw μ).real {0} * (nonnegStepLaw μ).real {d} /
        ((nonnegStepLaw μ).real {1}) ^ 2 := by
  have hc := nonnegInvTilt_sub_truncInvTilt_coeff μ h0 h1 h2 hd le_rfl
  simp only [↓reduceIte, sub_div] at hc; linarith

/-- Agreement of `nonnegGenFun μ x` and `ProbabilityTheory.natGenFun (nonnegStepLaw μ) x`. -/
theorem nonnegGenFun_eq_natGenFun (μ : Measure ℕ) (x : ℝ) :
    nonnegGenFun μ x = natGenFun (nonnegStepLaw μ) x := by
  rw [nonnegGenFun_def, natGenFun_def]

/-- On $(-1, 1)$, `nonnegTiltRatio μ x` equals `natTiltLogDeriv (nonnegStepLaw μ) x`. -/
theorem nonnegTiltRatio_eq_natTiltLogDeriv (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (h0 : μ.real {0} < 1) {x : ℝ} (hx : x ∈ Set.Ioo (-1) 1) :
    nonnegTiltRatio μ x = natTiltLogDeriv (nonnegStepLaw μ) x := by
  have := isProbabilityMeasure_nonnegStepLaw μ h0
  have heq : nonnegGenFun μ = natGenFun (nonnegStepLaw μ) := funext (nonnegGenFun_eq_natGenFun μ)
  rw [nonnegTiltRatio_def, natTiltLogDeriv_def, heq,
    (hasDerivAt_natGenFun (nonnegStepLaw μ) hx).deriv]

/-- Agreement of `truncGenFun μ d x` and `ProbabilityTheory.natGenFun (truncStepLaw μ d) x`. -/
theorem truncGenFun_eq_natGenFun (μ : Measure ℕ) (d : ℕ) (x : ℝ) :
    truncGenFun μ d x = natGenFun (truncStepLaw μ d) x := by
  rw [truncGenFun_def, natGenFun_def, tsum_eq_sum]
  intro i hi; simp [truncStepLaw_real_singleton, Finset.mem_range.not.mp hi]

/-- On $(-1, 1)$, `truncTiltRatio μ d x` equals `natTiltLogDeriv (truncStepLaw μ d) x`. -/
theorem truncTiltRatio_eq_natTiltLogDeriv (μ : Measure ℕ) {d : ℕ} (hd : 2 ≤ d)
    (h1 : 0 < μ.real {1}) (h2 : 0 < μ.real {2}) {x : ℝ} (hx : x ∈ Set.Ioo (-1) 1) :
    truncTiltRatio μ d x = natTiltLogDeriv (truncStepLaw μ d) x := by
  have := isProbabilityMeasure_truncStepLaw μ hd h1 h2
  have heq : truncGenFun μ d = natGenFun (truncStepLaw μ d) := funext (truncGenFun_eq_natGenFun μ d)
  rw [truncTiltRatio_def, natTiltLogDeriv_def, heq,
    (hasDerivAt_natGenFun (truncStepLaw μ d) hx).deriv]

/-- Simultaneous eventual existence of saddlepoints $b_n$ and $b_{d,n}$ in $(0, 1)$ solving
both the `natTiltLogDeriv` and `nonnegTiltRatio`/`truncTiltRatio` equations. -/
theorem exists_nonneg_and_trunc_saddlepoint {μ : Measure ℕ} {k : ℕ → ℕ}
    (hreg : SublinearLeafRegime μ k) (hbin : HasPosBinaryOffspring μ) {d : ℕ} (hd : 2 ≤ d) :
    ∃ b b_d : ℕ → ℝ,
      (∀ᶠ n in atTop, 0 < b n ∧ b n < 1 ∧
        natTiltLogDeriv (nonnegStepLaw μ) (b n) = (k n : ℝ) / ((n : ℝ) - (k n : ℝ)) ∧
        b n ∈ Set.Ico 0 1 ∧
        nonnegTiltRatio μ (b n) = (k n : ℝ) / ((n - k n : ℕ) : ℝ)) ∧
      (∀ᶠ n in atTop, 0 < b_d n ∧ b_d n < 1 ∧
        natTiltLogDeriv (truncStepLaw μ d) (b_d n) = (k n : ℝ) / ((n : ℝ) - (k n : ℝ)) ∧
        b_d n ∈ Set.Icc 0 1 ∧
        truncTiltRatio μ d (b_d n) = (k n : ℝ) / ((n - k n : ℕ) : ℝ)) := by
  have := hreg.isProb
  have h0 := hreg.measure_real_zero_lt_one
  have h1 := hreg.one_pos
  have h2 : 0 < μ.real {2} := by simpa using hbin
  have := isProbabilityMeasure_nonnegStepLaw μ h0
  have := isProbabilityMeasure_truncStepLaw μ hd h1 h2
  obtain ⟨b, hb⟩ := exists_eventually_saddlepoint (nonnegStepLaw μ)
    (nonnegStepLaw_pos_of_pos h0 h1) (nonnegStepLaw_pos_of_pos h0 h2)
    hreg.sublinear hreg.tendsto_atTop
  have htrunc01 := truncStepLaw_real_zero_and_one_pos μ hd h1 h2
  obtain ⟨b_d, hbd⟩ := exists_eventually_saddlepoint (truncStepLaw μ d)
    htrunc01.1 htrunc01.2 hreg.sublinear hreg.tendsto_atTop
  refine ⟨b, b_d, ?_, ?_⟩
  · filter_upwards [hb, hreg.eventually_k_lt_n] with n ⟨hb0, hb1, hbeq⟩ hkn
    refine ⟨hb0, hb1, hbeq, ⟨hb0.le, hb1⟩, ?_⟩
    rw [nonnegTiltRatio_eq_natTiltLogDeriv μ h0 ⟨by linarith, hb1⟩, hbeq, Nat.cast_sub hkn.le]
  · filter_upwards [hbd, hreg.eventually_k_lt_n] with n ⟨hb0, hb1, hbeq⟩ hkn
    refine ⟨hb0, hb1, hbeq, ⟨hb0.le, hb1.le⟩, ?_⟩
    rw [truncTiltRatio_eq_natTiltLogDeriv μ hd h1 h2 ⟨by linarith, hb1⟩, hbeq,
      Nat.cast_sub hkn.le]

end GeneratingFunctions

end Papers.arxiv_2607_14792
