module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdallah BenAbdallah, Mohsen Dlala,
   "Gradient Discrete Schrodinger Bridge Matching for Peptide Generation", arXiv:2610.31361,
   https://arxiv.org/abs/2610.31361. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Per-State Girsanov Kernels and Gauge Decomposition of the Action

This module formalizes, under standard Lean axioms, the Girsanov action kernels for finite-state
continuous-time jump processes, the per-state controlled destination kernel, and the gauge
decomposition of the per-state reverse and forward Girsanov actions from `arXiv:2610.31361`.

At a fixed state and time with nonnegative outgoing reference rates $R^0 : Y \to \mathbb{R}$ of
positive total intensity $\nu = \sum_y R^0(y) > 0$, an edge control $u : Y \to \mathbb{R}$ induces
controlled rates $R^0(y) e^{u(y)}$, normalization $Z = \sum_y R^0(y) e^{u(y)}$, destination law
$p(y) = R^0(y) e^{u(y)} / Z$, and rate-inflation factor $\zeta = Z / \nu$. Notably, the identities
for the reverse action and support-matched forward action hold without requiring $R^0(y) > 0$
everywhere on $Y$, directly accommodating sequence edit graphs where $R^0$ vanishes outside the
active outgoing edit edges.

## Main declarations

- `Papers.arxiv_2610_31361.forwardKernel`, `Papers.arxiv_2610_31361.reverseKernel`,
  `Papers.arxiv_2610_31361.gaugeExcess`: forward Girsanov kernel $a(z) = z e^z - e^z + 1$,
  reverse Girsanov kernel $\Psi(z) = e^z - z - 1$, and rate-inflation excess
  $h(\zeta) = \zeta - 1 - \log \zeta$, together with nonnegativity, unique zeros, boundary
  divergence, directional asymptotics (`tendsto_gaugeExcess_div_self_atTop`,
  `tendsto_gaugeExcess_div_log_inv_nhdsGT_zero`), strict convexity of $\Psi$, and non-convexity
  of $a$.
- `Papers.arxiv_2610_31361.discreteKL`: finite-alphabet Kullback-Leibler divergence
  $\sum_y p(y) \log(p(y) / q(y))$, bridged to `InformationTheory.klFun` and to Mathlib's
  measure-theoretic `InformationTheory.klDiv` on `PMF.toMeasure`.
- `Papers.arxiv_2610_31361.totalRefRate`, `Papers.arxiv_2610_31361.refDist`,
  `Papers.arxiv_2610_31361.controlledPartition`, `Papers.arxiv_2610_31361.controlledDist`,
  `Papers.arxiv_2610_31361.rateInflation`, `Papers.arxiv_2610_31361.perStateReverseAction`,
  `Papers.arxiv_2610_31361.perStateForwardAction`: per-state jump-kernel normalization,
  probability laws, rate inflation, and action functionals.
- `Papers.arxiv_2610_31361.perStateReverseAction_eq_add_gaugeExcess`: exact splitting
  $\sum_y R^0(y) \Psi(u(y)) = \nu\,\mathrm{KL}(r \parallel p) + \nu\,h(\zeta)$ into nonnegative
  conditional-divergence and gauge-excess terms.
- `Papers.arxiv_2610_31361.controlledDist_add_const`,
  `Papers.arxiv_2610_31361.range_perStateReverseAction_add_const`,
  `Papers.arxiv_2610_31361.isLeast_perStateReverseAction_orbit`,
  `Papers.arxiv_2610_31361.perStateReverseAction_add_const_eq_min_iff`: gauge invariance of $p$
  and cross-entropy under $u \mapsto u + c \mathbf{1}$, full range
  $[\nu\,\mathrm{KL}(r \parallel p), \infty)$ along the gauge orbit, and unique minimum at
  $c = -\log \zeta$.
- `Papers.arxiv_2610_31361.perStateForwardAction_log_div_add_const`,
  `Papers.arxiv_2610_31361.perStateForwardAction_log_div_add_const_of_support`,
  `Papers.arxiv_2610_31361.bijOn_forwardGaugeFixedValue`: closed form of the forward action along
  $u = \log(p / r) + c \mathbf{1}$, unique minimization at $c = -\mathrm{KL}(p \parallel r)$ with
  value $\nu (1 - e^{-\mathrm{KL}(p \parallel r)}) \in [0, \nu)$, and bijectivity onto $[0, \nu)$.
- `Papers.arxiv_2610_31361.peptideTokenRates`, `Papers.arxiv_2610_31361.peptideTokenControl`,
  `Papers.arxiv_2610_31361.peptideTokenWitness_reverse_and_forward`: concrete peptide-vocabulary
  witness on `Option (Fin 20)` with a zero-rate mask token and $20$ positive amino-acid rates.

## Source correspondence

Source file: `arxivmain.tex` (`arXiv:2610.31361v1`):

- Section 2, Remark `\label{rem:two-kernels}`, and Appendix B: `forwardKernel`, `reverseKernel`,
  `gaugeExcess`,
  `reverseKernel_eq_exp_mul_forwardKernel_neg`, `forwardKernel_eq_klFun_exp`,
  `forwardKernel_nonneg`, `forwardKernel_eq_zero_iff`, `reverseKernel_nonneg`,
  `reverseKernel_eq_zero_iff`, `strictConvexOn_reverseKernel`, `deriv_deriv_forwardKernel`,
  `deriv_deriv_forwardKernel_neg`, `not_convexOn_forwardKernel`.
- Section 2 per-state definitions, Section 3 Theorem `\label{thm:gauge}`, Appendix A Remarks
  `\label{rem:gauge}` (`tendsto_gaugeExcess_div_self_atTop`,
  `tendsto_gaugeExcess_div_log_inv_nhdsGT_zero`) and `\label{rem:forward-gauge}`, and Appendix D:
  `gaugeExcess_nonneg`, `gaugeExcess_eq_zero_iff`, `gaugeExcess_exp_eq_reverseKernel`,
  `tendsto_gaugeExcess_nhdsGT_zero`, `tendsto_gaugeExcess_atTop`, `discreteKL`,
  `totalRefRate`, `refDist`, `controlledPartition`, `controlledDist`, `rateInflation`,
  `perStateReverseAction`, `perStateForwardAction`, `perStateReverseAction_eq_add_gaugeExcess`,
  `controlledDist_add_const`, `rateInflation_add_const`, `perStateReverseAction_add_const`,
  `range_perStateReverseAction_add_const`, `isLeast_perStateReverseAction_orbit`,
  `perStateReverseAction_add_const_eq_min_iff`, `perStateForwardAction_log_div_add_const`,
  `perStateForwardAction_log_div_add_const_of_support`,
  `isLeast_perStateForwardAction_log_div_orbit`,
  `perStateForwardAction_log_div_add_const_eq_min_iff`, `bijOn_forwardGaugeFixedValue`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2610_31361

/-! ### Girsanov Kernels and Rate-Inflation Excess -/

section Kernels

/-- The forward Girsanov action kernel $a(z) = z e^z - e^z + 1$ for jump processes. -/
noncomputable def forwardKernel (z : ℝ) : ℝ :=
  z * Real.exp z - Real.exp z + 1

/-- Unfolding identity for `forwardKernel`. -/
lemma forwardKernel_def : forwardKernel = fun z ↦ z * Real.exp z - Real.exp z + 1 :=
  rfl

@[grind =]
lemma forwardKernel_apply (z : ℝ) : forwardKernel z = z * Real.exp z - Real.exp z + 1 :=
  rfl

@[simp, grind =]
lemma forwardKernel_zero : forwardKernel 0 = 0 := by
  simp [forwardKernel]

/-- The reverse Girsanov action kernel $\Psi(z) = e^z - z - 1$ for jump processes. -/
noncomputable def reverseKernel (z : ℝ) : ℝ :=
  Real.exp z - z - 1

/-- Unfolding identity for `reverseKernel`. -/
lemma reverseKernel_def : reverseKernel = fun z ↦ Real.exp z - z - 1 :=
  rfl

@[grind =]
lemma reverseKernel_apply (z : ℝ) : reverseKernel z = Real.exp z - z - 1 :=
  rfl

@[simp, grind =]
lemma reverseKernel_zero : reverseKernel 0 = 0 := by
  simp [reverseKernel]

/-- The rate-inflation excess function $h(\zeta) = \zeta - 1 - \log \zeta$. -/
noncomputable def gaugeExcess (ζ : ℝ) : ℝ :=
  ζ - 1 - Real.log ζ

/-- Unfolding identity for `gaugeExcess`. -/
lemma gaugeExcess_def : gaugeExcess = fun ζ ↦ ζ - 1 - Real.log ζ :=
  rfl

@[grind =]
lemma gaugeExcess_apply (ζ : ℝ) : gaugeExcess ζ = ζ - 1 - Real.log ζ :=
  rfl

@[simp, grind =]
lemma gaugeExcess_one : gaugeExcess 1 = 0 := by
  simp [gaugeExcess]

/-- The reverse and forward Girsanov kernels satisfy $\Psi(z) = e^z a(-z)$ for all
$z \in \mathbb{R}$. -/
theorem reverseKernel_eq_exp_mul_forwardKernel_neg (z : ℝ) :
    reverseKernel z = Real.exp z * forwardKernel (-z) := by
  rw [reverseKernel_apply, forwardKernel_apply]
  have hexp : Real.exp z * Real.exp (-z) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc
    Real.exp z - z - 1
      = -z * (Real.exp z * Real.exp (-z)) - Real.exp z * Real.exp (-z) + Real.exp z := by
        rw [hexp]
        ring
    _ = Real.exp z * (-z * Real.exp (-z) - Real.exp (-z) + 1) := by ring

/-- Dual kernel relation $a(z) = e^z \Psi(-z)$ for all $z \in \mathbb{R}$. -/
theorem forwardKernel_eq_exp_mul_reverseKernel_neg (z : ℝ) :
    forwardKernel z = Real.exp z * reverseKernel (-z) := by
  have h := reverseKernel_eq_exp_mul_forwardKernel_neg (-z)
  rw [neg_neg] at h
  calc
    forwardKernel z = Real.exp z * (Real.exp (-z) * forwardKernel z) := by
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ = Real.exp z * reverseKernel (-z) := by rw [← h]

/-- The forward Girsanov kernel agrees with Mathlib's Kullback-Leibler generator composed with the
exponential: $a(z) = \mathrm{klFun}(e^z)$. -/
theorem forwardKernel_eq_klFun_exp (z : ℝ) :
    forwardKernel z = InformationTheory.klFun (Real.exp z) := by
  rw [forwardKernel_apply, InformationTheory.klFun_apply, Real.log_exp]
  ring

/-- The forward Girsanov kernel $a(z)$ is nonnegative for every $z \in \mathbb{R}$. -/
theorem forwardKernel_nonneg (z : ℝ) : 0 ≤ forwardKernel z := by
  rw [forwardKernel_eq_klFun_exp]
  exact InformationTheory.klFun_nonneg (Real.exp_nonneg z)

/-- The forward Girsanov kernel $a(z)$ vanishes if and only if $z = 0$. -/
theorem forwardKernel_eq_zero_iff {z : ℝ} : forwardKernel z = 0 ↔ z = 0 := by
  rw [forwardKernel_eq_klFun_exp, InformationTheory.klFun_eq_zero_iff (Real.exp_nonneg z),
    Real.exp_eq_one_iff]

/-- The forward Girsanov kernel $a(z)$ is strictly positive for every $z \ne 0$. -/
theorem forwardKernel_pos_of_ne_zero {z : ℝ} (hz : z ≠ 0) : 0 < forwardKernel z :=
  (forwardKernel_nonneg z).lt_of_ne' (mt forwardKernel_eq_zero_iff.mp hz)

/-- The reverse Girsanov kernel $\Psi(z)$ is nonnegative for every $z \in \mathbb{R}$. -/
theorem reverseKernel_nonneg (z : ℝ) : 0 ≤ reverseKernel z := by
  rw [reverseKernel_eq_exp_mul_forwardKernel_neg]
  exact mul_nonneg (Real.exp_nonneg z) (forwardKernel_nonneg (-z))

/-- The reverse Girsanov kernel $\Psi(z)$ vanishes if and only if $z = 0$. -/
theorem reverseKernel_eq_zero_iff {z : ℝ} : reverseKernel z = 0 ↔ z = 0 := by
  rw [reverseKernel_eq_exp_mul_forwardKernel_neg, mul_eq_zero,
    or_iff_right (Real.exp_ne_zero z), forwardKernel_eq_zero_iff, neg_eq_zero]

/-- The reverse Girsanov kernel $\Psi(z)$ is strictly positive for every $z \ne 0$. -/
theorem reverseKernel_pos_of_ne_zero {z : ℝ} (hz : z ≠ 0) : 0 < reverseKernel z :=
  (reverseKernel_nonneg z).lt_of_ne' (mt reverseKernel_eq_zero_iff.mp hz)

/-- Evaluating the rate-inflation excess at $e^z$ recovers the reverse Girsanov kernel:
$h(e^z) = \Psi(z)$. -/
@[simp, grind =]
theorem gaugeExcess_exp_eq_reverseKernel (z : ℝ) :
    gaugeExcess (Real.exp z) = reverseKernel z := by
  rw [gaugeExcess_apply, reverseKernel_apply, Real.log_exp]
  ring

/-- For every $\zeta > 0$, $h(\zeta) = \Psi(\log \zeta)$. -/
theorem gaugeExcess_eq_reverseKernel_log {ζ : ℝ} (hζ : 0 < ζ) :
    gaugeExcess ζ = reverseKernel (Real.log ζ) := by
  rw [← gaugeExcess_exp_eq_reverseKernel, Real.exp_log hζ]

/-- For every $\zeta > 0$, the rate-inflation excess $h(\zeta) = \zeta - 1 - \log \zeta$ is
nonnegative. -/
theorem gaugeExcess_nonneg {ζ : ℝ} (hζ : 0 < ζ) : 0 ≤ gaugeExcess ζ := by
  rw [gaugeExcess_eq_reverseKernel_log hζ]
  exact reverseKernel_nonneg (Real.log ζ)

/-- For $\zeta > 0$, the rate-inflation excess $h(\zeta)$ vanishes if and only if $\zeta = 1$. -/
theorem gaugeExcess_eq_zero_iff {ζ : ℝ} (hζ : 0 < ζ) :
    gaugeExcess ζ = 0 ↔ ζ = 1 := by
  rw [gaugeExcess_eq_reverseKernel_log hζ, reverseKernel_eq_zero_iff, Real.log_eq_zero]
  refine ⟨fun h ↦ ?_, fun h ↦ Or.inr (Or.inl h)⟩
  rcases h with rfl | rfl | rfl <;> linarith

/-- Explicit affine lower bound $\zeta / 2 - \log 2 \le h(\zeta)$ valid for every $\zeta > 0$. -/
private lemma half_sub_log_two_le_gaugeExcess {ζ : ℝ} (hζ : 0 < ζ) :
    ζ / 2 - Real.log 2 ≤ gaugeExcess ζ := by
  have hhalf : 0 < ζ / 2 := half_pos hζ
  have hlog : Real.log (ζ / 2) ≤ ζ / 2 - 1 := Real.log_le_sub_one_of_pos hhalf
  rw [Real.log_div hζ.ne' two_ne_zero] at hlog
  rw [gaugeExcess_apply]
  linarith

/-- The rate-inflation excess diverges to $+\infty$ as $\zeta \downarrow 0$. -/
theorem tendsto_gaugeExcess_nhdsGT_zero :
    Filter.Tendsto gaugeExcess (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  have h1 : Filter.Tendsto (fun ζ : ℝ ↦ ζ - 1) (nhdsWithin 0 (Set.Ioi 0)) (nhds (0 - 1)) :=
    ((continuous_id.sub continuous_const).tendsto 0).mono_left nhdsWithin_le_nhds
  have h2 : Filter.Tendsto (fun ζ : ℝ ↦ -Real.log ζ) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
    Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  simpa [gaugeExcess_def, sub_eq_add_neg] using h1.add_atTop h2

/-- The rate-inflation excess diverges to $+\infty$ as $\zeta \to +\infty$. -/
theorem tendsto_gaugeExcess_atTop :
    Filter.Tendsto gaugeExcess Filter.atTop Filter.atTop := by
  have hlin : Filter.Tendsto (fun ζ : ℝ ↦ ζ / 2 - Real.log 2) Filter.atTop Filter.atTop :=
    ((Filter.tendsto_id.atTop_mul_const (by norm_num : (0 : ℝ) < 2⁻¹)).atTop_add
      (tendsto_const_nhds (x := -Real.log 2))).congr fun ζ ↦ by
        dsimp only [id]
        ring
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hlin
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with ζ hζ
  exact half_sub_log_two_le_gaugeExcess hζ

/-- Upper-tail linear asymptotic equivalence $h(s) \sim s$ as $s \to +\infty$:
$h(s) / s \to 1$. -/
theorem tendsto_gaugeExcess_div_self_atTop :
    Filter.Tendsto (fun s : ℝ ↦ gaugeExcess s / s) Filter.atTop (𝓝 1) := by
  have hsqrt_top : Filter.Tendsto Real.sqrt Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨max 0 b ^ 2, fun s hs ↦ by
      calc b ≤ max 0 b := le_max_right 0 b
        _ = Real.sqrt (max 0 b ^ 2) := (Real.sqrt_sq (le_max_left 0 b)).symm
        _ ≤ Real.sqrt s := Real.sqrt_le_sqrt hs⟩
  have h2_sqrt : Filter.Tendsto (fun s : ℝ ↦ 2 * (Real.sqrt s)⁻¹) Filter.atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp hsqrt_top).const_mul (2 : ℝ)
  have hlog_div : Filter.Tendsto (fun s : ℝ ↦ Real.log s / s) Filter.atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2_sqrt ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with s hs
      exact div_nonneg (Real.log_nonneg hs) (zero_lt_one.trans_le hs).le
    · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with s hs
      have hs0 : 0 < s := zero_lt_one.trans_le hs
      have hsq : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs0
      have hms : Real.sqrt s * Real.sqrt s = s := Real.mul_self_sqrt hs0.le
      have hlog_eq : Real.log s = 2 * Real.log (Real.sqrt s) := by
        calc Real.log s = Real.log (Real.sqrt s * Real.sqrt s) := by rw [hms]
          _ = Real.log (Real.sqrt s) + Real.log (Real.sqrt s) := Real.log_mul hsq.ne' hsq.ne'
          _ = 2 * Real.log (Real.sqrt s) := by ring
      have hle : Real.log s ≤ 2 * Real.sqrt s := by
        linarith [Real.log_le_sub_one_of_pos hsq]
      calc Real.log s / s ≤ (2 * Real.sqrt s) / (Real.sqrt s * Real.sqrt s) := by
            rw [hms]; exact div_le_div_of_nonneg_right hle hs0.le
        _ = 2 * (Real.sqrt s)⁻¹ := by field_simp [hsq.ne']
  have hcomb : Filter.Tendsto (fun s : ℝ ↦ 1 - s⁻¹ - Real.log s / s) Filter.atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_inv_atTop_zero |>.sub
      hlog_div
  refine hcomb.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with s hs
  rw [gaugeExcess_apply]
  field_simp [hs.ne']

/-- Lower-tail logarithmic asymptotic equivalence $h(s) \sim \log(1 / s)$ as $s \downarrow 0$:
$h(s) / \log(1 / s) \to 1$. -/
theorem tendsto_gaugeExcess_div_log_inv_nhdsGT_zero :
    Filter.Tendsto (fun s : ℝ ↦ gaugeExcess s / Real.log (1 / s)) (𝓝[>] 0) (𝓝 1) := by
  have h1 : Filter.Tendsto (fun s : ℝ ↦ s - 1) (𝓝[>] 0) (𝓝 (0 - 1)) :=
    ((continuous_id.sub continuous_const).tendsto 0).mono_left nhdsWithin_le_nhds
  have h2 : Filter.Tendsto (fun s : ℝ ↦ (-Real.log s)⁻¹) (𝓝[>] 0) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
  have hcomb : Filter.Tendsto (fun s : ℝ ↦ (s - 1) * (-Real.log s)⁻¹ + 1) (𝓝[>] 0) (𝓝 1) := by
    simpa using (h1.mul h2).add (tendsto_const_nhds (x := (1 : ℝ)))
  have hIoo : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) :=
    mem_nhdsWithin.mpr ⟨Set.Iio 1, isOpen_Iio, zero_lt_one,
      fun s ⟨hs1, hs0⟩ ↦ ⟨hs0, hs1⟩⟩
  refine hcomb.congr' ?_
  filter_upwards [hIoo] with s ⟨hs0, hs1⟩
  have hlog_neg : Real.log s < 0 := Real.log_neg hs0 hs1
  rw [gaugeExcess_apply, one_div, Real.log_inv]
  field_simp [hlog_neg.ne]
  ring

/-- Every nonnegative real value $v \ge 0$ is attained by `gaugeExcess` at some $\zeta > 0$. -/
theorem exists_pos_gaugeExcess_eq {v : ℝ} (hv : 0 ≤ v) :
    ∃ ζ > 0, gaugeExcess ζ = v := by
  let b : ℝ := max 1 (2 * (v + Real.log 2))
  have hb1 : 1 ≤ b := le_max_left _ _
  have hb_pos : 0 < b := zero_lt_one.trans_le hb1
  have hvb : v ≤ gaugeExcess b := by
    have hle : 2 * (v + Real.log 2) ≤ b := le_max_right _ _
    linarith [half_sub_log_two_le_gaugeExcess hb_pos]
  have hcont : ContinuousOn gaugeExcess (Set.Icc 1 b) := by
    refine ((continuousOn_id.sub continuousOn_const).sub ?_)
    exact Real.continuousOn_log.mono fun x hx ↦ (zero_lt_one.trans_le hx.1).ne'
  have hmem : v ∈ Set.Icc (gaugeExcess 1) (gaugeExcess b) := by
    rw [gaugeExcess_one]
    exact ⟨hv, hvb⟩
  rcases intermediate_value_Icc hb1 hcont hmem with ⟨ζ, hζ_mem, hζ_eq⟩
  exact ⟨ζ, zero_lt_one.trans_le hζ_mem.1, hζ_eq⟩

/-- The reverse Girsanov kernel $\Psi(z) = e^z - z - 1$ is strictly convex on $\mathbb{R}$. -/
theorem strictConvexOn_reverseKernel : StrictConvexOn ℝ Set.univ reverseKernel := by
  have haff : ConcaveOn ℝ Set.univ (fun z : ℝ ↦ z + 1) :=
    (concaveOn_id convex_univ).add_const 1
  have hconv : StrictConvexOn ℝ Set.univ (Real.exp - fun z : ℝ ↦ z + 1) :=
    strictConvexOn_exp.sub_concaveOn haff
  refine hconv.congr fun z _ ↦ ?_
  rw [Pi.sub_apply, reverseKernel_apply]
  ring

/-- First derivative of `forwardKernel`: $a'(z) = z e^z$. -/
theorem hasDerivAt_forwardKernel (z : ℝ) :
    HasDerivAt forwardKernel (z * Real.exp z) z := by
  have hprod : HasDerivAt (fun x : ℝ ↦ x * Real.exp x) (1 * Real.exp z + z * Real.exp z) z :=
    (hasDerivAt_id' z).mul (Real.hasDerivAt_exp z)
  have hsub : HasDerivAt forwardKernel
      ((1 * Real.exp z + z * Real.exp z) - Real.exp z + 0) z := by
    rw [forwardKernel_def]
    exact (hprod.sub (Real.hasDerivAt_exp z)).add (hasDerivAt_const z 1)
  convert hsub using 1
  ring

/-- Formula for the first derivative of `forwardKernel`: $a'(z) = z e^z$. -/
@[simp]
theorem deriv_forwardKernel (z : ℝ) : deriv forwardKernel z = z * Real.exp z :=
  (hasDerivAt_forwardKernel z).deriv

/-- Second derivative of `forwardKernel` via `HasDerivAt`: $a''(z) = (z + 1) e^z$. -/
theorem hasDerivAt_deriv_forwardKernel (z : ℝ) :
    HasDerivAt (deriv forwardKernel) ((z + 1) * Real.exp z) z := by
  have hfun : deriv forwardKernel = fun x : ℝ ↦ x * Real.exp x :=
    funext deriv_forwardKernel
  rw [hfun]
  have hprod : HasDerivAt (fun x : ℝ ↦ x * Real.exp x) (1 * Real.exp z + z * Real.exp z) z :=
    (hasDerivAt_id' z).mul (Real.hasDerivAt_exp z)
  convert hprod using 1
  ring

/-- Formula for the second derivative of `forwardKernel`: $a''(z) = (z + 1) e^z$. -/
theorem deriv_deriv_forwardKernel (z : ℝ) :
    deriv (deriv forwardKernel) z = (z + 1) * Real.exp z :=
  (hasDerivAt_deriv_forwardKernel z).deriv

/-- For every $z < -1$, the second derivative $a''(z) = (z + 1) e^z$ of `forwardKernel` is strictly
negative. -/
theorem deriv_deriv_forwardKernel_neg {z : ℝ} (hz : z < -1) :
    deriv (deriv forwardKernel) z < 0 := by
  rw [deriv_deriv_forwardKernel]
  exact mul_neg_of_neg_of_pos (by linarith) (Real.exp_pos z)

/-- The forward Girsanov kernel $a(z) = z e^z - e^z + 1$ is not convex on $\mathbb{R}$. -/
theorem not_convexOn_forwardKernel : ¬ ConvexOn ℝ Set.univ forwardKernel := by
  intro hconv
  have hmid := hconv.2 (Set.mem_univ (-3 : ℝ)) (Set.mem_univ (-1 : ℝ))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have harg : (1 / 2 : ℝ) • (-3 : ℝ) + (1 / 2 : ℝ) • (-1 : ℝ) = -2 := by norm_num
  rw [harg, smul_eq_mul, smul_eq_mul, forwardKernel_apply, forwardKernel_apply,
    forwardKernel_apply] at hmid
  have he2 : 2 < Real.exp 1 := by
    have h1 := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
    linarith
  have hexp_m2 : Real.exp (-2) = Real.exp (-3) * Real.exp 1 := by
    rw [← Real.exp_add]
    norm_num
  have hexp_m1 : Real.exp (-1) = Real.exp (-3) * (Real.exp 1 * Real.exp 1) := by
    rw [← mul_assoc, ← Real.exp_add, ← Real.exp_add]
    norm_num
  have hprod_pos : 0 < Real.exp (-3) * ((Real.exp 1 - 1) * (Real.exp 1 - 2)) :=
    mul_pos (Real.exp_pos (-3)) (mul_pos (by linarith) (by linarith))
  rw [hexp_m2, hexp_m1] at hmid
  linarith

end Kernels

/-! ### Discrete Relative Entropy and Per-State Jump Kernel -/

section DiscreteKL

variable {Y : Type*} [Fintype Y]

/-- Finite-alphabet Kullback-Leibler divergence $\mathrm{KL}(p \parallel q) =
\sum_y p(y) \log(p(y) / q(y))$. -/
noncomputable def discreteKL (p q : Y → ℝ) : ℝ :=
  ∑ y, p y * Real.log (p y / q y)

/-- Unfolding identity for `discreteKL`. -/
lemma discreteKL_def (p q : Y → ℝ) :
    discreteKL p q = ∑ y, p y * Real.log (p y / q y) :=
  rfl

@[simp, grind =]
lemma discreteKL_self (p : Y → ℝ) : discreteKL p p = 0 := by
  rw [discreteKL_def]
  refine Finset.sum_eq_zero fun y _ ↦ ?_
  by_cases hp : p y = 0
  · simp [hp]
  · simp [div_self hp]

/-- Representation of `discreteKL` as a `q`-weighted sum of `InformationTheory.klFun` whenever
both vectors sum to $1$ and $p$ vanishes wherever $q$ vanishes. -/
theorem discreteKL_eq_sum_klFun_of_zero_imp {p q : Y → ℝ}
    (hp_sum : ∑ y, p y = 1) (hq_sum : ∑ y, q y = 1) (hac : ∀ y, q y = 0 → p y = 0) :
    discreteKL p q = ∑ y, q y * InformationTheory.klFun (p y / q y) := by
  have hterm : ∀ y : Y, q y * InformationTheory.klFun (p y / q y) =
      p y * Real.log (p y / q y) + q y - p y := by
    intro y
    by_cases hq : q y = 0
    · simp [hq, hac y hq]
    · rw [InformationTheory.klFun_apply]
      have hmul : q y * (p y / q y) = p y := mul_div_cancel₀ (p y) hq
      calc
        q y * (p y / q y * Real.log (p y / q y) + 1 - p y / q y)
          = (q y * (p y / q y)) * Real.log (p y / q y) + q y - q y * (p y / q y) := by ring
        _ = p y * Real.log (p y / q y) + q y - p y := by rw [hmul]
  calc
    discreteKL p q = (∑ y, p y * Real.log (p y / q y)) + (∑ y, q y) - (∑ y, p y) := by
      rw [discreteKL_def, hp_sum, hq_sum]
      ring
    _ = ∑ y, (p y * Real.log (p y / q y) + q y - p y) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    _ = ∑ y, q y * InformationTheory.klFun (p y / q y) :=
      Finset.sum_congr rfl fun y _ ↦ (hterm y).symm

/-- Representation of `discreteKL` as a `q`-weighted sum of `InformationTheory.klFun` for
unit-mass vectors with strictly positive second argument. -/
theorem discreteKL_eq_sum_klFun {p q : Y → ℝ}
    (hp_sum : ∑ y, p y = 1) (hq_sum : ∑ y, q y = 1) (hq_pos : ∀ y, 0 < q y) :
    discreteKL p q = ∑ y, q y * InformationTheory.klFun (p y / q y) :=
  discreteKL_eq_sum_klFun_of_zero_imp hp_sum hq_sum fun y hy ↦ absurd hy (hq_pos y).ne'

/-- Bridge from `discreteKL` to Mathlib's measure-theoretic `InformationTheory.klDiv` on finite
probability mass functions with full-support second argument. -/
theorem klDiv_toMeasure_eq_ofReal_discreteKL [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (p q : PMF Y) (hq : ∀ y, q y ≠ 0) :
    InformationTheory.klDiv p.toMeasure q.toMeasure =
      ENNReal.ofReal (discreteKL (fun y ↦ (p y).toReal) (fun y ↦ (q y).toReal)) := by
  have hq_meas : ∀ y : Y, q.toMeasure {y} ≠ 0 := by
    intro y
    rw [q.toMeasure_apply_singleton y (measurableSet_singleton y)]
    exact hq y
  rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hq_meas]
  have hp_real : ∀ y : Y, p.toMeasure.real {y} = (p y).toReal := by
    intro y
    rw [MeasureTheory.measureReal_def, p.toMeasure_apply_singleton y (measurableSet_singleton y)]
  have hq_real : ∀ y : Y, q.toMeasure.real {y} = (q y).toReal := by
    intro y
    rw [MeasureTheory.measureReal_def, q.toMeasure_apply_singleton y (measurableSet_singleton y)]
  simp only [hp_real, hq_real, MeasureTheory.probReal_univ, add_sub_cancel_right, discreteKL_def]

/-- Gibbs' inequality for `discreteKL` on probability vectors whenever $p$ vanishes wherever $q$
vanishes. -/
theorem discreteKL_nonneg_of_zero_imp {p q : Y → ℝ}
    (hp_nonneg : ∀ y, 0 ≤ p y) (hp_sum : ∑ y, p y = 1)
    (hq_nonneg : ∀ y, 0 ≤ q y) (hq_sum : ∑ y, q y = 1)
    (hac : ∀ y, q y = 0 → p y = 0) :
    0 ≤ discreteKL p q := by
  rw [discreteKL_eq_sum_klFun_of_zero_imp hp_sum hq_sum hac]
  refine Finset.sum_nonneg fun y _ ↦ mul_nonneg (hq_nonneg y) ?_
  exact InformationTheory.klFun_nonneg (div_nonneg (hp_nonneg y) (hq_nonneg y))

/-- Gibbs' inequality for `discreteKL` on probability vectors with strictly positive second
argument. -/
theorem discreteKL_nonneg {p q : Y → ℝ}
    (hp_nonneg : ∀ y, 0 ≤ p y) (hp_sum : ∑ y, p y = 1)
    (hq_pos : ∀ y, 0 < q y) (hq_sum : ∑ y, q y = 1) :
    0 ≤ discreteKL p q :=
  discreteKL_nonneg_of_zero_imp hp_nonneg hp_sum (fun y ↦ (hq_pos y).le) hq_sum
    fun y hy ↦ absurd hy (hq_pos y).ne'

/-- Equality characterization in Gibbs' inequality for `discreteKL` on probability vectors whenever
$p$ vanishes wherever $q$ vanishes: $\mathrm{KL}(p \parallel q) = 0$ if and only if $p = q$. -/
theorem discreteKL_eq_zero_iff_of_zero_imp {p q : Y → ℝ}
    (hp_nonneg : ∀ y, 0 ≤ p y) (hp_sum : ∑ y, p y = 1)
    (hq_nonneg : ∀ y, 0 ≤ q y) (hq_sum : ∑ y, q y = 1)
    (hac : ∀ y, q y = 0 → p y = 0) :
    discreteKL p q = 0 ↔ p = q := by
  refine ⟨fun hzero ↦ ?_, fun h ↦ h ▸ discreteKL_self p⟩
  rw [discreteKL_eq_sum_klFun_of_zero_imp hp_sum hq_sum hac] at hzero
  have hnonneg : ∀ y ∈ Finset.univ, 0 ≤ q y * InformationTheory.klFun (p y / q y) :=
    fun y _ ↦ mul_nonneg (hq_nonneg y)
      (InformationTheory.klFun_nonneg (div_nonneg (hp_nonneg y) (hq_nonneg y)))
  have hall := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hzero
  ext y
  have hy := hall y (Finset.mem_univ y)
  by_cases hq : q y = 0
  · rw [hq, hac y hq]
  · have hkl : InformationTheory.klFun (p y / q y) = 0 :=
      (mul_eq_zero.mp hy).resolve_left hq
    rw [InformationTheory.klFun_eq_zero_iff (div_nonneg (hp_nonneg y) (hq_nonneg y)),
      div_eq_one_iff_eq hq] at hkl
    exact hkl

/-- Equality characterization in Gibbs' inequality for `discreteKL` on probability vectors with
strictly positive second argument: $\mathrm{KL}(p \parallel q) = 0$ if and only if $p = q$. -/
theorem discreteKL_eq_zero_iff {p q : Y → ℝ}
    (hp_nonneg : ∀ y, 0 ≤ p y) (hp_sum : ∑ y, p y = 1)
    (hq_pos : ∀ y, 0 < q y) (hq_sum : ∑ y, q y = 1) :
    discreteKL p q = 0 ↔ p = q :=
  discreteKL_eq_zero_iff_of_zero_imp hp_nonneg hp_sum (fun y ↦ (hq_pos y).le) hq_sum
    fun y hy ↦ absurd hy (hq_pos y).ne'

end DiscreteKL

section PerStateJumpKernel

variable {Y : Type*} [Fintype Y]

/-- Total outgoing reference jump rate $\nu = \sum_y R^0(y)$ at a fixed state and time. -/
def totalRefRate (R0 : Y → ℝ) : ℝ :=
  ∑ y, R0 y

/-- Unfolding identity for `totalRefRate`. -/
lemma totalRefRate_def (R0 : Y → ℝ) : totalRefRate R0 = ∑ y, R0 y :=
  rfl

/-- Reference destination distribution $r(y) = R^0(y) / \nu$ of the next jump. -/
noncomputable def refDist (R0 : Y → ℝ) (y : Y) : ℝ :=
  R0 y / totalRefRate R0

/-- Unfolding identity for `refDist`. -/
lemma refDist_def (R0 : Y → ℝ) : refDist R0 = fun y ↦ R0 y / totalRefRate R0 :=
  rfl

@[grind =]
lemma refDist_apply (R0 : Y → ℝ) (y : Y) : refDist R0 y = R0 y / totalRefRate R0 :=
  rfl

/-- Controlled partition function (total controlled jump rate)
$Z = \sum_y R^0(y) e^{u(y)}$. -/
noncomputable def controlledPartition (R0 u : Y → ℝ) : ℝ :=
  ∑ y, R0 y * Real.exp (u y)

/-- Unfolding identity for `controlledPartition`. -/
lemma controlledPartition_def (R0 u : Y → ℝ) :
    controlledPartition R0 u = ∑ y, R0 y * Real.exp (u y) :=
  rfl

/-- Controlled destination jump distribution $p(y) = R^0(y) e^{u(y)} / Z$. -/
noncomputable def controlledDist (R0 u : Y → ℝ) (y : Y) : ℝ :=
  R0 y * Real.exp (u y) / controlledPartition R0 u

/-- Unfolding identity for `controlledDist`. -/
lemma controlledDist_def (R0 u : Y → ℝ) :
    controlledDist R0 u = fun y ↦ R0 y * Real.exp (u y) / controlledPartition R0 u :=
  rfl

@[grind =]
lemma controlledDist_apply (R0 u : Y → ℝ) (y : Y) :
    controlledDist R0 u y = R0 y * Real.exp (u y) / controlledPartition R0 u :=
  rfl

/-- Rate-inflation factor $\zeta = Z / \nu$ induced by an edge control $u$. -/
noncomputable def rateInflation (R0 u : Y → ℝ) : ℝ :=
  controlledPartition R0 u / totalRefRate R0

/-- Unfolding identity for `rateInflation`. -/
lemma rateInflation_def (R0 u : Y → ℝ) :
    rateInflation R0 u = controlledPartition R0 u / totalRefRate R0 :=
  rfl

/-- Per-state reverse Girsanov action $\sum_y R^0(y) \Psi(u(y))$. -/
noncomputable def perStateReverseAction (R0 u : Y → ℝ) : ℝ :=
  ∑ y, R0 y * reverseKernel (u y)

/-- Unfolding identity for `perStateReverseAction`. -/
lemma perStateReverseAction_def (R0 u : Y → ℝ) :
    perStateReverseAction R0 u = ∑ y, R0 y * reverseKernel (u y) :=
  rfl

/-- Per-state forward Girsanov action $\sum_y R^0(y) a(u(y))$. -/
noncomputable def perStateForwardAction (R0 u : Y → ℝ) : ℝ :=
  ∑ y, R0 y * forwardKernel (u y)

/-- Unfolding identity for `perStateForwardAction`. -/
lemma perStateForwardAction_def (R0 u : Y → ℝ) :
    perStateForwardAction R0 u = ∑ y, R0 y * forwardKernel (u y) :=
  rfl

/-- Discrete cross-entropy $-\sum_y q(y) \log p(y)$ of a model distribution $p$ relative to a
clean-token posterior $q$. -/
noncomputable def crossEntropy (q p : Y → ℝ) : ℝ :=
  -∑ y, q y * Real.log (p y)

/-- Unfolding identity for `crossEntropy`. -/
lemma crossEntropy_def (q p : Y → ℝ) :
    crossEntropy q p = -∑ y, q y * Real.log (p y) :=
  rfl

/-- A nonnegative reference rate vector with positive total rate has at least one strictly positive
coordinate. -/
theorem exists_pos_of_totalRefRate_pos {R0 : Y → ℝ} (hν : 0 < totalRefRate R0) :
    ∃ y, 0 < R0 y := by
  by_contra! hle
  have hsum : totalRefRate R0 ≤ 0 := Finset.sum_nonpos fun y _ ↦ hle y
  linarith

/-- For nonnegative reference rates with positive total rate $\nu > 0$, the controlled partition
function $Z = \sum_y R^0(y) e^{u(y)}$ is strictly positive for every control $u$. -/
theorem controlledPartition_pos {R0 : Y → ℝ}
    (hR0 : ∀ y, 0 ≤ R0 y) (hν : 0 < totalRefRate R0) (u : Y → ℝ) :
    0 < controlledPartition R0 u := by
  rcases exists_pos_of_totalRefRate_pos hν with ⟨y₀, hy₀⟩
  have hterm : 0 < R0 y₀ * Real.exp (u y₀) := mul_pos hy₀ (Real.exp_pos (u y₀))
  refine hterm.trans_le ?_
  rw [controlledPartition_def]
  exact Finset.single_le_sum (fun y _ ↦ mul_nonneg (hR0 y) (Real.exp_nonneg (u y)))
    (Finset.mem_univ y₀)

/-- For nonnegative reference rates with positive total rate $\nu > 0$, the rate-inflation factor
$\zeta = Z / \nu$ is strictly positive. -/
theorem rateInflation_pos {R0 : Y → ℝ}
    (hR0 : ∀ y, 0 ≤ R0 y) (hν : 0 < totalRefRate R0) (u : Y → ℝ) :
    0 < rateInflation R0 u :=
  div_pos (controlledPartition_pos hR0 hν u) hν

/-- Nonnegativity of the reference destination distribution $r(y) = R^0(y) / \nu$. -/
theorem refDist_nonneg {R0 : Y → ℝ} (hR0 : ∀ y, 0 ≤ R0 y) (hν : 0 < totalRefRate R0) (y : Y) :
    0 ≤ refDist R0 y :=
  div_nonneg (hR0 y) hν.le

/-- Whenever $\nu = \sum_y R^0(y) > 0$, the reference destination distribution sums to $1$. -/
theorem sum_refDist {R0 : Y → ℝ} (hν : 0 < totalRefRate R0) :
    ∑ y, refDist R0 y = 1 := by
  simp only [refDist_apply, ← Finset.sum_div]
  exact div_self hν.ne'

/-- Nonnegativity of the controlled destination distribution $p(y) = R^0(y) e^{u(y)} / Z$. -/
theorem controlledDist_nonneg {R0 : Y → ℝ}
    (hR0 : ∀ y, 0 ≤ R0 y) (hν : 0 < totalRefRate R0) (u : Y → ℝ) (y : Y) :
    0 ≤ controlledDist R0 u y :=
  div_nonneg (mul_nonneg (hR0 y) (Real.exp_nonneg (u y))) (controlledPartition_pos hR0 hν u).le

/-- For nonnegative reference rates with $\nu > 0$, the controlled destination distribution sums to
$1$. -/
theorem sum_controlledDist {R0 : Y → ℝ}
    (hR0 : ∀ y, 0 ≤ R0 y) (hν : 0 < totalRefRate R0) (u : Y → ℝ) :
    ∑ y, controlledDist R0 u y = 1 := by
  simp only [controlledDist_apply, ← Finset.sum_div]
  exact div_self (controlledPartition_pos hR0 hν u).ne'

/-- Expectation identity $\zeta = \sum_y r(y) e^{u(y)}$ expressing rate inflation under the
reference destination distribution. -/
theorem rateInflation_eq_sum_refDist (R0 u : Y → ℝ) :
    rateInflation R0 u = ∑ y, refDist R0 y * Real.exp (u y) := by
  simp only [rateInflation_def, controlledPartition_def, refDist_apply, div_mul_eq_mul_div,
    Finset.sum_div]

/-- Normalized softmax relation $p(y) = r(y) e^{u(y)} / \zeta$ between the controlled and reference
destination distributions. -/
theorem controlledDist_eq_refDist {R0 : Y → ℝ}
    (hν : 0 < totalRefRate R0) (u : Y → ℝ) (y : Y) :
    controlledDist R0 u y = refDist R0 y * Real.exp (u y) / rateInflation R0 u := by
  have hν_ne : totalRefRate R0 ≠ 0 := hν.ne'
  rw [controlledDist_apply, refDist_apply, rateInflation_def]
  by_cases hZ : controlledPartition R0 u = 0
  · simp [hZ]
  · field_simp

/-- Zero-support preservation for `refDist`: $r(y) = 0$ if and only if $R^0(y) = 0$. -/
theorem refDist_eq_zero_iff {R0 : Y → ℝ} (hν : 0 < totalRefRate R0) (y : Y) :
    refDist R0 y = 0 ↔ R0 y = 0 := by
  rw [refDist_apply, div_eq_zero_iff, or_iff_left hν.ne']

/-- Positive-support preservation for `refDist`: $0 < r(y)$ if and only if $0 < R^0(y)$. -/
theorem refDist_pos_iff {R0 : Y → ℝ} (hν : 0 < totalRefRate R0) (y : Y) :
    0 < refDist R0 y ↔ 0 < R0 y :=
  div_pos_iff_of_pos_right hν

/-- Zero-support preservation for `controlledDist`: $R^0(y) = 0$ if and only if $p(y) = 0$. -/
theorem controlledDist_eq_zero_iff {R0 : Y → ℝ}
    (hR0 : ∀ y, 0 ≤ R0 y) (hν : 0 < totalRefRate R0) (u : Y → ℝ) (y : Y) :
    controlledDist R0 u y = 0 ↔ R0 y = 0 := by
  rw [controlledDist_apply, div_eq_zero_iff,
    or_iff_left (controlledPartition_pos hR0 hν u).ne', mul_eq_zero,
    or_iff_left (Real.exp_ne_zero (u y))]

/-- Positive-support preservation for `controlledDist`: $0 < p(y)$ if and only if $0 < R^0(y)$. -/
theorem controlledDist_pos_iff {R0 : Y → ℝ}
    (hR0 : ∀ y, 0 ≤ R0 y) (hν : 0 < totalRefRate R0) (u : Y → ℝ) (y : Y) :
    0 < controlledDist R0 u y ↔ 0 < R0 y := by
  rw [controlledDist_apply, div_pos_iff_of_pos_right (controlledPartition_pos hR0 hν u),
    mul_pos_iff_of_pos_right (Real.exp_pos (u y))]

end PerStateJumpKernel

/-! ### Gauge Decomposition of the Per-State Action -/

section GaugeDecomposition

variable {Y : Type*} [Fintype Y]

/-- Pointwise log-ratio identity connecting $\nu r(y) \log(r(y) / p(y))$ to
$R^0(y) \log \zeta - R^0(y) u(y)$, valid both on and off the support of $R^0$. -/
private lemma mul_refDist_log_div_controlledDist {R0 : Y → ℝ}
    (hR0 : ∀ y, 0 ≤ R0 y) (hν : 0 < totalRefRate R0) (u : Y → ℝ) (y : Y) :
    totalRefRate R0 * (refDist R0 y * Real.log (refDist R0 y / controlledDist R0 u y)) =
      R0 y * Real.log (rateInflation R0 u) - R0 y * u y := by
  by_cases hy : R0 y = 0
  · simp [refDist_apply, hy]
  · have hν_ne : totalRefRate R0 ≠ 0 := hν.ne'
    have hZ_pos : 0 < controlledPartition R0 u := controlledPartition_pos hR0 hν u
    have hZ_ne : controlledPartition R0 u ≠ 0 := hZ_pos.ne'
    have hζ_pos : 0 < rateInflation R0 u := rateInflation_pos hR0 hν u
    have hexp_ne : Real.exp (u y) ≠ 0 := Real.exp_ne_zero (u y)
    have hmul_r : totalRefRate R0 * refDist R0 y = R0 y := by
      rw [refDist_apply, mul_div_cancel₀ _ hν_ne]
    have hquot : refDist R0 y / controlledDist R0 u y = rateInflation R0 u / Real.exp (u y) := by
      rw [refDist_apply, controlledDist_apply, rateInflation_def]
      field_simp
    calc
      totalRefRate R0 * (refDist R0 y * Real.log (refDist R0 y / controlledDist R0 u y))
        = (totalRefRate R0 * refDist R0 y) * Real.log (rateInflation R0 u / Real.exp (u y)) := by
          rw [← mul_assoc, hquot]
      _ = R0 y * (Real.log (rateInflation R0 u) - Real.log (Real.exp (u y))) := by
          rw [hmul_r, Real.log_div hζ_pos.ne' hexp_ne]
      _ = R0 y * Real.log (rateInflation R0 u) - R0 y * u y := by
          rw [Real.log_exp]
          ring

/-- Gauge decomposition of the per-state reverse Girsanov action:
$\sum_y R^0(y) \Psi(u(y)) = \nu\,\mathrm{KL}(r \parallel p) + \nu\,h(\zeta)$, valid for any
nonnegative outgoing rate vector $R^0$ with positive total rate $\nu > 0$ (including edit graphs
where $R^0(y) = 0$ outside outgoing edit edges). -/
theorem perStateReverseAction_eq_add_gaugeExcess {R0 : Y → ℝ}
    (hR0 : ∀ y, 0 ≤ R0 y) (hν : 0 < totalRefRate R0) (u : Y → ℝ) :
    perStateReverseAction R0 u =
      totalRefRate R0 * discreteKL (refDist R0) (controlledDist R0 u) +
        totalRefRate R0 * gaugeExcess (rateInflation R0 u) := by
  have hkl : totalRefRate R0 * discreteKL (refDist R0) (controlledDist R0 u) =
      totalRefRate R0 * Real.log (rateInflation R0 u) - ∑ y, R0 y * u y := by
    rw [discreteKL_def, Finset.mul_sum]
    calc
      ∑ y, totalRefRate R0 * (refDist R0 y * Real.log (refDist R0 y / controlledDist R0 u y))
        = ∑ y, (R0 y * Real.log (rateInflation R0 u) - R0 y * u y) :=
          Finset.sum_congr rfl fun y _ ↦ mul_refDist_log_div_controlledDist hR0 hν u y
      _ = (∑ y, R0 y) * Real.log (rateInflation R0 u) - ∑ y, R0 y * u y := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
      _ = totalRefRate R0 * Real.log (rateInflation R0 u) - ∑ y, R0 y * u y := rfl
  have hZ : controlledPartition R0 u = totalRefRate R0 * rateInflation R0 u := by
    rw [rateInflation_def, mul_div_cancel₀ _ hν.ne']
  have hsum : perStateReverseAction R0 u =
      controlledPartition R0 u - (∑ y, R0 y * u y) - totalRefRate R0 := by
    calc
      perStateReverseAction R0 u
        = ∑ y, (R0 y * Real.exp (u y) - R0 y * u y - R0 y) := by
          rw [perStateReverseAction_def]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [reverseKernel_apply]
          ring
      _ = controlledPartition R0 u - (∑ y, R0 y * u y) - totalRefRate R0 := by
          rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, controlledPartition_def,
            totalRefRate_def]
  rw [hsum, hZ, hkl, gaugeExcess_apply]
  ring

/-- Nonnegativity of the conditional-divergence term $\nu\,\mathrm{KL}(r \parallel p)$ in the
reverse action splitting. -/
theorem mul_discreteKL_refDist_controlledDist_nonneg {R0 : Y → ℝ}
    (hR0 : ∀ y, 0 ≤ R0 y) (hν : 0 < totalRefRate R0) (u : Y → ℝ) :
    0 ≤ totalRefRate R0 * discreteKL (refDist R0) (controlledDist R0 u) := by
  refine mul_nonneg hν.le ?_
  refine discreteKL_nonneg_of_zero_imp (refDist_nonneg hR0 hν) (sum_refDist hν)
    (controlledDist_nonneg hR0 hν u) (sum_controlledDist hR0 hν u) ?_
  intro y hy
  exact (refDist_eq_zero_iff hν y).mpr ((controlledDist_eq_zero_iff hR0 hν u y).mp hy)

/-- Nonnegativity of the gauge-excess term $\nu\,h(\zeta)$ in the reverse action splitting. -/
theorem mul_gaugeExcess_rateInflation_nonneg {R0 : Y → ℝ}
    (hR0 : ∀ y, 0 ≤ R0 y) (hν : 0 < totalRefRate R0) (u : Y → ℝ) :
    0 ≤ totalRefRate R0 * gaugeExcess (rateInflation R0 u) :=
  mul_nonneg hν.le (gaugeExcess_nonneg (rateInflation_pos hR0 hν u))

/-- Lower bound $\nu\,\mathrm{KL}(r \parallel p) \le \sum_y R^0(y) \Psi(u(y))$ on the per-state
reverse action. -/
theorem mul_discreteKL_le_perStateReverseAction {R0 : Y → ℝ}
    (hR0 : ∀ y, 0 ≤ R0 y) (hν : 0 < totalRefRate R0) (u : Y → ℝ) :
    totalRefRate R0 * discreteKL (refDist R0) (controlledDist R0 u) ≤
      perStateReverseAction R0 u := by
  rw [perStateReverseAction_eq_add_gaugeExcess hR0 hν u]
  linarith [mul_gaugeExcess_rateInflation_nonneg hR0 hν u]

/-- Shifting a control by an additive constant $c$ scales `controlledPartition` by $e^c$. -/
@[simp]
theorem controlledPartition_add_const (R0 u : Y → ℝ) (c : ℝ) :
    controlledPartition R0 (fun y ↦ u y + c) = controlledPartition R0 u * Real.exp c := by
  simp only [controlledPartition_def, Real.exp_add, ← mul_assoc, ← Finset.sum_mul]

/-- Gauge invariance of the controlled destination distribution: shifting
$u \mapsto u + c\mathbf{1}$ leaves `controlledDist` unchanged. -/
@[simp]
theorem controlledDist_add_const (R0 u : Y → ℝ) (c : ℝ) :
    controlledDist R0 (fun y ↦ u y + c) = controlledDist R0 u := by
  ext y
  rw [controlledDist_apply, controlledPartition_add_const, Real.exp_add, ← mul_assoc,
    mul_div_mul_right _ _ (Real.exp_ne_zero c), ← controlledDist_apply]

/-- Gauge invariance of the cross-entropy loss under constant control shifts
$u \mapsto u + c\mathbf{1}$. -/
theorem crossEntropy_controlledDist_add_const (q R0 u : Y → ℝ) (c : ℝ) :
    crossEntropy q (controlledDist R0 (fun y ↦ u y + c)) =
      crossEntropy q (controlledDist R0 u) := by
  rw [controlledDist_add_const]

/-- Shifting a control by an additive constant $c$ multiplies the rate-inflation factor $\zeta$ by
$e^c$. -/
@[simp]
theorem rateInflation_add_const (R0 u : Y → ℝ) (c : ℝ) :
    rateInflation R0 (fun y ↦ u y + c) = rateInflation R0 u * Real.exp c := by
  rw [rateInflation_def, controlledPartition_add_const, rateInflation_def, div_mul_eq_mul_div]

/-- Closed form of the per-state reverse action along the gauge orbit $u + c\mathbf{1}$:
$\sum_y R^0(y) \Psi(u(y) + c) = \nu\,\mathrm{KL}(r \parallel p) + \nu\,h(\zeta e^c)$. -/
theorem perStateReverseAction_add_const {R0 : Y → ℝ}
    (hR0 : ∀ y, 0 ≤ R0 y) (hν : 0 < totalRefRate R0) (u : Y → ℝ) (c : ℝ) :
    perStateReverseAction R0 (fun y ↦ u y + c) =
      totalRefRate R0 * discreteKL (refDist R0) (controlledDist R0 u) +
        totalRefRate R0 * gaugeExcess (rateInflation R0 u * Real.exp c) := by
  rw [perStateReverseAction_eq_add_gaugeExcess hR0 hν, controlledDist_add_const,
    rateInflation_add_const]

/-- At the optimal gauge shift $c^* = -\log \zeta$, the per-state reverse action equals the
conditional divergence $\nu\,\mathrm{KL}(r \parallel p)$. -/
theorem perStateReverseAction_add_neg_log_rateInflation {R0 : Y → ℝ}
    (hR0 : ∀ y, 0 ≤ R0 y) (hν : 0 < totalRefRate R0) (u : Y → ℝ) :
    perStateReverseAction R0 (fun y ↦ u y + (-Real.log (rateInflation R0 u))) =
      totalRefRate R0 * discreteKL (refDist R0) (controlledDist R0 u) := by
  have hζ : 0 < rateInflation R0 u := rateInflation_pos hR0 hν u
  rw [perStateReverseAction_add_const hR0 hν, Real.exp_neg, Real.exp_log hζ,
    mul_inv_cancel₀ hζ.ne', gaugeExcess_one, mul_zero, add_zero]

/-- Characterization of the unique gauge shift minimizing the per-state reverse action along the
orbit $u + c\mathbf{1}$: equality with $\nu\,\mathrm{KL}(r \parallel p)$ holds if and only if
$c = -\log \zeta$. -/
theorem perStateReverseAction_add_const_eq_min_iff {R0 : Y → ℝ}
    (hR0 : ∀ y, 0 ≤ R0 y) (hν : 0 < totalRefRate R0) (u : Y → ℝ) {c : ℝ} :
    perStateReverseAction R0 (fun y ↦ u y + c) =
      totalRefRate R0 * discreteKL (refDist R0) (controlledDist R0 u) ↔
        c = -Real.log (rateInflation R0 u) := by
  have hζ : 0 < rateInflation R0 u := rateInflation_pos hR0 hν u
  rw [perStateReverseAction_add_const hR0 hν, add_eq_left, mul_eq_zero,
    or_iff_right hν.ne', gaugeExcess_eq_zero_iff (mul_pos hζ (Real.exp_pos c))]
  refine ⟨fun hmul ↦ ?_, fun hc ↦ ?_⟩
  · have hexp : Real.exp c = Real.exp (-Real.log (rateInflation R0 u)) := by
      rw [Real.exp_neg, Real.exp_log hζ]
      exact eq_inv_of_mul_eq_one_right hmul
    exact Real.exp_injective hexp
  · rw [hc, Real.exp_neg, Real.exp_log hζ, mul_inv_cancel₀ hζ.ne']

/-- The conditional divergence $\nu\,\mathrm{KL}(r \parallel p)$ is the least element of the
per-state reverse action along the gauge orbit $u + c\mathbf{1}$. -/
theorem isLeast_perStateReverseAction_orbit {R0 : Y → ℝ}
    (hR0 : ∀ y, 0 ≤ R0 y) (hν : 0 < totalRefRate R0) (u : Y → ℝ) :
    IsLeast {perStateReverseAction R0 (fun y ↦ u y + c) | c : ℝ}
      (totalRefRate R0 * discreteKL (refDist R0) (controlledDist R0 u)) := by
  refine ⟨⟨-Real.log (rateInflation R0 u),
      perStateReverseAction_add_neg_log_rateInflation hR0 hν u⟩, ?_⟩
  rintro _ ⟨c, rfl⟩
  exact mul_discreteKL_le_perStateReverseAction hR0 hν (fun y ↦ u y + c) |>.trans_eq'
    (by rw [controlledDist_add_const])

/-- Along the gauge orbit $c \mapsto u + c\mathbf{1}$, the per-state reverse action takes every
value in $[\nu\,\mathrm{KL}(r \parallel p), \infty)$. -/
theorem range_perStateReverseAction_add_const {R0 : Y → ℝ}
    (hR0 : ∀ y, 0 ≤ R0 y) (hν : 0 < totalRefRate R0) (u : Y → ℝ) :
    {perStateReverseAction R0 (fun y ↦ u y + c) | c : ℝ} =
      Set.Ici (totalRefRate R0 * discreteKL (refDist R0) (controlledDist R0 u)) := by
  ext a
  simp only [Set.mem_ofPred_eq, Set.mem_Ici]
  refine ⟨?_, fun ha ↦ ?_⟩
  · rintro ⟨c, rfl⟩
    rw [perStateReverseAction_add_const hR0 hν]
    linarith [mul_nonneg hν.le
      (gaugeExcess_nonneg (mul_pos (rateInflation_pos hR0 hν u) (Real.exp_pos c)))]
  · have hv : 0 ≤ (a - totalRefRate R0 * discreteKL (refDist R0) (controlledDist R0 u)) /
        totalRefRate R0 :=
      div_nonneg (sub_nonneg.mpr ha) hν.le
    rcases exists_pos_gaugeExcess_eq hv with ⟨ξ, hξ_pos, hξ_eq⟩
    have hζ : 0 < rateInflation R0 u := rateInflation_pos hR0 hν u
    refine ⟨Real.log (ξ / rateInflation R0 u), ?_⟩
    rw [perStateReverseAction_add_const hR0 hν, Real.exp_log (div_pos hξ_pos hζ),
      mul_div_cancel₀ _ hζ.ne', hξ_eq, mul_div_cancel₀ _ hν.ne']
    ring

/-! ### Forward Girsanov Kernel Along the Gauge Orbit -/

/-- Closed form of the per-state forward Girsanov action for $u(y) = \log(p(y) / r(y)) + c$ whenever
$R^0$ and $p$ have matching zero sets ($R^0(y) = 0 \iff p(y) = 0$):
$\sum_y R^0(y) a(u(y)) = \nu [1 + e^c (\mathrm{KL}(p \parallel r) + c - 1)]$. -/
theorem perStateForwardAction_log_div_add_const_of_support {R0 p : Y → ℝ}
    (hR0 : ∀ y, 0 ≤ R0 y) (hν : 0 < totalRefRate R0)
    (hp : ∀ y, 0 ≤ p y) (hp_sum : ∑ y, p y = 1)
    (hsupp : ∀ y, R0 y = 0 ↔ p y = 0) (c : ℝ) :
    perStateForwardAction R0 (fun y ↦ Real.log (p y / refDist R0 y) + c) =
      totalRefRate R0 * (1 + Real.exp c * (discreteKL p (refDist R0) + c - 1)) := by
  have hterm : ∀ y : Y,
      R0 y * forwardKernel (Real.log (p y / refDist R0 y) + c) =
        totalRefRate R0 * Real.exp c * (p y * Real.log (p y / refDist R0 y) + p y * c - p y) +
          R0 y := by
    intro y
    by_cases hy : R0 y = 0
    · have hpy : p y = 0 := (hsupp y).mp hy
      simp [hy, hpy]
    · have hr_pos : 0 < refDist R0 y :=
        (refDist_pos_iff hν y).mpr ((hR0 y).lt_of_ne' hy)
      have hp_pos : 0 < p y := (hp y).lt_of_ne' ((hsupp y).not.mp hy)
      have hexp : Real.exp (Real.log (p y / refDist R0 y) + c) =
          (p y / refDist R0 y) * Real.exp c := by
        rw [Real.exp_add, Real.exp_log (div_pos hp_pos hr_pos)]
      have hR0_eq : R0 y = totalRefRate R0 * refDist R0 y := by
        rw [refDist_apply, mul_div_cancel₀ _ hν.ne']
      have hR0_exp : R0 y * Real.exp (Real.log (p y / refDist R0 y) + c) =
          totalRefRate R0 * p y * Real.exp c := by
        rw [hexp, hR0_eq]
        calc
          totalRefRate R0 * refDist R0 y * (p y / refDist R0 y * Real.exp c)
            = totalRefRate R0 * (refDist R0 y * (p y / refDist R0 y)) * Real.exp c := by ring
          _ = totalRefRate R0 * p y * Real.exp c := by rw [mul_div_cancel₀ _ hr_pos.ne']
      rw [forwardKernel_apply]
      calc
        R0 y * ((Real.log (p y / refDist R0 y) + c) *
            Real.exp (Real.log (p y / refDist R0 y) + c) -
            Real.exp (Real.log (p y / refDist R0 y) + c) + 1)
          = (R0 y * Real.exp (Real.log (p y / refDist R0 y) + c)) *
              (Real.log (p y / refDist R0 y) + c - 1) + R0 y := by ring
        _ = (totalRefRate R0 * p y * Real.exp c) *
              (Real.log (p y / refDist R0 y) + c - 1) + R0 y := by rw [hR0_exp]
        _ = totalRefRate R0 * Real.exp c *
              (p y * Real.log (p y / refDist R0 y) + p y * c - p y) + R0 y := by ring
  calc
    perStateForwardAction R0 (fun y ↦ Real.log (p y / refDist R0 y) + c)
      = ∑ y, (totalRefRate R0 * Real.exp c *
          (p y * Real.log (p y / refDist R0 y) + p y * c - p y) + R0 y) :=
        Finset.sum_congr rfl fun y _ ↦ hterm y
    _ = totalRefRate R0 * Real.exp c *
          ((∑ y, p y * Real.log (p y / refDist R0 y)) + (∑ y, p y) * c - ∑ y, p y) +
          ∑ y, R0 y := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
          Finset.sum_add_distrib, ← Finset.sum_mul]
    _ = totalRefRate R0 * (1 + Real.exp c * (discreteKL p (refDist R0) + c - 1)) := by
        rw [ ← discreteKL_def, hp_sum, ← totalRefRate_def]
        ring

/-- Closed form of the per-state forward Girsanov action for $u(y) = \log(p(y) / r(y)) + c$ when
both $R^0$ and $p$ are strictly positive:
$\sum_y R^0(y) a(u(y)) = \nu [1 + e^c (\mathrm{KL}(p \parallel r) + c - 1)]$. -/
theorem perStateForwardAction_log_div_add_const {R0 p : Y → ℝ}
    (hR0 : ∀ y, 0 < R0 y) (hp : ∀ y, 0 < p y) (hp_sum : ∑ y, p y = 1) (c : ℝ) :
    perStateForwardAction R0 (fun y ↦ Real.log (p y / refDist R0 y) + c) =
      totalRefRate R0 * (1 + Real.exp c * (discreteKL p (refDist R0) + c - 1)) := by
  have hne : Nonempty Y := by
    by_contra! h
    have hzero : (∑ y : Y, p y) = 0 := by simp
    linarith
  obtain ⟨y₀⟩ := hne
  have hν : 0 < totalRefRate R0 :=
    (hR0 y₀).trans_le (Finset.single_le_sum (fun y _ ↦ (hR0 y).le) (Finset.mem_univ y₀))
  exact perStateForwardAction_log_div_add_const_of_support (fun y ↦ (hR0 y).le) hν
    (fun y ↦ (hp y).le) hp_sum (fun y ↦ ⟨fun hy ↦ absurd hy (hR0 y).ne',
      fun hy ↦ absurd hy (hp y).ne'⟩) c

/-- Gauge-fixed forward action map $d \mapsto \nu (1 - e^{-d})$. -/
noncomputable def forwardGaugeFixedValue (ν d : ℝ) : ℝ :=
  ν * (1 - Real.exp (-d))

/-- Unfolding identity for `forwardGaugeFixedValue`. -/
lemma forwardGaugeFixedValue_def (ν d : ℝ) :
    forwardGaugeFixedValue ν d = ν * (1 - Real.exp (-d)) :=
  rfl

/-- Explicit inverse $a_{\mathrm{gf}} \mapsto -\log(1 - a_{\mathrm{gf}} / \nu)$ of
`forwardGaugeFixedValue`. -/
noncomputable def forwardGaugeFixedInv (ν a : ℝ) : ℝ :=
  -Real.log (1 - a / ν)

/-- Unfolding identity for `forwardGaugeFixedInv`. -/
lemma forwardGaugeFixedInv_def (ν a : ℝ) :
    forwardGaugeFixedInv ν a = -Real.log (1 - a / ν) :=
  rfl

/-- Exact algebraic splitting of the forward gauge-orbit profile:
$1 + e^c (d + c - 1) = (1 - e^{-d}) + e^{-d} a(c + d)$. -/
theorem one_add_exp_mul_sub_one_eq_forwardKernel (d c : ℝ) :
    1 + Real.exp c * (d + c - 1) =
      (1 - Real.exp (-d)) + Real.exp (-d) * forwardKernel (c + d) := by
  rw [forwardKernel_apply]
  have hexp : Real.exp (-d) * Real.exp (c + d) = Real.exp c := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    1 + Real.exp c * (d + c - 1)
      = (1 - Real.exp (-d)) +
          ((c + d) * (Real.exp (-d) * Real.exp (c + d)) -
            (Real.exp (-d) * Real.exp (c + d)) + Real.exp (-d)) := by
        rw [hexp]
        ring
    _ = (1 - Real.exp (-d)) + Real.exp (-d) * ((c + d) * Real.exp (c + d) - Real.exp (c + d) + 1) :=
        by ring

/-- At $c^* = -\mathrm{KL}(p \parallel r)$, the per-state forward action attains the gauge-fixed
value $\nu (1 - e^{-\mathrm{KL}(p \parallel r)})$. -/
theorem perStateForwardAction_log_div_sub_discreteKL_of_support {R0 p : Y → ℝ}
    (hR0 : ∀ y, 0 ≤ R0 y) (hν : 0 < totalRefRate R0)
    (hp : ∀ y, 0 ≤ p y) (hp_sum : ∑ y, p y = 1)
    (hsupp : ∀ y, R0 y = 0 ↔ p y = 0) :
    perStateForwardAction R0
        (fun y ↦ Real.log (p y / refDist R0 y) + (-discreteKL p (refDist R0))) =
      totalRefRate R0 * (1 - Real.exp (-discreteKL p (refDist R0))) := by
  rw [perStateForwardAction_log_div_add_const_of_support hR0 hν hp hp_sum hsupp,
    one_add_exp_mul_sub_one_eq_forwardKernel, neg_add_cancel, forwardKernel_zero, mul_zero,
    add_zero]

/-- Unique minimizer characterization for the forward action along $u = \log(p / r) + c\mathbf{1}$:
equality with $\nu (1 - e^{-\mathrm{KL}(p \parallel r)})$ holds if and only if
$c = -\mathrm{KL}(p \parallel r)$. -/
theorem perStateForwardAction_log_div_add_const_eq_min_iff {R0 p : Y → ℝ}
    (hR0 : ∀ y, 0 ≤ R0 y) (hν : 0 < totalRefRate R0)
    (hp : ∀ y, 0 ≤ p y) (hp_sum : ∑ y, p y = 1)
    (hsupp : ∀ y, R0 y = 0 ↔ p y = 0) {c : ℝ} :
    perStateForwardAction R0 (fun y ↦ Real.log (p y / refDist R0 y) + c) =
      totalRefRate R0 * (1 - Real.exp (-discreteKL p (refDist R0))) ↔
        c = -discreteKL p (refDist R0) := by
  rw [perStateForwardAction_log_div_add_const_of_support hR0 hν hp hp_sum hsupp,
    one_add_exp_mul_sub_one_eq_forwardKernel, mul_add, add_eq_left, mul_eq_zero,
    or_iff_right hν.ne', mul_eq_zero,
    or_iff_right (Real.exp_ne_zero (-discreteKL p (refDist R0))),
    forwardKernel_eq_zero_iff, add_eq_zero_iff_eq_neg]

/-- The gauge-fixed value $\nu (1 - e^{-\mathrm{KL}(p \parallel r)})$ is the least element of the
per-state forward action along $c \mapsto \log(p / r) + c\mathbf{1}$. -/
theorem isLeast_perStateForwardAction_log_div_orbit {R0 p : Y → ℝ}
    (hR0 : ∀ y, 0 ≤ R0 y) (hν : 0 < totalRefRate R0)
    (hp : ∀ y, 0 ≤ p y) (hp_sum : ∑ y, p y = 1)
    (hsupp : ∀ y, R0 y = 0 ↔ p y = 0) :
    IsLeast {perStateForwardAction R0 (fun y ↦ Real.log (p y / refDist R0 y) + c) | c : ℝ}
      (totalRefRate R0 * (1 - Real.exp (-discreteKL p (refDist R0)))) := by
  refine ⟨⟨-discreteKL p (refDist R0),
      perStateForwardAction_log_div_sub_discreteKL_of_support hR0 hν hp hp_sum hsupp⟩, ?_⟩
  rintro _ ⟨c, rfl⟩
  rw [perStateForwardAction_log_div_add_const_of_support hR0 hν hp hp_sum hsupp,
    one_add_exp_mul_sub_one_eq_forwardKernel, mul_add]
  have hnonneg : 0 ≤ totalRefRate R0 *
      (Real.exp (-discreteKL p (refDist R0)) *
        forwardKernel (c + discreteKL p (refDist R0))) :=
    mul_nonneg hν.le (mul_nonneg (Real.exp_nonneg _) (forwardKernel_nonneg _))
  linarith

/-- The gauge-fixed forward action value $\nu (1 - e^{-\mathrm{KL}(p \parallel r)})$ lies strictly
below $\nu$ and in $[0, \nu)$. -/
theorem forwardGaugeFixed_mem_Ico {R0 p : Y → ℝ}
    (hR0 : ∀ y, 0 ≤ R0 y) (hν : 0 < totalRefRate R0)
    (hp : ∀ y, 0 ≤ p y) (hp_sum : ∑ y, p y = 1)
    (hsupp : ∀ y, R0 y = 0 ↔ p y = 0) :
    totalRefRate R0 * (1 - Real.exp (-discreteKL p (refDist R0))) ∈
      Set.Ico 0 (totalRefRate R0) := by
  have hd_nonneg : 0 ≤ discreteKL p (refDist R0) :=
    discreteKL_nonneg_of_zero_imp hp hp_sum (refDist_nonneg hR0 hν) (sum_refDist hν)
      fun y hy ↦ (hsupp y).mp ((refDist_eq_zero_iff hν y).mp hy)
  have hexp_le : Real.exp (-discreteKL p (refDist R0)) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith)
  have hexp_pos : 0 < Real.exp (-discreteKL p (refDist R0)) := Real.exp_pos _
  refine ⟨mul_nonneg hν.le (by linarith), ?_⟩
  nlinarith

/-- For $\nu > 0$, `forwardGaugeFixedValue ν` is strictly increasing on $\mathbb{R}$ (and hence on
$[0, \infty)$). -/
theorem strictMono_forwardGaugeFixedValue {ν : ℝ} (hν : 0 < ν) :
    StrictMono (forwardGaugeFixedValue ν) := by
  intro d₁ d₂ hd
  rw [forwardGaugeFixedValue_def, forwardGaugeFixedValue_def]
  have hexp : Real.exp (-d₂) < Real.exp (-d₁) := Real.exp_lt_exp.mpr (neg_lt_neg hd)
  exact mul_lt_mul_of_pos_left (by linarith) hν

/-- Restriction of strict monotonicity of `forwardGaugeFixedValue ν` to $[0, \infty)$. -/
theorem strictMonoOn_forwardGaugeFixedValue {ν : ℝ} (hν : 0 < ν) :
    StrictMonoOn (forwardGaugeFixedValue ν) (Set.Ici 0) :=
  (strictMono_forwardGaugeFixedValue hν).strictMonoOn _

/-- Left-inverse identity recovering the divergence $d$ from its gauge-fixed forward action value
$\nu (1 - e^{-d})$. -/
@[simp, grind =]
theorem forwardGaugeFixedInv_apply_forwardGaugeFixedValue {ν : ℝ} (hν : 0 < ν) (d : ℝ) :
    forwardGaugeFixedInv ν (forwardGaugeFixedValue ν d) = d := by
  rw [forwardGaugeFixedInv_def, forwardGaugeFixedValue_def,
    mul_div_cancel_left₀ _ hν.ne', sub_sub_cancel, Real.log_exp, neg_neg]

/-- Right-inverse identity on $[0, \nu)$ between `forwardGaugeFixedValue ν` and
`forwardGaugeFixedInv ν`. -/
theorem forwardGaugeFixedValue_apply_forwardGaugeFixedInv {ν a : ℝ}
    (hν : 0 < ν) (ha : a ∈ Set.Ico 0 ν) :
    forwardGaugeFixedValue ν (forwardGaugeFixedInv ν a) = a := by
  have h1 : 0 < 1 - a / ν := by
    have hlt : a / ν < 1 := (div_lt_one hν).mpr ha.2
    linarith
  rw [forwardGaugeFixedValue_def, forwardGaugeFixedInv_def, neg_neg, Real.exp_log h1,
    sub_sub_cancel, mul_div_cancel₀ _ hν.ne']

/-- For every $\nu > 0$, the gauge-fixed forward action map $d \mapsto \nu (1 - e^{-d})$ is a
bijection from $[0, \infty)$ onto $[0, \nu)$. -/
theorem bijOn_forwardGaugeFixedValue {ν : ℝ} (hν : 0 < ν) :
    Set.BijOn (forwardGaugeFixedValue ν) (Set.Ici 0) (Set.Ico 0 ν) := by
  refine ⟨?_, (strictMonoOn_forwardGaugeFixedValue hν).injOn, ?_⟩
  · intro d hd
    rw [Set.mem_Ici] at hd
    rw [forwardGaugeFixedValue_def]
    have hexp_le : Real.exp (-d) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by linarith)
    have hexp_pos : 0 < Real.exp (-d) := Real.exp_pos (-d)
    exact ⟨mul_nonneg hν.le (by linarith), by nlinarith⟩
  · intro a ha
    refine ⟨forwardGaugeFixedInv ν a, ?_, forwardGaugeFixedValue_apply_forwardGaugeFixedInv hν ha⟩
    rw [Set.mem_Ici, forwardGaugeFixedInv_def, Left.nonneg_neg_iff]
    have hpos : 0 < 1 - a / ν := by
      have hlt : a / ν < 1 := (div_lt_one hν).mpr ha.2
      linarith
    have hle1 : 1 - a / ν ≤ 1 := by
      have hdiv_nonneg : 0 ≤ a / ν := div_nonneg ha.1 hν.le
      linarith
    exact Real.log_nonpos hpos.le hle1

end GaugeDecomposition

/-! ### Intended-Domain Peptide Vocabulary Witness -/

section PeptideWitness

/-- Outgoing reference rates at a masked position on `Option (Fin 20)`, where `none` represents the
mask token $\mathsf{m}$ (zero self-jump rate) and `some a` represents the $20$ canonical amino
acids with uniform rate $1 / 10$ (total outgoing intensity $\nu = 2$). -/
noncomputable def peptideTokenRates : Option (Fin 20) → ℝ
  | none => 0
  | some _ => 1 / 10

/-- Non-constant edge control on `Option (Fin 20)` boosting amino acid `0` relative to the
remaining $19$ amino acids and assigning a nonzero value at the zero-rate mask coordinate. -/
def peptideTokenControl : Option (Fin 20) → ℝ
  | none => 3
  | some a => if a = 0 then 1 else 0

/-- Non-uniform target amino-acid distribution on `Option (Fin 20)` supported on the $20$ canonical
amino acids (`none` assigned probability $0$, `some 0` assigned $1 / 4$, and each of the other $19$
amino acids assigned $3 / 76$). -/
noncomputable def peptideTargetDist : Option (Fin 20) → ℝ
  | none => 0
  | some a => if a = 0 then 1 / 4 else 3 / 76

/-- Nonnegativity of `peptideTokenRates` across `Option (Fin 20)`. -/
theorem peptideTokenRates_nonneg (y : Option (Fin 20)) : 0 ≤ peptideTokenRates y := by
  cases y <;> norm_num [peptideTokenRates]

/-- Total outgoing reference rate $\nu = 2 > 0$ of `peptideTokenRates`. -/
theorem totalRefRate_peptideTokenRates : totalRefRate peptideTokenRates = 2 := by
  rw [totalRefRate_def, Fintype.sum_option]
  simp only [peptideTokenRates, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  norm_num

/-- Nonnegativity of `peptideTargetDist` across `Option (Fin 20)`. -/
theorem peptideTargetDist_nonneg (y : Option (Fin 20)) : 0 ≤ peptideTargetDist y := by
  cases y with
  | none => norm_num [peptideTargetDist]
  | some a =>
    simp only [peptideTargetDist]
    split_ifs <;> norm_num

/-- Total mass $\sum_y q(y) = 1$ of `peptideTargetDist`. -/
theorem sum_peptideTargetDist : ∑ y, peptideTargetDist y = 1 := by
  rw [Fintype.sum_option]
  simp only [peptideTargetDist, zero_add]
  rw [Finset.sum_ite, Finset.filter_eq', Finset.filter_ne']
  simp only [Finset.mem_univ, ↓reduceIte, Finset.sum_const,
    Finset.card_erase_of_mem, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

/-- Exact support matching between `peptideTokenRates` and `peptideTargetDist` (both vanish
precisely at the mask coordinate `none`). -/
theorem peptideTokenRates_eq_zero_iff_peptideTargetDist (y : Option (Fin 20)) :
    peptideTokenRates y = 0 ↔ peptideTargetDist y = 0 := by
  cases y with
  | none => simp [peptideTokenRates, peptideTargetDist]
  | some a =>
    simp only [peptideTokenRates, peptideTargetDist]
    split_ifs <;> norm_num

/-- Simultaneous non-degenerate instantiation of the reverse and forward gauge decomposition
identities on the $21$-state masked peptide vocabulary `Option (Fin 20)`, confirming strict
positivity of both the conditional divergence and the rate-inflation excess. -/
theorem peptideTokenWitness_reverse_and_forward :
    0 < totalRefRate peptideTokenRates ∧
      0 < discreteKL (refDist peptideTokenRates)
        (controlledDist peptideTokenRates peptideTokenControl) ∧
      0 < gaugeExcess (rateInflation peptideTokenRates peptideTokenControl) ∧
      perStateReverseAction peptideTokenRates peptideTokenControl =
        totalRefRate peptideTokenRates *
            discreteKL (refDist peptideTokenRates)
              (controlledDist peptideTokenRates peptideTokenControl) +
          totalRefRate peptideTokenRates *
            gaugeExcess (rateInflation peptideTokenRates peptideTokenControl) ∧
      (∀ c : ℝ,
        perStateForwardAction peptideTokenRates
            (fun y ↦ Real.log (peptideTargetDist y / refDist peptideTokenRates y) + c) =
          totalRefRate peptideTokenRates *
            (1 + Real.exp c *
              (discreteKL peptideTargetDist (refDist peptideTokenRates) + c - 1))) := by
  have hν_eq : totalRefRate peptideTokenRates = 2 := totalRefRate_peptideTokenRates
  have hν : 0 < totalRefRate peptideTokenRates := by linarith
  have hR0 : ∀ y, 0 ≤ peptideTokenRates y := peptideTokenRates_nonneg
  have hZ_eq : controlledPartition peptideTokenRates peptideTokenControl =
      (Real.exp 1 + 19) / 10 := by
    rw [controlledPartition_def, Fintype.sum_option]
    simp only [peptideTokenRates, peptideTokenControl, zero_mul, zero_add]
    have hfun : (fun a : Fin 20 ↦ (1 / 10 : ℝ) * Real.exp (if a = 0 then 1 else 0)) =
        fun a : Fin 20 ↦ if a = 0 then (1 / 10 : ℝ) * Real.exp 1 else 1 / 10 := by
      ext a
      split_ifs <;> simp
    rw [hfun, Finset.sum_ite, Finset.filter_eq', Finset.filter_ne']
    simp only [Finset.mem_univ, ↓reduceIte, Finset.sum_const,
      Finset.card_erase_of_mem, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
    ring
  have hζ_gt_one : 1 < rateInflation peptideTokenRates peptideTokenControl := by
    rw [rateInflation_def, hZ_eq, hν_eq]
    have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    linarith
  have hg_pos : 0 < gaugeExcess (rateInflation peptideTokenRates peptideTokenControl) := by
    have hζ_pos : 0 < rateInflation peptideTokenRates peptideTokenControl :=
      zero_lt_one.trans hζ_gt_one
    exact (gaugeExcess_nonneg hζ_pos).lt_of_ne'
      (mt (gaugeExcess_eq_zero_iff hζ_pos).mp hζ_gt_one.ne')
  have hkl_pos : 0 < discreteKL (refDist peptideTokenRates)
      (controlledDist peptideTokenRates peptideTokenControl) := by
    have hnonneg : 0 ≤ discreteKL (refDist peptideTokenRates)
        (controlledDist peptideTokenRates peptideTokenControl) :=
      discreteKL_nonneg_of_zero_imp (refDist_nonneg hR0 hν) (sum_refDist hν)
        (controlledDist_nonneg hR0 hν peptideTokenControl)
        (sum_controlledDist hR0 hν peptideTokenControl) fun y hy ↦
          (refDist_eq_zero_iff hν y).mpr
            ((controlledDist_eq_zero_iff hR0 hν peptideTokenControl y).mp hy)
    refine hnonneg.lt_of_ne' fun hzero ↦ ?_
    have heq := (discreteKL_eq_zero_iff_of_zero_imp (refDist_nonneg hR0 hν) (sum_refDist hν)
      (controlledDist_nonneg hR0 hν peptideTokenControl)
      (sum_controlledDist hR0 hν peptideTokenControl) fun y hy ↦
        (refDist_eq_zero_iff hν y).mpr
          ((controlledDist_eq_zero_iff hR0 hν peptideTokenControl y).mp hy)).mp hzero
    have hval := congr_fun heq (some 0)
    rw [refDist_apply, controlledDist_apply, hν_eq, hZ_eq] at hval
    simp only [peptideTokenRates, peptideTokenControl, ↓reduceIte] at hval
    have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    have hden_ne : (Real.exp 1 + 19) / 10 ≠ 0 := by positivity
    rw [div_eq_div_iff (by norm_num) hden_ne] at hval
    linarith
  refine ⟨hν, hkl_pos, hg_pos, perStateReverseAction_eq_add_gaugeExcess hR0 hν peptideTokenControl,
    fun c ↦ perStateForwardAction_log_div_add_const_of_support hR0 hν peptideTargetDist_nonneg
      sum_peptideTargetDist peptideTokenRates_eq_zero_iff_peptideTargetDist c⟩

end PeptideWitness

end Papers.arxiv_2610_31361
