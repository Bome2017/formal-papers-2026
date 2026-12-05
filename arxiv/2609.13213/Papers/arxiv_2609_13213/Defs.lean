module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomás Caraballo, Macarena Gómez-Mármol,
   Ignacio Roldán, "A Stochastic Model of Intracellular Calcium Concentrations",
   arXiv:2609.13213 (v1), https://arxiv.org/abs/2609.13213. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import PaperLib.Probability.StochasticDifferentialEquation.MonotoneCoercive
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Definitions for the Stochastic Intracellular Calcium Concentration (ICC) Models

This file defines the canonical mathematical objects for Tomás Caraballo, Macarena Gómez-Mármol,
and Ignacio Roldán, *"A Stochastic Model of Intracellular Calcium Concentrations"*
(`arXiv:2609.13213v1`):

1. **Young's inequality (`\eqref{ine}`)**: parameterized two-sided product bounds (`young_mul_le`,
   `neg_young_le_mul`, `two_sided_young_mul`).
2. **Hill feedback and sigmoidal activation (`Section 1`)**: $\phi_f(z) = \mu z /
   (z + z_0)$ and $\phi_r(x) = \lambda / (1 + \exp(-\rho(x - x_{\mathrm{on}})))$, bounds,
   derivatives, global Lipschitz constants, and clamped domain retractions onto $\mathcal{R} =
   \mathbb{R}^2 \times [0, \infty)$ and $\mathcal{R} \times \mathcal{R}$.
3. **Single-cell 3D deterministic & stochastic ICC models (`\eqref{ICC}`, `\eqref{SICC}`,
   `\eqref{lineal}`)**: parameter bundle `ICCParams`, cubic fold points $\pm x_f$, critical
   manifold $S = S_l \cup \Gamma^- \cup S_m \cup \Gamma^+ \cup S_r$, equilibria, global asymptotic
   stability, and strong $L^2$ Itô SDE solutions (`IsStochasticSolutionOn`, `IsStochasticSolution`).
4. **Coupled two-cell 6D deterministic & stochastic ICC models (`\eqref{6d}`, `\eqref{S6d}`,
   `\eqref{lineal6d}`)**: parameter bundle `CoupledICCParams`, 4-Wiener general coupled solutions
   (`\eqref{S6d}`), and 2-Wiener shared-noise coupled solutions (`\eqref{lineal6d}`).
-/

namespace Papers.arxiv_2609_13213

open MeasureTheory ProbabilityTheory Filter Set Matrix Topology
open scoped NNReal ENNReal InnerProductSpace

@[expose] public section

noncomputable section

/-! ### 1. Parameterized Two-Sided Young Inequality (`\eqref{ine}`) -/

/-- Upper Young's inequality (`\eqref{ine}`, `main.tex:174`):
for all $u, v \in \mathbb{R}$ and $\delta > 0$,
$u v \le \frac{1}{2\delta} u^2 + \frac{\delta}{2} v^2$. -/
theorem young_mul_le (u v : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    u * v ≤ (1 / (2 * δ)) * u ^ 2 + (δ / 2) * v ^ 2 := by
  have hsq : 0 ≤ (u / Real.sqrt δ - v * Real.sqrt δ) ^ 2 := sq_nonneg _
  have hδ_ne : δ ≠ 0 := ne_of_gt hδ
  have hsq_eq : (u / Real.sqrt δ - v * Real.sqrt δ) ^ 2 =
      u ^ 2 / δ - 2 * (u * v) + δ * v ^ 2 := by
    rw [sub_sq, div_pow, mul_pow, Real.sq_sqrt (le_of_lt hδ)]
    field_simp [hδ_ne]
  linarith [show (1 / (2 * δ)) * u ^ 2 + (δ / 2) * v ^ 2 - u * v =
      (1 / 2) * (u ^ 2 / δ - 2 * (u * v) + δ * v ^ 2) by field_simp [hδ_ne]; ring]

/-- Lower Young's inequality (`\eqref{ine}`, `main.tex:174`):
for all $u, v \in \mathbb{R}$ and $\delta > 0$,
$-\frac{1}{2\delta} u^2 - \frac{\delta}{2} v^2 \le u v$. -/
theorem neg_young_le_mul (u v : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    -((1 / (2 * δ)) * u ^ 2 + (δ / 2) * v ^ 2) ≤ u * v := by
  have h := young_mul_le (-u) v hδ
  linarith [show (-u) ^ 2 = u ^ 2 by ring, show (-u) * v = -(u * v) by ring]

/-- Combined two-sided Young's inequality (`\eqref{ine}`, `main.tex:174`):
$-\frac{1}{2\delta} u^2 - \frac{\delta}{2} v^2 \le u v \le
\frac{1}{2\delta} u^2 + \frac{\delta}{2} v^2$
for all $u, v \in \mathbb{R}$ and $\delta > 0$. -/
theorem two_sided_young_mul (u v : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    -((1 / (2 * δ)) * u ^ 2 + (δ / 2) * v ^ 2) ≤ u * v ∧
      u * v ≤ (1 / (2 * δ)) * u ^ 2 + (δ / 2) * v ^ 2 :=
  ⟨neg_young_le_mul u v hδ, young_mul_le u v hδ⟩

/-! ### 2. Hill Feedback and Sigmoidal Activation Functions (`Section 2`) -/

/-- Hill calcium feedback function $\phi_f(z) = \frac{\mu z}{z + z_0}$ (`main.tex:67`). -/
def hillFeedback (μ z₀ z : ℝ) : ℝ :=
  μ * z / (z + z₀)

/-- Definitional unfolding of `hillFeedback`. -/
lemma hillFeedback_def (μ z₀ : ℝ) :
    hillFeedback μ z₀ = fun z ↦ μ * z / (z + z₀) := rfl

/-- Pointwise evaluation of `hillFeedback`. -/
@[simp]
lemma hillFeedback_apply (μ z₀ z : ℝ) :
    hillFeedback μ z₀ z = μ * z / (z + z₀) := rfl

/-- `hillFeedback` vanishes at $z = 0$. -/
lemma hillFeedback_zero (μ z₀ : ℝ) : hillFeedback μ z₀ 0 = 0 := by
  simp [hillFeedback_apply]

/-- Nonnegativity $\phi_f(z) \ge 0$ for $z \ge 0$ when $\mu, z_0 > 0$. -/
lemma hillFeedback_nonneg {μ z₀ z : ℝ} (hμ : 0 < μ) (hz₀ : 0 < z₀) (hz : 0 ≤ z) :
    0 ≤ hillFeedback μ z₀ z := by
  rw [hillFeedback_apply]
  exact div_nonneg (mul_nonneg (le_of_lt hμ) hz) (by linarith)

/-- Strict positivity $\phi_f(z) > 0$ for $z > 0$ when $\mu, z_0 > 0$. -/
lemma hillFeedback_pos {μ z₀ z : ℝ} (hμ : 0 < μ) (hz₀ : 0 < z₀) (hz : 0 < z) :
    0 < hillFeedback μ z₀ z := by
  rw [hillFeedback_apply]
  exact div_pos (mul_pos hμ hz) (by linarith)

/-- Saturation bound $\phi_f(z) \le \mu$ for $z \ge 0$ when $\mu, z_0 > 0$. -/
lemma hillFeedback_le {μ z₀ z : ℝ} (hμ : 0 < μ) (hz₀ : 0 < z₀) (hz : 0 ≤ z) :
    hillFeedback μ z₀ z ≤ μ := by
  rw [hillFeedback_apply, div_le_iff₀ (by linarith)]
  nlinarith

/-- Derivative of $\phi_f$ on $[0, \infty)$: $\phi_f'(z) = \mu z_0 / (z + z_0)^2$. -/
lemma hasDerivAt_hillFeedback {μ z₀ z : ℝ} (hz₀ : 0 < z₀) (hz : 0 ≤ z) :
    HasDerivAt (hillFeedback μ z₀) (μ * z₀ / (z + z₀) ^ 2) z := by
  have hne : z + z₀ ≠ 0 := by linarith
  have h1 : HasDerivAt (fun w ↦ μ * w) (μ * 1) z := (hasDerivAt_id z).const_mul μ
  have h2 : HasDerivAt (fun w ↦ w + z₀) 1 z := (hasDerivAt_id z).add_const z₀
  convert h1.div h2 hne using 1
  · rfl
  · ring

/-- Strict positivity of $\phi_f'(z)$ on $[0, \infty)$. -/
lemma hillFeedback_deriv_pos {μ z₀ z : ℝ} (hμ : 0 < μ) (hz₀ : 0 < z₀) (hz : 0 ≤ z) :
    0 < μ * z₀ / (z + z₀) ^ 2 :=
  div_pos (mul_pos hμ hz₀) (sq_pos_of_pos (by linarith))

/-- Uniform derivative bound $\phi_f'(z) \le \mu / z_0$ on $[0, \infty)$. -/
lemma hillFeedback_deriv_le {μ z₀ z : ℝ} (hμ : 0 < μ) (hz₀ : 0 < z₀) (hz : 0 ≤ z) :
    μ * z₀ / (z + z₀) ^ 2 ≤ μ / z₀ := by
  rw [div_le_div_iff₀ (sq_pos_of_pos (by linarith)) hz₀]
  have hle : z₀ * z₀ ≤ (z + z₀) ^ 2 := by nlinarith [sq_nonneg z]
  simpa [mul_assoc] using mul_le_mul_of_nonneg_left hle (le_of_lt hμ)

/-- Global Lipschitz bound for $\phi_f$ on $[0, \infty)$ (`main.tex:304, 458`):
$|\phi_f(z_1) - \phi_f(z_2)| \le \frac{\mu}{z_0} |z_1 - z_2|$ for $z_1, z_2 \ge 0$. -/
theorem abs_hillFeedback_sub_le {μ z₀ z₁ z₂ : ℝ} (hμ : 0 < μ) (hz₀ : 0 < z₀)
    (hz₁ : 0 ≤ z₁) (hz₂ : 0 ≤ z₂) :
    |hillFeedback μ z₀ z₁ - hillFeedback μ z₀ z₂| ≤ (μ / z₀) * |z₁ - z₂| := by
  have hpos₁ : 0 < z₁ + z₀ := by linarith
  have hpos₂ : 0 < z₂ + z₀ := by linarith
  have hdiff : hillFeedback μ z₀ z₁ - hillFeedback μ z₀ z₂ =
      (μ * z₀ / ((z₁ + z₀) * (z₂ + z₀))) * (z₁ - z₂) := by
    simp only [hillFeedback_apply]
    field_simp [ne_of_gt hpos₁, ne_of_gt hpos₂]
    ring
  rw [hdiff, abs_mul, abs_of_pos (div_pos (mul_pos hμ hz₀) (mul_pos hpos₁ hpos₂))]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rw [div_le_div_iff₀ (mul_pos hpos₁ hpos₂) hz₀]
  have hle : z₀ * z₀ ≤ (z₁ + z₀) * (z₂ + z₀) := by nlinarith
  simpa [mul_assoc] using mul_le_mul_of_nonneg_left hle (le_of_lt hμ)

/-- Sigmoidal activation $\phi_r(x) = \frac{\lambda}{1 + \exp(-\rho(x - x_{\mathrm{on}}))}$
(`main.tex:67`). -/
def sigmoidActivation (lam ρ xon x : ℝ) : ℝ :=
  lam / (1 + Real.exp (-ρ * (x - xon)))

/-- Definitional unfolding of `sigmoidActivation`. -/
lemma sigmoidActivation_def (lam ρ xon : ℝ) :
    sigmoidActivation lam ρ xon = fun x ↦ lam / (1 + Real.exp (-ρ * (x - xon))) := rfl

/-- Pointwise evaluation of `sigmoidActivation`. -/
@[simp]
lemma sigmoidActivation_apply (lam ρ xon x : ℝ) :
    sigmoidActivation lam ρ xon x = lam / (1 + Real.exp (-ρ * (x - xon))) := rfl

/-- Continuity of `sigmoidActivation`. -/
lemma continuous_sigmoidActivation (lam ρ xon : ℝ) :
    Continuous (sigmoidActivation lam ρ xon) := by
  rw [sigmoidActivation_def]
  exact continuous_const.div
    (continuous_const.add (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const))))
    fun x ↦ by linarith [Real.exp_pos (-ρ * (x - xon))]

/-- Strict positivity $\phi_r(x) > 0$ for all $x \in \mathbb{R}$ when $\lambda > 0$. -/
lemma sigmoidActivation_pos {lam ρ xon : ℝ} (hlam : 0 < lam) (x : ℝ) :
    0 < sigmoidActivation lam ρ xon x := by
  rw [sigmoidActivation_apply]
  exact div_pos hlam (by linarith [Real.exp_pos (-ρ * (x - xon))])

/-- Strict upper bound $\phi_r(x) < \lambda$ for all $x \in \mathbb{R}$ when $\lambda > 0$. -/
lemma sigmoidActivation_lt {lam ρ xon : ℝ} (hlam : 0 < lam) (x : ℝ) :
    sigmoidActivation lam ρ xon x < lam := by
  rw [sigmoidActivation_apply, div_lt_iff₀ (by linarith [Real.exp_pos (-ρ * (x - xon))])]
  nlinarith [Real.exp_pos (-ρ * (x - xon))]

/-- Upper bound $\phi_r(x) \le \lambda$ for all $x \in \mathbb{R}$ when $\lambda > 0$. -/
lemma sigmoidActivation_le {lam ρ xon : ℝ} (hlam : 0 < lam) (x : ℝ) :
    sigmoidActivation lam ρ xon x ≤ lam :=
  le_of_lt (sigmoidActivation_lt hlam x)

/-- Derivative of $\phi_r$:
$\phi_r'(x) =
\lambda \rho \exp(-\rho(x - x_{\mathrm{on}})) / (1 + \exp(-\rho(x - x_{\mathrm{on}})))^2$. -/
lemma hasDerivAt_sigmoidActivation (lam ρ xon x : ℝ) :
    HasDerivAt (sigmoidActivation lam ρ xon)
      (lam * ρ * Real.exp (-ρ * (x - xon)) / (1 + Real.exp (-ρ * (x - xon))) ^ 2) x := by
  have hne : 1 + Real.exp (-ρ * (x - xon)) ≠ 0 := by
    linarith [Real.exp_pos (-ρ * (x - xon))]
  have hlin : HasDerivAt (fun w ↦ -ρ * (w - xon)) (-ρ * 1) x :=
    ((hasDerivAt_id x).sub_const xon).const_mul (-ρ)
  have hexp : HasDerivAt (fun w ↦ 1 + Real.exp (-ρ * (w - xon)))
      (Real.exp (-ρ * (x - xon)) * (-ρ * 1)) x :=
    (Real.hasDerivAt_exp _).comp x hlin |>.const_add 1
  convert (hasDerivAt_const x lam).div hexp hne using 1
  · rfl
  · ring

/-- Strict positivity of $\phi_r'(x)$ when $\lambda, \rho > 0$. -/
lemma sigmoidActivation_deriv_pos {lam ρ xon : ℝ} (hlam : 0 < lam) (hρ : 0 < ρ) (x : ℝ) :
    0 < lam * ρ * Real.exp (-ρ * (x - xon)) / (1 + Real.exp (-ρ * (x - xon))) ^ 2 := by
  have hexp := Real.exp_pos (-ρ * (x - xon))
  exact div_pos (mul_pos (mul_pos hlam hρ) hexp) (sq_pos_of_pos (by linarith))

/-- Uniform derivative bound $\phi_r'(x) \le \lambda \rho / 4$. -/
lemma sigmoidActivation_deriv_le {lam ρ xon : ℝ} (hlam : 0 < lam) (hρ : 0 < ρ) (x : ℝ) :
    lam * ρ * Real.exp (-ρ * (x - xon)) / (1 + Real.exp (-ρ * (x - xon))) ^ 2 ≤
      lam * ρ / 4 := by
  set e := Real.exp (-ρ * (x - xon))
  have he : 0 < e := Real.exp_pos _
  rw [div_le_div_iff₀ (sq_pos_of_pos (by linarith)) (by norm_num)]
  nlinarith [sq_nonneg (1 - e), mul_pos hlam hρ]

/-- Global Lipschitz bound for $\phi_r$ on $\mathbb{R}$ (`main.tex:304, 464`):
$|\phi_r(x_1) - \phi_r(x_2)| \le \frac{\lambda \rho}{4} |x_1 - x_2|$ for all
$x_1, x_2 \in \mathbb{R}$. -/
theorem abs_sigmoidActivation_sub_le {lam ρ xon : ℝ} (hlam : 0 < lam) (hρ : 0 < ρ)
    (x₁ x₂ : ℝ) :
    |sigmoidActivation lam ρ xon x₁ - sigmoidActivation lam ρ xon x₂| ≤
      (lam * ρ / 4) * |x₁ - x₂| := by
  have hdiff : ∀ a b : ℝ, a ≤ b →
      |sigmoidActivation lam ρ xon b - sigmoidActivation lam ρ xon a| ≤
        (lam * ρ / 4) * |b - a| := by
    intro a b hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have hcont : ContinuousOn (sigmoidActivation lam ρ xon) (Set.Icc a b) :=
        fun w _ ↦ (hasDerivAt_sigmoidActivation lam ρ xon w).continuousAt.continuousWithinAt
      have hderiv : ∀ w ∈ Set.Ioo a b,
          HasDerivAt (sigmoidActivation lam ρ xon)
            (lam * ρ * Real.exp (-ρ * (w - xon)) / (1 + Real.exp (-ρ * (w - xon))) ^ 2) w :=
        fun w _ ↦ hasDerivAt_sigmoidActivation lam ρ xon w
      obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope
        (sigmoidActivation lam ρ xon) _ hlt hcont hderiv
      have hpos := sigmoidActivation_deriv_pos (xon := xon) hlam hρ c
      have hle := sigmoidActivation_deriv_le (xon := xon) hlam hρ c
      have hne : b - a ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlt)
      have hslope : sigmoidActivation lam ρ xon b - sigmoidActivation lam ρ xon a =
          (lam * ρ * Real.exp (-ρ * (c - xon)) /
            (1 + Real.exp (-ρ * (c - xon))) ^ 2) * (b - a) := by
        rw [hc]; field_simp [hne]
      rw [hslope, abs_mul, abs_of_pos hpos]
      exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)
  rcases le_total x₁ x₂ with h12 | h21
  · rw [abs_sub_comm, abs_sub_comm x₁ x₂]
    exact hdiff x₁ x₂ h12
  · exact hdiff x₂ x₁ h21

/-! ### 3. Single-Cell 3D ICC Model (`\eqref{ICC}`, `\eqref{SICC}`, `\eqref{lineal}`) -/

/-- Parameter bundle for the 3D single-cell Intracellular Calcium Concentration (ICC) model
(`\eqref{ICC}`, `main.tex:55-82`). -/
structure ICCParams where
  /-- Global time-scaling factor $\tau > 0$. -/
  τ : ℝ
  /-- Recovery-to-membrane coupling coefficient $b_0 < 0$. -/
  b₀ : ℝ
  /-- Linear membrane excitability parameter $b_1 > 0$. -/
  b₁ : ℝ
  /-- Half-saturation calcium concentration $z_0 > 0$ in $\phi_f(z)$. -/
  z₀ : ℝ
  /-- Slow-fast time-scale separation parameter $\varepsilon > 0$. -/
  ε : ℝ
  /-- Recovery-variable kinetic rate factor $k > 0$. -/
  k : ℝ
  /-- Membrane-to-recovery coupling coefficient $a_0 > 0$. -/
  a₀ : ℝ
  /-- Recovery linear damping coefficient $a_1 < 0$. -/
  a₁ : ℝ
  /-- Constant recovery drive $a_2 > 0$. -/
  a₂ : ℝ
  /-- Maximal sigmoidal calcium influx rate $\lambda > 0$. -/
  lam : ℝ
  /-- Sigmoidal activation steepness $\rho > 0$. -/
  ρ : ℝ
  /-- Sigmoidal activation half-potential threshold $x_{\mathrm{on}} \in \mathbb{R}$. -/
  xon : ℝ
  /-- Basal intracellular calcium concentration $z_b > 0$. -/
  zb : ℝ
  /-- Intracellular calcium clearance time constant $\tau_z > 0$. -/
  τz : ℝ
  /-- Maximal calcium-activated feedback strength $\mu > 0$. -/
  μ : ℝ
  hτ : 0 < τ
  hb₀ : b₀ < 0
  hb₁ : 0 < b₁
  hz₀ : 0 < z₀
  hε : 0 < ε
  hk : 0 < k
  ha₀ : 0 < a₀
  ha₁ : a₁ < 0
  ha₂ : 0 < a₂
  hlam : 0 < lam
  hρ : 0 < ρ
  hzb : 0 < zb
  hτz : 0 < τz
  hμ : 0 < μ

/-- Concrete numerical parameter regime from Section 1 (`\label{sec2}`, `main.tex:78-82`) with
feedback strength $\mu > 0$ (e.g. $\mu \in \{2.21, 2.4, 2.5\}$). -/
def benchmarkICCParams (μ : ℝ) (hμ : 0 < μ) : ICCParams where
  τ := 37
  b₀ := -1
  b₁ := 4
  z₀ := 5
  ε := 0.06
  k := 1
  a₀ := 1
  a₁ := -0.1
  a₂ := 0.8
  lam := 1.75
  ρ := 4.5
  xon := -0.45
  zb := 1
  τz := 2
  μ := μ
  hτ := by norm_num
  hb₀ := by norm_num
  hb₁ := by norm_num
  hz₀ := by norm_num
  hε := by norm_num
  hk := by norm_num
  ha₀ := by norm_num
  ha₁ := by norm_num
  ha₂ := by norm_num
  hlam := by norm_num
  hρ := by norm_num
  hzb := by norm_num
  hτz := by norm_num
  hμ := hμ

/-- Fold coordinate $x_f = \sqrt{b_1 / 3} > 0$ where the cubic $b_1 x - x^3$ attains its local
extrema (`main.tex:73`). -/
def ICCParams.xf (p : ICCParams) : ℝ :=
  Real.sqrt (p.b₁ / 3)

lemma ICCParams.xf_pos (p : ICCParams) : 0 < p.xf :=
  Real.sqrt_pos.mpr (div_pos p.hb₁ (by norm_num))

lemma ICCParams.xf_sq (p : ICCParams) : p.xf ^ 2 = p.b₁ / 3 :=
  Real.sq_sqrt (le_of_lt (div_pos p.hb₁ (by norm_num)))

/-- Derivative of the fast cubic $x \mapsto b_1 x - x^3$ equals $b_1 - 3 x^2$. -/
lemma hasDerivAt_cubicFast (b₁ x : ℝ) :
    HasDerivAt (fun u : ℝ ↦ b₁ * u - u ^ 3) (b₁ - 3 * x ^ 2) x := by
  have h1 : HasDerivAt (fun u : ℝ ↦ b₁ * u) (b₁ * 1) x := (hasDerivAt_id x).const_mul b₁
  have h2 : HasDerivAt (fun u : ℝ ↦ u ^ 3) (3 * x ^ 2) x := by
    simpa using (hasDerivAt_pow 3 x)
  convert h1.sub h2 using 1
  ring

/-- The fast cubic $x \mapsto b_1 x - x^3$ has stationary points precisely at $\pm x_f$
(`main.tex:73`). -/
theorem ICCParams.cubicFast_deriv_eq_zero_iff (p : ICCParams) (x : ℝ) :
    p.b₁ - 3 * x ^ 2 = 0 ↔ x = -p.xf ∨ x = p.xf := by
  have hsq : p.b₁ = 3 * p.xf ^ 2 := by linarith [p.xf_sq]
  rw [hsq, show 3 * p.xf ^ 2 - 3 * x ^ 2 = -3 * (x + p.xf) * (x - p.xf) by ring]
  constructor
  · intro h
    have hmul : (x + p.xf) * (x - p.xf) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h1 | h2
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · rintro (rfl | rfl) <;> ring

/-- Local maximum of $b_1 x - x^3$ at $+x_f$: $b_1 x - x^3 \le b_1 x_f - x_f^3$ for all
$x \ge -2 x_f$ (`main.tex:73`). -/
theorem ICCParams.cubicFast_le_at_xf (p : ICCParams) {x : ℝ} (hx : -2 * p.xf ≤ x) :
    p.b₁ * x - x ^ 3 ≤ p.b₁ * p.xf - p.xf ^ 3 := by
  have hsq : p.b₁ = 3 * p.xf ^ 2 := by linarith [p.xf_sq]
  have hdiff : (p.b₁ * p.xf - p.xf ^ 3) - (p.b₁ * x - x ^ 3) =
      (x - p.xf) ^ 2 * (x + 2 * p.xf) := by rw [hsq]; ring
  nlinarith [sq_nonneg (x - p.xf)]

/-- Local minimum of $b_1 x - x^3$ at $-x_f$: $b_1(-x_f) - (-x_f)^3 \le b_1 x - x^3$ for all
$x \le 2 x_f$ (`main.tex:73`). -/
theorem ICCParams.cubicFast_ge_at_neg_xf (p : ICCParams) {x : ℝ} (hx : x ≤ 2 * p.xf) :
    p.b₁ * (-p.xf) - (-p.xf) ^ 3 ≤ p.b₁ * x - x ^ 3 := by
  have hsq : p.b₁ = 3 * p.xf ^ 2 := by linarith [p.xf_sq]
  have hdiff : (p.b₁ * x - x ^ 3) - (p.b₁ * (-p.xf) - (-p.xf) ^ 3) =
      (x + p.xf) ^ 2 * (2 * p.xf - x) := by rw [hsq]; ring
  nlinarith [sq_nonneg (x + p.xf)]

/-- Critical manifold $S = \{(x, y, z) \mid -b_0 y = b_1 x - x^3 - \phi_f(z)\}$ (`main.tex:86`). -/
def ICCParams.criticalManifold (p : ICCParams) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {ξ | -p.b₀ * ξ.ofLp 1 = p.b₁ * ξ.ofLp 0 - (ξ.ofLp 0) ^ 3 -
    hillFeedback p.μ p.z₀ (ξ.ofLp 2)}

/-- Left fold curve $\Gamma^-$ (`main.tex:90`). -/
def ICCParams.foldCurveLeft (p : ICCParams) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {ξ ∈ p.criticalManifold | ξ.ofLp 0 = -p.xf}

/-- Right fold curve $\Gamma^+$ (`main.tex:93`). -/
def ICCParams.foldCurveRight (p : ICCParams) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {ξ ∈ p.criticalManifold | ξ.ofLp 0 = p.xf}

/-- Left sheet $S_l$ of the critical manifold (`main.tex:98`). -/
def ICCParams.sheetLeft (p : ICCParams) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {ξ ∈ p.criticalManifold | ξ.ofLp 0 < -p.xf}

/-- Right sheet $S_r$ of the critical manifold (`main.tex:101`). -/
def ICCParams.sheetRight (p : ICCParams) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {ξ ∈ p.criticalManifold | p.xf < ξ.ofLp 0}

/-- Middle sheet $S_m$ of the critical manifold (`main.tex:104`). -/
def ICCParams.sheetMiddle (p : ICCParams) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {ξ ∈ p.criticalManifold | ξ.ofLp 0 ∈ Set.Ioo (-p.xf) p.xf}

/-- Decomposition of the critical manifold $S = S_l \cup \Gamma^- \cup S_m \cup \Gamma^+ \cup S_r$
(`main.tex:86-105`). -/
theorem ICCParams.criticalManifold_eq_union (p : ICCParams) :
    p.criticalManifold =
      p.sheetLeft ∪ p.foldCurveLeft ∪ p.sheetMiddle ∪ p.foldCurveRight ∪ p.sheetRight := by
  ext ξ
  simp only [Set.mem_union, sheetLeft, foldCurveLeft, sheetMiddle, foldCurveRight, sheetRight,
    Set.mem_ofPred_eq, Set.mem_Ioo]
  constructor
  · intro hS
    rcases lt_trichotomy (ξ.ofLp 0) (-p.xf) with hlt | heq | hgt
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hS, hlt⟩)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hS, heq⟩)))
    · rcases lt_trichotomy (ξ.ofLp 0) p.xf with hlt2 | heq2 | hgt2
      · exact Or.inl (Or.inl (Or.inr ⟨hS, hgt, hlt2⟩))
      · exact Or.inl (Or.inr ⟨hS, heq2⟩)
      · exact Or.inr ⟨hS, hgt2⟩
  · rintro ((((h | h) | h) | h) | h) <;> exact h.1

/-- Nonnegative-calcium phase domain $\overline{\mathcal{R}} = \mathbb{R}^2 \times [0, \infty)$
(closure of the strict domain $\mathcal{R} = \mathbb{R}^2 \times (0, \infty)$ `iccStrictDomain`,
`main.tex:289, 304`). -/
def iccDomain : Set (EuclideanSpace ℝ (Fin 3)) :=
  {ξ | 0 ≤ ξ.ofLp 2}

lemma iccDomain_def : iccDomain = {ξ | 0 ≤ ξ.ofLp 2} := rfl

@[simp]
lemma mem_iccDomain_iff {ξ : EuclideanSpace ℝ (Fin 3)} :
    ξ ∈ iccDomain ↔ 0 ≤ ξ.ofLp 2 := Iff.rfl

/-- Strict positive-calcium domain $\mathbb{R}^2 \times (0, \infty)$. -/
def iccStrictDomain : Set (EuclideanSpace ℝ (Fin 3)) :=
  {ξ | 0 < ξ.ofLp 2}

@[simp]
lemma mem_iccStrictDomain_iff {ξ : EuclideanSpace ℝ (Fin 3)} :
    ξ ∈ iccStrictDomain ↔ 0 < ξ.ofLp 2 := Iff.rfl

/-- Orthogonal retraction $\pi_{\mathcal{R}}(x, y, z) = (x, y, \max(z, 0))$ from $\mathbb{R}^3$
onto $\mathcal{R} = \mathbb{R}^2 \times [0, \infty)$. -/
def iccDomainProj (ξ : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![ξ.ofLp 0, ξ.ofLp 1, max (ξ.ofLp 2) 0]

lemma iccDomainProj_def (ξ : EuclideanSpace ℝ (Fin 3)) :
    iccDomainProj ξ = WithLp.toLp 2 ![ξ.ofLp 0, ξ.ofLp 1, max (ξ.ofLp 2) 0] := rfl

@[simp]
lemma iccDomainProj_apply_zero (ξ : EuclideanSpace ℝ (Fin 3)) :
    (iccDomainProj ξ).ofLp 0 = ξ.ofLp 0 := rfl

@[simp]
lemma iccDomainProj_apply_one (ξ : EuclideanSpace ℝ (Fin 3)) :
    (iccDomainProj ξ).ofLp 1 = ξ.ofLp 1 := rfl

@[simp]
lemma iccDomainProj_apply_two (ξ : EuclideanSpace ℝ (Fin 3)) :
    (iccDomainProj ξ).ofLp 2 = max (ξ.ofLp 2) 0 := rfl

/-- `iccDomainProj` maps every vector into $\mathcal{R}$. -/
lemma iccDomainProj_mem (ξ : EuclideanSpace ℝ (Fin 3)) : iccDomainProj ξ ∈ iccDomain := by
  simp

@[simp]
lemma iccDomainProj_eq_self {ξ : EuclideanSpace ℝ (Fin 3)} (hξ : ξ ∈ iccDomain) :
    iccDomainProj ξ = ξ := by
  rw [mem_iccDomain_iff] at hξ
  ext i
  fin_cases i <;> simp [max_eq_left hξ]

/-- Drift vector field $f = (f_1, f_2, f_3)^\top$ of the 3D ICC model (`\eqref{ICC}`,
`\eqref{SICC}`, `main.tex:55-63, 239-245`). -/
def ICCParams.drift (p : ICCParams) (ξ : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![
    p.τ * (p.b₀ * ξ.ofLp 1 + p.b₁ * ξ.ofLp 0 - (ξ.ofLp 0) ^ 3 -
      hillFeedback p.μ p.z₀ (ξ.ofLp 2)),
    p.τ * p.ε * p.k * (p.a₀ * ξ.ofLp 0 + p.a₁ * ξ.ofLp 1 + p.a₂),
    p.τ * p.ε * (sigmoidActivation p.lam p.ρ p.xon (ξ.ofLp 0) -
      (ξ.ofLp 2 - p.zb) / p.τz)
  ]

lemma ICCParams.drift_def (p : ICCParams) :
    p.drift = fun ξ ↦ WithLp.toLp 2 ![
      p.τ * (p.b₀ * ξ.ofLp 1 + p.b₁ * ξ.ofLp 0 - (ξ.ofLp 0) ^ 3 -
        hillFeedback p.μ p.z₀ (ξ.ofLp 2)),
      p.τ * p.ε * p.k * (p.a₀ * ξ.ofLp 0 + p.a₁ * ξ.ofLp 1 + p.a₂),
      p.τ * p.ε * (sigmoidActivation p.lam p.ρ p.xon (ξ.ofLp 0) -
        (ξ.ofLp 2 - p.zb) / p.τz)
    ] := rfl

@[simp]
lemma ICCParams.drift_apply_zero (p : ICCParams) (ξ : EuclideanSpace ℝ (Fin 3)) :
    (p.drift ξ).ofLp 0 =
      p.τ * (p.b₀ * ξ.ofLp 1 + p.b₁ * ξ.ofLp 0 - (ξ.ofLp 0) ^ 3 -
        hillFeedback p.μ p.z₀ (ξ.ofLp 2)) := rfl

@[simp]
lemma ICCParams.drift_apply_one (p : ICCParams) (ξ : EuclideanSpace ℝ (Fin 3)) :
    (p.drift ξ).ofLp 1 =
      p.τ * p.ε * p.k * (p.a₀ * ξ.ofLp 0 + p.a₁ * ξ.ofLp 1 + p.a₂) := rfl

@[simp]
lemma ICCParams.drift_apply_two (p : ICCParams) (ξ : EuclideanSpace ℝ (Fin 3)) :
    (p.drift ξ).ofLp 2 =
      p.τ * p.ε * (sigmoidActivation p.lam p.ρ p.xon (ξ.ofLp 0) -
        (ξ.ofLp 2 - p.zb) / p.τz) := rfl

/-- Equilibrium predicate for the deterministic 3D ICC system (`main.tex:75, 423`). -/
def ICCParams.IsEquilibrium (p : ICCParams) (ξStar : EuclideanSpace ℝ (Fin 3)) : Prop :=
  ξStar ∈ iccDomain ∧ p.drift ξStar = 0

lemma ICCParams.isEquilibrium_iff (p : ICCParams) {ξStar : EuclideanSpace ℝ (Fin 3)} :
    p.IsEquilibrium ξStar ↔
      0 ≤ ξStar.ofLp 2 ∧
      p.b₀ * ξStar.ofLp 1 + p.b₁ * ξStar.ofLp 0 - (ξStar.ofLp 0) ^ 3 -
        hillFeedback p.μ p.z₀ (ξStar.ofLp 2) = 0 ∧
      p.a₀ * ξStar.ofLp 0 + p.a₁ * ξStar.ofLp 1 + p.a₂ = 0 ∧
      sigmoidActivation p.lam p.ρ p.xon (ξStar.ofLp 0) -
        (ξStar.ofLp 2 - p.zb) / p.τz = 0 := by
  have hτ : p.τ ≠ 0 := ne_of_gt p.hτ
  have hε : p.ε ≠ 0 := ne_of_gt p.hε
  have hk : p.k ≠ 0 := ne_of_gt p.hk
  constructor
  · rintro ⟨hdom, hdr⟩
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 0) hdr
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 1) hdr
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 2) hdr
    simp only [ICCParams.drift_apply_zero, ICCParams.drift_apply_one, ICCParams.drift_apply_two,
      WithLp.ofLp_zero, Pi.zero_apply, mul_eq_zero, hτ, hε, hk, false_or] at h0 h1 h2
    exact ⟨hdom, h0, h1, h2⟩
  · rintro ⟨hdom, h0, h1, h2⟩
    refine ⟨hdom, ?_⟩
    ext i
    fin_cases i
    · change (p.drift ξStar).ofLp 0 = 0
      rw [ICCParams.drift_apply_zero, h0, mul_zero]
    · change (p.drift ξStar).ofLp 1 = 0
      rw [ICCParams.drift_apply_one, h1, mul_zero]
    · change (p.drift ξStar).ofLp 2 = 0
      rw [ICCParams.drift_apply_two, h2, mul_zero]

/-- Every equilibrium $\xi^* \in \mathcal{R}$ of `\eqref{ICC}` automatically has strictly
positive calcium coordinate $z^* = z_b + \tau_z \phi_r(x^*) > 0$ (`main.tex:428`). -/
lemma ICCParams.IsEquilibrium.z_pos {p : ICCParams} {ξStar : EuclideanSpace ℝ (Fin 3)}
    (h : p.IsEquilibrium ξStar) : 0 < ξStar.ofLp 2 := by
  have h2 := (p.isEquilibrium_iff.mp h).2.2.2
  have hz : ξStar.ofLp 2 =
      p.zb + p.τz * sigmoidActivation p.lam p.ρ p.xon (ξStar.ofLp 0) := by
    have hτz : p.τz ≠ 0 := p.hτz.ne'
    field_simp [hτz] at h2 ⊢
    linarith
  rw [hz]
  exact add_pos p.hzb (mul_pos p.hτz (sigmoidActivation_pos p.hlam _))

lemma ICCParams.isEquilibrium_of_isGloballyAsymptoticallyStableIn
    {p : ICCParams} {ξStar : EuclideanSpace ℝ (Fin 3)}
    (h : ODE.IsGloballyAsymptoticallyStableIn p.drift iccDomain ξStar) :
    p.IsEquilibrium ξStar :=
  ⟨h.mem, h.isLyapunovStable.apply_eq_zero⟩

/-- Any globally asymptotically stable equilibrium of `\eqref{ICC}` in $\mathcal{R}$
(`ODE.IsGloballyAsymptoticallyStableIn p.drift iccDomain ξStar`) is automatically the unique
equilibrium in $\mathcal{R}$. -/
theorem ICCParams.eq_of_isGloballyAsymptoticallyStableIn_of_isEquilibrium
    {p : ICCParams} {ξStar η : EuclideanSpace ℝ (Fin 3)}
    (h : ODE.IsGloballyAsymptoticallyStableIn p.drift iccDomain ξStar)
    (hη : p.IsEquilibrium η) :
    η = ξStar := by
  have hsol : ODE.IsGlobalForwardODESol p.drift Set.univ η (fun _ ↦ η) :=
    ⟨rfl, fun _ _ ↦ Set.mem_univ _, fun t _ ↦ by
      simpa [hη.2] using (hasDerivAt_const t η).hasDerivWithinAt⟩
  exact tendsto_nhds_unique tendsto_const_nhds (h.2.2 (fun _ ↦ η) hsol hη.1)

/-- Channel-0 diffusion vector $(g_1(\xi), 0, 0)^\top$ and channel-1 diffusion vector
$(0, \sqrt{\varepsilon}\, g_2(\xi), 0)^\top$ of the 3D stochastic ICC model (`\eqref{SICC}`,
`main.tex:239-245`). -/
def ICCParams.diffusionVec (p : ICCParams)
    (g₁ g₂ : EuclideanSpace ℝ (Fin 3) → ℝ) (k : Fin 2)
    (ξ : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  Fin.cases
    (WithLp.toLp 2 ![g₁ ξ, 0, 0])
    (fun _ ↦ WithLp.toLp 2 ![0, Real.sqrt p.ε * g₂ ξ, 0])
    k

lemma ICCParams.diffusionVec_def (p : ICCParams)
    (g₁ g₂ : EuclideanSpace ℝ (Fin 3) → ℝ) (k : Fin 2)
    (ξ : EuclideanSpace ℝ (Fin 3)) :
    p.diffusionVec g₁ g₂ k ξ =
      Fin.cases
        (WithLp.toLp 2 ![g₁ ξ, 0, 0])
        (fun _ ↦ WithLp.toLp 2 ![0, Real.sqrt p.ε * g₂ ξ, 0])
        k := rfl

@[simp]
lemma ICCParams.diffusionVec_zero (p : ICCParams)
    (g₁ g₂ : EuclideanSpace ℝ (Fin 3) → ℝ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    p.diffusionVec g₁ g₂ 0 ξ = WithLp.toLp 2 ![g₁ ξ, 0, 0] := rfl

@[simp]
lemma ICCParams.diffusionVec_one (p : ICCParams)
    (g₁ g₂ : EuclideanSpace ℝ (Fin 3) → ℝ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    p.diffusionVec g₁ g₂ 1 ξ = WithLp.toLp 2 ![0, Real.sqrt p.ε * g₂ ξ, 0] := rfl

/-- Strong $L^2$ solution on $[0, T]$ of the 3D stochastic ICC model `\eqref{SICC}`
(`main.tex:239-246, 291-297`) driven by two mutually independent filtered Brownian motions
`hB : IsFilteredIndepPreBrownian ℱ W P`. -/
def ICCParams.IsStochasticSolutionOn (p : ICCParams)
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin 2 → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ W P) (T : ℝ≥0)
    (g₁ g₂ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (ξ₀ : Ω → EuclideanSpace ℝ (Fin 3))
    (ξ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)) : Prop :=
  IsStrongItoSDESolutionOn hB T (fun _ ↦ p.drift) (fun k _ ↦ p.diffusionVec g₁ g₂ k) ξ₀ ξ

@[simp]
lemma ICCParams.isStochasticSolutionOn_iff (p : ICCParams)
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin 2 → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hB : IsFilteredIndepPreBrownian ℱ W P} {T : ℝ≥0}
    {g₁ g₂ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {ξ₀ : Ω → EuclideanSpace ℝ (Fin 3)}
    {ξ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)} :
    p.IsStochasticSolutionOn hB T g₁ g₂ ξ₀ ξ ↔
      IsStrongItoSDESolutionOn hB T (fun _ ↦ p.drift) (fun k _ ↦ p.diffusionVec g₁ g₂ k) ξ₀ ξ :=
  Iff.rfl

/-- Global strong $L^2$ solution on $[0, \infty)$ of the 3D stochastic ICC model `\eqref{SICC}`. -/
def ICCParams.IsStochasticSolution (p : ICCParams)
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin 2 → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ W P)
    (g₁ g₂ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (ξ₀ : Ω → EuclideanSpace ℝ (Fin 3))
    (ξ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)) : Prop :=
  IsStrongItoSDESolution hB (fun _ ↦ p.drift) (fun k _ ↦ p.diffusionVec g₁ g₂ k) ξ₀ ξ

@[simp]
lemma ICCParams.isStochasticSolution_iff (p : ICCParams)
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin 2 → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hB : IsFilteredIndepPreBrownian ℱ W P}
    {g₁ g₂ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {ξ₀ : Ω → EuclideanSpace ℝ (Fin 3)}
    {ξ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)} :
    p.IsStochasticSolution hB g₁ g₂ ξ₀ ξ ↔
      ∀ T : ℝ≥0, p.IsStochasticSolutionOn hB T g₁ g₂ ξ₀ ξ := Iff.rfl

/-- Linear multiplicative noise coefficients $g_1(\xi) = \sigma_1 x + \sigma_2 y$ and
$g_2(\xi) = \sigma_3 x + \sigma_4 y$ of the 3D linear stochastic ICC model `\eqref{lineal}`
(`main.tex:253-259`). -/
def linearICCNoise1 (σ₁ σ₂ : ℝ) (ξ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  σ₁ * ξ.ofLp 0 + σ₂ * ξ.ofLp 1

@[simp]
lemma linearICCNoise1_apply (σ₁ σ₂ : ℝ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    linearICCNoise1 σ₁ σ₂ ξ = σ₁ * ξ.ofLp 0 + σ₂ * ξ.ofLp 1 := rfl

/-- Channel-1 linear multiplicative noise coefficient $g_2(\xi) = \sigma_3 x + \sigma_4 y$ of the
3D linear stochastic ICC model `\eqref{lineal}` (`main.tex:256`). -/
def linearICCNoise2 (σ₃ σ₄ : ℝ) (ξ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  σ₃ * ξ.ofLp 0 + σ₄ * ξ.ofLp 1

@[simp]
lemma linearICCNoise2_apply (σ₃ σ₄ : ℝ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    linearICCNoise2 σ₃ σ₄ ξ = σ₃ * ξ.ofLp 0 + σ₄ * ξ.ofLp 1 := rfl

/-! ### 4. Coupled Two-Cell 6D ICC Model (`\eqref{6d}`, `\eqref{S6d}`, `\eqref{lineal6d}`) -/

/-- Parameter bundle for the 6D coupled two-cell ICC model (`\eqref{6d}`, `main.tex:688-708`). -/
structure CoupledICCParams where
  /-- Global time-scaling factor $\tau > 0$. -/
  τ : ℝ
  /-- Recovery-to-membrane coupling coefficient $b_0 < 0$. -/
  b₀ : ℝ
  /-- Linear membrane excitability parameter $b_1 > 0$. -/
  b₁ : ℝ
  /-- Half-saturation calcium concentration $z_0 > 0$ in $\phi_f(z)$. -/
  z₀ : ℝ
  /-- Slow-fast time-scale separation parameter $\varepsilon > 0$. -/
  ε : ℝ
  /-- Recovery-variable kinetic rate factor $k_1 > 0$ of cell 1. -/
  k₁ : ℝ
  /-- Recovery-variable kinetic rate factor $k_2 > 0$ of cell 2. -/
  k₂ : ℝ
  /-- Membrane-to-recovery coupling coefficient $a_0 > 0$. -/
  a₀ : ℝ
  /-- Recovery linear damping coefficient $a_1 < 0$. -/
  a₁ : ℝ
  /-- Constant recovery drive $a_2 > 0$. -/
  a₂ : ℝ
  /-- Intercellular diffusive coupling strength $c \in \mathbb{R}$. -/
  c : ℝ
  /-- Maximal sigmoidal calcium influx rate $\lambda > 0$. -/
  lam : ℝ
  /-- Sigmoidal activation steepness $\rho > 0$. -/
  ρ : ℝ
  /-- Sigmoidal activation half-potential threshold $x_{\mathrm{on}} \in \mathbb{R}$. -/
  xon : ℝ
  /-- Basal intracellular calcium concentration $z_b > 0$. -/
  zb : ℝ
  /-- Intracellular calcium clearance time constant $\tau_z > 0$. -/
  τz : ℝ
  /-- Maximal calcium-activated feedback strength $\mu > 0$. -/
  μ : ℝ
  hτ : 0 < τ
  hb₀ : b₀ < 0
  hb₁ : 0 < b₁
  hz₀ : 0 < z₀
  hε : 0 < ε
  hk₁ : 0 < k₁
  hk₂ : 0 < k₂
  ha₀ : 0 < a₀
  ha₁ : a₁ < 0
  ha₂ : 0 < a₂
  hlam : 0 < lam
  hρ : 0 < ρ
  hzb : 0 < zb
  hτz : 0 < τz
  hμ : 0 < μ

/-- Project a 6D coupled parameter bundle onto cell `1` (`k = k₁`) or cell `2` (`k = k₂`). -/
def CoupledICCParams.cell1Params (p : CoupledICCParams) : ICCParams where
  τ := p.τ
  b₀ := p.b₀
  b₁ := p.b₁
  z₀ := p.z₀
  ε := p.ε
  k := p.k₁
  a₀ := p.a₀
  a₁ := p.a₁
  a₂ := p.a₂
  lam := p.lam
  ρ := p.ρ
  xon := p.xon
  zb := p.zb
  τz := p.τz
  μ := p.μ
  hτ := p.hτ
  hb₀ := p.hb₀
  hb₁ := p.hb₁
  hz₀ := p.hz₀
  hε := p.hε
  hk := p.hk₁
  ha₀ := p.ha₀
  ha₁ := p.ha₁
  ha₂ := p.ha₂
  hlam := p.hlam
  hρ := p.hρ
  hzb := p.hzb
  hτz := p.hτz
  hμ := p.hμ

/-- Project a 6D coupled parameter bundle onto cell `2` (`k = k₂`). -/
def CoupledICCParams.cell2Params (p : CoupledICCParams) : ICCParams where
  τ := p.τ
  b₀ := p.b₀
  b₁ := p.b₁
  z₀ := p.z₀
  ε := p.ε
  k := p.k₂
  a₀ := p.a₀
  a₁ := p.a₁
  a₂ := p.a₂
  lam := p.lam
  ρ := p.ρ
  xon := p.xon
  zb := p.zb
  τz := p.τz
  μ := p.μ
  hτ := p.hτ
  hb₀ := p.hb₀
  hb₁ := p.hb₁
  hz₀ := p.hz₀
  hε := p.hε
  hk := p.hk₂
  ha₀ := p.ha₀
  ha₁ := p.ha₁
  ha₂ := p.ha₂
  hlam := p.hlam
  hρ := p.hρ
  hzb := p.hzb
  hτz := p.hτz
  hμ := p.hμ

/-- Concrete homogeneous two-cell parameter set from Section 4 (`\label{sec5}`,
`main.tex:706-708`, `k₁ = k₂ = 1`, `μ = 2.4`, coupling `c : ℝ`). -/
def benchmarkCoupledICCParams (c : ℝ) : CoupledICCParams where
  τ := 37
  b₀ := -1
  b₁ := 4
  z₀ := 5
  ε := 0.06
  k₁ := 1
  k₂ := 1
  a₀ := 1
  a₁ := -0.1
  a₂ := 0.8
  c := c
  lam := 1.75
  ρ := 4.5
  xon := -0.45
  zb := 1
  τz := 2
  μ := 2.4
  hτ := by norm_num
  hb₀ := by norm_num
  hb₁ := by norm_num
  hz₀ := by norm_num
  hε := by norm_num
  hk₁ := by norm_num
  hk₂ := by norm_num
  ha₀ := by norm_num
  ha₁ := by norm_num
  ha₂ := by norm_num
  hlam := by norm_num
  hρ := by norm_num
  hzb := by norm_num
  hτz := by norm_num
  hμ := by norm_num

/-- Positive-calcium phase domain $\mathcal{R} \times \mathcal{R}$ in $\mathbb{R}^6$
(`main.tex:831`, coordinates `2` and `5` are $z_1 \ge 0$ and $z_2 \ge 0$). -/
def coupledICCDomain : Set (EuclideanSpace ℝ (Fin 6)) :=
  {Ξ | 0 ≤ Ξ.ofLp 2 ∧ 0 ≤ Ξ.ofLp 5}

lemma coupledICCDomain_def :
    coupledICCDomain = {Ξ | 0 ≤ Ξ.ofLp 2 ∧ 0 ≤ Ξ.ofLp 5} := rfl

@[simp]
lemma mem_coupledICCDomain_iff {Ξ : EuclideanSpace ℝ (Fin 6)} :
    Ξ ∈ coupledICCDomain ↔ 0 ≤ Ξ.ofLp 2 ∧ 0 ≤ Ξ.ofLp 5 := Iff.rfl

/-- Strict positive-calcium domain in $\mathbb{R}^6$ (`0 < z₁` and `0 < z₂`). -/
def coupledICCStrictDomain : Set (EuclideanSpace ℝ (Fin 6)) :=
  {Ξ | 0 < Ξ.ofLp 2 ∧ 0 < Ξ.ofLp 5}

@[simp]
lemma mem_coupledICCStrictDomain_iff {Ξ : EuclideanSpace ℝ (Fin 6)} :
    Ξ ∈ coupledICCStrictDomain ↔ 0 < Ξ.ofLp 2 ∧ 0 < Ξ.ofLp 5 := Iff.rfl

/-- Orthogonal retraction $\pi_{\mathcal{R} \times \mathcal{R}}$ from $\mathbb{R}^6$ onto
$\mathcal{R} \times \mathcal{R}$. -/
def coupledICCDomainProj (Ξ : EuclideanSpace ℝ (Fin 6)) : EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2 ![Ξ.ofLp 0, Ξ.ofLp 1, max (Ξ.ofLp 2) 0, Ξ.ofLp 3, Ξ.ofLp 4, max (Ξ.ofLp 5) 0]

lemma coupledICCDomainProj_def (Ξ : EuclideanSpace ℝ (Fin 6)) :
    coupledICCDomainProj Ξ =
      WithLp.toLp 2
        ![Ξ.ofLp 0, Ξ.ofLp 1, max (Ξ.ofLp 2) 0, Ξ.ofLp 3, Ξ.ofLp 4, max (Ξ.ofLp 5) 0] := rfl

@[simp]
lemma coupledICCDomainProj_apply_zero (Ξ : EuclideanSpace ℝ (Fin 6)) :
    (coupledICCDomainProj Ξ).ofLp 0 = Ξ.ofLp 0 := rfl

@[simp]
lemma coupledICCDomainProj_apply_one (Ξ : EuclideanSpace ℝ (Fin 6)) :
    (coupledICCDomainProj Ξ).ofLp 1 = Ξ.ofLp 1 := rfl

@[simp]
lemma coupledICCDomainProj_apply_two (Ξ : EuclideanSpace ℝ (Fin 6)) :
    (coupledICCDomainProj Ξ).ofLp 2 = max (Ξ.ofLp 2) 0 := rfl

@[simp]
lemma coupledICCDomainProj_apply_three (Ξ : EuclideanSpace ℝ (Fin 6)) :
    (coupledICCDomainProj Ξ).ofLp 3 = Ξ.ofLp 3 := rfl

@[simp]
lemma coupledICCDomainProj_apply_four (Ξ : EuclideanSpace ℝ (Fin 6)) :
    (coupledICCDomainProj Ξ).ofLp 4 = Ξ.ofLp 4 := rfl

@[simp]
lemma coupledICCDomainProj_apply_five (Ξ : EuclideanSpace ℝ (Fin 6)) :
    (coupledICCDomainProj Ξ).ofLp 5 = max (Ξ.ofLp 5) 0 := rfl

/-- `coupledICCDomainProj` maps every vector into $\mathcal{R} \times \mathcal{R}$. -/
lemma coupledICCDomainProj_mem (Ξ : EuclideanSpace ℝ (Fin 6)) :
    coupledICCDomainProj Ξ ∈ coupledICCDomain := by
  simp

@[simp]
lemma coupledICCDomainProj_eq_self {Ξ : EuclideanSpace ℝ (Fin 6)} (hΞ : Ξ ∈ coupledICCDomain) :
    coupledICCDomainProj Ξ = Ξ := by
  rw [mem_coupledICCDomain_iff] at hΞ
  ext i
  fin_cases i <;> simp [max_eq_left hΞ.1, max_eq_left hΞ.2]

/-- Drift vector field $F = (F_1, \dots, F_6)^\top$ of the 6D coupled ICC model
(`\eqref{6d}`, `\eqref{S6d}`, `main.tex:688-702`). -/
def CoupledICCParams.drift (p : CoupledICCParams)
    (Ξ : EuclideanSpace ℝ (Fin 6)) : EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2 ![
    p.τ * (p.b₀ * Ξ.ofLp 1 + p.b₁ * Ξ.ofLp 0 - (Ξ.ofLp 0) ^ 3 -
      hillFeedback p.μ p.z₀ (Ξ.ofLp 2)),
    p.τ * p.ε * p.k₁ * (p.a₀ * Ξ.ofLp 0 + p.a₁ * Ξ.ofLp 1 + p.a₂ +
      p.c * (Ξ.ofLp 0 - Ξ.ofLp 3)),
    p.τ * p.ε * (sigmoidActivation p.lam p.ρ p.xon (Ξ.ofLp 0) -
      (Ξ.ofLp 2 - p.zb) / p.τz),
    p.τ * (p.b₀ * Ξ.ofLp 4 + p.b₁ * Ξ.ofLp 3 - (Ξ.ofLp 3) ^ 3 -
      hillFeedback p.μ p.z₀ (Ξ.ofLp 5)),
    p.τ * p.ε * p.k₂ * (p.a₀ * Ξ.ofLp 3 + p.a₁ * Ξ.ofLp 4 + p.a₂ +
      p.c * (Ξ.ofLp 3 - Ξ.ofLp 0)),
    p.τ * p.ε * (sigmoidActivation p.lam p.ρ p.xon (Ξ.ofLp 3) -
      (Ξ.ofLp 5 - p.zb) / p.τz)
  ]

lemma CoupledICCParams.drift_def (p : CoupledICCParams) :
    p.drift = fun Ξ ↦ WithLp.toLp 2 ![
      p.τ * (p.b₀ * Ξ.ofLp 1 + p.b₁ * Ξ.ofLp 0 - (Ξ.ofLp 0) ^ 3 -
        hillFeedback p.μ p.z₀ (Ξ.ofLp 2)),
      p.τ * p.ε * p.k₁ * (p.a₀ * Ξ.ofLp 0 + p.a₁ * Ξ.ofLp 1 + p.a₂ +
        p.c * (Ξ.ofLp 0 - Ξ.ofLp 3)),
      p.τ * p.ε * (sigmoidActivation p.lam p.ρ p.xon (Ξ.ofLp 0) -
        (Ξ.ofLp 2 - p.zb) / p.τz),
      p.τ * (p.b₀ * Ξ.ofLp 4 + p.b₁ * Ξ.ofLp 3 - (Ξ.ofLp 3) ^ 3 -
        hillFeedback p.μ p.z₀ (Ξ.ofLp 5)),
      p.τ * p.ε * p.k₂ * (p.a₀ * Ξ.ofLp 3 + p.a₁ * Ξ.ofLp 4 + p.a₂ +
        p.c * (Ξ.ofLp 3 - Ξ.ofLp 0)),
      p.τ * p.ε * (sigmoidActivation p.lam p.ρ p.xon (Ξ.ofLp 3) -
        (Ξ.ofLp 5 - p.zb) / p.τz)
    ] := rfl

@[simp]
lemma CoupledICCParams.drift_apply_zero (p : CoupledICCParams) (Ξ : EuclideanSpace ℝ (Fin 6)) :
    (p.drift Ξ).ofLp 0 =
      p.τ * (p.b₀ * Ξ.ofLp 1 + p.b₁ * Ξ.ofLp 0 - (Ξ.ofLp 0) ^ 3 -
        hillFeedback p.μ p.z₀ (Ξ.ofLp 2)) := rfl

@[simp]
lemma CoupledICCParams.drift_apply_one (p : CoupledICCParams) (Ξ : EuclideanSpace ℝ (Fin 6)) :
    (p.drift Ξ).ofLp 1 =
      p.τ * p.ε * p.k₁ * (p.a₀ * Ξ.ofLp 0 + p.a₁ * Ξ.ofLp 1 + p.a₂ +
        p.c * (Ξ.ofLp 0 - Ξ.ofLp 3)) := rfl

@[simp]
lemma CoupledICCParams.drift_apply_two (p : CoupledICCParams) (Ξ : EuclideanSpace ℝ (Fin 6)) :
    (p.drift Ξ).ofLp 2 =
      p.τ * p.ε * (sigmoidActivation p.lam p.ρ p.xon (Ξ.ofLp 0) -
        (Ξ.ofLp 2 - p.zb) / p.τz) := rfl

@[simp]
lemma CoupledICCParams.drift_apply_three (p : CoupledICCParams) (Ξ : EuclideanSpace ℝ (Fin 6)) :
    (p.drift Ξ).ofLp 3 =
      p.τ * (p.b₀ * Ξ.ofLp 4 + p.b₁ * Ξ.ofLp 3 - (Ξ.ofLp 3) ^ 3 -
        hillFeedback p.μ p.z₀ (Ξ.ofLp 5)) := rfl

@[simp]
lemma CoupledICCParams.drift_apply_four (p : CoupledICCParams) (Ξ : EuclideanSpace ℝ (Fin 6)) :
    (p.drift Ξ).ofLp 4 =
      p.τ * p.ε * p.k₂ * (p.a₀ * Ξ.ofLp 3 + p.a₁ * Ξ.ofLp 4 + p.a₂ +
        p.c * (Ξ.ofLp 3 - Ξ.ofLp 0)) := rfl

@[simp]
lemma CoupledICCParams.drift_apply_five (p : CoupledICCParams) (Ξ : EuclideanSpace ℝ (Fin 6)) :
    (p.drift Ξ).ofLp 5 =
      p.τ * p.ε * (sigmoidActivation p.lam p.ρ p.xon (Ξ.ofLp 3) -
        (Ξ.ofLp 5 - p.zb) / p.τz) := rfl

/-- Equilibrium predicate for the deterministic 6D coupled ICC model (`main.tex:860`). -/
def CoupledICCParams.IsEquilibrium (p : CoupledICCParams)
    (ΞStar : EuclideanSpace ℝ (Fin 6)) : Prop :=
  ΞStar ∈ coupledICCDomain ∧ p.drift ΞStar = 0

lemma CoupledICCParams.isEquilibrium_iff (p : CoupledICCParams)
    {ΞStar : EuclideanSpace ℝ (Fin 6)} :
    p.IsEquilibrium ΞStar ↔
      0 ≤ ΞStar.ofLp 2 ∧ 0 ≤ ΞStar.ofLp 5 ∧
      p.b₀ * ΞStar.ofLp 1 + p.b₁ * ΞStar.ofLp 0 - (ΞStar.ofLp 0) ^ 3 -
        hillFeedback p.μ p.z₀ (ΞStar.ofLp 2) = 0 ∧
      p.a₀ * ΞStar.ofLp 0 + p.a₁ * ΞStar.ofLp 1 + p.a₂ +
        p.c * (ΞStar.ofLp 0 - ΞStar.ofLp 3) = 0 ∧
      sigmoidActivation p.lam p.ρ p.xon (ΞStar.ofLp 0) -
        (ΞStar.ofLp 2 - p.zb) / p.τz = 0 ∧
      p.b₀ * ΞStar.ofLp 4 + p.b₁ * ΞStar.ofLp 3 - (ΞStar.ofLp 3) ^ 3 -
        hillFeedback p.μ p.z₀ (ΞStar.ofLp 5) = 0 ∧
      p.a₀ * ΞStar.ofLp 3 + p.a₁ * ΞStar.ofLp 4 + p.a₂ +
        p.c * (ΞStar.ofLp 3 - ΞStar.ofLp 0) = 0 ∧
      sigmoidActivation p.lam p.ρ p.xon (ΞStar.ofLp 3) -
        (ΞStar.ofLp 5 - p.zb) / p.τz = 0 := by
  have hτ : p.τ ≠ 0 := ne_of_gt p.hτ
  have hε : p.ε ≠ 0 := ne_of_gt p.hε
  have hk₁ : p.k₁ ≠ 0 := ne_of_gt p.hk₁
  have hk₂ : p.k₂ ≠ 0 := ne_of_gt p.hk₂
  constructor
  · rintro ⟨⟨hd2, hd5⟩, hdr⟩
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 6) ↦ v.ofLp 0) hdr
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 6) ↦ v.ofLp 1) hdr
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 6) ↦ v.ofLp 2) hdr
    have h3 := congrArg (fun v : EuclideanSpace ℝ (Fin 6) ↦ v.ofLp 3) hdr
    have h4 := congrArg (fun v : EuclideanSpace ℝ (Fin 6) ↦ v.ofLp 4) hdr
    have h5 := congrArg (fun v : EuclideanSpace ℝ (Fin 6) ↦ v.ofLp 5) hdr
    simp only [CoupledICCParams.drift_apply_zero, CoupledICCParams.drift_apply_one,
      CoupledICCParams.drift_apply_two, CoupledICCParams.drift_apply_three,
      CoupledICCParams.drift_apply_four, CoupledICCParams.drift_apply_five,
      WithLp.ofLp_zero, Pi.zero_apply, mul_eq_zero, hτ, hε, hk₁, hk₂, false_or]
      at h0 h1 h2 h3 h4 h5
    exact ⟨hd2, hd5, h0, h1, h2, h3, h4, h5⟩
  · rintro ⟨hd2, hd5, h0, h1, h2, h3, h4, h5⟩
    refine ⟨⟨hd2, hd5⟩, ?_⟩
    ext i
    fin_cases i
    · change (p.drift ΞStar).ofLp 0 = 0
      rw [CoupledICCParams.drift_apply_zero, h0, mul_zero]
    · change (p.drift ΞStar).ofLp 1 = 0
      rw [CoupledICCParams.drift_apply_one, h1, mul_zero]
    · change (p.drift ΞStar).ofLp 2 = 0
      rw [CoupledICCParams.drift_apply_two, h2, mul_zero]
    · change (p.drift ΞStar).ofLp 3 = 0
      rw [CoupledICCParams.drift_apply_three, h3, mul_zero]
    · change (p.drift ΞStar).ofLp 4 = 0
      rw [CoupledICCParams.drift_apply_four, h4, mul_zero]
    · change (p.drift ΞStar).ofLp 5 = 0
      rw [CoupledICCParams.drift_apply_five, h5, mul_zero]

/-- Every equilibrium $\Xi^* \in \mathcal{R} \times \mathcal{R}$ of `\eqref{6d}` automatically
has strictly positive calcium coordinates $z_1^*, z_2^* > 0$. -/
lemma CoupledICCParams.IsEquilibrium.z_pos {p : CoupledICCParams}
    {ΞStar : EuclideanSpace ℝ (Fin 6)} (h : p.IsEquilibrium ΞStar) :
    0 < ΞStar.ofLp 2 ∧ 0 < ΞStar.ofLp 5 := by
  have hiff := p.isEquilibrium_iff.mp h
  have h2 := hiff.2.2.2.2.1
  have h5 := hiff.2.2.2.2.2.2.2
  have hτz : p.τz ≠ 0 := p.hτz.ne'
  have hz1 : ΞStar.ofLp 2 =
      p.zb + p.τz * sigmoidActivation p.lam p.ρ p.xon (ΞStar.ofLp 0) := by
    field_simp [hτz] at h2 ⊢; linarith
  have hz2 : ΞStar.ofLp 5 =
      p.zb + p.τz * sigmoidActivation p.lam p.ρ p.xon (ΞStar.ofLp 3) := by
    field_simp [hτz] at h5 ⊢; linarith
  exact ⟨hz1 ▸ add_pos p.hzb (mul_pos p.hτz (sigmoidActivation_pos p.hlam _)),
    hz2 ▸ add_pos p.hzb (mul_pos p.hτz (sigmoidActivation_pos p.hlam _))⟩

lemma CoupledICCParams.isEquilibrium_of_isGloballyAsymptoticallyStableIn
    {p : CoupledICCParams} {ΞStar : EuclideanSpace ℝ (Fin 6)}
    (h : ODE.IsGloballyAsymptoticallyStableIn p.drift coupledICCDomain ΞStar) :
    p.IsEquilibrium ΞStar :=
  ⟨h.mem, h.isLyapunovStable.apply_eq_zero⟩

/-- Any globally asymptotically stable equilibrium of `\eqref{6d}` in
$\mathcal{R} \times \mathcal{R}$
(`ODE.IsGloballyAsymptoticallyStableIn p.drift coupledICCDomain ΞStar`) is automatically the unique
equilibrium in $\mathcal{R} \times \mathcal{R}$. -/
theorem CoupledICCParams.eq_of_isGloballyAsymptoticallyStableIn_of_isEquilibrium
    {p : CoupledICCParams} {ΞStar H : EuclideanSpace ℝ (Fin 6)}
    (h : ODE.IsGloballyAsymptoticallyStableIn p.drift coupledICCDomain ΞStar)
    (hH : p.IsEquilibrium H) :
    H = ΞStar := by
  have hsol : ODE.IsGlobalForwardODESol p.drift Set.univ H (fun _ ↦ H) :=
    ⟨rfl, fun _ _ ↦ Set.mem_univ _, fun t _ ↦ by
      simpa [hH.2] using (hasDerivAt_const t H).hasDerivWithinAt⟩
  exact tendsto_nhds_unique tendsto_const_nhds (h.2.2 (fun _ ↦ H) hsol hH.1)

/-- Diffusion vectors in $\mathbb{R}^6$ for the 4 independent Wiener channels $W^1, W^2, W^3, W^4$
of the 6D stochastic coupled ICC model `\eqref{S6d}` (`main.tex:777-783`). -/
def CoupledICCParams.diffusionVec (p : CoupledICCParams)
    (G₁ G₂ G₃ G₄ : EuclideanSpace ℝ (Fin 6) → ℝ) (k : Fin 4)
    (Ξ : EuclideanSpace ℝ (Fin 6)) : EuclideanSpace ℝ (Fin 6) :=
  match k with
  | 0 => WithLp.toLp 2 ![G₁ Ξ, 0, 0, 0, 0, 0]
  | 1 => WithLp.toLp 2 ![0, Real.sqrt p.ε * G₂ Ξ, 0, 0, 0, 0]
  | 2 => WithLp.toLp 2 ![0, 0, 0, G₃ Ξ, 0, 0]
  | 3 => WithLp.toLp 2 ![0, 0, 0, 0, Real.sqrt p.ε * G₄ Ξ, 0]

lemma CoupledICCParams.diffusionVec_def (p : CoupledICCParams)
    (G₁ G₂ G₃ G₄ : EuclideanSpace ℝ (Fin 6) → ℝ) (k : Fin 4)
    (Ξ : EuclideanSpace ℝ (Fin 6)) :
    p.diffusionVec G₁ G₂ G₃ G₄ k Ξ =
      match k with
      | 0 => WithLp.toLp 2 ![G₁ Ξ, 0, 0, 0, 0, 0]
      | 1 => WithLp.toLp 2 ![0, Real.sqrt p.ε * G₂ Ξ, 0, 0, 0, 0]
      | 2 => WithLp.toLp 2 ![0, 0, 0, G₃ Ξ, 0, 0]
      | 3 => WithLp.toLp 2 ![0, 0, 0, 0, Real.sqrt p.ε * G₄ Ξ, 0] := rfl

@[simp]
lemma CoupledICCParams.diffusionVec_zero (p : CoupledICCParams)
    (G₁ G₂ G₃ G₄ : EuclideanSpace ℝ (Fin 6) → ℝ) (Ξ : EuclideanSpace ℝ (Fin 6)) :
    p.diffusionVec G₁ G₂ G₃ G₄ 0 Ξ = WithLp.toLp 2 ![G₁ Ξ, 0, 0, 0, 0, 0] := rfl

@[simp]
lemma CoupledICCParams.diffusionVec_one (p : CoupledICCParams)
    (G₁ G₂ G₃ G₄ : EuclideanSpace ℝ (Fin 6) → ℝ) (Ξ : EuclideanSpace ℝ (Fin 6)) :
    p.diffusionVec G₁ G₂ G₃ G₄ 1 Ξ =
      WithLp.toLp 2 ![0, Real.sqrt p.ε * G₂ Ξ, 0, 0, 0, 0] := rfl

@[simp]
lemma CoupledICCParams.diffusionVec_two (p : CoupledICCParams)
    (G₁ G₂ G₃ G₄ : EuclideanSpace ℝ (Fin 6) → ℝ) (Ξ : EuclideanSpace ℝ (Fin 6)) :
    p.diffusionVec G₁ G₂ G₃ G₄ 2 Ξ = WithLp.toLp 2 ![0, 0, 0, G₃ Ξ, 0, 0] := rfl

@[simp]
lemma CoupledICCParams.diffusionVec_three (p : CoupledICCParams)
    (G₁ G₂ G₃ G₄ : EuclideanSpace ℝ (Fin 6) → ℝ) (Ξ : EuclideanSpace ℝ (Fin 6)) :
    p.diffusionVec G₁ G₂ G₃ G₄ 3 Ξ =
      WithLp.toLp 2 ![0, 0, 0, 0, Real.sqrt p.ε * G₄ Ξ, 0] := rfl

/-- Strong $L^2$ solution on $[0, T]$ of the 6D stochastic coupled ICC model `\eqref{S6d}`
(`main.tex:776-785, 826-834`) driven by four mutually independent filtered Brownian motions. -/
def CoupledICCParams.IsStochasticSolutionOn (p : CoupledICCParams)
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin 4 → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ W P) (T : ℝ≥0)
    (G₁ G₂ G₃ G₄ : EuclideanSpace ℝ (Fin 6) → ℝ)
    (Ξ₀ : Ω → EuclideanSpace ℝ (Fin 6))
    (Ξ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 6)) : Prop :=
  IsStrongItoSDESolutionOn hB T (fun _ ↦ p.drift)
    (fun k _ ↦ p.diffusionVec G₁ G₂ G₃ G₄ k) Ξ₀ Ξ

@[simp]
lemma CoupledICCParams.isStochasticSolutionOn_iff (p : CoupledICCParams)
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin 4 → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hB : IsFilteredIndepPreBrownian ℱ W P} {T : ℝ≥0}
    {G₁ G₂ G₃ G₄ : EuclideanSpace ℝ (Fin 6) → ℝ}
    {Ξ₀ : Ω → EuclideanSpace ℝ (Fin 6)}
    {Ξ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 6)} :
    p.IsStochasticSolutionOn hB T G₁ G₂ G₃ G₄ Ξ₀ Ξ ↔
      IsStrongItoSDESolutionOn hB T (fun _ ↦ p.drift)
        (fun k _ ↦ p.diffusionVec G₁ G₂ G₃ G₄ k) Ξ₀ Ξ := Iff.rfl

/-- Global strong $L^2$ solution on $[0, \infty)$ of the 6D coupled model `\eqref{S6d}`. -/
def CoupledICCParams.IsStochasticSolution (p : CoupledICCParams)
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin 4 → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ W P)
    (G₁ G₂ G₃ G₄ : EuclideanSpace ℝ (Fin 6) → ℝ)
    (Ξ₀ : Ω → EuclideanSpace ℝ (Fin 6))
    (Ξ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 6)) : Prop :=
  IsStrongItoSDESolution hB (fun _ ↦ p.drift)
    (fun k _ ↦ p.diffusionVec G₁ G₂ G₃ G₄ k) Ξ₀ Ξ

@[simp]
lemma CoupledICCParams.isStochasticSolution_iff (p : CoupledICCParams)
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin 4 → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hB : IsFilteredIndepPreBrownian ℱ W P}
    {G₁ G₂ G₃ G₄ : EuclideanSpace ℝ (Fin 6) → ℝ}
    {Ξ₀ : Ω → EuclideanSpace ℝ (Fin 6)}
    {Ξ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 6)} :
    p.IsStochasticSolution hB G₁ G₂ G₃ G₄ Ξ₀ Ξ ↔
      ∀ T : ℝ≥0, p.IsStochasticSolutionOn hB T G₁ G₂ G₃ G₄ Ξ₀ Ξ := Iff.rfl

/-- Diffusion vectors in $\mathbb{R}^6$ for the 2 shared Wiener channels $W^1, W^2$ in
`\eqref{lineal6d}` (`main.tex:789-803`), where $W^1$ drives both $X_{1,t}$ and $X_{2,t}$ and
$W^2$ drives both $Y_{1,t}$ and $Y_{2,t}$. -/
def CoupledICCParams.sharedDiffusionVec (p : CoupledICCParams)
    (G₁ G₂ G₃ G₄ : EuclideanSpace ℝ (Fin 6) → ℝ) (k : Fin 2)
    (Ξ : EuclideanSpace ℝ (Fin 6)) : EuclideanSpace ℝ (Fin 6) :=
  Fin.cases
    (WithLp.toLp 2 ![G₁ Ξ, 0, 0, G₃ Ξ, 0, 0])
    (fun _ ↦ WithLp.toLp 2 ![0, Real.sqrt p.ε * G₂ Ξ, 0, 0, Real.sqrt p.ε * G₄ Ξ, 0])
    k

lemma CoupledICCParams.sharedDiffusionVec_def (p : CoupledICCParams)
    (G₁ G₂ G₃ G₄ : EuclideanSpace ℝ (Fin 6) → ℝ) (k : Fin 2)
    (Ξ : EuclideanSpace ℝ (Fin 6)) :
    p.sharedDiffusionVec G₁ G₂ G₃ G₄ k Ξ =
      Fin.cases
        (WithLp.toLp 2 ![G₁ Ξ, 0, 0, G₃ Ξ, 0, 0])
        (fun _ ↦ WithLp.toLp 2 ![0, Real.sqrt p.ε * G₂ Ξ, 0, 0, Real.sqrt p.ε * G₄ Ξ, 0])
        k := rfl

@[simp]
lemma CoupledICCParams.sharedDiffusionVec_zero (p : CoupledICCParams)
    (G₁ G₂ G₃ G₄ : EuclideanSpace ℝ (Fin 6) → ℝ) (Ξ : EuclideanSpace ℝ (Fin 6)) :
    p.sharedDiffusionVec G₁ G₂ G₃ G₄ 0 Ξ = WithLp.toLp 2 ![G₁ Ξ, 0, 0, G₃ Ξ, 0, 0] := rfl

@[simp]
lemma CoupledICCParams.sharedDiffusionVec_one (p : CoupledICCParams)
    (G₁ G₂ G₃ G₄ : EuclideanSpace ℝ (Fin 6) → ℝ) (Ξ : EuclideanSpace ℝ (Fin 6)) :
    p.sharedDiffusionVec G₁ G₂ G₃ G₄ 1 Ξ =
      WithLp.toLp 2 ![0, Real.sqrt p.ε * G₂ Ξ, 0, 0, Real.sqrt p.ε * G₄ Ξ, 0] := rfl

/-- Strong $L^2$ solution on $[0, T]$ of the 6D coupled ICC model driven by 2 shared independent
Wiener channels $W^1, W^2$ (`\eqref{lineal6d}`, `main.tex:789-803`). -/
def CoupledICCParams.IsSharedStochasticSolutionOn (p : CoupledICCParams)
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin 2 → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ W P) (T : ℝ≥0)
    (G₁ G₂ G₃ G₄ : EuclideanSpace ℝ (Fin 6) → ℝ)
    (Ξ₀ : Ω → EuclideanSpace ℝ (Fin 6))
    (Ξ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 6)) : Prop :=
  IsStrongItoSDESolutionOn hB T (fun _ ↦ p.drift)
    (fun k _ ↦ p.sharedDiffusionVec G₁ G₂ G₃ G₄ k) Ξ₀ Ξ

@[simp]
lemma CoupledICCParams.isSharedStochasticSolutionOn_iff (p : CoupledICCParams)
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin 2 → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hB : IsFilteredIndepPreBrownian ℱ W P} {T : ℝ≥0}
    {G₁ G₂ G₃ G₄ : EuclideanSpace ℝ (Fin 6) → ℝ}
    {Ξ₀ : Ω → EuclideanSpace ℝ (Fin 6)}
    {Ξ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 6)} :
    p.IsSharedStochasticSolutionOn hB T G₁ G₂ G₃ G₄ Ξ₀ Ξ ↔
      IsStrongItoSDESolutionOn hB T (fun _ ↦ p.drift)
        (fun k _ ↦ p.sharedDiffusionVec G₁ G₂ G₃ G₄ k) Ξ₀ Ξ := Iff.rfl

/-- Global strong $L^2$ solution on $[0, \infty)$ of the 2-Wiener shared-noise 6D coupled ICC model
(`\eqref{lineal6d}`). -/
def CoupledICCParams.IsSharedStochasticSolution (p : CoupledICCParams)
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin 2 → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ W P)
    (G₁ G₂ G₃ G₄ : EuclideanSpace ℝ (Fin 6) → ℝ)
    (Ξ₀ : Ω → EuclideanSpace ℝ (Fin 6))
    (Ξ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 6)) : Prop :=
  IsStrongItoSDESolution hB (fun _ ↦ p.drift)
    (fun k _ ↦ p.sharedDiffusionVec G₁ G₂ G₃ G₄ k) Ξ₀ Ξ

@[simp]
lemma CoupledICCParams.isSharedStochasticSolution_iff (p : CoupledICCParams)
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin 2 → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hB : IsFilteredIndepPreBrownian ℱ W P}
    {G₁ G₂ G₃ G₄ : EuclideanSpace ℝ (Fin 6) → ℝ}
    {Ξ₀ : Ω → EuclideanSpace ℝ (Fin 6)}
    {Ξ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 6)} :
    p.IsSharedStochasticSolution hB G₁ G₂ G₃ G₄ Ξ₀ Ξ ↔
      ∀ T : ℝ≥0, p.IsSharedStochasticSolutionOn hB T G₁ G₂ G₃ G₄ Ξ₀ Ξ := Iff.rfl

/-- Cell-1 channel-1 linear multiplicative noise $G_1(\Xi) = \sigma_1 x_1 + \sigma_2 y_1$ of the
6D linear stochastic coupled ICC model `\eqref{lineal6d}` (`main.tex:791`). -/
def linearCoupledICCNoise1 (σ₁ σ₂ : ℝ) (Ξ : EuclideanSpace ℝ (Fin 6)) : ℝ :=
  σ₁ * Ξ.ofLp 0 + σ₂ * Ξ.ofLp 1

@[simp]
lemma linearCoupledICCNoise1_apply (σ₁ σ₂ : ℝ) (Ξ : EuclideanSpace ℝ (Fin 6)) :
    linearCoupledICCNoise1 σ₁ σ₂ Ξ = σ₁ * Ξ.ofLp 0 + σ₂ * Ξ.ofLp 1 := rfl

/-- Cell-1 channel-2 linear multiplicative noise
$G_2(\Xi) = \sigma_3 x_1 + \sigma_4 y_1 + \sigma_5 (x_1 - x_2)$ of `\eqref{lineal6d}`
(`main.tex:793`). -/
def linearCoupledICCNoise2 (σ₃ σ₄ σ₅ : ℝ) (Ξ : EuclideanSpace ℝ (Fin 6)) : ℝ :=
  σ₃ * Ξ.ofLp 0 + σ₄ * Ξ.ofLp 1 + σ₅ * (Ξ.ofLp 0 - Ξ.ofLp 3)

@[simp]
lemma linearCoupledICCNoise2_apply (σ₃ σ₄ σ₅ : ℝ) (Ξ : EuclideanSpace ℝ (Fin 6)) :
    linearCoupledICCNoise2 σ₃ σ₄ σ₅ Ξ =
      σ₃ * Ξ.ofLp 0 + σ₄ * Ξ.ofLp 1 + σ₅ * (Ξ.ofLp 0 - Ξ.ofLp 3) := rfl

/-- Cell-2 channel-1 linear multiplicative noise $G_3(\Xi) = \sigma_1 x_2 + \sigma_2 y_2$ of
`\eqref{lineal6d}` (`main.tex:797`). -/
def linearCoupledICCNoise3 (σ₁ σ₂ : ℝ) (Ξ : EuclideanSpace ℝ (Fin 6)) : ℝ :=
  σ₁ * Ξ.ofLp 3 + σ₂ * Ξ.ofLp 4

@[simp]
lemma linearCoupledICCNoise3_apply (σ₁ σ₂ : ℝ) (Ξ : EuclideanSpace ℝ (Fin 6)) :
    linearCoupledICCNoise3 σ₁ σ₂ Ξ = σ₁ * Ξ.ofLp 3 + σ₂ * Ξ.ofLp 4 := rfl

/-- Cell-2 channel-2 linear multiplicative noise
$G_4(\Xi) = \sigma_3 x_2 + \sigma_4 y_2 + \sigma_5 (x_2 - x_1)$ of `\eqref{lineal6d}`
(`main.tex:799`). -/
def linearCoupledICCNoise4 (σ₃ σ₄ σ₅ : ℝ) (Ξ : EuclideanSpace ℝ (Fin 6)) : ℝ :=
  σ₃ * Ξ.ofLp 3 + σ₄ * Ξ.ofLp 4 + σ₅ * (Ξ.ofLp 3 - Ξ.ofLp 0)

@[simp]
lemma linearCoupledICCNoise4_apply (σ₃ σ₄ σ₅ : ℝ) (Ξ : EuclideanSpace ℝ (Fin 6)) :
    linearCoupledICCNoise4 σ₃ σ₄ σ₅ Ξ =
      σ₃ * Ξ.ofLp 3 + σ₄ * Ξ.ofLp 4 + σ₅ * (Ξ.ofLp 3 - Ξ.ofLp 0) := rfl

end

end

end Papers.arxiv_2609_13213
