module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Puyu Zeng, "A summation rule for the
   four-coupling beta function of four-dimensional nonplanar Euclidean scalar $φ^{4}$ theory
   under factorial coefficient bounds, and a domain on which the summed beta function is well
   defined", arXiv:2609.29605 (v1), https://arxiv.org/abs/2609.29605. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Analytic.PartialDeriv
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2609_29605.Prelim
public import Papers.arxiv_2609_29605.Rule

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2609_29605.Elementary
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Complexified Gauge, Cut Height, and Lower Gamma (`arXiv:2609.29605v1`, Section 7.1–7.3a)

Foundational complex-analytic infrastructure for Section 7 (`\label{sec:reg}`) of Puyu Zeng,
*"A summation rule for the four-coupling beta function of four-dimensional nonplanar Euclidean
scalar $\varphi^{4}$ theory under factorial coefficient bounds, and a domain on which the summed
beta function is well defined"* (`arXiv:2609.29605v1`), proved under standard Lean axioms:

- **Section 7 parameters and complexified polydisc**: `deltaK` ($\delta_k$), `kappaZero`
  ($\kappa_0 = \cos(\pi / 12)$), `kappaOne` ($\kappa_1$), `complexPolydisc` ($\Delta_0$), and
  `complexPolydiscNhd`.
- **Complexified gauge and cut height (`lem:cxgauge`, `rem:notoptimal`)**: `complexGaugePoly`
  ($P_k(\mathbf{z})$), `complexGauge` ($\nu_k(\mathbf{z})$), `complexCutHeight` ($T(\mathbf{z})$),
  slit-plane inclusion, argument bounds, holomorphy, real-slice compatibility, and two-sided
  modulus bounds (including sharp $73/100$--$127/100$ bounds for Remark `rem:notoptimal`).
- **Entire complex lower incomplete gamma function (`prop:analytic` / `thm:cxmaster` base)**:
  `complexLowerGamma` ($\gamma_p(w)$), segment-integral and closed-form representations, entire
  holomorphy, modulus bound, real-slice compatibility with `TauCeti.regularizedGamma`, and
  improper ray tail identity on $\{w \in \mathbb{C} : \mathrm{Re}\,w > 0\}$.
-/

public section

open Filter Finset MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Interval NNReal

namespace Papers.arxiv_2609_29605

/-! ### Section 7.1: Parameters and Complexified Polydisc -/

section ParamsAndPolydisc

/-- Relative polydisc radius factor $\delta_k := \frac{1}{32 k}$. -/
noncomputable def deltaK (k : ℕ) : ℝ := 1 / (32 * (k : ℝ))

/-- Definitional unfolding of `deltaK`. -/
theorem deltaK_def (k : ℕ) : deltaK k = 1 / (32 * (k : ℝ)) := by rfl

/-- Nonnegativity of `deltaK k` for all $k \in \mathbb{N}$. -/
theorem deltaK_nonneg (k : ℕ) : 0 ≤ deltaK k := by
  rw [deltaK_def]; positivity

/-- Strict positivity of `deltaK k` for $k \ge 1$. -/
theorem deltaK_pos {k : ℕ} (hk : 1 ≤ k) : 0 < deltaK k := by
  rw [deltaK_def]
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  positivity

/-- Upper bound $\delta_k \le \frac{1}{32}$ for $k \ge 1$. -/
theorem deltaK_le {k : ℕ} (hk : 1 ≤ k) : deltaK k ≤ 1 / 32 := by
  rw [deltaK_def]
  have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

/-- Upper bound $1 + \delta_k \le \frac{33}{32}$ for $k \ge 1$. -/
theorem one_add_deltaK_le {k : ℕ} (hk : 1 ≤ k) : 1 + deltaK k ≤ 33 / 32 := by
  linarith [deltaK_le hk]

/-- Compatibility `p.thetaStar = (1 + deltaK p.k) * 2^(1/(2*p.k)) * p.θ`. -/
theorem thetaStar_eq_deltaK (p : AdmissibleParams) :
    p.thetaStar = (1 + deltaK p.k) * (2 : ℝ) ^ (1 / (2 * (p.k : ℝ))) * p.θ := by
  rw [AdmissibleParams.thetaStar_def, deltaK_def]

/-- Sector cosine constant $\kappa_0 := \cos(\pi / 12)$. -/
noncomputable def kappaZero : ℝ := Real.cos (Real.pi / 12)

/-- Definitional unfolding of `kappaZero`. -/
theorem kappaZero_def : kappaZero = Real.cos (Real.pi / 12) := by rfl

/-- Strict positivity $0 < \kappa_0$. -/
theorem kappaZero_pos : 0 < kappaZero := by
  rw [kappaZero_def]
  refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩ <;> linarith [Real.pi_pos]

/-- Upper bound $\kappa_0 \le 1$. -/
theorem kappaZero_le_one : kappaZero ≤ 1 := by
  rw [kappaZero_def]
  exact Real.cos_le_one _

/-- Effective complex decay constant
$\kappa_1(k, \vartheta) := \frac{\kappa_0 \, \vartheta \, 4^{-1/(2k)}}{\sqrt{2}}$. -/
noncomputable def kappaOne (k : ℕ) (θ : ℝ) : ℝ :=
  kappaZero * (θ * (4 : ℝ) ^ (-(1 : ℝ) / (2 * (k : ℝ)))) / Real.sqrt 2

/-- Definitional unfolding of `kappaOne`. -/
theorem kappaOne_def (k : ℕ) (θ : ℝ) :
    kappaOne k θ =
      kappaZero * (θ * (4 : ℝ) ^ (-(1 : ℝ) / (2 * (k : ℝ)))) / Real.sqrt 2 := by rfl

/-- Strict positivity of `kappaOne k θ` for $\vartheta > 0$. -/
theorem kappaOne_pos (k : ℕ) {θ : ℝ} (hθ : 0 < θ) : 0 < kappaOne k θ := by
  rw [kappaOne_def]
  have h0 : 0 < kappaZero := kappaZero_pos
  have h4 : 0 < (4 : ℝ) ^ (-(1 : ℝ) / (2 * (k : ℝ))) := Real.rpow_pos_of_pos (by norm_num) _
  positivity

/-- Expression of `kappaOne p.k p.θ` in terms of `p.thetaK`. -/
theorem kappaOne_admissible_eq (p : AdmissibleParams) :
    kappaOne p.k p.θ = kappaZero * p.thetaK / Real.sqrt 2 := by
  rw [kappaOne_def, AdmissibleParams.thetaK_def]

/-- Complexified closed polydisc
$\Delta_0 := \{\mathbf{z} \in \mathbb{C}^4 : |z_i - c_{0i}| \le \delta_k \|\mathbf{c}_0\|_\infty\}$
around $\mathbf{c}_0 \in \mathbb{R}^4$. -/
noncomputable def complexPolydisc (k : ℕ) (c₀ : Fin 4 → ℝ) : Set (Fin 4 → ℂ) :=
  {z : Fin 4 → ℂ | ∀ i : Fin 4, ‖z i - (c₀ i : ℂ)‖ ≤ deltaK k * ‖c₀‖}

/-- Definitional unfolding of `complexPolydisc`. -/
theorem complexPolydisc_def (k : ℕ) (c₀ : Fin 4 → ℝ) :
    complexPolydisc k c₀ =
      {z : Fin 4 → ℂ | ∀ i : Fin 4, ‖z i - (c₀ i : ℂ)‖ ≤ deltaK k * ‖c₀‖} := by rfl

/-- Coordinatewise membership characterization of `complexPolydisc`. -/
@[simp, grind =]
theorem mem_complexPolydisc_iff {k : ℕ} {c₀ : Fin 4 → ℝ} {z : Fin 4 → ℂ} :
    z ∈ complexPolydisc k c₀ ↔ ∀ i : Fin 4, ‖z i - (c₀ i : ℂ)‖ ≤ deltaK k * ‖c₀‖ := by rfl

/-- Identification of `complexPolydisc k c₀` with
`Metric.closedBall (ofRealPi c₀) (deltaK k * ‖c₀‖)` in the sup norm on `Fin 4 → ℂ`. -/
theorem complexPolydisc_eq_closedBall (k : ℕ) (c₀ : Fin 4 → ℝ) :
    complexPolydisc k c₀ = Metric.closedBall (ofRealPi c₀) (deltaK k * ‖c₀‖) :=
  (closedBall_eq_polydisc (ofRealPi c₀)
    (mul_nonneg (deltaK_nonneg k) (norm_nonneg c₀))).symm

/-- Center membership `ofRealPi c₀ ∈ complexPolydisc k c₀`. -/
theorem ofRealPi_mem_complexPolydisc (k : ℕ) (c₀ : Fin 4 → ℝ) :
    ofRealPi c₀ ∈ complexPolydisc k c₀ := by
  rw [complexPolydisc_eq_closedBall]
  exact Metric.mem_closedBall_self (mul_nonneg (deltaK_nonneg k) (norm_nonneg c₀))

/-- Compactness of `complexPolydisc k c₀`. -/
theorem isCompact_complexPolydisc (k : ℕ) (c₀ : Fin 4 → ℝ) :
    IsCompact (complexPolydisc k c₀) := by
  rw [complexPolydisc_eq_closedBall]
  exact isCompact_closedBall _ _

/-- The interior of `complexPolydisc k c₀` for $k \ge 1$ and $\mathbf{c}_0 \neq 0$ is the open
sup-norm ball `Metric.ball (ofRealPi c₀) (deltaK k * ‖c₀‖)`. -/
theorem interior_complexPolydisc {k : ℕ} (hk : 1 ≤ k) {c₀ : Fin 4 → ℝ} (hc₀ : c₀ ≠ 0) :
    interior (complexPolydisc k c₀) = Metric.ball (ofRealPi c₀) (deltaK k * ‖c₀‖) := by
  rw [complexPolydisc_eq_closedBall]
  exact interior_closedBall (ofRealPi c₀)
    (mul_pos (deltaK_pos hk) (norm_pos_iff.mpr hc₀)).ne'

/-- Sup-norm bound $\|\mathbf{z}\|_\infty \le (1 + \delta_k) \|\mathbf{c}_0\|_\infty$ for
$\mathbf{z} \in \Delta_0$. -/
theorem norm_le_of_mem_complexPolydisc {k : ℕ} {c₀ : Fin 4 → ℝ} {z : Fin 4 → ℂ}
    (hz : z ∈ complexPolydisc k c₀) :
    ‖z‖ ≤ (1 + deltaK k) * ‖c₀‖ := by
  rw [complexPolydisc_eq_closedBall, Metric.mem_closedBall, dist_eq_norm] at hz
  calc
    ‖z‖ = ‖(z - ofRealPi c₀) + ofRealPi c₀‖ := by abel_nf
    _ ≤ ‖z - ofRealPi c₀‖ + ‖ofRealPi c₀‖ := norm_add_le _ _
    _ ≤ deltaK k * ‖c₀‖ + ‖c₀‖ := by rw [norm_ofRealPi]; linarith
    _ = (1 + deltaK k) * ‖c₀‖ := by ring

/-- Every real point $\mathbf{c} \in \mathbb{R}^4$ with `ofRealPi c ∈ complexPolydisc k c₀`
($k \ge 1$, $\mathbf{c}_0 \neq 0$) is nonzero. -/
theorem ne_zero_of_ofRealPi_mem_complexPolydisc {k : ℕ} (hk : 1 ≤ k)
    {c₀ c : Fin 4 → ℝ} (hc₀ : c₀ ≠ 0) (hc : ofRealPi c ∈ complexPolydisc k c₀) :
    c ≠ 0 := by
  intro rfl
  rw [complexPolydisc_eq_closedBall, Metric.mem_closedBall, ofRealPi_zero, dist_zero_left,
    norm_ofRealPi] at hc
  have hc₀_pos : 0 < ‖c₀‖ := norm_pos_iff.mpr hc₀
  have hδ : deltaK k ≤ 1 / 32 := deltaK_le hk
  nlinarith

end ParamsAndPolydisc

/-! ### Section 7.2: Complexified Gauge and Cut Height (`lem:cxgauge`) -/

section ComplexGauge

/-- Complexified even-power polynomial $P_k(\mathbf{z}) := \sum_{i=0}^{3} z_i^{2k}$. -/
def complexGaugePoly (k : ℕ) (z : Fin 4 → ℂ) : ℂ := ∑ i : Fin 4, z i ^ (2 * k)

/-- Definitional unfolding of `complexGaugePoly`. -/
theorem complexGaugePoly_def (k : ℕ) (z : Fin 4 → ℂ) :
    complexGaugePoly k z = ∑ i : Fin 4, z i ^ (2 * k) := by rfl

/-- Restriction of `complexGaugePoly k` to `ofRealPi` equals `(gaugePoly k c : ℂ)`. -/
@[simp, grind =]
theorem complexGaugePoly_ofRealPi (k : ℕ) (c : Fin 4 → ℝ) :
    complexGaugePoly k (ofRealPi c) = (gaugePoly k c : ℂ) := by
  simp [complexGaugePoly_def, gaugePoly_def]

/-- Entire complex differentiability of `complexGaugePoly k`. -/
@[fun_prop]
theorem differentiable_complexGaugePoly (k : ℕ) : Differentiable ℂ (complexGaugePoly k) := by
  rw [show complexGaugePoly k = fun z : Fin 4 → ℂ ↦ ∑ i : Fin 4, z i ^ (2 * k) from
    funext (complexGaugePoly_def k)]
  exact Differentiable.fun_sum fun i _ ↦ (differentiable_apply i).pow (2 * k)

/-- Entire complex analyticity of `complexGaugePoly k`. -/
theorem analyticOnNhd_complexGaugePoly (k : ℕ) :
    AnalyticOnNhd ℂ (complexGaugePoly k) Set.univ :=
  DifferentiableOn.analyticOnNhd_of_finiteDimensional
    (differentiable_complexGaugePoly k).differentiableOn isOpen_univ

/-- Explicit open neighborhood
$\{\mathbf{z} \in \mathbb{C}^4 :
  |P_k(\mathbf{z}) - P_k(\mathbf{c}_0)| < \frac{1}{2} P_k(\mathbf{c}_0)\}$
of `complexPolydisc k c₀` on which `complexGaugePoly k` stays strictly in the right half-plane. -/
noncomputable def complexPolydiscNhd (k : ℕ) (c₀ : Fin 4 → ℝ) : Set (Fin 4 → ℂ) :=
  {z : Fin 4 → ℂ | ‖complexGaugePoly k z - (gaugePoly k c₀ : ℂ)‖ < (1 / 2) * gaugePoly k c₀}

/-- Definitional unfolding of `complexPolydiscNhd`. -/
theorem complexPolydiscNhd_def (k : ℕ) (c₀ : Fin 4 → ℝ) :
    complexPolydiscNhd k c₀ =
      {z : Fin 4 → ℂ |
        ‖complexGaugePoly k z - (gaugePoly k c₀ : ℂ)‖ < (1 / 2) * gaugePoly k c₀} := by rfl

/-- Membership characterization of `complexPolydiscNhd`. -/
@[simp, grind =]
theorem mem_complexPolydiscNhd_iff {k : ℕ} {c₀ : Fin 4 → ℝ} {z : Fin 4 → ℂ} :
    z ∈ complexPolydiscNhd k c₀ ↔
      ‖complexGaugePoly k z - (gaugePoly k c₀ : ℂ)‖ < (1 / 2) * gaugePoly k c₀ := by rfl

/-- `complexPolydiscNhd k c₀` is open in $\mathbb{C}^4$. -/
theorem isOpen_complexPolydiscNhd (k : ℕ) (c₀ : Fin 4 → ℝ) :
    IsOpen (complexPolydiscNhd k c₀) :=
  isOpen_lt (((differentiable_complexGaugePoly k).continuous.sub continuous_const).norm)
    continuous_const

private lemma norm_pow_sub_pow_le_of_norm_le (a b : ℂ) {R : ℝ} (hR : 0 ≤ R)
    (ha : ‖a‖ ≤ R) (hb : ‖b‖ ≤ R) :
    ∀ n : ℕ, ‖a ^ n - b ^ n‖ ≤ (n : ℝ) * R ^ (n - 1) * ‖a - b‖
  | 0 => by simp
  | 1 => by simp
  | n + 2 => by
    have ih : ‖a ^ (n + 1) - b ^ (n + 1)‖ ≤ ((n + 1 : ℕ) : ℝ) * R ^ n * ‖a - b‖ := by
      simpa using norm_pow_sub_pow_le_of_norm_le a b hR ha hb (n + 1)
    have hsplit : a ^ (n + 2) - b ^ (n + 2) =
        a * (a ^ (n + 1) - b ^ (n + 1)) + (a - b) * b ^ (n + 1) := by
      ring
    rw [hsplit]
    calc
      ‖a * (a ^ (n + 1) - b ^ (n + 1)) + (a - b) * b ^ (n + 1)‖
          ≤ ‖a * (a ^ (n + 1) - b ^ (n + 1))‖ + ‖(a - b) * b ^ (n + 1)‖ := norm_add_le _ _
      _ = ‖a‖ * ‖a ^ (n + 1) - b ^ (n + 1)‖ + ‖a - b‖ * ‖b‖ ^ (n + 1) := by
          rw [norm_mul, norm_mul, norm_pow]
      _ ≤ R * (((n + 1 : ℕ) : ℝ) * R ^ n * ‖a - b‖) + ‖a - b‖ * R ^ (n + 1) := by
          gcongr
      _ = ((n + 2 : ℕ) : ℝ) * R ^ (n + 1) * ‖a - b‖ := by
          push_cast; rw [pow_succ']; ring

private lemma norm_pow_two_mul_le_gaugePoly (k : ℕ) (c₀ : Fin 4 → ℝ) :
    ‖c₀‖ ^ (2 * k) ≤ gaugePoly k c₀ := by
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i : Fin 4 ↦ ‖c₀ i‖₊)
  have hnorm : ‖c₀‖ = |c₀ i₀| := by
    rw [Pi.norm_def, congrArg NNReal.toReal hi₀, coe_nnNorm, Real.norm_eq_abs]
  have hci : |c₀ i₀| ^ (2 * k) = c₀ i₀ ^ (2 * k) := by rw [pow_mul, sq_abs, ← pow_mul]
  rw [hnorm, hci, gaugePoly_def]
  exact Finset.single_le_sum (f := fun j : Fin 4 ↦ c₀ j ^ (2 * k))
    (fun j _ ↦ by rw [pow_mul]; exact pow_nonneg (sq_nonneg (c₀ j)) k)
    (Finset.mem_univ i₀)

/-- Lemma `lem:cxgauge(a)` (perturbation bound): for $k \ge 1$, $\mathbf{c}_0 \in \mathbb{R}^4$,
and $\mathbf{z} \in \Delta_0$,
$\|P_k(\mathbf{z}) - P_k(\mathbf{c}_0)\| \le \frac{27}{100} P_k(\mathbf{c}_0)$. -/
theorem norm_complexGaugePoly_sub_le {k : ℕ} (hk : 1 ≤ k) (c₀ : Fin 4 → ℝ)
    {z : Fin 4 → ℂ} (hz : z ∈ complexPolydisc k c₀) :
    ‖complexGaugePoly k z - (gaugePoly k c₀ : ℂ)‖ ≤ (27 / 100) * gaugePoly k c₀ := by
  set t₀ : ℝ := ‖c₀‖
  set R : ℝ := (1 + deltaK k) * t₀
  have hR_nn : 0 ≤ R := mul_nonneg (by linarith [deltaK_nonneg k]) (norm_nonneg c₀)
  have hz_coord (i : Fin 4) : ‖z i‖ ≤ R :=
    (norm_le_pi_norm z i).trans (norm_le_of_mem_complexPolydisc hz)
  have hc_coord (i : Fin 4) : ‖(c₀ i : ℂ)‖ ≤ R := by
    rw [Complex.norm_real]
    exact (norm_le_pi_norm c₀ i).trans
      (le_mul_of_one_le_left (norm_nonneg c₀) (by linarith [deltaK_nonneg k]))
  have hsub_eq : complexGaugePoly k z - (gaugePoly k c₀ : ℂ) =
      ∑ i : Fin 4, (z i ^ (2 * k) - (c₀ i : ℂ) ^ (2 * k)) := by
    rw [complexGaugePoly_def, gaugePoly_def, Complex.ofReal_sum, ← Finset.sum_sub_distrib]
    simp
  have hcoord_diff (i : Fin 4) :
      ‖z i ^ (2 * k) - (c₀ i : ℂ) ^ (2 * k)‖ ≤
        ((2 * k : ℕ) : ℝ) * deltaK k * (1 + deltaK k) ^ (2 * k - 1) * t₀ ^ (2 * k) := by
    have h1 := norm_pow_sub_pow_le_of_norm_le (z i) (c₀ i : ℂ) hR_nn (hz_coord i) (hc_coord i)
      (2 * k)
    have h2 : ‖z i - (c₀ i : ℂ)‖ ≤ deltaK k * t₀ := mem_complexPolydisc_iff.mp hz i
    have htpow : t₀ ^ (2 * k - 1) * t₀ = t₀ ^ (2 * k) := by
      rw [← pow_succ, show 2 * k - 1 + 1 = 2 * k by omega]
    calc
      ‖z i ^ (2 * k) - (c₀ i : ℂ) ^ (2 * k)‖
          ≤ ((2 * k : ℕ) : ℝ) * R ^ (2 * k - 1) * ‖z i - (c₀ i : ℂ)‖ := h1
      _ ≤ ((2 * k : ℕ) : ℝ) * R ^ (2 * k - 1) * (deltaK k * t₀) := by gcongr
      _ = ((2 * k : ℕ) : ℝ) * deltaK k * (1 + deltaK k) ^ (2 * k - 1) *
            (t₀ ^ (2 * k - 1) * t₀) := by dsimp [R]; rw [mul_pow]; ring
      _ = ((2 * k : ℕ) : ℝ) * deltaK k * (1 + deltaK k) ^ (2 * k - 1) * t₀ ^ (2 * k) := by
          rw [htpow]
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have h8k : (4 : ℝ) * ((2 * k : ℕ) : ℝ) * deltaK k = 1 / 4 := by
    rw [deltaK_def]; push_cast; field_simp [hk_pos.ne']; ring
  have hexp16 : (1 + deltaK k) ^ (2 * k - 1) ≤ 16 / 15 := by
    have h1 : 1 + deltaK k ≤ Real.exp (deltaK k) := by
      linarith [Real.add_one_le_exp (deltaK k)]
    have hpow : (1 + deltaK k) ^ (2 * k - 1) ≤ Real.exp (((2 * k - 1 : ℕ) : ℝ) * deltaK k) := by
      calc
        (1 + deltaK k) ^ (2 * k - 1) ≤ (Real.exp (deltaK k)) ^ (2 * k - 1) :=
          pow_le_pow_left₀ (by linarith [deltaK_nonneg k]) h1 _
        _ = Real.exp (((2 * k - 1 : ℕ) : ℝ) * deltaK k) := (Real.exp_nat_mul _ _).symm
    have hexp_arg : ((2 * k - 1 : ℕ) : ℝ) * deltaK k ≤ 1 / 16 := by
      have hle_num : ((2 * k - 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by
        have : 2 * k - 1 ≤ 2 * k := Nat.sub_le _ _
        exact_mod_cast this
      calc
        ((2 * k - 1 : ℕ) : ℝ) * deltaK k
            ≤ (2 * (k : ℝ)) * (1 / (32 * (k : ℝ))) := by
              rw [deltaK_def]
              exact mul_le_mul_of_nonneg_right hle_num (by positivity)
        _ = 1 / 16 := by field_simp [hk_pos.ne']; ring
    have hexp_inv : (15 / 16 : ℝ) ≤ Real.exp (-1 / 16) := by
      linarith [Real.add_one_le_exp (-1 / 16 : ℝ)]
    have hexp_prod : Real.exp (-1 / 16 : ℝ) * Real.exp (1 / 16 : ℝ) = 1 := by
      rw [← Real.exp_add]; norm_num
    have hexp_16 : Real.exp (1 / 16 : ℝ) ≤ 16 / 15 := by
      have hmul := mul_le_mul_of_nonneg_right hexp_inv (Real.exp_pos (1 / 16 : ℝ)).le
      linarith
    exact hpow.trans ((Real.exp_le_exp.mpr hexp_arg).trans hexp_16)
  have ht_le_P : t₀ ^ (2 * k) ≤ gaugePoly k c₀ := norm_pow_two_mul_le_gaugePoly k c₀
  have hP_nn : 0 ≤ gaugePoly k c₀ := gaugePoly_nonneg k c₀
  rw [hsub_eq]
  calc
    ‖∑ i : Fin 4, (z i ^ (2 * k) - (c₀ i : ℂ) ^ (2 * k))‖
        ≤ ∑ i : Fin 4, ‖z i ^ (2 * k) - (c₀ i : ℂ) ^ (2 * k)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin 4,
          ((2 * k : ℕ) : ℝ) * deltaK k * (1 + deltaK k) ^ (2 * k - 1) * t₀ ^ (2 * k) :=
        Finset.sum_le_sum fun i _ ↦ hcoord_diff i
    _ = ((4 : ℝ) * ((2 * k : ℕ) : ℝ) * deltaK k) *
          (1 + deltaK k) ^ (2 * k - 1) * t₀ ^ (2 * k) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    _ = (1 / 4) * (1 + deltaK k) ^ (2 * k - 1) * t₀ ^ (2 * k) := by rw [h8k]
    _ ≤ (1 / 4) * (16 / 15) * gaugePoly k c₀ := by
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left hexp16 (by norm_num))
          ht_le_P (pow_nonneg (norm_nonneg c₀) _) (by norm_num)
    _ ≤ (27 / 100) * gaugePoly k c₀ := by nlinarith

/-- Inclusion `complexPolydisc k c₀ ⊆ complexPolydiscNhd k c₀` for $k \ge 1$ and
$\mathbf{c}_0 \neq 0$. -/
theorem complexPolydisc_subset_nhd {k : ℕ} (hk : 1 ≤ k) {c₀ : Fin 4 → ℝ} (hc₀ : c₀ ≠ 0) :
    complexPolydisc k c₀ ⊆ complexPolydiscNhd k c₀ := by
  intro z hz
  rw [mem_complexPolydiscNhd_iff]
  have hP : 0 < gaugePoly k c₀ := gaugePoly_pos hk hc₀
  linarith [norm_complexGaugePoly_sub_le hk c₀ hz]

/-- On `complexPolydiscNhd k c₀` ($k \ge 1$, $\mathbf{c}_0 \neq 0$),
$\mathrm{Re}\,P_k(\mathbf{z}) > \frac{1}{2} P_k(\mathbf{c}_0) > 0$. -/
theorem re_complexGaugePoly_gt_of_mem_nhd {k : ℕ} (hk : 1 ≤ k) {c₀ : Fin 4 → ℝ}
    (hc₀ : c₀ ≠ 0) {z : Fin 4 → ℂ} (hz : z ∈ complexPolydiscNhd k c₀) :
    (1 / 2) * gaugePoly k c₀ < (complexGaugePoly k z).re := by
  rw [mem_complexPolydiscNhd_iff] at hz
  have hre : -‖complexGaugePoly k z - (gaugePoly k c₀ : ℂ)‖ ≤
      (complexGaugePoly k z - (gaugePoly k c₀ : ℂ)).re :=
    neg_le_of_abs_le (Complex.abs_re_le_norm _)
  simp only [Complex.sub_re, Complex.ofReal_re] at hre
  have hP : 0 < gaugePoly k c₀ := gaugePoly_pos hk hc₀
  linarith

/-- On `complexPolydiscNhd k c₀` ($k \ge 1$, $\mathbf{c}_0 \neq 0$),
$P_k(\mathbf{z}) \in \mathbb{C} \setminus (-\infty, 0]$. -/
theorem complexGaugePoly_mem_slitPlane_of_mem_nhd {k : ℕ} (hk : 1 ≤ k) {c₀ : Fin 4 → ℝ}
    (hc₀ : c₀ ≠ 0) {z : Fin 4 → ℂ} (hz : z ∈ complexPolydiscNhd k c₀) :
    complexGaugePoly k z ∈ Complex.slitPlane := by
  rw [Complex.slitPlane_eq_union]
  exact Or.inl ((mul_pos (by norm_num) (gaugePoly_pos hk hc₀)).trans
    (re_complexGaugePoly_gt_of_mem_nhd hk hc₀ hz))

/-- Sharp real-part lower bound $\frac{73}{100} P_k(\mathbf{c}_0) \le \mathrm{Re}\,P_k(\mathbf{z})$
on $\Delta_0$ (Remark `rem:notoptimal`). -/
theorem re_complexGaugePoly_ge {k : ℕ} (hk : 1 ≤ k) (c₀ : Fin 4 → ℝ)
    {z : Fin 4 → ℂ} (hz : z ∈ complexPolydisc k c₀) :
    (73 / 100) * gaugePoly k c₀ ≤ (complexGaugePoly k z).re := by
  have hsub := norm_complexGaugePoly_sub_le hk c₀ hz
  have hre : -‖complexGaugePoly k z - (gaugePoly k c₀ : ℂ)‖ ≤
      (complexGaugePoly k z - (gaugePoly k c₀ : ℂ)).re :=
    neg_le_of_abs_le (Complex.abs_re_le_norm _)
  simp only [Complex.sub_re, Complex.ofReal_re] at hre
  linarith

/-- Lemma `lem:cxgauge(a)` (slit-plane membership): for $k \ge 1$, $\mathbf{c}_0 \neq 0$, and
$\mathbf{z} \in \Delta_0$, $P_k(\mathbf{z}) \in \mathbb{C} \setminus (-\infty, 0]$. -/
theorem complexGaugePoly_mem_slitPlane {k : ℕ} (hk : 1 ≤ k) {c₀ : Fin 4 → ℝ} (hc₀ : c₀ ≠ 0)
    {z : Fin 4 → ℂ} (hz : z ∈ complexPolydisc k c₀) :
    complexGaugePoly k z ∈ Complex.slitPlane :=
  complexGaugePoly_mem_slitPlane_of_mem_nhd hk hc₀ (complexPolydisc_subset_nhd hk hc₀ hz)

/-- Numerical comparison $\arcsin(27 / 100) < \pi / 6$. -/
theorem arcsin_27_div_100_lt_pi_div_six : Real.arcsin (27 / 100) < Real.pi / 6 := by
  have hsin : Real.arcsin (1 / 2) = Real.pi / 6 := by
    rw [← Real.sin_pi_div_six]
    exact Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  rw [← hsin]
  exact Real.arcsin_lt_arcsin (by norm_num) (by norm_num) (by norm_num)

/-- Lemma `lem:cxgauge(a)` (argument bound): for $k \ge 1$, $\mathbf{c}_0 \neq 0$, and
$\mathbf{z} \in \Delta_0$, $|\arg P_k(\mathbf{z})| \le \arcsin(27 / 100)$. -/
theorem abs_arg_complexGaugePoly_le {k : ℕ} (hk : 1 ≤ k) {c₀ : Fin 4 → ℝ} (hc₀ : c₀ ≠ 0)
    {z : Fin 4 → ℂ} (hz : z ∈ complexPolydisc k c₀) :
    |(complexGaugePoly k z).arg| ≤ Real.arcsin (27 / 100) := by
  set w : ℂ := complexGaugePoly k z
  set P₀ : ℝ := gaugePoly k c₀
  have hP₀ : 0 < P₀ := gaugePoly_pos hk hc₀
  have hw_re : 0 < w.re :=
    (mul_pos (by norm_num) hP₀).trans_le (re_complexGaugePoly_ge hk c₀ hz)
  have hw_ne : w ≠ 0 := fun h0 ↦ by simp [h0] at hw_re
  have hw_norm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  have hdist : ‖w - (P₀ : ℂ)‖ ≤ (27 / 100) * P₀ := norm_complexGaugePoly_sub_le hk c₀ hz
  have hdist_sq : (w.re - P₀) ^ 2 + w.im ^ 2 ≤ ((27 / 100) * P₀) ^ 2 := by
    have hsq : ‖w - (P₀ : ℂ)‖ ^ 2 ≤ ((27 / 100) * P₀) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hdist 2
    rwa [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.ofReal_re,
      Complex.sub_im, Complex.ofReal_im, sub_zero, ← sq, ← sq] at hsq
  have him_sq : w.im ^ 2 ≤ ((27 / 100) * ‖w‖) ^ 2 := by
    have hnorm_sq : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq]
    have hid : ((27 / 100) * ‖w‖) ^ 2 - w.im ^ 2 =
        (w.re - (1 - (27 / 100) ^ 2) * P₀) ^ 2 +
          (1 - (27 / 100) ^ 2) * (((27 / 100) * P₀) ^ 2 - ((w.re - P₀) ^ 2 + w.im ^ 2)) := by
      rw [mul_pow, hnorm_sq]; ring
    nlinarith [sq_nonneg (w.re - (1 - (27 / 100) ^ 2) * P₀)]
  have him_le : |w.im| ≤ (27 / 100) * ‖w‖ := by
    have h1 : √(w.im ^ 2) ≤ √(((27 / 100) * ‖w‖) ^ 2) := Real.sqrt_le_sqrt him_sq
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by positivity)] at h1
  have hsin_le : |Real.sin w.arg| ≤ 27 / 100 := by
    rw [Complex.sin_arg, abs_div, abs_of_pos hw_norm_pos, div_le_iff₀ hw_norm_pos]
    exact him_le
  have harg_le_pi2 : |w.arg| ≤ Real.pi / 2 := Complex.abs_arg_le_pi_div_two_iff.mpr hw_re.le
  have hsin_abs : Real.sin |w.arg| = |Real.sin w.arg| := by
    rcases le_or_gt 0 w.arg with h0 | h0
    · rw [abs_of_nonneg h0, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h0
        (by linarith [abs_of_nonneg h0, Real.pi_pos]))]
    · have hneg : -w.arg ≤ Real.pi := by
        rw [abs_of_neg h0] at harg_le_pi2; linarith [Real.pi_pos]
      have hsin_nn : 0 ≤ Real.sin (-w.arg) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) hneg
      have hsin_neg : Real.sin w.arg ≤ 0 := by
        rw [Real.sin_neg] at hsin_nn; linarith
      rw [abs_of_neg h0, Real.sin_neg, abs_of_nonpos hsin_neg]
  have harcsin_id : Real.arcsin (Real.sin |w.arg|) = |w.arg| :=
    Real.arcsin_sin (by linarith [abs_nonneg w.arg, Real.pi_pos]) harg_le_pi2
  rw [← harcsin_id, hsin_abs]
  exact Real.arcsin_le_arcsin hsin_le

/-- Two-sided modulus bounds $\frac{73}{100} P_k(\mathbf{c}_0) \le \|P_k(\mathbf{z})\| \le
\frac{127}{100} P_k(\mathbf{c}_0)$ on $\Delta_0$. -/
theorem norm_complexGaugePoly_bounds {k : ℕ} (hk : 1 ≤ k) (c₀ : Fin 4 → ℝ)
    {z : Fin 4 → ℂ} (hz : z ∈ complexPolydisc k c₀) :
    (73 / 100) * gaugePoly k c₀ ≤ ‖complexGaugePoly k z‖ ∧
      ‖complexGaugePoly k z‖ ≤ (127 / 100) * gaugePoly k c₀ := by
  refine ⟨(re_complexGaugePoly_ge hk c₀ hz).trans ((le_abs_self _).trans
    (Complex.abs_re_le_norm _)), ?_⟩
  have hsub := norm_complexGaugePoly_sub_le hk c₀ hz
  have hP_nn : 0 ≤ gaugePoly k c₀ := gaugePoly_nonneg k c₀
  calc
    ‖complexGaugePoly k z‖
        = ‖(complexGaugePoly k z - (gaugePoly k c₀ : ℂ)) + (gaugePoly k c₀ : ℂ)‖ := by ring_nf
    _ ≤ ‖complexGaugePoly k z - (gaugePoly k c₀ : ℂ)‖ + ‖(gaugePoly k c₀ : ℂ)‖ :=
        norm_add_le _ _
    _ ≤ (27 / 100) * gaugePoly k c₀ + gaugePoly k c₀ := by
        rw [Complex.norm_real, Real.norm_of_nonneg hP_nn]; linarith
    _ = (127 / 100) * gaugePoly k c₀ := by ring

/-- Complexified gauge
$\nu_k(\mathbf{z}) := \exp\big(\frac{1}{2k} \mathrm{Log}\,P_k(\mathbf{z})\big)$ on
$\mathbb{C}^4$. -/
noncomputable def complexGauge (k : ℕ) (z : Fin 4 → ℂ) : ℂ :=
  Complex.exp ((1 / (2 * (k : ℂ))) * Complex.log (complexGaugePoly k z))

/-- Definitional unfolding of `complexGauge`. -/
theorem complexGauge_def (k : ℕ) (z : Fin 4 → ℂ) :
    complexGauge k z =
      Complex.exp ((1 / (2 * (k : ℂ))) * Complex.log (complexGaugePoly k z)) := by rfl

/-- Nonvanishing of `complexGauge k z` for all $k$ and $\mathbf{z}$. -/
theorem complexGauge_ne_zero (k : ℕ) (z : Fin 4 → ℂ) : complexGauge k z ≠ 0 :=
  Complex.exp_ne_zero _

/-- Lemma `lem:cxgauge(b)` (holomorphy): `complexGauge k` is complex-differentiable on the open
neighborhood `complexPolydiscNhd k c₀` of $\Delta_0$ for $k \ge 1$ and $\mathbf{c}_0 \neq 0$. -/
theorem differentiableOn_complexGauge {k : ℕ} (hk : 1 ≤ k) {c₀ : Fin 4 → ℝ} (hc₀ : c₀ ≠ 0) :
    DifferentiableOn ℂ (complexGauge k) (complexPolydiscNhd k c₀) := by
  intro z hz
  have hslit := complexGaugePoly_mem_slitPlane_of_mem_nhd hk hc₀ hz
  have hlog : DifferentiableAt ℂ (fun w ↦ Complex.log (complexGaugePoly k w)) z :=
    (Complex.differentiableAt_log hslit).comp z (differentiable_complexGaugePoly k z)
  have hexp : DifferentiableAt ℂ
      (fun w ↦ Complex.exp ((1 / (2 * (k : ℂ))) * Complex.log (complexGaugePoly k w))) z :=
    Complex.differentiable_exp.differentiableAt.comp z (hlog.const_mul _)
  exact hexp.differentiableWithinAt

/-- Lemma `lem:cxgauge(b)` (complex analyticity): `complexGauge k` is `AnalyticOnNhd ℂ` on
`complexPolydiscNhd k c₀` for $k \ge 1$ and $\mathbf{c}_0 \neq 0$. -/
theorem analyticOnNhd_complexGauge {k : ℕ} (hk : 1 ≤ k) {c₀ : Fin 4 → ℝ} (hc₀ : c₀ ≠ 0) :
    AnalyticOnNhd ℂ (complexGauge k) (complexPolydiscNhd k c₀) :=
  DifferentiableOn.analyticOnNhd_of_finiteDimensional (differentiableOn_complexGauge hk hc₀)
    (isOpen_complexPolydiscNhd k c₀)

/-- Lemma `lem:cxgauge(b)` (real-slice compatibility): for $k \ge 1$ and $\mathbf{c} \neq 0$,
`complexGauge k (ofRealPi c) = (gauge k c : ℂ)`. -/
theorem complexGauge_ofRealPi {k : ℕ} (hk : 1 ≤ k) {c : Fin 4 → ℝ} (hc : c ≠ 0) :
    complexGauge k (ofRealPi c) = (gauge k c : ℂ) := by
  have hP : 0 < gaugePoly k c := gaugePoly_pos hk hc
  rw [complexGauge_def, complexGaugePoly_ofRealPi, ← Complex.ofReal_log hP.le, gauge_def,
    Real.rpow_def_of_pos hP]
  have hcast : (1 / (2 * (k : ℂ))) * (Real.log (gaugePoly k c) : ℂ) =
      ((Real.log (gaugePoly k c) * ((1 : ℝ) / (2 * (k : ℝ))) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hcast, Complex.ofReal_exp]

/-- Real-slice compatibility of `complexGauge k` on $\Delta_0 \cap \mathbb{R}^4$. -/
theorem complexGauge_ofRealPi_of_mem {k : ℕ} (hk : 1 ≤ k) {c₀ c : Fin 4 → ℝ} (hc₀ : c₀ ≠ 0)
    (hc : ofRealPi c ∈ complexPolydisc k c₀) :
    complexGauge k (ofRealPi c) = (gauge k c : ℂ) :=
  complexGauge_ofRealPi hk (ne_zero_of_ofRealPi_mem_complexPolydisc hk hc₀ hc)

private lemma log_factor_re_im (k : ℕ) (w : ℂ) :
    (((1 / (2 * (k : ℂ))) * Complex.log w).re = (1 / (2 * (k : ℝ))) * Real.log ‖w‖) ∧
      (((1 / (2 * (k : ℂ))) * Complex.log w).im = (1 / (2 * (k : ℝ))) * w.arg) := by
  have hcoeff : (1 / (2 * (k : ℂ))) = ((1 / (2 * (k : ℝ)) : ℝ) : ℂ) := by push_cast; rfl
  rw [hcoeff, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.log_re, Complex.log_im]
  exact ⟨rfl, rfl⟩

/-- Exact modulus formula `‖complexGauge k z‖ = ‖complexGaugePoly k z‖ ^ (1 / (2 * k))` whenever
`complexGaugePoly k z ≠ 0`. -/
theorem norm_complexGauge_eq {k : ℕ} {z : Fin 4 → ℂ} (hw : complexGaugePoly k z ≠ 0) :
    ‖complexGauge k z‖ = ‖complexGaugePoly k z‖ ^ ((1 : ℝ) / (2 * (k : ℝ))) := by
  rw [complexGauge_def, Complex.norm_exp, (log_factor_re_im k _).1,
    Real.rpow_def_of_pos (norm_pos_iff.mpr hw), mul_comm]

/-- Lemma `lem:cxgauge(b)` (argument bound): for $k \ge 1$, $\mathbf{c}_0 \neq 0$, and
$\mathbf{z} \in \Delta_0$,
$|\arg \nu_k(\mathbf{z})| \le \frac{\pi}{12 k} \le \frac{\pi}{12}$. -/
theorem abs_arg_complexGauge_le {k : ℕ} (hk : 1 ≤ k) {c₀ : Fin 4 → ℝ} (hc₀ : c₀ ≠ 0)
    {z : Fin 4 → ℂ} (hz : z ∈ complexPolydisc k c₀) :
    |(complexGauge k z).arg| ≤ Real.pi / (12 * (k : ℝ)) ∧
      Real.pi / (12 * (k : ℝ)) ≤ Real.pi / 12 := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
  have hpi_step : Real.pi / (12 * (k : ℝ)) ≤ Real.pi / 12 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith)
  refine ⟨?_, hpi_step⟩
  have hargP : |(complexGaugePoly k z).arg| ≤ Real.pi / 6 :=
    (abs_arg_complexGaugePoly_le hk hc₀ hz).trans arcsin_27_div_100_lt_pi_div_six.le
  set u : ℂ := (1 / (2 * (k : ℂ))) * Complex.log (complexGaugePoly k z)
  have hu_im : u.im = (1 / (2 * (k : ℝ))) * (complexGaugePoly k z).arg :=
    (log_factor_re_im k _).2
  have hu_abs : |u.im| ≤ Real.pi / (12 * (k : ℝ)) := by
    rw [hu_im, abs_mul, abs_of_pos (by positivity)]
    calc
      (1 / (2 * (k : ℝ))) * |(complexGaugePoly k z).arg|
          ≤ (1 / (2 * (k : ℝ))) * (Real.pi / 6) := by gcongr
      _ = Real.pi / (12 * (k : ℝ)) := by ring
  have hu_ioc : u.im ∈ Set.Ioc (-Real.pi) Real.pi := by
    have h12 : Real.pi / (12 * (k : ℝ)) ≤ Real.pi / 12 := hpi_step
    rw [abs_le] at hu_abs
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have harg_exp : (Complex.exp u).arg = u.im := by
    have hexp_eq : Complex.exp u =
        (Real.exp u.re : ℂ) * (Complex.cos u.im + Complex.sin u.im * Complex.I) := by
      rw [← Complex.exp_mul_I, Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
    rw [hexp_eq]
    exact Complex.arg_mul_cos_add_sin_mul_I (Real.exp_pos u.re) hu_ioc
  rw [complexGauge_def, harg_exp]
  exact hu_abs

/-- Lemma `lem:cxgauge(b)` (two-sided modulus bounds): for $k \ge 1$, $\mathbf{c}_0 \neq 0$, and
$\mathbf{z} \in \Delta_0$,
$2^{-1/(2k)} \nu_k(\mathbf{c}_0) \le \|\nu_k(\mathbf{z})\| \le 2^{1/(2k)} \nu_k(\mathbf{c}_0)$. -/
theorem norm_complexGauge_bounds {k : ℕ} (hk : 1 ≤ k) {c₀ : Fin 4 → ℝ} (hc₀ : c₀ ≠ 0)
    {z : Fin 4 → ℂ} (hz : z ∈ complexPolydisc k c₀) :
    (2 : ℝ) ^ (-(1 : ℝ) / (2 * (k : ℝ))) * gauge k c₀ ≤ ‖complexGauge k z‖ ∧
      ‖complexGauge k z‖ ≤ (2 : ℝ) ^ (1 / (2 * (k : ℝ))) * gauge k c₀ := by
  have hw_ne : complexGaugePoly k z ≠ 0 :=
    Complex.slitPlane_ne_zero (complexGaugePoly_mem_slitPlane hk hc₀ hz)
  rw [norm_complexGauge_eq hw_ne, gauge_def]
  obtain ⟨hlowP, hhighP⟩ := norm_complexGaugePoly_bounds hk c₀ hz
  have hP₀ : 0 < gaugePoly k c₀ := gaugePoly_pos hk hc₀
  set α : ℝ := (1 : ℝ) / (2 * (k : ℝ))
  have hα_nn : 0 ≤ α := by dsimp [α]; positivity
  have hhalf_rpow : ((1 / 2 : ℝ) * gaugePoly k c₀) ^ α =
      (2 : ℝ) ^ (-(1 : ℝ) / (2 * (k : ℝ))) * (gaugePoly k c₀) ^ α := by
    rw [Real.mul_rpow (by norm_num) hP₀.le, one_div, Real.inv_rpow (by norm_num),
      ← Real.rpow_neg (by norm_num)]
    dsimp [α]; rw [neg_div]
  have htwo_rpow : (2 * gaugePoly k c₀) ^ α =
      (2 : ℝ) ^ (1 / (2 * (k : ℝ))) * (gaugePoly k c₀) ^ α :=
    Real.mul_rpow (by norm_num) hP₀.le
  refine ⟨?_, ?_⟩
  · rw [← hhalf_rpow]
    exact Real.rpow_le_rpow (by positivity) (by linarith) hα_nn
  · rw [← htwo_rpow]
    exact Real.rpow_le_rpow (norm_nonneg _) (by linarith) hα_nn

/-- Complexified cut height $T(\mathbf{z}) := \frac{\vartheta}{C \, \nu_k(\mathbf{z})}$. -/
noncomputable def complexCutHeight (C : ℝ) (k : ℕ) (θ : ℝ) (z : Fin 4 → ℂ) : ℂ :=
  (θ : ℂ) / ((C : ℂ) * complexGauge k z)

/-- Definitional unfolding of `complexCutHeight`. -/
theorem complexCutHeight_def (C : ℝ) (k : ℕ) (θ : ℝ) (z : Fin 4 → ℂ) :
    complexCutHeight C k θ z = (θ : ℂ) / ((C : ℂ) * complexGauge k z) := by rfl

/-- Exponential representation of `complexCutHeight` as $(\vartheta / C) \exp(-u)$. -/
private lemma complexCutHeight_eq_mul_exp_neg (C : ℝ) (k : ℕ) (θ : ℝ) (z : Fin 4 → ℂ) :
    complexCutHeight C k θ z =
      ((θ / C : ℝ) : ℂ) *
        Complex.exp (-((1 / (2 * (k : ℂ))) * Complex.log (complexGaugePoly k z))) := by
  rw [complexCutHeight_def, complexGauge_def, Complex.exp_neg, Complex.ofReal_div]
  ring

/-- Lemma `lem:cxgauge(c)` (holomorphy): for $C \neq 0$, $k \ge 1$, and $\mathbf{c}_0 \neq 0$,
`complexCutHeight C k θ` is complex-differentiable on `complexPolydiscNhd k c₀`. -/
theorem differentiableOn_complexCutHeight {C : ℝ} (hC : C ≠ 0) {k : ℕ} (hk : 1 ≤ k)
    (θ : ℝ) {c₀ : Fin 4 → ℝ} (hc₀ : c₀ ≠ 0) :
    DifferentiableOn ℂ (complexCutHeight C k θ) (complexPolydiscNhd k c₀) := by
  rw [show complexCutHeight C k θ = fun z ↦ (θ : ℂ) / ((C : ℂ) * complexGauge k z) from
    funext (complexCutHeight_def C k θ)]
  intro z hz
  have hg : DifferentiableWithinAt ℂ (complexGauge k) (complexPolydiscNhd k c₀) z :=
    differentiableOn_complexGauge hk hc₀ z hz
  have hne : (C : ℂ) * complexGauge k z ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hC) (complexGauge_ne_zero k z)
  exact ((differentiableAt_const (θ : ℂ)).div differentiableAt_id hne).comp_differentiableWithinAt
    z (hg.const_mul (C : ℂ))

/-- Lemma `lem:cxgauge(c)` (complex analyticity): for $C \neq 0$, $k \ge 1$, and
$\mathbf{c}_0 \neq 0$, `complexCutHeight C k θ` is `AnalyticOnNhd ℂ` on
`complexPolydiscNhd k c₀`. -/
theorem analyticOnNhd_complexCutHeight {C : ℝ} (hC : C ≠ 0) {k : ℕ} (hk : 1 ≤ k)
    (θ : ℝ) {c₀ : Fin 4 → ℝ} (hc₀ : c₀ ≠ 0) :
    AnalyticOnNhd ℂ (complexCutHeight C k θ) (complexPolydiscNhd k c₀) :=
  DifferentiableOn.analyticOnNhd_of_finiteDimensional
    (differentiableOn_complexCutHeight hC hk θ hc₀) (isOpen_complexPolydiscNhd k c₀)

/-- Real-slice compatibility `complexCutHeight C k θ (ofRealPi c) = (cutHeight C k θ c : ℂ)` for
$k \ge 1$ and $\mathbf{c} \neq 0$. -/
theorem complexCutHeight_ofRealPi (C : ℝ) {k : ℕ} (hk : 1 ≤ k) (θ : ℝ)
    {c : Fin 4 → ℝ} (hc : c ≠ 0) :
    complexCutHeight C k θ (ofRealPi c) = (cutHeight C k θ c : ℂ) := by
  rw [complexCutHeight_def, complexGauge_ofRealPi hk hc, cutHeight_def]
  push_cast; rfl

/-- Real-slice compatibility of `complexCutHeight` on $\Delta_0 \cap \mathbb{R}^4$. -/
theorem complexCutHeight_ofRealPi_of_mem (C : ℝ) {k : ℕ} (hk : 1 ≤ k) (θ : ℝ)
    {c₀ c : Fin 4 → ℝ} (hc₀ : c₀ ≠ 0) (hc : ofRealPi c ∈ complexPolydisc k c₀) :
    complexCutHeight C k θ (ofRealPi c) = (cutHeight C k θ c : ℂ) :=
  complexCutHeight_ofRealPi C hk θ (ne_zero_of_ofRealPi_mem_complexPolydisc hk hc₀ hc)

/-- Lemma `lem:cxgauge(c)` (sector real-part bound): for $C > 0$, $k \ge 1$, $\vartheta \ge 0$,
$\mathbf{c}_0 \neq 0$, and $\mathbf{z} \in \Delta_0$,
$\kappa_0 \|T(\mathbf{z})\| \le \mathrm{Re}\,T(\mathbf{z})$. -/
theorem kappaZero_mul_norm_le_re_complexCutHeight {C : ℝ} (hC : 0 < C) {k : ℕ} (hk : 1 ≤ k)
    {θ : ℝ} (hθ : 0 ≤ θ) {c₀ : Fin 4 → ℝ} (hc₀ : c₀ ≠ 0)
    {z : Fin 4 → ℂ} (hz : z ∈ complexPolydisc k c₀) :
    kappaZero * ‖complexCutHeight C k θ z‖ ≤ (complexCutHeight C k θ z).re := by
  set u : ℂ := (1 / (2 * (k : ℂ))) * Complex.log (complexGaugePoly k z)
  have hargP : |(complexGaugePoly k z).arg| ≤ Real.pi / 6 :=
    (abs_arg_complexGaugePoly_le hk hc₀ hz).trans arcsin_27_div_100_lt_pi_div_six.le
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
  have hu_abs : |u.im| ≤ Real.pi / 12 := by
    rw [(log_factor_re_im k _).2, abs_mul, abs_of_pos (by positivity)]
    calc
      (1 / (2 * (k : ℝ))) * |(complexGaugePoly k z).arg|
          ≤ (1 / (2 * (k : ℝ))) * (Real.pi / 6) := by gcongr
      _ = Real.pi / (12 * (k : ℝ)) := by ring
      _ ≤ Real.pi / 12 := div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith)
  have hcos_ge : kappaZero ≤ Real.cos (-u.im) := by
    rw [Real.cos_neg, ← Real.cos_abs, kappaZero_def]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hu_abs
  have hθC_nn : 0 ≤ θ / C := div_nonneg hθ hC.le
  have hre : (complexCutHeight C k θ z).re =
      (θ / C) * Real.exp (-u.re) * Real.cos (-u.im) := by
    rw [complexCutHeight_eq_mul_exp_neg, Complex.re_ofReal_mul, Complex.exp_re, Complex.neg_re,
      Complex.neg_im, mul_assoc]
  have hnorm : ‖complexCutHeight C k θ z‖ = (θ / C) * Real.exp (-u.re) := by
    rw [complexCutHeight_eq_mul_exp_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hθC_nn,
      Complex.norm_exp, Complex.neg_re]
  rw [hre, hnorm, mul_comm kappaZero]
  exact mul_le_mul_of_nonneg_left hcos_ge (by positivity)

/-- Lemma `lem:cxgauge(c)` (two-sided modulus bounds): for $C > 0$, $k \ge 1$, $\vartheta \ge 0$,
$\mathbf{c}_0 \neq 0$, and $\mathbf{z} \in \Delta_0$,
$2^{-1/(2k)} T(\mathbf{c}_0) \le \|T(\mathbf{z})\| \le 2^{1/(2k)} T(\mathbf{c}_0)$. -/
theorem norm_complexCutHeight_bounds {C : ℝ} (hC : 0 < C) {k : ℕ} (hk : 1 ≤ k)
    {θ : ℝ} (hθ : 0 ≤ θ) {c₀ : Fin 4 → ℝ} (hc₀ : c₀ ≠ 0)
    {z : Fin 4 → ℂ} (hz : z ∈ complexPolydisc k c₀) :
    (2 : ℝ) ^ (-(1 : ℝ) / (2 * (k : ℝ))) * cutHeight C k θ c₀ ≤
        ‖complexCutHeight C k θ z‖ ∧
      ‖complexCutHeight C k θ z‖ ≤
        (2 : ℝ) ^ (1 / (2 * (k : ℝ))) * cutHeight C k θ c₀ := by
  obtain ⟨hlow, hhigh⟩ := norm_complexGauge_bounds hk hc₀ hz
  have hg₀ : 0 < gauge k c₀ := gauge_pos hk hc₀
  have hnorm_eq : ‖complexCutHeight C k θ z‖ = θ / (C * ‖complexGauge k z‖) := by
    rw [complexCutHeight_def, norm_div, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hθ, Real.norm_of_nonneg hC.le]
  rw [hnorm_eq, cutHeight_def]
  have hrpow_inv : ((2 : ℝ) ^ (1 / (2 * (k : ℝ))))⁻¹ =
      (2 : ℝ) ^ (-(1 : ℝ) / (2 * (k : ℝ))) := by
    rw [neg_div, Real.rpow_neg (by norm_num)]
  have hrpow_inv' : ((2 : ℝ) ^ (-(1 : ℝ) / (2 * (k : ℝ))))⁻¹ =
      (2 : ℝ) ^ (1 / (2 * (k : ℝ))) := by
    rw [neg_div, Real.rpow_neg (by norm_num), inv_inv]
  have hnu_pos : 0 < ‖complexGauge k z‖ :=
    (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hg₀).trans_le hlow
  refine ⟨?_, ?_⟩
  · calc
      (2 : ℝ) ^ (-(1 : ℝ) / (2 * (k : ℝ))) * (θ / (C * gauge k c₀))
          = θ / (C * ((2 : ℝ) ^ (1 / (2 * (k : ℝ))) * gauge k c₀)) := by
            rw [← hrpow_inv]; ring
      _ ≤ θ / (C * ‖complexGauge k z‖) :=
          div_le_div_of_nonneg_left hθ (mul_pos hC hnu_pos)
            (mul_le_mul_of_nonneg_left hhigh hC.le)
  · calc
      θ / (C * ‖complexGauge k z‖)
          ≤ θ / (C * ((2 : ℝ) ^ (-(1 : ℝ) / (2 * (k : ℝ))) * gauge k c₀)) :=
            div_le_div_of_nonneg_left hθ
              (mul_pos hC (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hg₀))
              (mul_le_mul_of_nonneg_left hlow hC.le)
      _ = (2 : ℝ) ^ (1 / (2 * (k : ℝ))) * (θ / (C * gauge k c₀)) := by
          rw [← hrpow_inv']; ring

/-- Lemma `lem:cxgauge(c)` (polydisc product bound): for admissible $(k, \vartheta)$, $C > 0$,
$\mathbf{c}_0 \neq 0$, and $\mathbf{z} \in \Delta_0$,
$C \|\mathbf{z}\|_\infty \|T(\mathbf{z})\| \le \vartheta^* < 1$. -/
theorem mul_norm_mul_norm_complexCutHeight_le (p : AdmissibleParams) {C : ℝ} (hC : 0 < C)
    {c₀ : Fin 4 → ℝ} (hc₀ : c₀ ≠ 0) {z : Fin 4 → ℂ} (hz : z ∈ complexPolydisc p.k c₀) :
    C * ‖z‖ * ‖complexCutHeight C p.k p.θ z‖ ≤ p.thetaStar ∧
      C * ‖z‖ * ‖complexCutHeight C p.k p.θ z‖ < 1 := by
  have hz_norm := norm_le_of_mem_complexPolydisc hz
  have hT_norm := (norm_complexCutHeight_bounds hC p.hk p.hθ₀.le hc₀ hz).2
  have hc₀_T := mul_norm_mul_cutHeight_le hC p.hk p.hθ₀.le c₀
  have hle : C * ‖z‖ * ‖complexCutHeight C p.k p.θ z‖ ≤ p.thetaStar := by
    calc
      C * ‖z‖ * ‖complexCutHeight C p.k p.θ z‖
          ≤ C * ((1 + deltaK p.k) * ‖c₀‖) *
              ((2 : ℝ) ^ (1 / (2 * (p.k : ℝ))) * cutHeight C p.k p.θ c₀) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hz_norm hC.le) hT_norm
              (norm_nonneg _) (mul_nonneg hC.le
                (mul_nonneg (by linarith [deltaK_nonneg p.k]) (norm_nonneg c₀)))
      _ = (1 + deltaK p.k) * (2 : ℝ) ^ (1 / (2 * (p.k : ℝ))) *
            (C * ‖c₀‖ * cutHeight C p.k p.θ c₀) := by ring
      _ ≤ (1 + deltaK p.k) * (2 : ℝ) ^ (1 / (2 * (p.k : ℝ))) * p.θ :=
          mul_le_mul_of_nonneg_left hc₀_T
            (mul_nonneg (by linarith [deltaK_nonneg p.k])
              (Real.rpow_nonneg (by norm_num) _))
      _ = p.thetaStar := (thetaStar_eq_deltaK p).symm
  exact ⟨hle, hle.trans_lt p.thetaStar_lt_one⟩

/-- Remark `rem:notoptimal` (sharp modulus bounds on $\nu_k(\mathbf{z})$): for $k \ge 1$,
$\mathbf{c}_0 \neq 0$, and $\mathbf{z} \in \Delta_0$,
$(73 / 100)^{1/(2k)} \nu_k(\mathbf{c}_0) \le \|\nu_k(\mathbf{z})\| \le
(127 / 100)^{1/(2k)} \nu_k(\mathbf{c}_0)$. -/
theorem norm_complexGauge_bounds_sharp {k : ℕ} (hk : 1 ≤ k) {c₀ : Fin 4 → ℝ} (hc₀ : c₀ ≠ 0)
    {z : Fin 4 → ℂ} (hz : z ∈ complexPolydisc k c₀) :
    (73 / 100 : ℝ) ^ (1 / (2 * (k : ℝ))) * gauge k c₀ ≤ ‖complexGauge k z‖ ∧
      ‖complexGauge k z‖ ≤ (127 / 100 : ℝ) ^ (1 / (2 * (k : ℝ))) * gauge k c₀ := by
  have hw_ne : complexGaugePoly k z ≠ 0 :=
    Complex.slitPlane_ne_zero (complexGaugePoly_mem_slitPlane hk hc₀ hz)
  rw [norm_complexGauge_eq hw_ne, gauge_def]
  obtain ⟨hlowP, hhighP⟩ := norm_complexGaugePoly_bounds hk c₀ hz
  have hP₀ : 0 < gaugePoly k c₀ := gaugePoly_pos hk hc₀
  set α : ℝ := (1 : ℝ) / (2 * (k : ℝ))
  have hα_nn : 0 ≤ α := by dsimp [α]; positivity
  rw [← Real.mul_rpow (by norm_num) hP₀.le, ← Real.mul_rpow (by norm_num) hP₀.le]
  exact ⟨Real.rpow_le_rpow (by positivity) hlowP hα_nn,
    Real.rpow_le_rpow (norm_nonneg _) hhighP hα_nn⟩

/-- Remark `rem:notoptimal` (sharp modulus bounds on $T(\mathbf{z})$): for $C > 0$, $k \ge 1$,
$\vartheta \ge 0$, $\mathbf{c}_0 \neq 0$, and $\mathbf{z} \in \Delta_0$,
$(100 / 127)^{1/(2k)} T(\mathbf{c}_0) \le \|T(\mathbf{z})\| \le
(100 / 73)^{1/(2k)} T(\mathbf{c}_0)$. -/
theorem norm_complexCutHeight_bounds_sharp {C : ℝ} (hC : 0 < C) {k : ℕ} (hk : 1 ≤ k)
    {θ : ℝ} (hθ : 0 ≤ θ) {c₀ : Fin 4 → ℝ} (hc₀ : c₀ ≠ 0)
    {z : Fin 4 → ℂ} (hz : z ∈ complexPolydisc k c₀) :
    (100 / 127 : ℝ) ^ (1 / (2 * (k : ℝ))) * cutHeight C k θ c₀ ≤
        ‖complexCutHeight C k θ z‖ ∧
      ‖complexCutHeight C k θ z‖ ≤
        (100 / 73 : ℝ) ^ (1 / (2 * (k : ℝ))) * cutHeight C k θ c₀ := by
  obtain ⟨hlow, hhigh⟩ := norm_complexGauge_bounds_sharp hk hc₀ hz
  have hg₀ : 0 < gauge k c₀ := gauge_pos hk hc₀
  have hnorm_eq : ‖complexCutHeight C k θ z‖ = θ / (C * ‖complexGauge k z‖) := by
    rw [complexCutHeight_def, norm_div, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hθ, Real.norm_of_nonneg hC.le]
  rw [hnorm_eq, cutHeight_def]
  have hnu_pos : 0 < ‖complexGauge k z‖ :=
    (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hg₀).trans_le hlow
  have hinv_hi : ((127 / 100 : ℝ) ^ (1 / (2 * (k : ℝ))))⁻¹ =
      (100 / 127 : ℝ) ^ (1 / (2 * (k : ℝ))) := by
    rw [← Real.inv_rpow (by norm_num), inv_div]
  have hinv_lo : ((73 / 100 : ℝ) ^ (1 / (2 * (k : ℝ))))⁻¹ =
      (100 / 73 : ℝ) ^ (1 / (2 * (k : ℝ))) := by
    rw [← Real.inv_rpow (by norm_num), inv_div]
  refine ⟨?_, ?_⟩
  · calc
      (100 / 127 : ℝ) ^ (1 / (2 * (k : ℝ))) * (θ / (C * gauge k c₀))
          = θ / (C * ((127 / 100 : ℝ) ^ (1 / (2 * (k : ℝ))) * gauge k c₀)) := by
            rw [← hinv_hi]; ring
      _ ≤ θ / (C * ‖complexGauge k z‖) :=
          div_le_div_of_nonneg_left hθ (mul_pos hC hnu_pos)
            (mul_le_mul_of_nonneg_left hhigh hC.le)
  · calc
      θ / (C * ‖complexGauge k z‖)
          ≤ θ / (C * ((73 / 100 : ℝ) ^ (1 / (2 * (k : ℝ))) * gauge k c₀)) :=
            div_le_div_of_nonneg_left hθ
              (mul_pos hC (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hg₀))
              (mul_le_mul_of_nonneg_left hlow hC.le)
      _ = (100 / 73 : ℝ) ^ (1 / (2 * (k : ℝ))) * (θ / (C * gauge k c₀)) := by
          rw [← hinv_lo]; ring

/-- Remark `rem:notoptimal`: under the sharpened admissibility condition
$(1 + \delta_k) (100 / 73)^{1/(2k)} \vartheta < 1$, the bound
$C \|\mathbf{z}\|_\infty \|T(\mathbf{z})\| \le (1 + \delta_k)(100 / 73)^{1/(2k)} \vartheta < 1$
holds on $\Delta_0$. -/
theorem mul_norm_mul_norm_complexCutHeight_le_sharp {C : ℝ} (hC : 0 < C) {k : ℕ} (hk : 1 ≤ k)
    {θ : ℝ} (hθ : 0 ≤ θ)
    (hadm : (1 + deltaK k) * (100 / 73 : ℝ) ^ (1 / (2 * (k : ℝ))) * θ < 1)
    {c₀ : Fin 4 → ℝ} (hc₀ : c₀ ≠ 0) {z : Fin 4 → ℂ} (hz : z ∈ complexPolydisc k c₀) :
    C * ‖z‖ * ‖complexCutHeight C k θ z‖ ≤
        (1 + deltaK k) * (100 / 73 : ℝ) ^ (1 / (2 * (k : ℝ))) * θ ∧
      C * ‖z‖ * ‖complexCutHeight C k θ z‖ < 1 := by
  have hz_norm := norm_le_of_mem_complexPolydisc hz
  have hT_norm := (norm_complexCutHeight_bounds_sharp hC hk hθ hc₀ hz).2
  have hc₀_T := mul_norm_mul_cutHeight_le hC hk hθ c₀
  have hle : C * ‖z‖ * ‖complexCutHeight C k θ z‖ ≤
      (1 + deltaK k) * (100 / 73 : ℝ) ^ (1 / (2 * (k : ℝ))) * θ := by
    calc
      C * ‖z‖ * ‖complexCutHeight C k θ z‖
          ≤ C * ((1 + deltaK k) * ‖c₀‖) *
              ((100 / 73 : ℝ) ^ (1 / (2 * (k : ℝ))) * cutHeight C k θ c₀) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hz_norm hC.le) hT_norm
              (norm_nonneg _) (mul_nonneg hC.le
                (mul_nonneg (by linarith [deltaK_nonneg k]) (norm_nonneg c₀)))
      _ = (1 + deltaK k) * (100 / 73 : ℝ) ^ (1 / (2 * (k : ℝ))) *
            (C * ‖c₀‖ * cutHeight C k θ c₀) := by ring
      _ ≤ (1 + deltaK k) * (100 / 73 : ℝ) ^ (1 / (2 * (k : ℝ))) * θ :=
          mul_le_mul_of_nonneg_left hc₀_T
            (mul_nonneg (by linarith [deltaK_nonneg k])
              (Real.rpow_nonneg (by norm_num) _))
  exact ⟨hle, hle.trans_lt hadm⟩

end ComplexGauge

/-! ### Section 7.3: Holomorphic Extension and Real-Analyticity (`prop:analytic`) -/

section HolomorphicExtension

/-- Entire unnormalized complex lower incomplete gamma function
$\gamma_p(w) := w^p \int_0^1 e^{-w s} s^{p-1} \, ds$. -/
noncomputable def complexLowerGamma (p : ℕ) (w : ℂ) : ℂ :=
  w ^ p * ∫ s in (0 : ℝ)..1, Complex.exp (-w * (s : ℂ)) * (s : ℂ) ^ (p - 1)

/-- Definitional unfolding of `complexLowerGamma`. -/
theorem complexLowerGamma_def (p : ℕ) (w : ℂ) :
    complexLowerGamma p w =
      w ^ p * ∫ s in (0 : ℝ)..1, Complex.exp (-w * (s : ℂ)) * (s : ℂ) ^ (p - 1) := by rfl

/-- Segment-integral form $\gamma_p(w) = w \int_0^1 e^{-w s} (w s)^{p-1} \, ds$ for $p \ge 1$. -/
theorem complexLowerGamma_eq_segment {p : ℕ} (hp : 1 ≤ p) (w : ℂ) :
    complexLowerGamma p w =
      w * ∫ s in (0 : ℝ)..1, Complex.exp (-(w * (s : ℂ))) * (w * (s : ℂ)) ^ (p - 1) := by
  rw [complexLowerGamma_def]
  have hcongr : (fun s : ℝ ↦ Complex.exp (-(w * (s : ℂ))) * (w * (s : ℂ)) ^ (p - 1)) =
      fun s : ℝ ↦ w ^ (p - 1) * (Complex.exp (-w * (s : ℂ)) * (s : ℂ) ^ (p - 1)) := by
    ext s; rw [mul_pow, neg_mul]; ring
  rw [hcongr, intervalIntegral.integral_const_mul, ← mul_assoc]
  congr 1
  conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ']

private noncomputable def gammaRayPrim (q : ℕ) (w : ℂ) (s : ℝ) : ℂ :=
  -((q - 1).factorial : ℂ) * Complex.exp (-w * (s : ℂ)) *
    ∑ j ∈ Finset.range q, (w * (s : ℂ)) ^ j / (j.factorial : ℂ)

private lemma hasDerivAt_gammaRayPrim {q : ℕ} (hq : 1 ≤ q) (w : ℂ) (s : ℝ) :
    HasDerivAt (gammaRayPrim q w)
      (w ^ q * (Complex.exp (-w * (s : ℂ)) * (s : ℂ) ^ (q - 1))) s := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hq
  change HasDerivAt
    (fun t : ℝ ↦ -(m.factorial : ℂ) * Complex.exp (-w * (t : ℂ)) *
      ∑ j ∈ Finset.range (m + 1), (w * (t : ℂ)) ^ j / (j.factorial : ℂ))
    (w ^ (m + 1) * (Complex.exp (-w * (s : ℂ)) * (s : ℂ) ^ m)) s
  have hlin_neg : HasDerivAt (fun t : ℝ ↦ -w * (t : ℂ)) (-w) s := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul (-w)
  have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp (-w * (t : ℂ)))
      ((-w) * Complex.exp (-w * (s : ℂ))) s := by
    simpa [Function.comp_def, smul_eq_mul] using
      (Complex.hasDerivAt_exp (-w * (s : ℂ))).scomp s hlin_neg
  have hlin : HasDerivAt (fun t : ℝ ↦ w * (t : ℂ)) w s := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul w
  have hpow (j : ℕ) : HasDerivAt (fun t : ℝ ↦ (w * (t : ℂ)) ^ j / (j.factorial : ℂ))
      ((w * ((j : ℂ) * (w * (s : ℂ)) ^ (j - 1))) / (j.factorial : ℂ)) s := by
    simpa [Function.comp_def, smul_eq_mul] using
      (((hasDerivAt_pow j (w * (s : ℂ))).scomp s hlin).div_const (j.factorial : ℂ))
  have hsum : HasDerivAt
      (fun t : ℝ ↦ ∑ j ∈ Finset.range (m + 1), (w * (t : ℂ)) ^ j / (j.factorial : ℂ))
      (∑ j ∈ Finset.range (m + 1),
        (w * ((j : ℂ) * (w * (s : ℂ)) ^ (j - 1))) / (j.factorial : ℂ)) s :=
    HasDerivAt.fun_sum fun j _ ↦ hpow j
  have hsum_simp :
      (∑ j ∈ Finset.range (m + 1),
        (w * ((j : ℂ) * (w * (s : ℂ)) ^ (j - 1))) / (j.factorial : ℂ)) =
        w * ∑ k ∈ Finset.range m, (w * (s : ℂ)) ^ k / (k.factorial : ℂ) := by
    rw [Finset.sum_range_succ', Finset.mul_sum]
    simp only [Nat.cast_zero, zero_mul, mul_zero, zero_div, add_zero, Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hfac : ((k + 1).factorial : ℂ) = ((k + 1 : ℕ) : ℂ) * (k.factorial : ℂ) := by
      exact_mod_cast Nat.factorial_succ k
    have hk1_ne : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hkf_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    rw [hfac]; field_simp [hk1_ne, hkf_ne]
  have hprod := (hexp.const_mul (-(m.factorial : ℂ))).mul hsum
  refine hprod.congr_deriv ?_
  rw [hsum_simp, Finset.sum_range_succ]
  have hmf_ne : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [mul_pow, pow_succ']
  field_simp [hmf_ne]
  ring

/-- Closed-form finite-sum formula for `complexLowerGamma p w` when $p \ge 1$. -/
theorem complexLowerGamma_eq_closed {p : ℕ} (hp : 1 ≤ p) (w : ℂ) :
    complexLowerGamma p w =
      ((p - 1).factorial : ℂ) *
        (1 - Complex.exp (-w) * ∑ j ∈ Finset.range p, w ^ j / (j.factorial : ℂ)) := by
  have hcont : Continuous
      fun s : ℝ ↦ w ^ p * (Complex.exp (-w * (s : ℂ)) * (s : ℂ) ^ (p - 1)) :=
    continuous_const.mul
      ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
        (Complex.continuous_ofReal.pow (p - 1)))
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hasDerivAt_gammaRayPrim hp w s) (hcont.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_const_mul] at hint
  rw [complexLowerGamma_def, hint]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hp
  simp only [gammaRayPrim, Nat.add_sub_cancel, Complex.ofReal_one, mul_one, Complex.ofReal_zero,
    mul_zero, Complex.exp_zero]
  have hsum0 : (∑ j ∈ Finset.range (m + 1), (0 : ℂ) ^ j / (j.factorial : ℂ)) = 1 := by
    rw [Finset.sum_range_succ']
    simp
  rw [hsum0]
  ring

/-- Entire complex differentiability of `complexLowerGamma p` for every $p \in \mathbb{N}$. -/
@[fun_prop]
theorem differentiable_complexLowerGamma (p : ℕ) : Differentiable ℂ (complexLowerGamma p) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · let g : ℂ → ℂ := fun w ↦ 1 - Complex.exp (-w)
    have hg : Differentiable ℂ g :=
      (differentiable_const 1).sub (Complex.differentiable_exp.comp differentiable_neg)
    have hdslope : DifferentiableOn ℂ (dslope g 0) Set.univ :=
      (Complex.differentiableOn_dslope (s := Set.univ) (c := 0) Filter.univ_mem).mpr
        hg.differentiableOn
    have heq : complexLowerGamma 0 = dslope g 0 := by
      ext w
      by_cases hw : w = 0
      · subst hw
        have hderiv : HasDerivAt g 1 0 := by
          simpa [g] using ((hasDerivAt_neg (0 : ℂ)).cexp).const_sub (1 : ℂ)
        rw [dslope_same, hderiv.deriv, complexLowerGamma_def]
        simp
      · have h1 := complexLowerGamma_eq_closed (le_rfl : 1 ≤ 1) w
        have hmul : w * complexLowerGamma 0 w = complexLowerGamma 1 w := by
          simp [complexLowerGamma_def]
        rw [dslope_of_ne g hw, slope_def_field]
        have hg0 : g 0 = 0 := by simp [g]
        have h1' : complexLowerGamma 1 w = g w := by
          simpa [g, Finset.range_one] using h1
        rw [hg0, sub_zero, sub_zero, ← h1', ← hmul, mul_div_cancel_left₀ _ hw]
    rw [heq]
    exact differentiableOn_univ.mp hdslope
  · rw [show complexLowerGamma p = fun w ↦ ((p - 1).factorial : ℂ) *
        (1 - Complex.exp (-w) * ∑ j ∈ Finset.range p, w ^ j / (j.factorial : ℂ)) from
      funext (complexLowerGamma_eq_closed hp)]
    refine Differentiable.const_mul ?_ _
    refine (differentiable_const 1).sub
      ((Complex.differentiable_exp.comp differentiable_neg).mul ?_)
    exact Differentiable.fun_sum fun j _ ↦ (differentiable_id.pow j).div_const _

/-- Entire complex analyticity of `complexLowerGamma p` on `Set.univ`. -/
theorem analyticOnNhd_complexLowerGamma (p : ℕ) :
    AnalyticOnNhd ℂ (complexLowerGamma p) Set.univ :=
  DifferentiableOn.analyticOnNhd_of_finiteDimensional
    (differentiable_complexLowerGamma p).differentiableOn isOpen_univ

/-- Modulus bound $\|\gamma_p(w)\| \le \|w\|^p e^{\|w\|} / p$ for $p \ge 1$ and
$w \in \mathbb{C}$. -/
theorem norm_complexLowerGamma_le {p : ℕ} (hp : 1 ≤ p) (w : ℂ) :
    ‖complexLowerGamma p w‖ ≤ ‖w‖ ^ p * Real.exp ‖w‖ / (p : ℝ) := by
  rw [complexLowerGamma_def, norm_mul, norm_pow]
  have hpt : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖Complex.exp (-w * (s : ℂ)) * (s : ℂ) ^ (p - 1)‖ ≤ Real.exp ‖w‖ * s ^ (p - 1) := by
    intro s hs
    rw [norm_mul, Complex.norm_exp, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs.1]
    have hre : (-w * (s : ℂ)).re ≤ ‖w‖ := by
      have h1 : (-w * (s : ℂ)).re = -w.re * s := by simp
      have h2 : -w.re ≤ ‖w‖ := (neg_le_abs w.re).trans (Complex.abs_re_le_norm w)
      nlinarith [hs.1, hs.2, norm_nonneg w]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hre) (pow_nonneg hs.1 _)
  have hcont_c : Continuous fun s : ℝ ↦ Complex.exp (-w * (s : ℂ)) * (s : ℂ) ^ (p - 1) :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
      (Complex.continuous_ofReal.pow (p - 1))
  have hint_le : ‖∫ s in (0 : ℝ)..1, Complex.exp (-w * (s : ℂ)) * (s : ℂ) ^ (p - 1)‖ ≤
      Real.exp ‖w‖ / (p : ℝ) := by
    have h1 := intervalIntegral.norm_integral_le_integral_norm zero_le_one
      (f := fun s : ℝ ↦ Complex.exp (-w * (s : ℂ)) * (s : ℂ) ^ (p - 1))
      (μ := MeasureTheory.volume)
    have h2 : (∫ s in (0 : ℝ)..1, ‖Complex.exp (-w * (s : ℂ)) * (s : ℂ) ^ (p - 1)‖) ≤
        ∫ s in (0 : ℝ)..1, Real.exp ‖w‖ * s ^ (p - 1) :=
      intervalIntegral.integral_mono_on zero_le_one
        (hcont_c.norm.intervalIntegrable 0 1)
        ((continuous_const.mul (continuous_pow (p - 1))).intervalIntegrable 0 1) hpt
    have hp_cast : ((p - 1 : ℕ) : ℝ) + 1 = (p : ℝ) := by
      rw [Nat.cast_sub hp, Nat.cast_one, sub_add_cancel]
    have h3 : (∫ s in (0 : ℝ)..1, Real.exp ‖w‖ * s ^ (p - 1)) = Real.exp ‖w‖ / (p : ℝ) := by
      rw [intervalIntegral.integral_const_mul, integral_pow,
        show p - 1 + 1 = p by omega, one_pow, zero_pow (by omega), sub_zero, hp_cast]
      ring
    exact h1.trans (h2.trans_eq h3)
  calc
    ‖w‖ ^ p * ‖∫ s in (0 : ℝ)..1, Complex.exp (-w * (s : ℂ)) * (s : ℂ) ^ (p - 1)‖
        ≤ ‖w‖ ^ p * (Real.exp ‖w‖ / (p : ℝ)) :=
          mul_le_mul_of_nonneg_left hint_le (pow_nonneg (norm_nonneg w) p)
    _ = ‖w‖ ^ p * Real.exp ‖w‖ / (p : ℝ) := by ring

/-- Real-slice compatibility $\gamma_p(T) = (p-1)! \, P(p, T)$ for $p \ge 1$ and
$T \ge 0$. -/
theorem complexLowerGamma_ofReal {p : ℕ} (hp : 1 ≤ p) {T : ℝ} (hT : 0 ≤ T) :
    complexLowerGamma p (T : ℂ) =
      (((p - 1).factorial : ℝ) * TauCeti.regularizedGamma (p : ℝ) T : ℂ) := by
  rw [complexLowerGamma_eq_closed hp,
    TauCeti.regularizedGamma_natCast (by omega : p ≠ 0) hT]
  push_cast; rfl

private lemma tendsto_pow_mul_exp_neg_mul_atTop (j : ℕ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun s : ℝ ↦ s ^ j * Real.exp (-a * s)) atTop (𝓝 0) :=
  (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (j : ℝ) a ha).congr fun s ↦ by
    rw [Real.rpow_natCast]

private lemma tendsto_gammaRayPrim_atTop {q : ℕ} {w : ℂ} (hw : 0 < w.re) :
    Tendsto (gammaRayPrim q w) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  let B : ℝ → ℝ := fun s ↦ ∑ j ∈ Finset.range q,
    (((q - 1).factorial : ℝ) * (‖w‖ ^ j / (j.factorial : ℝ))) * (s ^ j * Real.exp (-w.re * s))
  refine squeeze_zero' (g := B) (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with s hs
    dsimp [gammaRayPrim, B]
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_natCast, Complex.norm_exp]
    have hre : (-w * (s : ℂ)).re = -w.re * s := by simp
    rw [hre]
    calc
      ((q - 1).factorial : ℝ) * Real.exp (-w.re * s) *
          ‖∑ j ∈ Finset.range q, (w * (s : ℂ)) ^ j / (j.factorial : ℂ)‖
          ≤ ((q - 1).factorial : ℝ) * Real.exp (-w.re * s) *
              ∑ j ∈ Finset.range q, ‖(w * (s : ℂ)) ^ j / (j.factorial : ℂ)‖ := by
            gcongr; exact norm_sum_le _ _
      _ = ∑ j ∈ Finset.range q,
            (((q - 1).factorial : ℝ) * (‖w‖ ^ j / (j.factorial : ℝ))) *
              (s ^ j * Real.exp (-w.re * s)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [norm_div, norm_pow, norm_mul, Complex.norm_natCast, Complex.norm_real,
              Real.norm_of_nonneg hs, mul_pow]
            ring
  · dsimp [B]
    have hsum : ∀ n : ℕ, Tendsto (fun s : ℝ ↦ ∑ j ∈ Finset.range n,
        (((q - 1).factorial : ℝ) * (‖w‖ ^ j / (j.factorial : ℝ))) *
          (s ^ j * Real.exp (-w.re * s))) atTop (𝓝 0) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        simp only [Finset.sum_range_succ]
        simpa using ih.add ((tendsto_pow_mul_exp_neg_mul_atTop n hw).const_mul
          (((q - 1).factorial : ℝ) * (‖w‖ ^ n / (n.factorial : ℝ))))
    exact hsum q

/-- Integrability of $s \mapsto e^{-a s} s^m$ on $(1, \infty)$ for $a > 0$ and
$m \in \mathbb{N}$. -/
theorem integrableOn_Ioi_exp_neg_mul_pow {a : ℝ} (ha : 0 < a) (m : ℕ) :
    IntegrableOn (fun s : ℝ ↦ Real.exp (-a * s) * s ^ m) (Set.Ioi 1) := by
  let g : ℝ → ℝ := fun s ↦ (gammaRayPrim (m + 1) (a : ℂ) s).re
  have hg_deriv : ∀ s ∈ Set.Ici (1 : ℝ),
      HasDerivAt g (a ^ (m + 1) * (Real.exp (-a * s) * s ^ m)) s := by
    intro s _
    have hc := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_gammaRayPrim (Nat.succ_pos m) (a : ℂ) s)
    have hre : Complex.reCLM
        ((a : ℂ) ^ (m + 1) * (Complex.exp (-(a : ℂ) * (s : ℂ)) * (s : ℂ) ^ m)) =
        a ^ (m + 1) * (Real.exp (-a * s) * s ^ m) := by
      have hcast : (a : ℂ) ^ (m + 1) * (Complex.exp (-(a : ℂ) * (s : ℂ)) * (s : ℂ) ^ m) =
          ((a ^ (m + 1) * (Real.exp (-a * s) * s ^ m) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_neg,
          ← Complex.ofReal_mul, ← Complex.ofReal_exp]
        push_cast; ring
      rw [hcast, Complex.reCLM_apply, Complex.ofReal_re]
    rw [← hre]
    exact hc
  have hg_nonneg : ∀ s ∈ Set.Ioi (1 : ℝ), 0 ≤ a ^ (m + 1) * (Real.exp (-a * s) * s ^ m) := by
    intro s hs
    have hs0 : 0 ≤ s := (zero_lt_one.trans hs).le
    positivity
  have hg_lim : Tendsto g atTop (𝓝 0) := by
    have h0 : Tendsto (gammaRayPrim (m + 1) (a : ℂ)) atTop (𝓝 0) :=
      tendsto_gammaRayPrim_atTop (by simpa using ha)
    simpa [g, Function.comp_def] using (Complex.continuous_re.tendsto 0).comp h0
  have hint := MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' hg_deriv hg_nonneg hg_lim
  have ha_ne : a ^ (m + 1) ≠ 0 := pow_ne_zero _ ha.ne'
  have hint' : IntegrableOn
      (fun s : ℝ ↦ (a ^ (m + 1))⁻¹ * (a ^ (m + 1) * (Real.exp (-a * s) * s ^ m)))
      (Set.Ioi 1) := hint.const_mul ((a ^ (m + 1))⁻¹)
  exact hint'.congr_fun (fun s _ ↦ inv_mul_cancel_left₀ ha_ne _) measurableSet_Ioi

/-- Ray-tail identity for `complexLowerGamma`: for $q \ge 1$ and $\mathrm{Re}\,w > 0$,
$(q - 1)! - \gamma_q(w) = w^q \int_1^\infty e^{-w s} s^{q-1} \, ds$. -/
theorem sub_complexLowerGamma_eq_integral_Ioi {q : ℕ} (hq : 1 ≤ q) {w : ℂ} (hw : 0 < w.re) :
    ((q - 1).factorial : ℂ) - complexLowerGamma q w =
      w ^ q * ∫ s in Set.Ioi (1 : ℝ), Complex.exp (-w * (s : ℂ)) * (s : ℂ) ^ (q - 1) := by
  let f' : ℝ → ℂ := fun s ↦ w ^ q * (Complex.exp (-w * (s : ℂ)) * (s : ℂ) ^ (q - 1))
  have hf'_cont : Continuous f' :=
    continuous_const.mul
      ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
        (Complex.continuous_ofReal.pow (q - 1)))
  have hf'_int : IntegrableOn f' (Set.Ioi 1) := by
    refine ((integrableOn_Ioi_exp_neg_mul_pow hw (q - 1)).const_mul (‖w‖ ^ q)).mono'
      hf'_cont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 ≤ s := (zero_lt_one.trans hs).le
    dsimp [f']
    rw [norm_mul, norm_pow, norm_mul, Complex.norm_exp, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hs0]
    have hre : (-w * (s : ℂ)).re = -w.re * s := by simp
    rw [hre]
  have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun s _ ↦ hasDerivAt_gammaRayPrim hq w s) hf'_int (tendsto_gammaRayPrim_atTop hw)
  have hpull : ∫ s in Set.Ioi (1 : ℝ), f' s =
      w ^ q * ∫ s in Set.Ioi (1 : ℝ), Complex.exp (-w * (s : ℂ)) * (s : ℂ) ^ (q - 1) :=
    MeasureTheory.integral_const_mul _ _
  rw [← hpull, hftc, zero_sub, complexLowerGamma_eq_closed hq w]
  simp only [gammaRayPrim, Complex.ofReal_one, mul_one]
  ring

/-- Integrability of $s \mapsto e^{-b (s - 1)}$ on $(1, \infty)$ for $b > 0$. -/
theorem integrableOn_Ioi_one_exp_neg_sub {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun s : ℝ ↦ Real.exp (-b * (s - 1))) (Set.Ioi 1) := by
  let g : ℝ → ℝ := fun s ↦ -(1 / b) * Real.exp (-b * (s - 1))
  have hg_deriv : ∀ s ∈ Set.Ici (1 : ℝ), HasDerivAt g (Real.exp (-b * (s - 1))) s := by
    intro s _
    have hlin : HasDerivAt (fun t : ℝ ↦ -b * (t - 1)) (-b) s := by
      simpa using ((hasDerivAt_id s).sub_const (1 : ℝ)).const_mul (-b)
    refine ((Real.hasDerivAt_exp _).comp s hlin |>.const_mul (-(1 / b))).congr_deriv ?_
    field_simp [hb.ne']
  have hg_lim : Tendsto g atTop (𝓝 0) := by
    have h0 : Tendsto (fun s : ℝ ↦ (-(1 / b) * Real.exp b) * (s ^ 0 * Real.exp (-b * s)))
        atTop (𝓝 ((-(1 / b) * Real.exp b) * 0)) :=
      (tendsto_pow_mul_exp_neg_mul_atTop 0 hb).const_mul (-(1 / b) * Real.exp b)
    rw [mul_zero] at h0
    refine h0.congr fun s ↦ ?_
    dsimp [g]
    rw [pow_zero, one_mul, mul_assoc, ← Real.exp_add]
    congr 2; ring
  exact MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' hg_deriv
    (fun _ _ ↦ (Real.exp_pos _).le) hg_lim

/-- Exact improper integral $\int_1^\infty e^{-b (s - 1)} \, ds = \frac{1}{b}$ for $b > 0$. -/
theorem integral_Ioi_one_exp_neg_sub {b : ℝ} (hb : 0 < b) :
    (∫ s in Set.Ioi (1 : ℝ), Real.exp (-b * (s - 1))) = 1 / b := by
  let g : ℝ → ℝ := fun s ↦ -(1 / b) * Real.exp (-b * (s - 1))
  have hg_deriv : ∀ s ∈ Set.Ici (1 : ℝ), HasDerivAt g (Real.exp (-b * (s - 1))) s := by
    intro s _
    have hlin : HasDerivAt (fun t : ℝ ↦ -b * (t - 1)) (-b) s := by
      simpa using ((hasDerivAt_id s).sub_const (1 : ℝ)).const_mul (-b)
    refine ((Real.hasDerivAt_exp _).comp s hlin |>.const_mul (-(1 / b))).congr_deriv ?_
    field_simp [hb.ne']
  have hg_lim : Tendsto g atTop (𝓝 0) := by
    have h0 : Tendsto (fun s : ℝ ↦ (-(1 / b) * Real.exp b) * (s ^ 0 * Real.exp (-b * s)))
        atTop (𝓝 ((-(1 / b) * Real.exp b) * 0)) :=
      (tendsto_pow_mul_exp_neg_mul_atTop 0 hb).const_mul (-(1 / b) * Real.exp b)
    rw [mul_zero] at h0
    refine h0.congr fun s ↦ ?_
    dsimp [g]
    rw [pow_zero, one_mul, mul_assoc, ← Real.exp_add]
    congr 2; ring
  have h := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' hg_deriv
    (fun _ _ ↦ (Real.exp_pos _).le) hg_lim
  simpa [g] using h

end HolomorphicExtension

end Papers.arxiv_2609_29605
