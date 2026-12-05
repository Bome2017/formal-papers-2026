module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Ali Hamza, "On the blow-up of
   solutions to scale-invariant wave equations with damping and mass: Beyond the positive
   discriminant restriction", arXiv:2604.06478, https://arxiv.org/abs/2604.06478. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2604_06478/README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
public import TauCeti.Analysis.Sobolev.W1p.Basic

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Scale-Invariant Wave Operators, Glassey Exponents, and Energy Solutions

This module establishes the foundational definitions and differential-algebraic identities for
scale-invariant semilinear wave equations with damping, mass, and time-derivative nonlinearity in
standard Lean axioms:

$$\partial_t^2 u - \Delta u + \frac{\mu}{1 + t} \partial_t u + \frac{\nu^2}{(1 + t)^2} u
  = |\partial_t u|^p, \qquad (x, t) \in \mathbb{R}^n \times [0, \infty).$$

## Main declarations

* `Papers.arxiv_2604_06478.Space`, `Papers.arxiv_2604_06478.H1Space`,
  `Papers.arxiv_2604_06478.L2Space`: Euclidean spatial domain $\mathbb{R}^n$ together with
  $H^1(\mathbb{R}^n)$ (`TauCeti.W1p`) and $L^2(\mathbb{R}^n)$ (`MeasureTheory.Lp`).
* `Papers.arxiv_2604_06478.glasseyExponent`, `Papers.arxiv_2604_06478.blowUpTheta`: the
  Glassey critical exponent $p_{\mathrm{Gla}}(s) = 1 + \frac{2}{s - 1}$ and perturbed lifespan
  rate $\theta = 1 - \frac{(n + d - 1)(p - 1)}{2}$.
* `Papers.arxiv_2604_06478.waveDiscriminant`, `Papers.arxiv_2604_06478.modifiedDamping`,
  `Papers.arxiv_2604_06478.modifiedMassSq`, `Papers.arxiv_2604_06478.linearWaveOp`:
  discriminant $\delta(\mu, \nu) = (\mu - 1)^2 - 4\nu^2$, linear scale-invariant wave operator,
  discriminant invariance, and $C^2$ scaling covariance for $V(x, t) = (1 + t)^\alpha U(x, t)$.
* `Papers.arxiv_2604_06478.IsAdmissibleTestFunction`: smooth test functions in
  $C_0^\infty(\mathbb{R}^n \times [0, T))$ supported in $\mathbb{R}^n \times (-\infty, T)$.
* `Papers.arxiv_2604_06478.EnergySolution`, `Papers.arxiv_2604_06478.HasConeSupport`,
  `Papers.arxiv_2604_06478.IsNonnegCompactInitialData`: weak solutions in
  $C([0, T), H^1(\mathbb{R}^n)) \cap C^1([0, T), L^2(\mathbb{R}^n))$, propagation of forward
  light-cone support to $\nabla u$ and $\partial_t u$, and non-negative compactly supported data.

## Source correspondence

* Introduction (`\eqref{Equ}`, `\eqref{Glassey}`, `\eqref{Equl}`, `\eqref{delta}`, lines 115–116):
  `glasseyExponent`, `waveDiscriminant`, `modifiedDamping`, `modifiedMassSq`, `linearWaveOp`,
  `linearWaveOp_scale_mul`, `linearWaveOp_scale_eq_zero_iff`.
* Section 2 (`\label{def1}`, `\eqref{energysol2}`):
  `IsAdmissibleTestFunction`, `EnergySolution`, `HasConeSupport`,
  `HasConeSupport.gradient_ae_eq_zero`, `HasConeSupport.ut_ae_eq_zero`,
  `HasConeSupport.utSpacetime_ae_eq_zero_prod`, `IsNonnegCompactInitialData`.
* Section 4 (`\eqref{life2}`, lines 712–716): `blowUpTheta`, `lt_glasseyExponent_shift_iff`,
  `blowUpTheta_pos_iff`, `lifespanExponent_eq_div_blowUpTheta`.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_06478

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff InnerProductSpace Topology

/-! ### Ambient Euclidean, Sobolev, and Lebesgue spaces -/

/-- Euclidean spatial domain $\mathbb{R}^n$. -/
abbrev Space (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)
/-- First-order Hilbertian Sobolev space $H^1(\mathbb{R}^n)$ realized via `TauCeti.W1p`. -/
abbrev H1Space (n : ℕ) : Type := TauCeti.W1p (volume : Measure (Space n)) ⊤ 2
/-- Spatial Lebesgue space $L^2(\mathbb{R}^n)$ aligned with `TauCeti.W1p.value`. -/
abbrev L2Space (n : ℕ) : Type :=
  Lp ℝ 2 ((volume : Measure (Space n)).restrict ((⊤ : Opens (Space n)) : Set (Space n)))
/-- Spatial vector Lebesgue space $L^2(\mathbb{R}^n; \mathbb{R}^n)$ aligned with
`TauCeti.W1p.gradient`. -/
abbrev GradL2Space (n : ℕ) : Type :=
  Lp (Space n) 2 ((volume : Measure (Space n)).restrict ((⊤ : Opens (Space n)) : Set (Space n)))

/-- Restricting Lebesgue measure on $\mathbb{R}^n$ to the top open set `⊤` yields `volume`. -/
theorem restrict_top_volume (n : ℕ) :
    (volume : Measure (Space n)).restrict ((⊤ : Opens (Space n)) : Set (Space n)) = volume := by
  simp

private theorem ae_restrict_top_iff {n : ℕ} {P : Space n → Prop} :
    (∀ᵐ x ∂(volume : Measure (Space n)).restrict ((⊤ : Opens (Space n)) : Set (Space n)), P x) ↔
      ∀ᵐ x ∂(volume : Measure (Space n)), P x := by rw [restrict_top_volume]
private theorem ae_eq_restrict_top_iff {n : ℕ} {α : Type*} {f₁ f₂ : Space n → α} :
    (f₁ =ᵐ[(volume : Measure (Space n)).restrict ((⊤ : Opens (Space n)) : Set (Space n))] f₂) ↔
      f₁ =ᵐ[(volume : Measure (Space n))] f₂ := ae_restrict_top_iff

/-- The value projection of the zero Sobolev element in `H1Space n` is zero. -/
theorem w1p_value_zero (n : ℕ) : TauCeti.W1p.value (0 : H1Space n) = 0 := by
  rw [← TauCeti.W1p.valueL_apply, map_zero]
/-- The gradient projection of the zero Sobolev element in `H1Space n` is zero. -/
theorem w1p_gradient_zero (n : ℕ) : TauCeti.W1p.gradient (0 : H1Space n) = 0 := by
  rw [← TauCeti.W1p.gradientL_apply, map_zero]
private theorem l2_zero_ae (n : ℕ) : ((0 : L2Space n) : Space n → ℝ) =ᵐ[volume] 0 :=
  ae_eq_restrict_top_iff.mp (Lp.coeFn_zero ℝ 2 _)

/-- Every element of `L2Space n` belongs to $L^2(\mathbb{R}^n)$ with respect to `volume`. -/
theorem memLp_l2 {n : ℕ} (v : L2Space n) :
    MemLp (v : Space n → ℝ) 2 (volume : Measure (Space n)) := by simpa using Lp.memLp v
/-- The value component of any $H^1(\mathbb{R}^n)$ function lies in $L^2(\mathbb{R}^n)$. -/
theorem memLp_h1_value {n : ℕ} (w : H1Space n) :
    MemLp (TauCeti.W1p.value w : Space n → ℝ) 2 (volume : Measure (Space n)) :=
  TauCeti.W1p.memLp_value w
/-- The weak gradient of any $H^1(\mathbb{R}^n)$ function lies in
$L^2(\mathbb{R}^n; \mathbb{R}^n)$. -/
theorem memLp_h1_gradient {n : ℕ} (w : H1Space n) :
    MemLp (TauCeti.W1p.gradient w : Space n → Space n) 2 (volume : Measure (Space n)) := by
  simpa using Lp.memLp (TauCeti.W1p.gradient w)

/-! ### Glassey critical exponent and subcritical lifespan exponent -/

/-- The Glassey critical exponent $p_{\mathrm{Gla}}(s) = 1 + \frac{2}{s - 1}$. -/
def glasseyExponent (s : ℝ) : ℝ := 1 + 2 / (s - 1)
/-- Unfolding formula for `glasseyExponent`. -/
@[simp, grind =]
theorem glasseyExponent_def (s : ℝ) : glasseyExponent s = 1 + 2 / (s - 1) := by rfl
/-- For effective dimension $s > 1$, the Glassey critical exponent strictly exceeds $1$. -/
theorem one_lt_glasseyExponent {s : ℝ} (hs : 1 < s) : 1 < glasseyExponent s := by
  linarith [glasseyExponent_def s, div_pos two_pos (sub_pos.mpr hs)]
/-- For effective dimension $s > 1$, the Glassey critical exponent is strictly positive. -/
theorem glasseyExponent_pos {s : ℝ} (hs : 1 < s) : 0 < glasseyExponent s :=
  zero_lt_one.trans (one_lt_glasseyExponent hs)

/-- Subcriticality $p < p_{\mathrm{Gla}}(s)$ for $s > 1$ is equivalent to
$\frac{(s - 1)(p - 1)}{2} < 1$. -/
theorem lt_glasseyExponent_iff {s p : ℝ} (hs : 1 < s) :
    p < glasseyExponent s ↔ (s - 1) * (p - 1) / 2 < 1 := by
  have hsub : 0 < s - 1 := sub_pos.mpr hs
  rw [glasseyExponent_def]
  constructor
  · intro hp
    have hmul : (p - 1) * (s - 1) < 2 := (lt_div_iff₀ hsub).mp (by linarith)
    linarith
  · intro hlt
    have hp1 : p - 1 < 2 / (s - 1) := (lt_div_iff₀ hsub).mpr (by linarith)
    linarith

/-- In spatial dimension $n \ge 1$ with $\mu > 0$ and $p > 1$, subcriticality
$p < p_{\mathrm{Gla}}(n + \mu)$ is equivalent to $\mu < \frac{p + 1}{p - 1} - n$. -/
theorem lt_glasseyExponent_shift_iff {n : ℕ} {μ p : ℝ} (hn : 1 ≤ n) (hμ : 0 < μ) (hp : 1 < p) :
    p < glasseyExponent ((n : ℝ) + μ) ↔ μ < (p + 1) / (p - 1) - (n : ℝ) := by
  have hn_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hs : 1 < (n : ℝ) + μ := by linarith
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hfrac : 1 + 2 / (p - 1) = (p + 1) / (p - 1) := by field_simp [hp1.ne']; ring
  rw [lt_glasseyExponent_iff hs]
  constructor <;> intro h
  · have hdiv : (n : ℝ) + μ - 1 < 2 / (p - 1) := (lt_div_iff₀ hp1).mpr (by linarith)
    linarith
  · have hmul : ((n : ℝ) + μ - 1) * (p - 1) < 2 := (lt_div_iff₀ hp1).mp (by linarith)
    linarith

/-- Nonemptiness of $(\mu, \frac{p + 1}{p - 1} - n)$ is equivalent to
$p < p_{\mathrm{Gla}}(n + \mu)$ whenever $n \ge 1$, $\mu > 0$, and $p > 1$. -/
theorem nonempty_Ioo_damping_shift_iff {n : ℕ} {μ p : ℝ} (hn : 1 ≤ n) (hμ : 0 < μ) (hp : 1 < p) :
    (Ioo μ ((p + 1) / (p - 1) - (n : ℝ))).Nonempty ↔ p < glasseyExponent ((n : ℝ) + μ) := by
  rw [Set.nonempty_Ioo, lt_glasseyExponent_shift_iff hn hμ hp]

/-- Perturbed blow-up growth exponent $\theta(n, d, p) = 1 - \frac{(n + d - 1)(p - 1)}{2}$. -/
def blowUpTheta (n : ℕ) (d p : ℝ) : ℝ := 1 - ((n : ℝ) + d - 1) * (p - 1) / 2
/-- Unfolding formula for `blowUpTheta`. -/
@[simp, grind =]
theorem blowUpTheta_def (n : ℕ) (d p : ℝ) :
    blowUpTheta n d p = 1 - ((n : ℝ) + d - 1) * (p - 1) / 2 := by rfl

/-- For $p > 1$, positivity $\theta(n, d, p) > 0$ holds iff $d < \frac{p + 1}{p - 1} - n$. -/
theorem blowUpTheta_pos_iff {n : ℕ} {d p : ℝ} (hp : 1 < p) :
    0 < blowUpTheta n d p ↔ d < (p + 1) / (p - 1) - (n : ℝ) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hfrac : 1 + 2 / (p - 1) = (p + 1) / (p - 1) := by field_simp [hp1.ne']; ring
  rw [blowUpTheta_def]
  constructor <;> intro h
  · have hdiv : (n : ℝ) + d - 1 < 2 / (p - 1) := (lt_div_iff₀ hp1).mpr (by linarith)
    linarith
  · have hmul : ((n : ℝ) + d - 1) * (p - 1) < 2 := (lt_div_iff₀ hp1).mp (by linarith)
    linarith

/-- Identity equating the lifespan exponent $\frac{2(p - 1)}{2 - (n + d - 1)(p - 1)}$ with
$\frac{p - 1}{\theta(n, d, p)}$. -/
theorem lifespanExponent_eq_div_blowUpTheta (n : ℕ) (d p : ℝ) :
    2 * (p - 1) / (2 - ((n : ℝ) + d - 1) * (p - 1)) = (p - 1) / blowUpTheta n d p := by
  rw [show 2 - ((n : ℝ) + d - 1) * (p - 1) = 2 * blowUpTheta n d p by rw [blowUpTheta_def]; ring,
    mul_div_mul_left _ _ two_ne_zero]

/-! ### Scale-invariant wave operators, discriminant regimes, and time-scaling covariance -/

/-- Scale-invariant damping-mass discriminant $\delta(\mu, \nu) = (\mu - 1)^2 - 4\nu^2$. -/
def waveDiscriminant (μ ν : ℝ) : ℝ := (μ - 1) ^ 2 - 4 * ν ^ 2
/-- Unfolding formula for `waveDiscriminant`. -/
@[simp, grind =]
theorem waveDiscriminant_def (μ ν : ℝ) : waveDiscriminant μ ν = (μ - 1) ^ 2 - 4 * ν ^ 2 := by rfl
/-- Negative discriminant $\delta(\mu, \nu) < 0$ is equivalent to $|\mu - 1| < 2 |\nu|$. -/
theorem waveDiscriminant_neg_iff (μ ν : ℝ) :
    waveDiscriminant μ ν < 0 ↔ |μ - 1| < 2 * |ν| := by
  rw [waveDiscriminant_def, show 4 * ν ^ 2 = (2 * ν) ^ 2 by ring, sub_lt_zero, sq_lt_sq, abs_mul]
  simp
/-- Non-negative discriminant $\delta(\mu, \nu) \ge 0$ is equivalent to $2 |\nu| \le |\mu - 1|$. -/
theorem waveDiscriminant_nonneg_iff (μ ν : ℝ) :
    0 ≤ waveDiscriminant μ ν ↔ 2 * |ν| ≤ |μ - 1| := by
  rw [← not_lt, waveDiscriminant_neg_iff, not_lt]
/-- Concrete positive parameter witness $(\mu, \nu) = (4, 1)$ with $\delta(\mu, \nu) \ge 0$. -/
theorem exists_pos_params_waveDiscriminant_nonneg :
    ∃ μ > 0, ∃ ν > 0, 0 ≤ waveDiscriminant μ ν :=
  ⟨4, by norm_num, 1, by norm_num, by norm_num [waveDiscriminant]⟩
/-- Concrete positive parameter witness $(\mu, \nu) = (1, 1)$ with $\delta(\mu, \nu) < 0$. -/
theorem exists_pos_params_waveDiscriminant_neg :
    ∃ μ > 0, ∃ ν > 0, waveDiscriminant μ ν < 0 :=
  ⟨1, by norm_num, 1, by norm_num, by norm_num [waveDiscriminant]⟩

/-- Modified damping coefficient $\mu - 2\alpha$ induced by $V(x, t) = (1 + t)^\alpha U(x, t)$. -/
def modifiedDamping (μ α : ℝ) : ℝ := μ - 2 * α
/-- Unfolding formula for `modifiedDamping`. -/
@[simp, grind =]
theorem modifiedDamping_def (μ α : ℝ) : modifiedDamping μ α = μ - 2 * α := by rfl
/-- Modified squared-mass coefficient $\alpha^2 - (\mu - 1)\alpha + \nu_{\mathrm{sq}}$ induced by
$V(x, t) = (1 + t)^\alpha U(x, t)$. -/
def modifiedMassSq (μ νSq α : ℝ) : ℝ := α ^ 2 - (μ - 1) * α + νSq
/-- Unfolding formula for `modifiedMassSq`. -/
@[simp, grind =]
theorem modifiedMassSq_def (μ νSq α : ℝ) :
    modifiedMassSq μ νSq α = α ^ 2 - (μ - 1) * α + νSq := by rfl
/-- Algebraic invariance of $(\mu - 1)^2 - 4 \nu_{\mathrm{sq}}$ under $(\mu, \nu_{\mathrm{sq}})
\mapsto (\mu - 2\alpha, \alpha^2 - (\mu - 1)\alpha + \nu_{\mathrm{sq}})$. -/
theorem modified_discriminant_invariance (μ νSq α : ℝ) :
    (modifiedDamping μ α - 1) ^ 2 - 4 * modifiedMassSq μ νSq α = (μ - 1) ^ 2 - 4 * νSq := by
  simp only [modifiedDamping_def, modifiedMassSq_def]; ring
/-- Specialization of discriminant invariance to $\nu_{\mathrm{sq}} = \nu^2$. -/
theorem modified_waveDiscriminant_eq (μ ν α : ℝ) :
    (modifiedDamping μ α - 1) ^ 2 - 4 * modifiedMassSq μ (ν ^ 2) α = waveDiscriminant μ ν := by
  rw [modified_discriminant_invariance, waveDiscriminant_def]

/-- Linear scale-invariant wave operator
$L_{\mu, \nu_{\mathrm{sq}}}(U)(x, t) = \partial_t^2 U(x, t) - \Delta U(x, t)
+ \frac{\mu}{1 + t} \partial_t U(x, t) + \frac{\nu_{\mathrm{sq}}}{(1 + t)^2} U(x, t)$. -/
def linearWaveOp (n : ℕ) (μ νSq : ℝ) (U : Space n × ℝ → ℝ) (x : Space n) (t : ℝ) : ℝ :=
  deriv (fun s ↦ deriv (fun τ ↦ U (x, τ)) s) t - Laplacian.laplacian (fun y ↦ U (y, t)) x
    + (μ / (1 + t)) * deriv (fun s ↦ U (x, s)) t + (νSq / (1 + t) ^ 2) * U (x, t)
/-- Unfolding formula for `linearWaveOp`. -/
@[simp, grind =]
theorem linearWaveOp_def (n : ℕ) (μ νSq : ℝ) (U : Space n × ℝ → ℝ) (x : Space n) (t : ℝ) :
    linearWaveOp n μ νSq U x t =
      deriv (fun s ↦ deriv (fun τ ↦ U (x, τ)) s) t - Laplacian.laplacian (fun y ↦ U (y, t)) x
        + (μ / (1 + t)) * deriv (fun s ↦ U (x, s)) t + (νSq / (1 + t) ^ 2) * U (x, t) := by rfl
/-- Specialization of `linearWaveOp` to mass parameter $\nu^2$. -/
abbrev linearWaveOpMass (n : ℕ) (μ ν : ℝ) (U : Space n × ℝ → ℝ) (x : Space n) (t : ℝ) : ℝ :=
  linearWaveOp n μ (ν ^ 2) U x t

private theorem hasDerivAt_one_add_rpow {s : ℝ} (hs : -1 < s) (β : ℝ) :
    HasDerivAt (fun τ ↦ (1 + τ) ^ β) (β * (1 + s) ^ (β - 1)) s := by
  have hpos : 0 < 1 + s := by linarith
  have hlin : HasDerivAt (fun τ : ℝ ↦ 1 + τ) 1 s := by
    simpa using (hasDerivAt_id s).const_add (1 : ℝ)
  simpa [mul_comm] using hlin.rpow_const (Or.inl hpos.ne')

/-- Differential covariance of `linearWaveOp` under $V(x, t) = (1 + t)^\alpha U(x, t)$ for $t > -1$
and $C^2$ spatial/temporal slices. -/
theorem linearWaveOp_scale_mul_of_slices {n : ℕ} (μ νSq α : ℝ) {U : Space n × ℝ → ℝ}
    {x : Space n} {t : ℝ} (ht : -1 < t)
    (hx : ContDiffAt ℝ 2 (fun y ↦ U (y, t)) x)
    (hs_reg : ContDiffAt ℝ 2 (fun s ↦ U (x, s)) t) :
    linearWaveOp n (modifiedDamping μ α) (modifiedMassSq μ νSq α)
        (fun q ↦ (1 + q.2) ^ α * U q) x t =
      (1 + t) ^ α * linearWaveOp n μ νSq U x t := by
  set f : ℝ → ℝ := fun s ↦ U (x, s)
  have hpos : 0 < 1 + t := by linarith
  have hf_diff : DifferentiableAt ℝ f t := hs_reg.differentiableAt (by simp)
  have hdf_diff : DifferentiableAt ℝ (deriv f) t :=
    (hs_reg.derivWithin (m := 1) le_rfl).differentiableAt (by simp)
  have hev_t : ∀ᶠ s in 𝓝 t, -1 < s ∧ ContDiffAt ℝ 2 f s :=
    Filter.Eventually.and (Ioi_mem_nhds ht) (hs_reg.eventually (by simp))
  have hderiv1_ev :
      deriv (fun τ ↦ (1 + τ) ^ α * f τ) =ᶠ[𝓝 t]
        fun s ↦ α * (1 + s) ^ (α - 1) * f s + (1 + s) ^ α * deriv f s := by
    filter_upwards [hev_t] with s ⟨hs_gt, hfs⟩
    exact ((hasDerivAt_one_add_rpow hs_gt α).mul
      (hfs.differentiableAt (by simp)).hasDerivAt).deriv
  have hterm1 := ((hasDerivAt_one_add_rpow ht (α - 1)).const_mul α).mul hf_diff.hasDerivAt
  have hterm2 := (hasDerivAt_one_add_rpow ht α).mul hdf_diff.hasDerivAt
  have hderiv2_at :
      deriv (fun s ↦ deriv (fun τ ↦ (1 + τ) ^ α * f τ) s) t =
        (α * ((α - 1) * (1 + t) ^ (α - 1 - 1)) * f t + α * (1 + t) ^ (α - 1) * deriv f t) +
          (α * (1 + t) ^ (α - 1) * deriv f t + (1 + t) ^ α * deriv (deriv f) t) :=
    ((hterm1.add hterm2).congr_of_eventuallyEq hderiv1_ev).deriv
  have hlap :
      Laplacian.laplacian (fun y ↦ (1 + t) ^ α * U (y, t)) x =
        (1 + t) ^ α * Laplacian.laplacian (fun y ↦ U (y, t)) x := by
    simpa [Pi.smul_def, smul_eq_mul] using InnerProductSpace.laplacian_smul ((1 + t) ^ α) hx
  have hrpow1 : (1 + t) ^ (α - 1) = (1 + t) ^ α / (1 + t) := by
    rw [Real.rpow_sub hpos, Real.rpow_one]
  have hrpow2 : (1 + t) ^ (α - 1 - 1) = (1 + t) ^ α / (1 + t) ^ 2 := by
    rw [show α - 1 - 1 = α - (2 : ℝ) by ring, Real.rpow_sub hpos, Real.rpow_two]
  rw [linearWaveOp_def, linearWaveOp_def, modifiedDamping_def, modifiedMassSq_def]
  change deriv (fun s ↦ deriv (fun τ ↦ (1 + τ) ^ α * f τ) s) t
      - Laplacian.laplacian (fun y ↦ (1 + t) ^ α * U (y, t)) x
      + ((μ - 2 * α) / (1 + t)) * deriv (fun τ ↦ (1 + τ) ^ α * f τ) t
      + ((α ^ 2 - (μ - 1) * α + νSq) / (1 + t) ^ 2) * ((1 + t) ^ α * f t) =
    (1 + t) ^ α *
      (deriv (deriv f) t - Laplacian.laplacian (fun y ↦ U (y, t)) x
        + (μ / (1 + t)) * deriv f t + (νSq / (1 + t) ^ 2) * f t)
  rw [hderiv2_at, hderiv1_ev.eq_of_nhds, hlap, hrpow1, hrpow2]
  field_simp [hpos.ne']
  ring

/-- Differential covariance of `linearWaveOp` under $V(x, t) = (1 + t)^\alpha U(x, t)$ for jointly
$C^2$ spacetime fields at $(x, t)$ with $t > -1$. -/
theorem linearWaveOp_scale_mul {n : ℕ} (μ νSq α : ℝ) {U : Space n × ℝ → ℝ}
    {x : Space n} {t : ℝ} (ht : -1 < t) (hU : ContDiffAt ℝ 2 U (x, t)) :
    linearWaveOp n (modifiedDamping μ α) (modifiedMassSq μ νSq α)
        (fun q ↦ (1 + q.2) ^ α * U q) x t =
      (1 + t) ^ α * linearWaveOp n μ νSq U x t :=
  linearWaveOp_scale_mul_of_slices μ νSq α ht
    (hU.comp x ((contDiff_id.prodMk contDiff_const).contDiffAt))
    (hU.comp t ((contDiff_const.prodMk contDiff_id).contDiffAt))

/-- Equivalence of the homogeneous linear wave equations for $U$ and
$V(x, t) = (1 + t)^\alpha U(x, t)$ when $t > -1$ and $U$ is $C^2$ at $(x, t)$. -/
theorem linearWaveOp_scale_eq_zero_iff {n : ℕ} (μ ν α : ℝ) {U : Space n × ℝ → ℝ}
    {x : Space n} {t : ℝ} (ht : -1 < t) (hU : ContDiffAt ℝ 2 U (x, t)) :
    linearWaveOp n μ (ν ^ 2) U x t = 0 ↔
      linearWaveOp n (modifiedDamping μ α) (modifiedMassSq μ (ν ^ 2) α)
        (fun q ↦ (1 + q.2) ^ α * U q) x t = 0 := by
  rw [linearWaveOp_scale_mul μ (ν ^ 2) α ht hU]
  have hw_pos : 0 < (1 + t) ^ α := Real.rpow_pos_of_pos (by linarith) α
  exact ⟨fun h ↦ by rw [h, mul_zero], fun h ↦ (mul_eq_zero.mp h).resolve_left hw_pos.ne'⟩

/-! ### Smooth compactly supported spacetime test functions -/

/-- A function $\Phi : \mathbb{R}^n \times \mathbb{R} \to \mathbb{R}$ belongs to the smooth test
space $C_0^\infty(\mathbb{R}^n \times [0, T))$ when it is smooth (`ContDiff ℝ ∞`), has compact
topological support, and its topological support lies in $\mathbb{R}^n \times (-\infty, T)$. -/
def IsAdmissibleTestFunction (n : ℕ) (T : ℝ) (Φ : Space n × ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ Φ ∧ HasCompactSupport Φ ∧ tsupport Φ ⊆ Set.univ ×ˢ Set.Iio T

/-- Unfolding characterization of `IsAdmissibleTestFunction`. -/
@[simp, grind =]
theorem isAdmissibleTestFunction_iff (n : ℕ) (T : ℝ) (Φ : Space n × ℝ → ℝ) :
    IsAdmissibleTestFunction n T Φ ↔
      ContDiff ℝ ∞ Φ ∧ HasCompactSupport Φ ∧ tsupport Φ ⊆ Set.univ ×ˢ Set.Iio T := by rfl

/-- Definitional equality for `IsAdmissibleTestFunction`. -/
theorem isAdmissibleTestFunction_def (n : ℕ) (T : ℝ) (Φ : Space n × ℝ → ℝ) :
    IsAdmissibleTestFunction n T Φ =
      (ContDiff ℝ ∞ Φ ∧ HasCompactSupport Φ ∧ tsupport Φ ⊆ Set.univ ×ˢ Set.Iio T) := by rfl

/-- Smoothness projection from `IsAdmissibleTestFunction`. -/
theorem IsAdmissibleTestFunction.contDiff {n : ℕ} {T : ℝ} {Φ : Space n × ℝ → ℝ}
    (hΦ : IsAdmissibleTestFunction n T Φ) : ContDiff ℝ ∞ Φ := hΦ.1
/-- Compact-support projection from `IsAdmissibleTestFunction`. -/
theorem IsAdmissibleTestFunction.hasCompactSupport {n : ℕ} {T : ℝ} {Φ : Space n × ℝ → ℝ}
    (hΦ : IsAdmissibleTestFunction n T Φ) : HasCompactSupport Φ := hΦ.2.1
/-- Support-inclusion projection from `IsAdmissibleTestFunction`. -/
theorem IsAdmissibleTestFunction.tsupport_subset {n : ℕ} {T : ℝ} {Φ : Space n × ℝ → ℝ}
    (hΦ : IsAdmissibleTestFunction n T Φ) : tsupport Φ ⊆ Set.univ ×ˢ Set.Iio T := hΦ.2.2

/-- The zero function is an admissible test function on any time horizon $T$. -/
theorem isAdmissibleTestFunction_zero (n : ℕ) (T : ℝ) : IsAdmissibleTestFunction n T 0 :=
  ⟨contDiff_const, HasCompactSupport.zero, by simp⟩
/-- Closure of `IsAdmissibleTestFunction` under addition. -/
theorem IsAdmissibleTestFunction.add {n : ℕ} {T : ℝ} {Φ Ψ : Space n × ℝ → ℝ}
    (hΦ : IsAdmissibleTestFunction n T Φ) (hΨ : IsAdmissibleTestFunction n T Ψ) :
    IsAdmissibleTestFunction n T (Φ + Ψ) :=
  ⟨hΦ.contDiff.add hΨ.contDiff, hΦ.hasCompactSupport.add hΨ.hasCompactSupport,
    (tsupport_add Φ Ψ).trans (union_subset hΦ.tsupport_subset hΨ.tsupport_subset)⟩
/-- Closure of `IsAdmissibleTestFunction` under negation. -/
theorem IsAdmissibleTestFunction.neg {n : ℕ} {T : ℝ} {Φ : Space n × ℝ → ℝ}
    (hΦ : IsAdmissibleTestFunction n T Φ) : IsAdmissibleTestFunction n T (-Φ) :=
  ⟨hΦ.contDiff.neg, hΦ.hasCompactSupport.neg, by simpa [tsupport_neg] using hΦ.tsupport_subset⟩
/-- Closure of `IsAdmissibleTestFunction` under subtraction. -/
theorem IsAdmissibleTestFunction.sub {n : ℕ} {T : ℝ} {Φ Ψ : Space n × ℝ → ℝ}
    (hΦ : IsAdmissibleTestFunction n T Φ) (hΨ : IsAdmissibleTestFunction n T Ψ) :
    IsAdmissibleTestFunction n T (Φ - Ψ) := by simpa [sub_eq_add_neg] using hΦ.add hΨ.neg
/-- Closure of `IsAdmissibleTestFunction` under real scalar multiplication. -/
theorem IsAdmissibleTestFunction.const_smul {n : ℕ} {T : ℝ} {Φ : Space n × ℝ → ℝ}
    (hΦ : IsAdmissibleTestFunction n T Φ) (c : ℝ) : IsAdmissibleTestFunction n T (c • Φ) :=
  ⟨hΦ.contDiff.const_smul c, hΦ.hasCompactSupport.smul_left,
    (tsupport_smul_subset_right (fun _ ↦ c) Φ).trans hΦ.tsupport_subset⟩
/-- Multiplying an admissible test function by a smooth function yields an admissible test
function. -/
theorem IsAdmissibleTestFunction.mul_smooth_right {n : ℕ} {T : ℝ} {Φ Ψ : Space n × ℝ → ℝ}
    (hΦ : IsAdmissibleTestFunction n T Φ) (hΨ : ContDiff ℝ ∞ Ψ) :
    IsAdmissibleTestFunction n T (fun q ↦ Φ q * Ψ q) :=
  ⟨hΦ.contDiff.mul hΨ, hΦ.hasCompactSupport.mul_right,
    (tsupport_mul_subset_left (f := Φ) (g := Ψ)).trans hΦ.tsupport_subset⟩
/-- Multiplying a smooth function on the right by an admissible test function yields an admissible
test function. -/
theorem IsAdmissibleTestFunction.mul_smooth_left {n : ℕ} {T : ℝ} {Φ Ψ : Space n × ℝ → ℝ}
    (hΨ : ContDiff ℝ ∞ Ψ) (hΦ : IsAdmissibleTestFunction n T Φ) :
    IsAdmissibleTestFunction n T (fun q ↦ Ψ q * Φ q) :=
  ⟨hΨ.mul hΦ.contDiff, hΦ.hasCompactSupport.mul_left,
    (tsupport_mul_subset_right (f := Ψ) (g := Φ)).trans hΦ.tsupport_subset⟩

/-- Every fixed-time spatial slice $x \mapsto \Phi(x, t)$ of an admissible test function is
smooth. -/
theorem IsAdmissibleTestFunction.contDiff_space_slice {n : ℕ} {T : ℝ} {Φ : Space n × ℝ → ℝ}
    (hΦ : IsAdmissibleTestFunction n T Φ) (t : ℝ) : ContDiff ℝ ∞ (fun x ↦ Φ (x, t)) :=
  hΦ.contDiff.comp (contDiff_id.prodMk contDiff_const)
/-- Every fixed-point temporal slice $s \mapsto \Phi(x, s)$ of an admissible test function is
smooth. -/
theorem IsAdmissibleTestFunction.contDiff_time_slice {n : ℕ} {T : ℝ} {Φ : Space n × ℝ → ℝ}
    (hΦ : IsAdmissibleTestFunction n T Φ) (x : Space n) : ContDiff ℝ ∞ (fun s ↦ Φ (x, s)) :=
  hΦ.contDiff.comp (contDiff_const.prodMk contDiff_id)
/-- Every fixed-time spatial slice $x \mapsto \Phi(x, t)$ has compact support in $\mathbb{R}^n$. -/
theorem IsAdmissibleTestFunction.hasCompactSupport_space_slice {n : ℕ} {T : ℝ}
    {Φ : Space n × ℝ → ℝ} (hΦ : IsAdmissibleTestFunction n T Φ) (t : ℝ) :
    HasCompactSupport (fun x ↦ Φ (x, t)) :=
  HasCompactSupport.of_support_subset_isCompact (hΦ.hasCompactSupport.image continuous_fst)
    fun x hx ↦ ⟨(x, t), subset_tsupport Φ hx, rfl⟩
/-- An admissible test function vanishes identically for all times $t \ge T$. -/
theorem IsAdmissibleTestFunction.apply_eq_zero_of_le {n : ℕ} {T : ℝ} {Φ : Space n × ℝ → ℝ}
    (hΦ : IsAdmissibleTestFunction n T Φ) (x : Space n) {t : ℝ} (ht : T ≤ t) : Φ (x, t) = 0 := by
  by_contra hne
  exact not_lt_of_ge ht (hΦ.tsupport_subset (subset_tsupport Φ hne)).2
/-- Uniform spatial radius bound on the support of an admissible test function. -/
theorem IsAdmissibleTestFunction.exists_norm_bound {n : ℕ} {T : ℝ} {Φ : Space n × ℝ → ℝ}
    (hΦ : IsAdmissibleTestFunction n T Φ) : ∃ M > 0, ∀ x s, Φ (x, s) ≠ 0 → ‖x‖ ≤ M := by
  obtain ⟨M₀, hM₀⟩ := (hΦ.hasCompactSupport.image continuous_fst).isBounded.exists_norm_le
  exact ⟨max M₀ 1, by positivity, fun x s hne ↦
    (hM₀ x ⟨(x, s), subset_tsupport Φ hne, rfl⟩).trans (le_max_left M₀ 1)⟩
/-- For $T > 0$, there exists a non-negative admissible test function on
$\mathbb{R}^n \times [0, T)$ taking the value $1$ at $(0, 0)$. -/
theorem exists_admissibleTestFunction_apply_zero_eq_one (n : ℕ) {T : ℝ} (hT : 0 < T) :
    ∃ Φ : Space n × ℝ → ℝ,
      IsAdmissibleTestFunction n T Φ ∧ (∀ q, 0 ≤ Φ q) ∧ Φ (0, 0) = 1 := by
  let b : ContDiffBump (0 : Space n × ℝ) := ⟨T / 4, T / 2, by linarith, by linarith⟩
  refine ⟨b, ⟨(b.contDiff : ContDiff ℝ ∞ b), b.hasCompactSupport, ?_⟩, fun _ ↦ b.nonneg,
    b.one_of_mem_closedBall (Metric.mem_closedBall_self (by change 0 ≤ T / 4; linarith))⟩
  rw [b.tsupport_eq]
  intro q hq
  refine ⟨trivial, ?_⟩
  simp only [mem_Iio]
  have hnorm : ‖q‖ ≤ T / 2 := mem_closedBall_zero_iff.mp hq
  have h2 : |q.2| ≤ ‖q‖ := by simpa [Real.norm_eq_abs] using norm_snd_le q
  linarith [le_abs_self q.2]

/-! ### Energy solutions, forward light-cone support, and initial data -/

/-- Weak solution of the scale-invariant semilinear wave equation on $[0, T)$ in the energy space
$C([0, T), H^1(\mathbb{R}^n)) \cap C^1([0, T), L^2(\mathbb{R}^n))$ with
$\partial_t u \in L^p_{\mathrm{loc}}(\mathbb{R}^n \times (0, T))$ and initial data
$(\varepsilon f, \varepsilon g)$. -/
structure EnergySolution (n : ℕ) (μ ν p ε T : ℝ) (f : H1Space n) (g : L2Space n) where
  /-- Spatial $H^1(\mathbb{R}^n)$ displacement trajectory $t \mapsto u(\cdot, t)$. -/
  u : ℝ → H1Space n
  /-- Spatial $L^2(\mathbb{R}^n)$ velocity trajectory $t \mapsto \partial_t u(\cdot, t)$. -/
  ut : ℝ → L2Space n
  /-- Measurable spacetime representative $(x, t) \mapsto \partial_t u(x, t)$. -/
  utSpacetime : Space n × ℝ → ℝ
  /-- Continuity of $u : [0, T) \to H^1(\mathbb{R}^n)$. -/
  continuousOn_u : ContinuousOn u (Ico 0 T)
  /-- Continuity of $\partial_t u : [0, T) \to L^2(\mathbb{R}^n)$. -/
  continuousOn_ut : ContinuousOn ut (Ico 0 T)
  /-- Time differentiability of $t \mapsto u(\cdot, t)$ in $L^2(\mathbb{R}^n)$ on $[0, T)$. -/
  hasDerivWithinAt_u :
    ∀ t ∈ Ico 0 T, HasDerivWithinAt (fun s ↦ TauCeti.W1p.value (u s)) (ut t) (Ico 0 T) t
  /-- Slicewise almost-everywhere agreement between `utSpacetime` and `ut t` on $[0, T)$. -/
  utSpacetime_ae_eq :
    ∀ t ∈ Ico 0 T, (fun x ↦ utSpacetime (x, t)) =ᵐ[volume] (ut t : Space n → ℝ)
  /-- Joint strong measurability of `utSpacetime` on $\mathbb{R}^n \times (0, T)$. -/
  aestronglyMeasurable_utSpacetime :
    AEStronglyMeasurable utSpacetime (volume.restrict (Set.univ ×ˢ Ioo 0 T))
  /-- Local $L^p$ integrability on compact subsets of $\mathbb{R}^n \times (0, T)$. -/
  memLp_loc_utSpacetime :
    ∀ K : Set (Space n × ℝ), IsCompact K → K ⊆ Set.univ ×ˢ Ioo 0 T →
      MemLp utSpacetime (ENNReal.ofReal p) (volume.restrict K)
  /-- Initial displacement $u(\cdot, 0) = \varepsilon f$ in $H^1(\mathbb{R}^n)$. -/
  u_zero : u 0 = ε • f
  /-- Initial velocity $\partial_t u(\cdot, 0) = \varepsilon g$ in $L^2(\mathbb{R}^n)$. -/
  ut_zero : ut 0 = ε • g
  /-- Product integrability of $|\partial_t u|^p \Phi$ on $\mathbb{R}^n \times (0, t)$, ensuring
  the nonlinear integral is finite rather than taking a totalized default value. -/
  integrableOn_nonlin :
    ∀ Φ : Space n × ℝ → ℝ, IsAdmissibleTestFunction n T Φ → ∀ t ∈ Ico 0 T,
      IntegrableOn (fun q : Space n × ℝ ↦ |utSpacetime q| ^ p * Φ q)
        (Set.univ ×ˢ Ioo 0 t) volume
  /-- Distributional energy-solution identity on $[0, t]$ for every admissible test function
  $\Phi \in C_0^\infty(\mathbb{R}^n \times [0, T))$ and $t \in [0, T)$. -/
  weak_eq :
    ∀ Φ : Space n × ℝ → ℝ, IsAdmissibleTestFunction n T Φ → ∀ t ∈ Ico 0 T,
      (∫ x, ut t x * Φ (x, t)) - (∫ x, ut 0 x * Φ (x, 0))
        - (∫ s in Ioo 0 t, ∫ x, ut s x * deriv (fun τ ↦ Φ (x, τ)) s)
        + (∫ s in Ioo 0 t,
            ∫ x, ⟪TauCeti.W1p.gradient (u s) x, gradient (fun y ↦ Φ (y, s)) x⟫_ℝ)
        + (∫ s in Ioo 0 t, ∫ x, (μ / (1 + s)) * ut s x * Φ (x, s))
        + (∫ s in Ioo 0 t,
            ∫ x, (ν ^ 2 / (1 + s) ^ 2) * TauCeti.W1p.value (u s) x * Φ (x, s))
        = ∫ s in Ioo 0 t, ∫ x, |utSpacetime (x, s)| ^ p * Φ (x, s)

/-- Reformulation of `EnergySolution.weak_eq` using oriented interval integrals $\int_0^t$. -/
theorem EnergySolution.weak_eq_intervalIntegral {n : ℕ} {μ ν p ε T : ℝ}
    {f : H1Space n} {g : L2Space n} (sol : EnergySolution n μ ν p ε T f g)
    {Φ : Space n × ℝ → ℝ} (hΦ : IsAdmissibleTestFunction n T Φ) {t : ℝ} (ht : t ∈ Ico 0 T) :
    (∫ x, sol.ut t x * Φ (x, t)) - (∫ x, sol.ut 0 x * Φ (x, 0))
      - (∫ s in (0 : ℝ)..t, ∫ x, sol.ut s x * deriv (fun τ ↦ Φ (x, τ)) s)
      + (∫ s in (0 : ℝ)..t,
          ∫ x, ⟪TauCeti.W1p.gradient (sol.u s) x, gradient (fun y ↦ Φ (y, s)) x⟫_ℝ)
      + (∫ s in (0 : ℝ)..t, ∫ x, (μ / (1 + s)) * sol.ut s x * Φ (x, s))
      + (∫ s in (0 : ℝ)..t,
          ∫ x, (ν ^ 2 / (1 + s) ^ 2) * TauCeti.W1p.value (sol.u s) x * Φ (x, s))
      = ∫ s in (0 : ℝ)..t, ∫ x, |sol.utSpacetime (x, s)| ^ p * Φ (x, s) := by
  simp only [intervalIntegral.integral_of_le ht.1, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  exact sol.weak_eq Φ hΦ t ht

/-- On $(0, T)$, `sol.u` has classical two-sided $L^2(\mathbb{R}^n)$ derivative `sol.ut t`. -/
theorem EnergySolution.hasDerivAt_u {n : ℕ} {μ ν p ε T : ℝ}
    {f : H1Space n} {g : L2Space n} (sol : EnergySolution n μ ν p ε T f g)
    {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun s ↦ TauCeti.W1p.value (sol.u s)) (sol.ut t) t :=
  (sol.hasDerivWithinAt_u t (Ioo_subset_Ico_self ht)).hasDerivAt
    (Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) Ioo_subset_Ico_self)

/-- Zero energy solution corresponding to zero initial data $(0, 0)$ whenever $p \ne 0$. -/
def EnergySolution.zero (n : ℕ) (μ ν p ε T : ℝ) (hp : p ≠ 0) :
    EnergySolution n μ ν p ε T 0 0 where
  u := fun _ ↦ 0
  ut := fun _ ↦ 0
  utSpacetime := fun _ ↦ 0
  continuousOn_u := continuousOn_const
  continuousOn_ut := continuousOn_const
  hasDerivWithinAt_u := fun t _ ↦ by
    simpa only [w1p_value_zero] using hasDerivWithinAt_const t (Ico 0 T) (0 : L2Space n)
  utSpacetime_ae_eq := fun _ _ ↦ (l2_zero_ae n).symm
  aestronglyMeasurable_utSpacetime := aestronglyMeasurable_zero
  memLp_loc_utSpacetime := fun _ _ _ ↦ MemLp.zero
  u_zero := (smul_zero ε).symm
  ut_zero := (smul_zero ε).symm
  integrableOn_nonlin := fun _ _ _ _ ↦ by simp [Real.zero_rpow hp]
  weak_eq := fun _ _ _ _ ↦ by simp [Real.zero_rpow hp]

/-- Forward light-cone support condition $\mathrm{supp}(u) \subseteq \{(x, t) : \|x\| \le t + R\}$
for an energy solution on $[0, T)$. -/
def HasConeSupport {n : ℕ} {μ ν p ε T : ℝ} {f : H1Space n} {g : L2Space n}
    (sol : EnergySolution n μ ν p ε T f g) (R : ℝ) : Prop :=
  ∀ t ∈ Ico 0 T, ∀ᵐ x ∂(volume : Measure (Space n)),
    t + R < ‖x‖ → TauCeti.W1p.value (sol.u t) x = 0

/-- Unfolding characterization of `HasConeSupport`. -/
@[simp, grind =]
theorem hasConeSupport_iff {n : ℕ} {μ ν p ε T : ℝ} {f : H1Space n} {g : L2Space n}
    (sol : EnergySolution n μ ν p ε T f g) (R : ℝ) :
    HasConeSupport sol R ↔
      ∀ t ∈ Ico 0 T, ∀ᵐ x ∂(volume : Measure (Space n)),
        t + R < ‖x‖ → TauCeti.W1p.value (sol.u t) x = 0 := by rfl

/-- Definitional equality for `HasConeSupport`. -/
theorem hasConeSupport_def {n : ℕ} {μ ν p ε T : ℝ} {f : H1Space n} {g : L2Space n}
    (sol : EnergySolution n μ ν p ε T f g) (R : ℝ) :
    HasConeSupport sol R =
      (∀ t ∈ Ico 0 T, ∀ᵐ x ∂(volume : Measure (Space n)),
        t + R < ‖x‖ → TauCeti.W1p.value (sol.u t) x = 0) := by rfl

/-- The zero energy solution satisfies `HasConeSupport` for every radius $R$. -/
theorem hasConeSupport_zero (n : ℕ) (μ ν p ε T R : ℝ) (hp : p ≠ 0) :
    HasConeSupport (EnergySolution.zero n μ ν p ε T hp) R := by
  intro t _
  filter_upwards [l2_zero_ae n] with x hx _
  simp [EnergySolution.zero]

/-- Light-cone support of `sol.u` automatically propagates to its weak spatial gradient
`TauCeti.W1p.gradient (sol.u t)` on every time slice $t \in [0, T)$. -/
theorem HasConeSupport.gradient_ae_eq_zero {n : ℕ} {μ ν p ε T R : ℝ}
    {f : H1Space n} {g : L2Space n} {sol : EnergySolution n μ ν p ε T f g}
    (hcone : HasConeSupport sol R) {t : ℝ} (ht : t ∈ Ico 0 T) :
    ∀ᵐ x ∂(volume : Measure (Space n)),
      t + R < ‖x‖ → TauCeti.W1p.gradient (sol.u t) x = 0 := by
  have hu_ball :
      ∀ᵐ x ∂(volume : Measure (Space n)).restrict ((⊤ : Opens (Space n)) : Set (Space n)),
        x ∉ Metric.closedBall (0 : Space n) (t + R) → TauCeti.W1p.value (sol.u t) x = 0 := by
    refine ae_restrict_top_iff.mpr ((hcone t ht).mono fun x hx hx_not ↦ hx ?_)
    simpa [Metric.mem_closedBall, dist_zero_right] using hx_not
  have hgrad := ae_restrict_top_iff.mp
    (TauCeti.W1p.gradient_ae_eq_zero_of_value_ae_eq_zero_of_isClosed
      Metric.isClosed_closedBall hu_ball)
  filter_upwards [hgrad] with x hx hx_gt
  exact hx (by simpa [Metric.mem_closedBall, dist_zero_right] using hx_gt)

/-- Light-cone support of `sol.u` automatically propagates to its $L^2(\mathbb{R}^n)$ time
derivative `sol.ut t` on every time slice $t \in [0, T)$. -/
theorem HasConeSupport.ut_ae_eq_zero {n : ℕ} {μ ν p ε T R : ℝ}
    {f : H1Space n} {g : L2Space n} {sol : EnergySolution n μ ν p ε T f g}
    (hcone : HasConeSupport sol R) {t : ℝ} (ht : t ∈ Ico 0 T) :
    ∀ᵐ x ∂(volume : Measure (Space n)),
      t + R < ‖x‖ → sol.ut t x = 0 := by
  have hstep : ∀ k : ℕ, ∀ᵐ x ∂(volume : Measure (Space n)),
      t + R + 1 / ((k : ℝ) + 1) < ‖x‖ → sol.ut t x = 0 := by
    intro k
    set δ : ℝ := 1 / ((k : ℝ) + 1)
    have hδ : 0 < δ := by positivity
    set U : Set (Space n) := {x : Space n | t + R + δ < ‖x‖}
    have hU_meas : MeasurableSet U := (isOpen_lt continuous_const continuous_norm).measurableSet
    set μtop := (volume : Measure (Space n)).restrict ((⊤ : Opens (Space n)) : Set (Space n))
    have hw_mem : MemLp (U.indicator (sol.ut t : Space n → ℝ)) 2 μtop :=
      MemLp.indicator hU_meas.nullMeasurableSet (Lp.memLp (sol.ut t))
    set w : L2Space n := hw_mem.toLp (U.indicator (sol.ut t : Space n → ℝ))
    have hw_ae : (w : Space n → ℝ) =ᵐ[volume] U.indicator (sol.ut t : Space n → ℝ) :=
      ae_eq_restrict_top_iff.mp hw_mem.coeFn_toLp
    have hderiv_inner :
        HasDerivWithinAt (fun s ↦ ⟪w, TauCeti.W1p.value (sol.u s)⟫_ℝ)
          ⟪w, sol.ut t⟫_ℝ (Ico 0 T) t :=
      (innerSL ℝ w).hasFDerivAt.comp_hasDerivWithinAt t (sol.hasDerivWithinAt_u t ht)
    have hev_zero :
        (fun s ↦ ⟪w, TauCeti.W1p.value (sol.u s)⟫_ℝ) =ᶠ[𝓝[Ico 0 T] t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (by linarith : t < t + δ)),
        self_mem_nhdsWithin] with s hs_lt hs_Ico
      rw [L2.inner_def]
      refine integral_eq_zero_of_ae (ae_eq_restrict_top_iff.mpr ?_)
      filter_upwards [hw_ae, hcone s hs_Ico] with x hwx hsx
      change ⟪w x, TauCeti.W1p.value (sol.u s) x⟫_ℝ = 0
      by_cases hxU : x ∈ U
      · have hgt : s + R < ‖x‖ := by
          have hx_norm : t + R + δ < ‖x‖ := hxU
          have hs_val : s < t + δ := hs_lt
          linarith
        rw [hsx hgt, inner_zero_right]
      · rw [hwx, Set.indicator_of_notMem hxU, inner_zero_left]
    have hderiv_zero : HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ)) ⟪w, sol.ut t⟫_ℝ (Ico 0 T) t :=
      hderiv_inner.congr_of_eventuallyEq hev_zero.symm (hev_zero.self_of_nhdsWithin ht).symm
    have hinner_eq_zero : ⟪w, sol.ut t⟫_ℝ = 0 :=
      UniqueDiffWithinAt.eq_deriv (Ico 0 T) (uniqueDiffOn_Ico 0 T t ht)
        hderiv_zero (hasDerivWithinAt_const t (Ico 0 T) (0 : ℝ))
    have hww_eq : ⟪w, w⟫_ℝ = ⟪w, sol.ut t⟫_ℝ := by
      rw [L2.inner_def, L2.inner_def]
      refine integral_congr_ae (ae_eq_restrict_top_iff.mpr (hw_ae.mono fun x hwx ↦ ?_))
      by_cases hxU : x ∈ U <;> simp [hwx, hxU]
    have hw_eq_zero : w = 0 := inner_self_eq_zero.mp (hww_eq.trans hinner_eq_zero)
    have hind_zero : U.indicator (sol.ut t : Space n → ℝ) =ᵐ[volume] 0 :=
      hw_ae.symm.trans (by rw [hw_eq_zero]; exact l2_zero_ae n)
    filter_upwards [hind_zero] with x hx hx_gt
    have hxU : x ∈ U := hx_gt
    simpa [hxU] using hx
  rw [← ae_all_iff] at hstep
  filter_upwards [hstep] with x hx hx_gt
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hx_gt)
  exact hx k (by linarith)

/-- Light-cone support propagates to the slicewise spacetime velocity representative
`sol.utSpacetime (x, t)` for every $t \in [0, T)$. -/
theorem HasConeSupport.utSpacetime_ae_eq_zero {n : ℕ} {μ ν p ε T R : ℝ}
    {f : H1Space n} {g : L2Space n} {sol : EnergySolution n μ ν p ε T f g}
    (hcone : HasConeSupport sol R) {t : ℝ} (ht : t ∈ Ico 0 T) :
    ∀ᵐ x ∂(volume : Measure (Space n)),
      t + R < ‖x‖ → sol.utSpacetime (x, t) = 0 := by
  filter_upwards [sol.utSpacetime_ae_eq t ht, hcone.ut_ae_eq_zero ht] with x heq hzero hgt
  exact heq.trans (hzero hgt)

/-- Light-cone support propagates to product-measure almost-everywhere vanishing of
`sol.utSpacetime` outside $\{(x, s) : \|x\| \le s + R\}$ on $\mathbb{R}^n \times (0, T)$. -/
theorem HasConeSupport.utSpacetime_ae_eq_zero_prod {n : ℕ} {μ ν p ε T R : ℝ}
    {f : H1Space n} {g : L2Space n} {sol : EnergySolution n μ ν p ε T f g}
    (hcone : HasConeSupport sol R) :
    ∀ᵐ q ∂(volume : Measure (Space n × ℝ)),
      q.2 ∈ Ioo 0 T → q.2 + R < ‖q.1‖ → sol.utSpacetime q = 0 := by
  have hS_meas : MeasurableSet (Set.univ ×ˢ Ioo 0 T : Set (Space n × ℝ)) :=
    MeasurableSet.univ.prod measurableSet_Ioo
  set v : Space n × ℝ → ℝ := sol.aestronglyMeasurable_utSpacetime.mk sol.utSpacetime
  have hv_meas : Measurable v := sol.aestronglyMeasurable_utSpacetime.measurable_mk
  have hv_ae : ∀ᵐ q ∂(volume : Measure (Space n × ℝ)),
      q.2 ∈ Ioo 0 T → sol.utSpacetime q = v q := by
    filter_upwards [(ae_restrict_iff' hS_meas).mp sol.aestronglyMeasurable_utSpacetime.ae_eq_mk]
      with q hq hqT
    exact hq ⟨trivial, hqT⟩
  have hvol_prod : (volume : Measure (Space n × ℝ)) =
      (volume : Measure (Space n)).prod (volume : Measure ℝ) := rfl
  have hv_slice : ∀ᵐ s ∂(volume : Measure ℝ), ∀ᵐ x ∂(volume : Measure (Space n)),
      s ∈ Ioo 0 T → sol.utSpacetime (x, s) = v (x, s) :=
    Measure.ae_ae_of_ae_prod <|
      (Measure.measurePreserving_swap
        (μ := (volume : Measure ℝ)) (ν := (volume : Measure (Space n))))
        |>.quasiMeasurePreserving.tendsto_ae.eventually hv_ae
  have hv_zero_slice : ∀ᵐ s ∂(volume : Measure ℝ), ∀ᵐ x ∂(volume : Measure (Space n)),
      s ∈ Ioo 0 T ∧ s + R < ‖x‖ → v (x, s) = 0 := by
    filter_upwards [hv_slice] with s hs
    by_cases hsT : s ∈ Ioo 0 T
    · filter_upwards [hs, hcone.utSpacetime_ae_eq_zero (Ioo_subset_Ico_self hsT)]
        with x heq hzero ⟨_, hgt⟩
      exact (heq hsT).symm.trans (hzero hgt)
    · exact ae_of_all _ fun _ ⟨h, _⟩ ↦ False.elim (hsT h)
  have hset_meas :
      MeasurableSet {q : Space n × ℝ | q.2 ∈ Ioo 0 T ∧ q.2 + R < ‖q.1‖ → v q = 0} := by
    have hcond : MeasurableSet {q : Space n × ℝ | q.2 ∈ Ioo 0 T ∧ q.2 + R < ‖q.1‖} :=
      (measurable_snd measurableSet_Ioo).inter
        (isOpen_lt (continuous_snd.add continuous_const)
          (continuous_norm.comp continuous_fst)).measurableSet
    convert hcond.compl.union (hv_meas (measurableSet_singleton 0)) using 1
    ext q; exact imp_iff_not_or
  have hv_prod : ∀ᵐ q ∂(volume : Measure (Space n × ℝ)),
      q.2 ∈ Ioo 0 T ∧ q.2 + R < ‖q.1‖ → v q = 0 := by
    rw [hvol_prod, Measure.ae_prod_iff_ae_ae hset_meas, Measure.ae_ae_comm hset_meas]
    exact hv_zero_slice
  filter_upwards [hv_ae, hv_prod] with q heq hzero hT hgt
  exact (heq hT).trans (hzero ⟨hT, hgt⟩)

/-! ### Non-negative compactly supported initial data -/

/-- Non-negative initial data $(f, g) \in H^1(\mathbb{R}^n) \times L^2(\mathbb{R}^n)$ supported in
the open ball $B(0, R)$. -/
def IsNonnegCompactInitialData (n : ℕ) (R : ℝ) (f : H1Space n) (g : L2Space n) : Prop :=
  (∀ᵐ x ∂(volume : Measure (Space n)), 0 ≤ TauCeti.W1p.value f x) ∧
    (∀ᵐ x ∂(volume : Measure (Space n)), 0 ≤ g x) ∧
    (∀ᵐ x ∂(volume : Measure (Space n)), x ∉ Metric.ball (0 : Space n) R →
      TauCeti.W1p.value f x = 0) ∧
    (∀ᵐ x ∂(volume : Measure (Space n)), x ∉ Metric.ball (0 : Space n) R → g x = 0)

/-- Unfolding characterization of `IsNonnegCompactInitialData`. -/
@[simp, grind =]
theorem isNonnegCompactInitialData_iff (n : ℕ) (R : ℝ) (f : H1Space n) (g : L2Space n) :
    IsNonnegCompactInitialData n R f g ↔
      (∀ᵐ x ∂(volume : Measure (Space n)), 0 ≤ TauCeti.W1p.value f x) ∧
        (∀ᵐ x ∂(volume : Measure (Space n)), 0 ≤ g x) ∧
        (∀ᵐ x ∂(volume : Measure (Space n)), x ∉ Metric.ball (0 : Space n) R →
          TauCeti.W1p.value f x = 0) ∧
        (∀ᵐ x ∂(volume : Measure (Space n)), x ∉ Metric.ball (0 : Space n) R → g x = 0) := by rfl

/-- Definitional equality for `IsNonnegCompactInitialData`. -/
theorem isNonnegCompactInitialData_def (n : ℕ) (R : ℝ) (f : H1Space n) (g : L2Space n) :
    IsNonnegCompactInitialData n R f g =
      ((∀ᵐ x ∂(volume : Measure (Space n)), 0 ≤ TauCeti.W1p.value f x) ∧
        (∀ᵐ x ∂(volume : Measure (Space n)), 0 ≤ g x) ∧
        (∀ᵐ x ∂(volume : Measure (Space n)), x ∉ Metric.ball (0 : Space n) R →
          TauCeti.W1p.value f x = 0) ∧
        (∀ᵐ x ∂(volume : Measure (Space n)), x ∉ Metric.ball (0 : Space n) R → g x = 0)) := by rfl

/-- If $(f, g)$ satisfies `IsNonnegCompactInitialData n R f g` and $(f, g) \ne (0, 0)$, then the
support radius $R$ is strictly positive. -/
theorem IsNonnegCompactInitialData.radius_pos {n : ℕ} {R : ℝ} {f : H1Space n} {g : L2Space n}
    (hfg : IsNonnegCompactInitialData n R f g) (hne : f ≠ 0 ∨ g ≠ 0) : 0 < R := by
  by_contra hR_le
  push Not at hR_le
  have hball : Metric.ball (0 : Space n) R = ∅ := Metric.ball_eq_empty.mpr hR_le
  rcases hne with hf_ne | hg_ne
  · refine hf_ne (TauCeti.W1p.ext_value (Lp.ext ?_))
    rw [w1p_value_zero]
    refine ae_eq_restrict_top_iff.mpr ?_
    filter_upwards [hfg.2.2.1, l2_zero_ae n] with x hx hx0
    rw [hball] at hx; exact (hx (Set.notMem_empty x)).trans hx0.symm
  · refine hg_ne (Lp.ext (ae_eq_restrict_top_iff.mpr ?_))
    filter_upwards [hfg.2.2.2, l2_zero_ae n] with x hx hx0
    rw [hball] at hx; exact (hx (Set.notMem_empty x)).trans hx0.symm

/-- Any $L^2(\mathbb{R}^n)$ function vanishing almost everywhere outside $B(0, R)$ is integrable
against any continuous weight on $\mathbb{R}^n$. -/
theorem integrable_mul_of_ae_ball_zero_of_continuous {n : ℕ} {R : ℝ} (v : L2Space n)
    (hv : ∀ᵐ x ∂(volume : Measure (Space n)), x ∉ Metric.ball (0 : Space n) R → v x = 0)
    {ψ : Space n → ℝ} (hψ : Continuous ψ) :
    Integrable (fun x ↦ v x * ψ x) (volume : Measure (Space n)) := by
  set K : Set (Space n) := Metric.closedBall (0 : Space n) R
  have hK_compact : IsCompact K := isCompact_closedBall (0 : Space n) R
  have hK_meas : MeasurableSet K := Metric.isClosed_closedBall.measurableSet
  let _ : IsFiniteMeasure ((volume : Measure (Space n)).restrict K) :=
    ⟨by simp [hK_compact.measure_lt_top]⟩
  have hv_K : IntegrableOn (v : Space n → ℝ) K volume :=
    ((memLp_l2 v).restrict K).integrable one_le_two
  obtain ⟨C, hC⟩ := hK_compact.exists_bound_of_continuousOn hψ.continuousOn
  have hprod_K : IntegrableOn (fun x ↦ v x * ψ x) K volume := by
    refine Integrable.mono' (hv_K.norm.mul_const C)
      (hv_K.aestronglyMeasurable.mul (hψ.continuousOn.aestronglyMeasurable hK_meas)) ?_
    rw [ae_restrict_iff' hK_meas]
    exact ae_of_all _ fun x hxK ↦ by
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hC x hxK) (abs_nonneg _)
  have hae_ind : K.indicator (fun x ↦ v x * ψ x) =ᵐ[volume] fun x ↦ v x * ψ x := by
    filter_upwards [hv] with x hx
    by_cases hxK : x ∈ K
    · simp [hxK]
    · simp [hxK, hx fun hb ↦ hxK (Metric.ball_subset_closedBall hb)]
  exact ((integrable_indicator_iff hK_meas).mpr hprod_K).congr hae_ind

/-- For `IsNonnegCompactInitialData n R f g` with $(f, g) \ne (0, 0)$ and any positive continuous
weight $\psi : \mathbb{R}^n \to (0, \infty)$, the weighted initial-data pairing
$\int_{\mathbb{R}^n} (f(x) + g(x)) \psi(x) \, dx$ is strictly positive. -/
theorem IsNonnegCompactInitialData.integral_add_mul_pos {n : ℕ} {R : ℝ}
    {f : H1Space n} {g : L2Space n} (hfg : IsNonnegCompactInitialData n R f g)
    (hne : f ≠ 0 ∨ g ≠ 0) {ψ : Space n → ℝ} (hψ_cont : Continuous ψ) (hψ_pos : ∀ x, 0 < ψ x) :
    0 < ∫ x, (TauCeti.W1p.value f x + g x) * ψ x := by
  have hf_int :=
    integrable_mul_of_ae_ball_zero_of_continuous (TauCeti.W1p.value f) hfg.2.2.1 hψ_cont
  have hg_int := integrable_mul_of_ae_ball_zero_of_continuous g hfg.2.2.2 hψ_cont
  have hsplit : (∫ x, (TauCeti.W1p.value f x + g x) * ψ x) =
      (∫ x, TauCeti.W1p.value f x * ψ x) + ∫ x, g x * ψ x := by
    rw [show (fun x ↦ (TauCeti.W1p.value f x + g x) * ψ x) =
      fun x ↦ TauCeti.W1p.value f x * ψ x + g x * ψ x by ext x; ring, integral_add hf_int hg_int]
  have hf_nonneg := integral_nonneg_of_ae (hfg.1.mono fun x hx ↦ mul_nonneg hx (hψ_pos x).le)
  have hg_nonneg := integral_nonneg_of_ae (hfg.2.1.mono fun x hx ↦ mul_nonneg hx (hψ_pos x).le)
  rw [hsplit]
  rcases hne with hf_ne | hg_ne
  · have hf_pos : 0 < ∫ x, TauCeti.W1p.value f x * ψ x := by
      refine lt_of_le_of_ne hf_nonneg fun hzero ↦ hf_ne (TauCeti.W1p.ext_value (Lp.ext ?_))
      have hae0 := (integral_eq_zero_iff_of_nonneg_ae
        (hfg.1.mono fun x hx ↦ mul_nonneg hx (hψ_pos x).le) hf_int).mp hzero.symm
      rw [w1p_value_zero]
      refine ae_eq_restrict_top_iff.mpr ?_
      filter_upwards [hae0, l2_zero_ae n] with x hx hx0
      exact ((mul_eq_zero.mp hx).resolve_right (hψ_pos x).ne').trans hx0.symm
    linarith
  · have hg_pos : 0 < ∫ x, g x * ψ x := by
      refine lt_of_le_of_ne hg_nonneg fun hzero ↦ hg_ne (Lp.ext (ae_eq_restrict_top_iff.mpr ?_))
      have hae0 := (integral_eq_zero_iff_of_nonneg_ae
        (hfg.2.1.mono fun x hx ↦ mul_nonneg hx (hψ_pos x).le) hg_int).mp hzero.symm
      filter_upwards [hae0, l2_zero_ae n] with x hx hx0
      exact ((mul_eq_zero.mp hx).resolve_right (hψ_pos x).ne').trans hx0.symm
    linarith

/-- For every dimension $n$ and radius $R > 0$, there exist non-zero smooth bump initial data
$(f, g) \in H^1(\mathbb{R}^n) \times L^2(\mathbb{R}^n)$ satisfying `IsNonnegCompactInitialData`. -/
theorem exists_nonnegCompactInitialData_ne_zero (n : ℕ) {R : ℝ} (hR : 0 < R) :
    ∃ (f : H1Space n) (g : L2Space n),
      IsNonnegCompactInitialData n R f g ∧ f ≠ 0 ∧ g ≠ 0 := by
  let b : ContDiffBump (0 : Space n) := ⟨R / 4, R / 2, by linarith, by linarith⟩
  obtain ⟨f, hfv, _, _, _⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_hasCompactSupport
      (mu := (volume : Measure (Space n))) (p := 2)
      (b.contDiff : ContDiff ℝ 1 b) b.hasCompactSupport
  set g : L2Space n := TauCeti.W1p.value f
  have hg_ne : g ≠ 0 := by
    intro hg0
    have hg0_ae : (g : Space n → ℝ) =ᵐ[volume] 0 := by rw [hg0]; exact l2_zero_ae n
    have hb_zero : ∀ᵐ x ∂(volume : Measure (Space n)), (b : Space n → ℝ) x = 0 :=
      (hfv.symm.trans hg0_ae).mono fun _ hx ↦ hx
    have hpos_meas : 0 < (volume : Measure (Space n)) (Metric.closedBall (0 : Space n) (R / 4)) :=
      Metric.measure_closedBall_pos volume (0 : Space n) (by linarith)
    have hsub : Metric.closedBall (0 : Space n) (R / 4) ⊆ {x : Space n | ¬b x = 0} := fun x hx ↦ by
      rw [Set.mem_ofPred_eq, b.one_of_mem_closedBall hx]; exact one_ne_zero
    exact hpos_meas.ne' (measure_mono_null hsub (ae_iff.mp hb_zero))
  have hf_ne : f ≠ 0 := fun hf0 ↦ hg_ne (by simp [g, hf0])
  have hnonneg : ∀ᵐ x ∂(volume : Measure (Space n)), 0 ≤ TauCeti.W1p.value f x :=
    hfv.mono fun _ hx ↦ hx.symm ▸ b.nonneg
  have hsupp : ∀ᵐ x ∂(volume : Measure (Space n)),
      x ∉ Metric.ball (0 : Space n) R → TauCeti.W1p.value f x = 0 := by
    filter_upwards [hfv] with x hx hx_not
    rw [hx]
    apply image_eq_zero_of_notMem_tsupport
    rw [b.tsupport_eq]
    exact fun hx_cb ↦ hx_not (Metric.closedBall_subset_ball (by change R / 2 < R; linarith) hx_cb)
  exact ⟨f, g, ⟨hnonneg, hnonneg, hsupp, hsupp⟩, hf_ne, hg_ne⟩

end Papers.arxiv_2604_06478
