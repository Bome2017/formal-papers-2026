module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Nugent, Carmen Calatayud Fernandez,
   Susana N. Gomes, "Emergent structures in coupled opinion and network dynamics",
   arXiv:2602.03738 (v1), https://arxiv.org/abs/2602.03738v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_03738.Model
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Short-Time Weight Approximations and Initial Distribution Laws

Formalizes the short-time memory/logistic weight approximations, probability-space Erdős–Rényi
edge-weight moments, and pairwise opinion distance density and tail laws from Section 5
(`Section: Early dynamics`) of Nugent, Calatayud Fernández, and Gomes (`arXiv:2602.03738v1`).

## Main declarations

- `phiQuadApprox`, `memoryShortTimeEstimate`, `memoryShortTimeEstimate_eq_integral`:
  small-$t$ memory weight approximation (`eqn: d and phi approximations`, `eqn: memory estimate`,
  `main.tex:478-487`).
- `logisticExponentApprox`, `logisticShortTimeEstimate`, `hasDerivAt_logisticShortTimeEstimate`:
  small-$t$ logistic weight approximation (`eqn:logistic estimate`, `main.tex:490-491`).
- `memory_constantPhi_approx_bound`, `memory_shortTime_weight_bounds`: Duhamel comparison bound
  and short-time sandwich bounds for constant-$\phi$ memory dynamics (`main.tex:460-469`).
- `erEdgeWeightMeasure`, `erEdgeWeight_first_moment`, `erEdgeWeight_variance`,
  `erEdgeWeight_hasLaw_nonvacuous`, `normalizedWeightVariance_eq`: probability-space Erdős–Rényi
  initial edge weight distribution, mean $p / 2$, variance $p(1/3 - p/4)$, and normalized
  weight-moment variance identity (`main.tex:499-506`).
- `uniformDistanceDensity`, `orderedDistanceDensity`, `uniformDistanceDensity_eq_integral`,
  `integral_uniformDistanceDensity`, `integral_orderedDistanceDensity`, `uniformDiff_tail_prob`,
  `orderedDistance_tail_prob`, `uniformDistance_nonvacuous`: pairwise opinion distance densities on
  $[0, 2]$ and exact tail laws for i.i.d. $\mathrm{Uniform}[-1, 1]$ opinions (`main.tex:562-571`).

## Source correspondence

- `main.tex`: Section 5 (`Section: Early dynamics`, lines 453–583),
  short-time memory comparison (lines 460–469), `eqn: d and phi approximations` (lines 475–480),
  `eqn: memory estimate` (lines 484–487), `eqn:logistic estimate` (lines 490–491), Erdős–Rényi
  initial edge weight moments (lines 499–506), and initial distance density (lines 562–572).

## Formalization Notes

- In Section 5 (`main.tex:568-571`), the reported density $\frac{1}{2}(1 - d/2)$ for the
  ordered distance $d_{ij} \ge 0$ (`main.tex:562`) integrates to $1/2$ over $[0, 2]$, omitting
  the factor of $2$ from ordering $(x_i, x_j)$ when $x_j < x_i$.
- At `main.tex:505`, $\mathrm{Var}[(w_{ij}/k_i)^2]$ is written where $\mathrm{Var}[w_{ij}/k_i]$ is
  meant (`main.tex:776`).
-/

open Filter MeasureTheory ProbabilityTheory Topology

namespace Papers.arxiv_2602_03738

public section

/-- Quadratic Taylor approximation $\phi_{ij}(0) + s v_{ij}\phi'_{ij}(0) +
\frac{1}{2} s^2 v_{ij}^2 \phi''_{ij}(0)$ of $\phi(d_{ij}(s))$ (`eqn: phi approximation`,
`main.tex:478`). -/
@[expose] noncomputable def phiQuadApprox (φ₀ φ'₀ φ''₀ v s : ℝ) : ℝ :=
  φ₀ + s * v * φ'₀ + (1 / 2) * s ^ 2 * v ^ 2 * φ''₀

/-- Short-time approximation for memory weight dynamics (`eqn: memory estimate`,
`main.tex:484-487`). -/
@[expose] noncomputable def memoryShortTimeEstimate (w₀ v φ₀ φ'₀ φ''₀ t : ℝ) : ℝ :=
  w₀ * Real.exp (-t) + φ₀ * (1 - Real.exp (-t)) +
    v * φ'₀ * (t - 1 + Real.exp (-t)) +
    (1 / 2) * v ^ 2 * φ''₀ * ((t - 2) * t + 2 - 2 * Real.exp (-t))

theorem memoryShortTimeEstimate_def (w₀ v φ₀ φ'₀ φ''₀ t : ℝ) :
    memoryShortTimeEstimate w₀ v φ₀ φ'₀ φ''₀ t =
      w₀ * Real.exp (-t) + φ₀ * (1 - Real.exp (-t)) +
        v * φ'₀ * (t - 1 + Real.exp (-t)) +
        (1 / 2) * v ^ 2 * φ''₀ * ((t - 2) * t + 2 - 2 * Real.exp (-t)) := rfl

@[simp]
theorem memoryShortTimeEstimate_zero (w₀ v φ₀ φ'₀ φ''₀ : ℝ) :
    memoryShortTimeEstimate w₀ v φ₀ φ'₀ φ''₀ 0 = w₀ := by
  simp [memoryShortTimeEstimate_def]

theorem memoryShortTimeEstimate_eq_integral (w₀ v φ₀ φ'₀ φ''₀ t : ℝ) :
    memoryShortTimeEstimate w₀ v φ₀ φ'₀ φ''₀ t =
      w₀ * Real.exp (-t) +
        ∫ s in (0 : ℝ)..t, Real.exp (s - t) * phiQuadApprox φ₀ φ'₀ φ''₀ v s := by
  let F : ℝ → ℝ := fun s =>
    Real.exp (s - t) * (φ₀ + (s - 1) * v * φ'₀ + (1 / 2) * ((s - 2) * s + 2) * v ^ 2 * φ''₀)
  have hftc : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt F (Real.exp (s - t) * phiQuadApprox φ₀ φ'₀ φ''₀ v s) s := by
    intro s _
    have hexp : HasDerivAt (fun u => Real.exp (u - t)) (Real.exp (s - t)) s := by
      have hsub : HasDerivAt (fun u : ℝ => u - t) 1 s := by
        simpa using (hasDerivAt_id s).sub_const t
      exact ((Real.hasDerivAt_exp (s - t)).comp s hsub).congr_deriv (mul_one _)
    have hpoly : HasDerivAt
        (fun u => φ₀ + (u - 1) * v * φ'₀ + (1 / 2) * ((u - 2) * u + 2) * v ^ 2 * φ''₀)
        (v * φ'₀ + (1 / 2) * (2 * s - 2) * v ^ 2 * φ''₀) s := by
      have h1 : HasDerivAt (fun u => (u - 1) * v * φ'₀) (v * φ'₀) s :=
        ((((hasDerivAt_id s).sub_const (1 : ℝ)).mul_const v).mul_const φ'₀).congr_deriv (by ring)
      have h2 : HasDerivAt (fun u => (u - 2) * u + 2) (2 * s - 2) s :=
        ((((hasDerivAt_id s).sub_const (2 : ℝ)).mul (hasDerivAt_id s)).add_const
          (2 : ℝ)).congr_deriv (by dsimp; ring)
      have h3 : HasDerivAt (fun u => (1 / 2) * ((u - 2) * u + 2) * v ^ 2 * φ''₀)
          ((1 / 2) * (2 * s - 2) * v ^ 2 * φ''₀) s :=
        ((h2.const_mul (1 / 2 : ℝ)).mul_const (v ^ 2)).mul_const φ''₀
      exact (h1.const_add φ₀).add h3
    exact (hexp.mul hpoly).congr_deriv (by dsimp [phiQuadApprox]; ring)
  have hint : IntervalIntegrable
      (fun s => Real.exp (s - t) * phiQuadApprox φ₀ φ'₀ φ''₀ v s) volume 0 t := by
    have hcont : Continuous (fun s => Real.exp (s - t) * phiQuadApprox φ₀ φ'₀ φ''₀ v s) := by
      unfold phiQuadApprox; fun_prop
    exact hcont.intervalIntegrable 0 t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hftc hint]
  dsimp [F, memoryShortTimeEstimate]
  simp only [sub_self, Real.exp_zero, zero_sub]
  ring

/-- Integrated exponent $\lambda(t) = 2(\phi_{ij}(0)t + \frac{1}{2}t^2 v_{ij}\phi'_{ij}(0) +
\frac{1}{6}t^3 v_{ij}^2 \phi''_{ij}(0)) - t$ in the short-time logistic weight approximation
(`eqn:logistic estimate`, `main.tex:491`). -/
@[expose] noncomputable def logisticExponentApprox (v φ₀ φ'₀ φ''₀ t : ℝ) : ℝ :=
  2 * (φ₀ * t + (1 / 2) * t ^ 2 * v * φ'₀ + (1 / 6) * t ^ 3 * v ^ 2 * φ''₀) - t

/-- Short-time approximation for logistic weight dynamics (`eqn:logistic estimate`,
`main.tex:490`). -/
@[expose] noncomputable def logisticShortTimeEstimate (w₀ v φ₀ φ'₀ φ''₀ t : ℝ) : ℝ :=
  w₀ / (w₀ + (1 - w₀) * Real.exp (-logisticExponentApprox v φ₀ φ'₀ φ''₀ t))

@[simp]
theorem logisticShortTimeEstimate_zero (w₀ v φ₀ φ'₀ φ''₀ : ℝ) :
    logisticShortTimeEstimate w₀ v φ₀ φ'₀ φ''₀ 0 = w₀ := by
  simp [logisticShortTimeEstimate, logisticExponentApprox]

theorem hasDerivAt_logisticShortTimeEstimate (w₀ v φ₀ φ'₀ φ''₀ t : ℝ)
    (hden : w₀ + (1 - w₀) * Real.exp (-logisticExponentApprox v φ₀ φ'₀ φ''₀ t) ≠ 0) :
    HasDerivAt (logisticShortTimeEstimate w₀ v φ₀ φ'₀ φ''₀)
      (logisticShortTimeEstimate w₀ v φ₀ φ'₀ φ''₀ t *
        (1 - logisticShortTimeEstimate w₀ v φ₀ φ'₀ φ''₀ t) *
        (2 * phiQuadApprox φ₀ φ'₀ φ''₀ v t - 1)) t := by
  have hlam : HasDerivAt (logisticExponentApprox v φ₀ φ'₀ φ''₀)
      (2 * phiQuadApprox φ₀ φ'₀ φ''₀ v t - 1) t := by
    unfold logisticExponentApprox phiQuadApprox
    have h1 : HasDerivAt (fun s => φ₀ * s) φ₀ t := by
      simpa using (hasDerivAt_id t).const_mul φ₀
    have h2 : HasDerivAt (fun s => (1 / 2) * s ^ 2 * v * φ'₀) (t * v * φ'₀) t :=
      ((((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ)).mul_const v).mul_const φ'₀).congr_deriv
        (by ring)
    have h3 : HasDerivAt (fun s => (1 / 6) * s ^ 3 * v ^ 2 * φ''₀)
        ((1 / 2) * t ^ 2 * v ^ 2 * φ''₀) t :=
      ((((hasDerivAt_pow 3 t).const_mul (1 / 6 : ℝ)).mul_const (v ^ 2)).mul_const
        φ''₀).congr_deriv (by ring)
    exact ((((h1.add h2).add h3).const_mul (2 : ℝ)).sub (hasDerivAt_id t)).congr_deriv
      (by dsimp)
  have hexp : HasDerivAt (fun s => Real.exp (-logisticExponentApprox v φ₀ φ'₀ φ''₀ s))
      (Real.exp (-logisticExponentApprox v φ₀ φ'₀ φ''₀ t) *
        (-(2 * phiQuadApprox φ₀ φ'₀ φ''₀ v t - 1))) t :=
    (Real.hasDerivAt_exp _).comp t hlam.neg
  have hdenom : HasDerivAt
      (fun s => w₀ + (1 - w₀) * Real.exp (-logisticExponentApprox v φ₀ φ'₀ φ''₀ s))
      ((1 - w₀) * (Real.exp (-logisticExponentApprox v φ₀ φ'₀ φ''₀ t) *
        (-(2 * phiQuadApprox φ₀ φ'₀ φ''₀ v t - 1)))) t :=
    (hexp.const_mul (1 - w₀)).const_add w₀
  refine ((hasDerivAt_const t w₀).div hdenom hden).congr_deriv ?_
  dsimp [logisticShortTimeEstimate]
  field_simp [hden]
  ring

private lemma memory_duhamel_interval_bounds {N : ℕ} {φ : ℝ → ℝ}
    {x : ℝ → Fin N → ℝ} {w : ℝ → Matrix (Fin N) (Fin N) ℝ}
    (htraj : IsMemoryWeightDynamics N φ x w)
    (hφ_cont : ContinuousOn φ (Set.Icc (-2 : ℝ) 2))
    {i j : Fin N} (hij : i ≠ j) {t φ_lo φ_hi : ℝ} (ht : 0 ≤ t)
    (hlo : ∀ s ∈ Set.Icc (0 : ℝ) t, φ_lo ≤ φ (x s j - x s i))
    (hhi : ∀ s ∈ Set.Icc (0 : ℝ) t, φ (x s j - x s i) ≤ φ_hi) :
    w 0 i j * Real.exp (-t) + φ_lo * (1 - Real.exp (-t)) ≤ w t i j ∧
      w t i j ≤ w 0 i j * Real.exp (-t) + φ_hi * (1 - Real.exp (-t)) := by
  have htraj' : IsCoupledTrajectory N φ (memoryFPlus N) (memoryFMinus N) x w :=
    isMemoryWeightDynamics_iff.mp htraj
  have hduh := memory_weight_duhamel htraj hφ_cont hij ht
  have hexp_int : ∫ s in (0 : ℝ)..t, Real.exp (s - t) = 1 - Real.exp (-t) := by
    have hftc : ∀ s ∈ Set.uIcc (0 : ℝ) t,
        HasDerivAt (fun u => Real.exp (u - t)) (Real.exp (s - t)) s := fun s _ => by
      have hsub : HasDerivAt (fun u : ℝ => u - t) 1 s := by
        simpa using (hasDerivAt_id s).sub_const t
      exact ((Real.hasDerivAt_exp (s - t)).comp s hsub).congr_deriv (mul_one _)
    have hint_exp : IntervalIntegrable (fun s => Real.exp (s - t)) volume 0 t :=
      (Real.continuous_exp.comp (continuous_id.sub continuous_const)).intervalIntegrable 0 t
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hftc hint_exp]
    simp [sub_self, Real.exp_zero]
  have hcont_mid : ContinuousOn (fun s => Real.exp (s - t) * φ (x s j - x s i))
      (Set.Icc 0 t) := by
    refine (Real.continuous_exp.comp (continuous_id.sub continuous_const)).continuousOn.mul ?_
    refine hφ_cont.comp ?_ (fun s hs => htraj'.opinion_diff_mem_Icc hs.1 i j)
    exact ((htraj'.continuousOn_opinion j).sub (htraj'.continuousOn_opinion i)).mono
      Set.Icc_subset_Ici_self
  have hint_mid : IntervalIntegrable
      (fun s => Real.exp (s - t) * φ (x s j - x s i)) volume 0 t :=
    hcont_mid.intervalIntegrable_of_Icc ht
  have hint_lo : IntervalIntegrable (fun s => Real.exp (s - t) * φ_lo) volume 0 t :=
    ((Real.continuous_exp.comp (continuous_id.sub continuous_const)).mul
      continuous_const).intervalIntegrable 0 t
  have hint_hi : IntervalIntegrable (fun s => Real.exp (s - t) * φ_hi) volume 0 t :=
    ((Real.continuous_exp.comp (continuous_id.sub continuous_const)).mul
      continuous_const).intervalIntegrable 0 t
  have h_le_mid :
      ∫ s in (0 : ℝ)..t, Real.exp (s - t) * φ_lo ≤
        ∫ s in (0 : ℝ)..t, Real.exp (s - t) * φ (x s j - x s i) :=
    intervalIntegral.integral_mono_on ht hint_lo hint_mid fun s hs =>
      mul_le_mul_of_nonneg_left (hlo s hs) (le_of_lt (Real.exp_pos _))
  have h_mid_le :
      ∫ s in (0 : ℝ)..t, Real.exp (s - t) * φ (x s j - x s i) ≤
        ∫ s in (0 : ℝ)..t, Real.exp (s - t) * φ_hi :=
    intervalIntegral.integral_mono_on ht hint_mid hint_hi fun s hs =>
      mul_le_mul_of_nonneg_left (hhi s hs) (le_of_lt (Real.exp_pos _))
  rw [intervalIntegral.integral_mul_const, hexp_int] at h_le_mid h_mid_le
  exact ⟨by linarith [hduh, h_le_mid], by linarith [hduh, h_mid_le]⟩

/-- Constant-$\phi$ short-time Duhamel error bound (`main.tex:460-465`): if $\phi(x_j(s) - x_i(s))$
varies by at most $\varepsilon$ from $\phi(x_j(0) - x_i(0))$ on $[0, t]$, then $w_{ij}(t)$ agrees
with $w_{ij}(0)e^{-t} + \phi_{ij}(0)(1 - e^{-t})$ up to $\varepsilon(1 - e^{-t})$. -/
theorem memory_constantPhi_approx_bound {N : ℕ} {φ : ℝ → ℝ}
    {x : ℝ → Fin N → ℝ} {w : ℝ → Matrix (Fin N) (Fin N) ℝ}
    (htraj : IsMemoryWeightDynamics N φ x w)
    (hφ_cont : ContinuousOn φ (Set.Icc (-2 : ℝ) 2))
    {i j : Fin N} (hij : i ≠ j) {t ε : ℝ} (ht : 0 ≤ t)
    (hε : ∀ s ∈ Set.Icc (0 : ℝ) t, |φ (x s j - x s i) - φ (x 0 j - x 0 i)| ≤ ε) :
    |w t i j - (w 0 i j * Real.exp (-t) + φ (x 0 j - x 0 i) * (1 - Real.exp (-t)))| ≤
      ε * (1 - Real.exp (-t)) := by
  have hb := memory_duhamel_interval_bounds htraj hφ_cont hij ht
    (φ_lo := φ (x 0 j - x 0 i) - ε) (φ_hi := φ (x 0 j - x 0 i) + ε)
    (fun s hs => by linarith [(abs_le.mp (hε s hs)).1])
    (fun s hs => by linarith [(abs_le.mp (hε s hs)).2])
  exact abs_le.mpr ⟨by linarith [hb.1], by linarith [hb.2]⟩

/-- Short-time weight comparison bounds for memory weight dynamics (`main.tex:468`): any bounds
$\phi_{\mathrm{lo}} \le \phi(x_j(s) - x_i(s)) \le \phi_{\mathrm{hi}}$ on $[0, t]$ yield
$w_{ij}(0)e^{-t} + \phi_{\mathrm{lo}}(1 - e^{-t}) \le w_{ij}(t) \le
e^{-t} + \phi_{\mathrm{hi}}(1 - e^{-t})$. -/
theorem memory_shortTime_weight_bounds {N : ℕ} {φ : ℝ → ℝ}
    {x : ℝ → Fin N → ℝ} {w : ℝ → Matrix (Fin N) (Fin N) ℝ}
    (htraj : IsMemoryWeightDynamics N φ x w)
    (hφ_cont : ContinuousOn φ (Set.Icc (-2 : ℝ) 2))
    {i j : Fin N} (hij : i ≠ j) {t φ_lo φ_hi : ℝ} (ht : 0 ≤ t)
    (hlo : ∀ s ∈ Set.Icc (0 : ℝ) t, φ_lo ≤ φ (x s j - x s i))
    (hhi : ∀ s ∈ Set.Icc (0 : ℝ) t, φ (x s j - x s i) ≤ φ_hi) :
    w 0 i j * Real.exp (-t) + φ_lo * (1 - Real.exp (-t)) ≤ w t i j ∧
      w t i j ≤ Real.exp (-t) + φ_hi * (1 - Real.exp (-t)) := by
  have htraj' : IsCoupledTrajectory N φ (memoryFPlus N) (memoryFMinus N) x w :=
    isMemoryWeightDynamics_iff.mp htraj
  have hb := memory_duhamel_interval_bounds htraj hφ_cont hij ht hlo hhi
  have hw0 : w 0 i j ≤ 1 := (htraj'.weight_mem_box 0 le_rfl i j).2
  have hexp_nn : 0 ≤ Real.exp (-t) := le_of_lt (Real.exp_pos _)
  have hw_exp : w 0 i j * Real.exp (-t) ≤ Real.exp (-t) := by
    simpa using mul_le_mul_of_nonneg_right hw0 hexp_nn
  exact ⟨hb.1, by linarith [hb.2, hw_exp]⟩

/-- Probability distribution $(1 - p)\delta_0 + p\,\mathrm{Uniform}[0, 1]$ of an initial edge weight
$w_{ij}$ in an Erdős–Rényi network with edge probability $p \in [0, 1]$ (`main.tex:499-501`). -/
@[expose] noncomputable def erEdgeWeightMeasure (p : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - p) • Measure.dirac 0 +
    ENNReal.ofReal p • TauCeti.Probability.uniformMeasure 0 1

theorem erEdgeWeightMeasure_def (p : ℝ) :
    erEdgeWeightMeasure p = ENNReal.ofReal (1 - p) • Measure.dirac 0 +
      ENNReal.ofReal p • TauCeti.Probability.uniformMeasure 0 1 := rfl

theorem isProbabilityMeasure_erEdgeWeightMeasure {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (erEdgeWeightMeasure p) := by
  rw [isProbabilityMeasure_iff]
  simp only [erEdgeWeightMeasure, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr hp.2) hp.1]
  norm_num

private lemma integrable_erEdgeWeightMeasure {p : ℝ} {f : ℝ → ℝ}
    (hf : Continuous f) : Integrable f (erEdgeWeightMeasure p) := by
  have h0 : Integrable f (Measure.dirac (0 : ℝ)) := integrable_dirac (by simp)
  have h1 : Integrable f (TauCeti.Probability.uniformMeasure 0 1) :=
    TauCeti.Probability.integrable_uniformMeasure
      (hf.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
  exact (h0.smul_measure ENNReal.ofReal_ne_top).add_measure
    (h1.smul_measure ENNReal.ofReal_ne_top)

private lemma integral_erEdgeWeightMeasure {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ u, f u ∂erEdgeWeightMeasure p = (1 - p) * f 0 + p * ∫ u in (0 : ℝ)..1, f u := by
  have h0 : Integrable f (ENNReal.ofReal (1 - p) • Measure.dirac (0 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have h1 : Integrable f (ENNReal.ofReal p • TauCeti.Probability.uniformMeasure 0 1) :=
    (TauCeti.Probability.integrable_uniformMeasure
      (hf.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)).smul_measure
        ENNReal.ofReal_ne_top
  rw [erEdgeWeightMeasure, integral_add_measure h0 h1, integral_smul_measure,
    integral_smul_measure, integral_dirac' f 0 hf.stronglyMeasurable,
    TauCeti.Probability.integral_uniformMeasure zero_le_one,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hp.2), ENNReal.toReal_ofReal hp.1,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, sub_zero, inv_one, one_mul]

/-- Expected initial edge weight $\mathbb{E}[w_{ij}] = p / 2$ for an Erdős–Rényi network with
edge probability $p \in [0, 1]$ and $\mathrm{Uniform}[0, 1]$ edge weights (`main.tex:501`). -/
theorem erEdgeWeight_first_moment {Ω : Type*} [MeasureSpace Ω]
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    {w : Ω → ℝ} (hw : HasLaw w (erEdgeWeightMeasure p) ℙ) :
    ∫ z, w z ∂ℙ = p / 2 := by
  rw [hw.integral_eq]
  change ∫ u, id u ∂erEdgeWeightMeasure p = p / 2
  rw [integral_erEdgeWeightMeasure hp continuous_id]
  simp only [id_eq]
  have hftc : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun u : ℝ => u ^ 2 / 2) s s := fun s _ =>
    ((hasDerivAt_pow 2 s).div_const (2 : ℝ)).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hftc (continuous_id.intervalIntegrable 0 1)]
  norm_num; ring

/-- Variance $\mathrm{Var}[w_{ij}] = p(1/3 - p/4)$ of an Erdős–Rényi initial edge weight with
edge probability $p \in [0, 1]$ and $\mathrm{Uniform}[0, 1]$ edge weights (`main.tex:501`). -/
theorem erEdgeWeight_variance {Ω : Type*} [MeasureSpace Ω]
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    {w : Ω → ℝ} (hw : HasLaw w (erEdgeWeightMeasure p) ℙ) :
    ProbabilityTheory.variance w ℙ = p * (1 / 3 - p / 4) := by
  have hP : IsProbabilityMeasure (erEdgeWeightMeasure p) :=
    isProbabilityMeasure_erEdgeWeightMeasure hp
  have hmem : MemLp (id : ℝ → ℝ) 2 (erEdgeWeightMeasure p) :=
    (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
      (integrable_erEdgeWeightMeasure (continuous_pow 2))
  rw [hw.variance_eq, @ProbabilityTheory.variance_eq_sub _ _ _ hP _ hmem]
  have h1 : ∫ u, (id : ℝ → ℝ) u ∂erEdgeWeightMeasure p = p / 2 := by
    rw [integral_erEdgeWeightMeasure hp continuous_id]
    simp only [id_eq]
    have hftc : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun u : ℝ => u ^ 2 / 2) s s := fun s _ =>
      ((hasDerivAt_pow 2 s).div_const (2 : ℝ)).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hftc (continuous_id.intervalIntegrable 0 1)]
    norm_num; ring
  have h2 : ∫ u, ((id : ℝ → ℝ) ^ 2) u ∂erEdgeWeightMeasure p = p / 3 := by
    change ∫ u, u ^ 2 ∂erEdgeWeightMeasure p = p / 3
    rw [integral_erEdgeWeightMeasure hp (continuous_pow 2)]
    have hftc : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun u : ℝ => u ^ 3 / 3) (s ^ 2) s := fun s _ =>
      ((hasDerivAt_pow 3 s).div_const (3 : ℝ)).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hftc
      ((continuous_pow 2).intervalIntegrable 0 1)]
    norm_num; ring
  change (∫ u, ((id : ℝ → ℝ) ^ 2) u ∂erEdgeWeightMeasure p) -
      (∫ u, (id : ℝ → ℝ) u ∂erEdgeWeightMeasure p) ^ 2 = p * (1 / 3 - p / 4)
  rw [h1, h2]; ring

/-- Non-vacuity witness for `erEdgeWeight_first_moment` and `erEdgeWeight_variance` for any
edge probability $p \in [0, 1]$. -/
theorem erEdgeWeight_hasLaw_nonvacuous {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ∃ (Ω : Type) (_ : MeasureSpace Ω) (_ : IsProbabilityMeasure (ℙ : Measure Ω)) (w : Ω → ℝ),
      HasLaw w (erEdgeWeightMeasure p) ℙ ∧
      ∫ z, w z ∂ℙ = p / 2 ∧
      ProbabilityTheory.variance w ℙ = p * (1 / 3 - p / 4) := by
  let instMS : MeasureSpace ℝ := ⟨erEdgeWeightMeasure p⟩
  have hP : IsProbabilityMeasure (erEdgeWeightMeasure p) :=
    isProbabilityMeasure_erEdgeWeightMeasure hp
  have hw : @HasLaw ℝ ℝ _ _ id (erEdgeWeightMeasure p) instMS.volume :=
    @HasLaw.id ℝ _ (erEdgeWeightMeasure p)
  exact ⟨ℝ, instMS, hP, id, hw,
    @erEdgeWeight_first_moment ℝ instMS p hp id hw,
    @erEdgeWeight_variance ℝ instMS p hp id hw⟩

theorem normalizedWeightVariance_eq {N : ℕ} (hN : N ≠ 0) {p : ℝ} (hp : p ≠ 0) :
    (1 / (N : ℝ) ^ 2) * (4 / (3 * p) - 1) = (4 - 3 * p) / (3 * p * (N : ℝ) ^ 2) := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  field_simp [hN', hp]

/-- Density $\frac{1}{2}(1 - d/2)$ on $[0, 2]$ (and $0$ outside) for the unswapped difference
$x_j - x_i$ restricted to $[0, 2]$ when $x_i, x_j \sim \mathrm{Uniform}[-1, 1]$ are i.i.d.
(`main.tex:568-571`). -/
@[expose] noncomputable def uniformDistanceDensity (d : ℝ) : ℝ :=
  if d ∈ Set.Icc (0 : ℝ) 2 then (1 / 2) * (1 - d / 2) else 0

/-- Corrected ordered pairwise distance density $2 \cdot \frac{1}{2}(1 - d/2) = 1 - d/2$ on
$[0, 2]$ (and $0$ outside) for $|x_j - x_i|$ (`main.tex:562, 568-571`). -/
@[expose] noncomputable def orderedDistanceDensity (d : ℝ) : ℝ :=
  2 * uniformDistanceDensity d

theorem uniformDistanceDensity_eq_integral {d : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 2) :
    (1 / 2) * ∫ _x in (-1 : ℝ)..(1 - d), (1 / 2 : ℝ) = uniformDistanceDensity d := by
  rw [intervalIntegral.integral_const]
  simp only [smul_eq_mul, uniformDistanceDensity, hd, ↓reduceIte]
  ring

private lemma integral_uniformDistanceDensity_Icc {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 2) :
    ∫ d in a..2, uniformDistanceDensity d = (2 - a) ^ 2 / 8 := by
  have hcongr : ∫ d in a..2, uniformDistanceDensity d =
      ∫ d in a..2, (1 / 2 : ℝ) * (1 - d / 2) := by
    refine intervalIntegral.integral_congr fun d hd => ?_
    rw [Set.uIcc_of_le ha.2] at hd
    have hd_mem : d ∈ Set.Icc (0 : ℝ) 2 := ⟨ha.1.trans hd.1, hd.2⟩
    simp only [uniformDistanceDensity, hd_mem, ↓reduceIte]
  rw [hcongr]
  have hftc : ∀ s ∈ Set.uIcc a 2,
      HasDerivAt (fun u : ℝ => (1 / 2) * (u - u ^ 2 / 4)) ((1 / 2) * (1 - s / 2)) s := by
    intro s _
    have hp : HasDerivAt (fun u : ℝ => u ^ 2 / 4) (s / 2) s :=
      ((hasDerivAt_pow 2 s).div_const (4 : ℝ)).congr_deriv (by ring)
    exact ((hasDerivAt_id s).sub hp).const_mul (1 / 2 : ℝ)
  have hint : IntervalIntegrable (fun u : ℝ => (1 / 2 : ℝ) * (1 - u / 2)) volume a 2 :=
    Continuous.intervalIntegrable (by fun_prop) a 2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hftc hint]
  ring

theorem integral_uniformDistanceDensity :
    ∫ d in (0 : ℝ)..2, uniformDistanceDensity d = 1 / 2 := by
  rw [integral_uniformDistanceDensity_Icc ⟨le_rfl, by norm_num⟩]
  norm_num

/-- Corrected ordered pairwise distance density $2 \cdot \frac{1}{2}(1 - d/2) = 1 - d/2$
on $[0, 2]$ integrates to $1$ (`main.tex:562, 568-571`). -/
theorem integral_orderedDistanceDensity :
    ∫ d in (0 : ℝ)..2, orderedDistanceDensity d = 1 := by
  rw [show orderedDistanceDensity = fun d => 2 * uniformDistanceDensity d from rfl,
    intervalIntegral.integral_const_mul, integral_uniformDistanceDensity]
  norm_num

/-- Tail probability $\mathbb{P}[X_2 - X_1 \ge d] = \int_d^2 \frac{1}{2}(1 - u/2)\,du$ for
i.i.d. $X_1, X_2 \sim \mathrm{Uniform}[-1, 1]$ and $d \in [0, 2]$ (`main.tex:568-571`). -/
theorem uniformDiff_tail_prob {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)] {X₁ X₂ : Ω → ℝ}
    (hX₁ : HasLaw X₁ (TauCeti.Probability.uniformMeasure (-1) 1) ℙ)
    (hX₂ : HasLaw X₂ (TauCeti.Probability.uniformMeasure (-1) 1) ℙ)
    (hindep : IndepFun X₁ X₂ ℙ) {d : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 2) :
    ℙ {ω | d ≤ X₂ ω - X₁ ω} = ENNReal.ofReal (∫ u in d..2, uniformDistanceDensity u) := by
  set μ := TauCeti.Probability.uniformMeasure (-1) 1
  have hpair : HasLaw (fun ω => (X₁ ω, X₂ ω)) (μ.prod μ) ℙ :=
    (indepFun_iff_hasLaw_prodMk_prod hX₁ hX₂).mp hindep
  let S : Set (ℝ × ℝ) := {p | d ≤ p.2 - p.1}
  have hS : MeasurableSet S :=
    (isClosed_le continuous_const (continuous_snd.sub continuous_fst)).measurableSet
  change ℙ {ω | (fun p : ℝ × ℝ => d ≤ p.2 - p.1) (X₁ ω, X₂ ω)} = _
  rw [hpair.measure_eq hS, Measure.prod_apply hS]
  have hμ_smul : μ = (ENNReal.ofReal 2)⁻¹ • volume.restrict (Set.Ioc (-1 : ℝ) 1) := by
    have heq := TauCeti.Probability.uniformMeasure_eq_smul (a := (-1 : ℝ)) (b := 1)
    simpa [show (1 : ℝ) - (-1) = 2 by norm_num] using heq
  have houter : ∫⁻ x, μ (Prod.mk x ⁻¹' S) ∂μ =
      (ENNReal.ofReal 2)⁻¹ * ∫⁻ x in Set.Ioc (-1 : ℝ) 1, μ (Prod.mk x ⁻¹' S) := by
    let f : ℝ → ENNReal := fun x => μ (Prod.mk x ⁻¹' S)
    change ∫⁻ x, f x ∂μ = (ENNReal.ofReal 2)⁻¹ * ∫⁻ x in Set.Ioc (-1 : ℝ) 1, f x
    rw [hμ_smul, lintegral_smul_measure, smul_eq_mul]
  rw [houter]
  let g : ℝ → ℝ := fun x => max 0 ((1 - d - x) / 2)
  have hcongr : ∫⁻ x in Set.Ioc (-1 : ℝ) 1, μ (Prod.mk x ⁻¹' S) =
      ∫⁻ x in Set.Ioc (-1 : ℝ) 1, ENNReal.ofReal (g x) := by
    refine setLIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
    have hpre : Prod.mk x ⁻¹' S = Set.Ici (x + d) := by
      ext y; simp only [S, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Ici]
      constructor <;> intro h <;> linarith
    rw [hpre, TauCeti.Probability.uniformMeasure_Ici (by norm_num) (by linarith [hx.1, hd.1])]
    have hnum : (1 - (x + d)) / (1 - (-1 : ℝ)) = (1 - d - x) / 2 := by ring
    rw [hnum]
    rcases le_total 0 ((1 - d - x) / 2) with h | h
    · dsimp [g]; rw [max_eq_right h]
    · dsimp [g]; rw [max_eq_left h, ENNReal.ofReal_of_nonpos h, ENNReal.ofReal_zero]
  have hg_cont : Continuous g := continuous_const.max (by fun_prop)
  have hg_int : IntegrableOn g (Set.Ioc (-1 : ℝ) 1) :=
    hg_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hg_nn : 0 ≤ᵐ[volume.restrict (Set.Ioc (-1 : ℝ) 1)] g :=
    Eventually.of_forall fun _ => le_max_left 0 _
  rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hg_int hg_nn,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hadj : (∫ x in (-1 : ℝ)..(1 - d), g x) + ∫ x in (1 - d)..1, g x =
      ∫ x in (-1 : ℝ)..1, g x :=
    intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (-1) (1 - d)) (hg_cont.intervalIntegrable (1 - d) 1)
  have hi1 : ∫ x in (-1 : ℝ)..(1 - d), g x = (2 - d) ^ 2 / 4 := by
    have hcongr1 : ∫ x in (-1 : ℝ)..(1 - d), g x = ∫ x in (-1 : ℝ)..(1 - d), (1 - d - x) / 2 := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le (by linarith [hd.2])] at hx
      exact max_eq_right (by linarith [hx.2])
    rw [hcongr1]
    have hftc : ∀ s ∈ Set.uIcc (-1 : ℝ) (1 - d),
        HasDerivAt (fun x : ℝ => -(1 - d - x) ^ 2 / 4) ((1 - d - s) / 2) s := fun s _ => by
      have hp := (((hasDerivAt_const s (1 - d)).sub (hasDerivAt_id s)).pow 2)
      exact (hp.neg.div_const 4).congr_deriv (by dsimp; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hftc
      (Continuous.intervalIntegrable (by fun_prop) (-1) (1 - d))]
    ring
  have hi2 : ∫ x in (1 - d)..1, g x = 0 := by
    have hcongr2 : ∫ x in (1 - d)..1, g x = ∫ _x in (1 - d)..1, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le (by linarith [hd.1])] at hx
      exact max_eq_left (by linarith [hx.1])
    rw [hcongr2, intervalIntegral.integral_zero]
  rw [← hadj, hi1, hi2, add_zero, ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2),
    ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  rw [integral_uniformDistanceDensity_Icc hd]
  ring

/-- Tail probability $\mathbb{P}[|X_2 - X_1| \ge d] = \int_d^2 (1 - u/2)\,du$ for i.i.d.
$X_1, X_2 \sim \mathrm{Uniform}[-1, 1]$ and $d \in [0, 2]$ (`main.tex:562, 568-571`). -/
theorem orderedDistance_tail_prob {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)] {X₁ X₂ : Ω → ℝ}
    (hX₁ : HasLaw X₁ (TauCeti.Probability.uniformMeasure (-1) 1) ℙ)
    (hX₂ : HasLaw X₂ (TauCeti.Probability.uniformMeasure (-1) 1) ℙ)
    (hindep : IndepFun X₁ X₂ ℙ) {d : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 2) :
    ℙ {ω | d ≤ |X₂ ω - X₁ ω|} = ENNReal.ofReal (∫ u in d..2, orderedDistanceDensity u) := by
  have hint_eq : ∫ u in d..2, orderedDistanceDensity u =
      2 * ∫ u in d..2, uniformDistanceDensity u := by
    rw [show orderedDistanceDensity = fun u => 2 * uniformDistanceDensity u from rfl,
      intervalIntegral.integral_const_mul]
  rcases eq_or_lt_of_le hd.1 with rfl | hd_pos
  · have huniv : {ω | (0 : ℝ) ≤ |X₂ ω - X₁ ω|} = Set.univ := by ext ω; simp [abs_nonneg]
    rw [huniv, measure_univ, hint_eq, integral_uniformDistanceDensity]
    norm_num
  · set μ := TauCeti.Probability.uniformMeasure (-1) 1
    have hpair : HasLaw (fun ω => (X₁ ω, X₂ ω)) (μ.prod μ) ℙ :=
      (indepFun_iff_hasLaw_prodMk_prod hX₁ hX₂).mp hindep
    let S₁ : Set (ℝ × ℝ) := {p | d ≤ p.2 - p.1}
    let S₂ : Set (ℝ × ℝ) := {p | d ≤ p.1 - p.2}
    let S : Set (ℝ × ℝ) := {p | d ≤ |p.2 - p.1|}
    have hS : MeasurableSet S :=
      (isClosed_le continuous_const (continuous_snd.sub continuous_fst).abs).measurableSet
    have hS₁ : MeasurableSet S₁ :=
      (isClosed_le continuous_const (continuous_snd.sub continuous_fst)).measurableSet
    have hS₂ : MeasurableSet S₂ :=
      (isClosed_le continuous_const (continuous_fst.sub continuous_snd)).measurableSet
    have hSunion : S = S₁ ∪ S₂ := by
      ext p
      change d ≤ |p.2 - p.1| ↔ d ≤ p.2 - p.1 ∨ d ≤ p.1 - p.2
      rw [le_abs']
      constructor <;> rintro (h | h) <;> [right; left; right; left] <;> linarith
    have hSdisj : Disjoint S₁ S₂ := Set.disjoint_iff.mpr fun p ⟨h1, h2⟩ => by
      change d ≤ p.2 - p.1 at h1
      change d ≤ p.1 - p.2 at h2
      linarith
    change ℙ {ω | (fun p : ℝ × ℝ => d ≤ |p.2 - p.1|) (X₁ ω, X₂ ω)} = _
    rw [hpair.measure_eq hS]
    change (μ.prod μ) S = _
    rw [hSunion, measure_union hSdisj hS₂, ← hpair.measure_eq hS₁, ← hpair.measure_eq hS₂]
    have hp1 : ℙ {ω | d ≤ X₂ ω - X₁ ω} =
        ENNReal.ofReal (∫ u in d..2, uniformDistanceDensity u) :=
      uniformDiff_tail_prob hX₁ hX₂ hindep hd
    have hp2 : ℙ {ω | d ≤ X₁ ω - X₂ ω} =
        ENNReal.ofReal (∫ u in d..2, uniformDistanceDensity u) :=
      uniformDiff_tail_prob hX₂ hX₁ hindep.symm hd
    change ℙ {ω | d ≤ X₂ ω - X₁ ω} + ℙ {ω | d ≤ X₁ ω - X₂ ω} = _
    rw [hp1, hp2, ← ENNReal.ofReal_add
      (by rw [integral_uniformDistanceDensity_Icc hd]; positivity)
      (by rw [integral_uniformDistanceDensity_Icc hd]; positivity), hint_eq, two_mul]

private lemma indepFun_fst_snd_prod {μ : Measure ℝ} [IsProbabilityMeasure μ] :
    HasLaw (Prod.fst : ℝ × ℝ → ℝ) μ (μ.prod μ) ∧
    HasLaw (Prod.snd : ℝ × ℝ → ℝ) μ (μ.prod μ) ∧
    IndepFun (Prod.fst : ℝ × ℝ → ℝ) Prod.snd (μ.prod μ) ∧
    IsProbabilityMeasure (μ.prod μ) := by
  have h1 : HasLaw (Prod.fst : ℝ × ℝ → ℝ) μ (μ.prod μ) := measurePreserving_fst.hasLaw
  have h2 : HasLaw (Prod.snd : ℝ × ℝ → ℝ) μ (μ.prod μ) := measurePreserving_snd.hasLaw
  have h3 : IndepFun (Prod.fst : ℝ × ℝ → ℝ) Prod.snd (μ.prod μ) :=
    (indepFun_iff_hasLaw_prodMk_prod h1 h2).mpr HasLaw.id
  exact ⟨h1, h2, h3, inferInstance⟩

/-- Non-vacuity witness for `uniformDiff_tail_prob` and `orderedDistance_tail_prob` on the
product space of two i.i.d. $\mathrm{Uniform}[-1, 1]$ opinions. -/
theorem uniformDistance_nonvacuous {d : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 2) :
    ∃ (Ω : Type) (_ : MeasureSpace Ω) (_ : IsProbabilityMeasure (ℙ : Measure Ω))
      (X₁ X₂ : Ω → ℝ),
      HasLaw X₁ (TauCeti.Probability.uniformMeasure (-1) 1) ℙ ∧
      HasLaw X₂ (TauCeti.Probability.uniformMeasure (-1) 1) ℙ ∧
      IndepFun X₁ X₂ ℙ ∧
      ℙ {ω | d ≤ X₂ ω - X₁ ω} = ENNReal.ofReal (∫ u in d..2, uniformDistanceDensity u) ∧
      ℙ {ω | d ≤ |X₂ ω - X₁ ω|} = ENNReal.ofReal (∫ u in d..2, orderedDistanceDensity u) := by
  let μ := TauCeti.Probability.uniformMeasure (-1) 1
  have hμP : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  obtain ⟨hX₁, hX₂, hindep, hP⟩ := @indepFun_fst_snd_prod μ hμP
  let instMS : MeasureSpace (ℝ × ℝ) := ⟨μ.prod μ⟩
  exact ⟨ℝ × ℝ, instMS, hP, Prod.fst, Prod.snd, hX₁, hX₂, hindep,
    @uniformDiff_tail_prob (ℝ × ℝ) instMS hP Prod.fst Prod.snd hX₁ hX₂ hindep d hd,
    @orderedDistance_tail_prob (ℝ × ℝ) instMS hP Prod.fst Prod.snd hX₁ hX₂ hindep d hd⟩

end

end Papers.arxiv_2602_03738
