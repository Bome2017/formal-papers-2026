module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Leonidas Kordalis and Samis Trevezas, "Discrete time-multidimensional renewal theory and
applications", arXiv:2606.31455v1 (staged 2026-06-30), https://arxiv.org/abs/2606.31455v1. Original
paper copyright (c) 2026 Leonidas Kordalis and Samis Trevezas, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2606.31455/README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2606_31455.Renewal
public import TauCeti.Probability.Moments.Covariance

import PaperLib.Probability.CentralLimitTheorem.AnscombeRenyi
import PaperLib.Probability.CentralLimitTheorem.MatrixSlutsky
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Probability.StrongLaw
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.Probability.Renewal.CentralLimitTheorem

/-!
# Limit Theorems for Multi-Time Renewal Chains and Additive Functionals (`arXiv:2606.31455`)

Formalizes Section 4 (`\label{sec:limit}`, Subsections 4.1--4.2, lines 1162--1665) of Leonidas
Kordalis and Samis Trevezas, *"Discrete time-multidimensional renewal theory and applications"*
(`arXiv:2606.31455`, `main.tex`).

## Main declarations

All declarations live in `namespace Papers.«arxiv-2606.31455»`:
- `coordMean`, `IsDirection`, `TendstoAlongDir`, `dirRenewalRate`: coordinate means
  $\mu_u = \mathbb{E}[X_1^{[u]}]$, proportional growth directions $\lambda$, directional scaling
  $k \stackrel{\lambda}{\to} \infty$, and directional renewal rate
  $\mu_\lambda = \min_{1 \le u \le d} \{\lambda^u / \mu_u\}$.
- `additiveFunc`, `additiveMean`, `additiveCovMatrix`: stopped additive functional
  $W_h(k) = \sum_{n=1}^{N(k)} h(X_n)$, mean vector $A_h = \mathbb{E}[h(X_1)]$, and covariance
  matrix $\Sigma_h = \mathrm{Cov}(h(X_1)) = B_h - A_h A_h^\top$.
- `ae_tendsto_comp_randomIndex`, `ae_tendsto_renewalEpoch_div_mean`,
  `ae_tendsto_renewalEpoch_atTop`, `ae_tendsto_multiCount_atTop`, `ae_tendsto_marginalCount_div`:
  random-index subsequence principle, coordinate SLLN and divergence of $S_n^{[u]}$ and $N(k)$,
  and univariate marginal renewal SLLN.
- `ae_tendsto_multiCount_div_l1Norm`, `tendsto_renewalFunc_div_l1Norm`: directional strong law
  $N(k) / |k|_1 \to \mu_\lambda$ a.s.\ (`\label{prop:SLLN-N}`) and renewal-function limit
  $M(k) / |k|_1 \to \mu_\lambda$ (`\label{prop:SLLN-M}`).
- `tendstoInDistribution_anscombe_multitime`, `tendstoInDistribution_additiveFunc`:
  multi-time Anscombe lemma (`\label{lem:anscombe-multitime}`) and multivariate central limit
  theorem $(W_h(k) - A_h N(k)) / \sqrt{|k|_1} \xrightarrow{d}
  \mathcal{N}_s(0, \mu_\lambda \Sigma_h)$ (`\label{thm:clt-additive}`).
- `ae_eventually_multiCount_eq_marginalCount_of_unique_min`,
  `tendstoInDistribution_multiCount_sub_div_sqrt`,
  `tendstoInDistribution_multiCount_div_sub_dirRenewalRate`: asymptotic normality of $N(k)$ under a
  unique minimizing coordinate (`\label{cor:clt-N-unique}`), covering both positive and zero
  marginal variance $\sigma_{u_\lambda}^2 \ge 0$.
- `balancedDir`, `isDirection_balancedDir`, `balancedDir_div_eq`, `dirRenewalRate_balancedDir`,
  `tendstoAlongDir_natFloor`: balanced non-unique minimizer direction (`\label{rem:nonunique}`) and
  canonical floor trajectory realizing any growth direction.

## Source correspondence

- `\eqref{eq:mu-u-def}`, `\eqref{eq:lambda-scaling}`, `\eqref{eq:mu-lambda}`: `coordMean`,
  `IsDirection`, `TendstoAlongDir`, `dirRenewalRate`, `TendstoAlongDir.tendsto_coord_atTop`,
  `tendstoAlongDir_natFloor`.
- `\label{lem:random-index}`: `ae_tendsto_comp_randomIndex`.
- `\label{lem:Sn-N-diverge}`: `ae_tendsto_renewalEpoch_div_mean`,
  `ae_tendsto_renewalEpoch_atTop`, `ae_tendsto_multiCount_atTop`.
- `\eqref{eq:univariate-SLLN}`: `ae_tendsto_marginalCount_div`.
- `\label{prop:SLLN-N}` (`\eqref{eq:SLLN-N}`): `ae_tendsto_multiCount_div_l1Norm`.
- `\label{prop:SLLN-M}` (`\eqref{eq:SLLN-M}`): `pmfSeq_zero_lt_one_of_coordMean_pos`,
  `tendsto_renewalFunc_div_l1Norm`.
- `\eqref{eq:Wh-def}`, `\eqref{eq:Ah-Bh}`, `\eqref{eq:clt-iid-h}`: `additiveFunc`, `additiveMean`,
  `additiveCovMatrix`, `additiveCovMatrix_apply`, `posSemidef_additiveCovMatrix`,
  `tendstoInDistribution_sum_additive_iid`.
- `\label{lem:anscombe-multitime}` (`\eqref{eq:anscombe}`):
  `tendstoInDistribution_anscombe_multitime`.
- `\label{thm:clt-additive}` (`\eqref{eq:clt-additive}`): `tendstoInDistribution_additiveFunc`,
  `tendstoInDistribution_additiveFunc_of_mean_zero`.
- `\label{cor:clt-N-unique}` (`\eqref{eq:unique-min}`, `\eqref{eq:clt-N-unique-centered-ku}`,
  `\eqref{eq:clt-N-unique}`): `ae_eventually_multiCount_eq_marginalCount_of_unique_min`,
  `tendstoInDistribution_multiCount_sub_div_sqrt`,
  `tendstoInDistribution_multiCount_div_sub_dirRenewalRate_iff`,
  `tendstoInDistribution_multiCount_div_sub_dirRenewalRate`.
- `\label{rem:nonunique}`: `balancedDir`, `isDirection_balancedDir`, `balancedDir_div_eq`,
  `dirRenewalRate_balancedDir`.
-/

public section

namespace Papers.arxiv_2606_31455

open Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

section CoreDefinitions

/-- Coordinatewise mean increment $\mu_u = \mathbb{E}[X_1^{[u]}]$ (`\eqref{eq:mu-u-def}`). -/
noncomputable def coordMean {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) (X₀ : Ω → Fin d → ℕ) (u : Fin d) : ℝ :=
  ∫ ω, (X₀ ω u : ℝ) ∂P

/-- Definitional formula for `coordMean`. -/
theorem coordMean_def {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) (X₀ : Ω → Fin d → ℕ) :
    coordMean P X₀ = fun u ↦ ∫ ω, (X₀ ω u : ℝ) ∂P := (rfl)

@[simp] theorem coordMean_apply {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) (X₀ : Ω → Fin d → ℕ) (u : Fin d) :
    coordMean P X₀ u = ∫ ω, (X₀ ω u : ℝ) ∂P := (rfl)

theorem coordMean_nonneg {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) (X₀ : Ω → Fin d → ℕ) (u : Fin d) :
    0 ≤ coordMean P X₀ u :=
  integral_nonneg fun _ ↦ Nat.cast_nonneg _

/-- If coordinate `u` has strictly positive expectation, then $\mathbb{P}(X_0^{[u]} = 0) < 1$. -/
theorem measure_coord_eq_zero_lt_one_of_coordMean_pos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} {X₀ : Ω → Fin d → ℕ}
    (hX₀ : AEMeasurable X₀ P) {u : Fin d} (hpos : 0 < coordMean P X₀ u) :
    P {ω | X₀ ω u = 0} < 1 := by
  refine lt_of_le_of_ne prob_le_one fun heq ↦ ?_
  have hu : AEMeasurable (fun ω ↦ X₀ ω u) P := (measurable_pi_apply u).comp_aemeasurable hX₀
  have hnull : NullMeasurableSet {ω | X₀ ω u = 0} P :=
    hu.nullMeasurable (measurableSet_singleton 0)
  have hc : P {ω | X₀ ω u = 0}ᶜ = 0 := by rw [prob_compl_eq_one_sub₀ hnull, heq, tsub_self]
  have hae : ∀ᵐ ω ∂P, (X₀ ω u : ℝ) = 0 := by
    rw [ae_iff]; exact measure_mono_null (fun _ hω ↦ by simpa using hω) hc
  exact hpos.ne' (by rw [coordMean_apply, integral_eq_zero_of_ae hae])

/-- If some coordinate `u` has strictly positive expectation, then $\mathbb{P}(X_0 = 0_d) < 1$. -/
theorem measure_eq_zero_lt_one_of_coordMean_pos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} {X₀ : Ω → Fin d → ℕ}
    (hX₀ : AEMeasurable X₀ P) {u : Fin d} (hpos : 0 < coordMean P X₀ u) :
    P {ω | X₀ ω = 0} < 1 :=
  (measure_mono fun _ hω ↦ congrFun hω u).trans_lt
    (measure_coord_eq_zero_lt_one_of_coordMean_pos hX₀ hpos)

/-- Strictly positive coordinate mean automatically implies $f(0_d) < 1$
(`\label{prop:SLLN-M}`). -/
theorem pmfSeq_zero_lt_one_of_coordMean_pos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} {X₀ : Ω → Fin d → ℕ}
    (hX₀ : AEMeasurable X₀ P) {u : Fin d} (hpos : 0 < coordMean P X₀ u) :
    pmfSeq P X₀ 0 < 1 := by
  rw [pmfSeq_apply, measureReal_def]
  simpa using (ENNReal.toReal_lt_toReal (measure_ne_top P _) ENNReal.one_ne_top).mpr
    (measure_eq_zero_lt_one_of_coordMean_pos hX₀ hpos)

/-- Proportional growth direction $\lambda = (\lambda^1, \dots, \lambda^d)$ with $\lambda^u > 0$
and $\sum_{u=1}^d \lambda^u = 1$ (`\eqref{eq:lambda-scaling}`). -/
def IsDirection {d : ℕ} (lam : Fin d → ℝ) : Prop :=
  (∀ u, 0 < lam u) ∧ ∑ u, lam u = 1

/-- Definitional characterization of `IsDirection`. -/
theorem isDirection_def {d : ℕ} (lam : Fin d → ℝ) :
    IsDirection lam ↔ (∀ u, 0 < lam u) ∧ ∑ u, lam u = 1 := Iff.rfl

@[simp] theorem isDirection_iff {d : ℕ} (lam : Fin d → ℝ) :
    IsDirection lam ↔ (∀ u, 0 < lam u) ∧ ∑ u, lam u = 1 := Iff.rfl

theorem IsDirection.pos {d : ℕ} {lam : Fin d → ℝ} (h : IsDirection lam) (u : Fin d) :
    0 < lam u := h.1 u

theorem IsDirection.sum_eq_one {d : ℕ} {lam : Fin d → ℝ} (h : IsDirection lam) :
    ∑ u, lam u = 1 := h.2

theorem IsDirection.le_one {d : ℕ} {lam : Fin d → ℝ} (h : IsDirection lam) (u : Fin d) :
    lam u ≤ 1 := by
  rw [← h.sum_eq_one]
  exact Finset.single_le_sum (fun v _ ↦ (h.pos v).le) (Finset.mem_univ u)

/-- Directional multi-index scaling $k^{(m)} \stackrel{\lambda}{\to} \infty$:
$|k^{(m)}|_1 \to \infty$ and $k^{(m)}_u / |k^{(m)}|_1 \to \lambda^u$ for all $u$
(`\eqref{eq:lambda-scaling}`). -/
def TendstoAlongDir {d : ℕ} (k : ℕ → Fin d → ℕ) (lam : Fin d → ℝ) : Prop :=
  Tendsto (fun m ↦ l1Norm (k m)) atTop atTop ∧
    ∀ u, Tendsto (fun m ↦ (k m u : ℝ) / (l1Norm (k m) : ℝ)) atTop (𝓝 (lam u))

/-- Definitional characterization of `TendstoAlongDir`. -/
theorem tendstoAlongDir_def {d : ℕ} (k : ℕ → Fin d → ℕ) (lam : Fin d → ℝ) :
    TendstoAlongDir k lam ↔
      Tendsto (fun m ↦ l1Norm (k m)) atTop atTop ∧
        ∀ u, Tendsto (fun m ↦ (k m u : ℝ) / (l1Norm (k m) : ℝ)) atTop (𝓝 (lam u)) := Iff.rfl

@[simp] theorem tendstoAlongDir_iff {d : ℕ} (k : ℕ → Fin d → ℕ) (lam : Fin d → ℝ) :
    TendstoAlongDir k lam ↔
      Tendsto (fun m ↦ l1Norm (k m)) atTop atTop ∧
        ∀ u, Tendsto (fun m ↦ (k m u : ℝ) / (l1Norm (k m) : ℝ)) atTop (𝓝 (lam u)) := Iff.rfl

theorem TendstoAlongDir.tendsto_l1Norm_atTop {d : ℕ} {k : ℕ → Fin d → ℕ} {lam : Fin d → ℝ}
    (hk : TendstoAlongDir k lam) : Tendsto (fun m ↦ l1Norm (k m)) atTop atTop := hk.1

theorem TendstoAlongDir.tendsto_l1Norm_real_atTop {d : ℕ} {k : ℕ → Fin d → ℕ} {lam : Fin d → ℝ}
    (hk : TendstoAlongDir k lam) : Tendsto (fun m ↦ (l1Norm (k m) : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp hk.1

theorem TendstoAlongDir.tendsto_div {d : ℕ} {k : ℕ → Fin d → ℕ} {lam : Fin d → ℝ}
    (hk : TendstoAlongDir k lam) (u : Fin d) :
    Tendsto (fun m ↦ (k m u : ℝ) / (l1Norm (k m) : ℝ)) atTop (𝓝 (lam u)) := hk.2 u

/-- Under `\eqref{eq:lambda-scaling}`, every coordinate with $\lambda^u > 0$ diverges:
$k^{(m)}_u \to \infty$ (L1197). -/
theorem TendstoAlongDir.tendsto_coord_atTop {d : ℕ} {k : ℕ → Fin d → ℕ} {lam : Fin d → ℝ}
    (hk : TendstoAlongDir k lam) (hlam : IsDirection lam) (u : Fin d) :
    Tendsto (fun m ↦ k m u) atTop atTop := by
  rw [← tendsto_natCast_atTop_iff (R := ℝ)]
  refine ((hk.tendsto_div u).pos_mul_atTop (hlam.pos u) hk.tendsto_l1Norm_real_atTop).congr' ?_
  filter_upwards [hk.tendsto_l1Norm_real_atTop.eventually_gt_atTop 0] with m hm
  exact div_mul_cancel₀ _ hm.ne'

/-- Directional renewal rate $\mu_\lambda = \min_{1 \le u \le d} \{\lambda^u / \mu_u\}$
(`\eqref{eq:mu-lambda}`). -/
noncomputable def dirRenewalRate {d : ℕ} [NeZero d] (lam μ : Fin d → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun u ↦ lam u / μ u)

/-- Definitional formula for `dirRenewalRate`. -/
theorem dirRenewalRate_def {d : ℕ} [NeZero d] (lam μ : Fin d → ℝ) :
    dirRenewalRate lam μ = Finset.univ.inf' Finset.univ_nonempty (fun u ↦ lam u / μ u) := (rfl)

theorem dirRenewalRate_le {d : ℕ} [NeZero d] (lam μ : Fin d → ℝ) (u : Fin d) :
    dirRenewalRate lam μ ≤ lam u / μ u :=
  Finset.inf'_le _ (Finset.mem_univ u)

theorem le_dirRenewalRate_iff {d : ℕ} [NeZero d] {lam μ : Fin d → ℝ} {c : ℝ} :
    c ≤ dirRenewalRate lam μ ↔ ∀ u, c ≤ lam u / μ u := by
  simp [dirRenewalRate_def]

/-- Strict positivity $\mu_\lambda > 0$ whenever $\lambda$ is a direction and $\mu_u > 0$ for all
$u$ (`\eqref{eq:mu-lambda}`). -/
theorem dirRenewalRate_pos {d : ℕ} [NeZero d] {lam μ : Fin d → ℝ}
    (hlam : IsDirection lam) (hμ : ∀ u, 0 < μ u) :
    0 < dirRenewalRate lam μ := by
  rw [dirRenewalRate_def, Finset.lt_inf'_iff]
  exact fun u _ ↦ div_pos (hlam.pos u) (hμ u)

/-- When `u` attains the minimum in `\eqref{eq:mu-lambda}` uniquely (`\eqref{eq:unique-min}`),
$\mu_\lambda = \lambda^u / \mu_u$. -/
theorem dirRenewalRate_eq_of_unique_min {d : ℕ} [NeZero d] {lam μ : Fin d → ℝ} {u : Fin d}
    (huniq : ∀ v ≠ u, lam u / μ u < lam v / μ v) :
    dirRenewalRate lam μ = lam u / μ u := by
  refine le_antisymm (dirRenewalRate_le lam μ u) (le_dirRenewalRate_iff.mpr fun v ↦ ?_)
  by_cases hv : v = u
  · subst hv; exact le_rfl
  · exact (huniq v hv).le

/-- Stopped additive functional $W_h(k) = \sum_{n=1}^{N(k)} h(X_n)$ (`\eqref{eq:Wh-def}`, with
$0$-indexed increments $X_0, \dots, X_{N(k)-1}$ and convention $W_h(k) = 0$ when $N(k) = 0$). -/
noncomputable def additiveFunc {Ω : Type*} {d s : ℕ} (X : ℕ → Ω → Fin d → ℕ)
    (h : (Fin d → ℕ) → EuclideanSpace ℝ (Fin s)) (k : Fin d → ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin s) :=
  ∑ i ∈ Finset.range (multiCount X k ω), h (X i ω)

/-- Definitional formula for `additiveFunc`. -/
theorem additiveFunc_def {Ω : Type*} {d s : ℕ} (X : ℕ → Ω → Fin d → ℕ)
    (h : (Fin d → ℕ) → EuclideanSpace ℝ (Fin s)) (k : Fin d → ℕ) :
    additiveFunc X h k = fun ω ↦ ∑ i ∈ Finset.range (multiCount X k ω), h (X i ω) := (rfl)

@[simp] theorem additiveFunc_apply {Ω : Type*} {d s : ℕ} (X : ℕ → Ω → Fin d → ℕ)
    (h : (Fin d → ℕ) → EuclideanSpace ℝ (Fin s)) (k : Fin d → ℕ) (ω : Ω) :
    additiveFunc X h k ω = ∑ i ∈ Finset.range (multiCount X k ω), h (X i ω) := (rfl)

/-- Mean increment vector $A_h = \mathbb{E}[h(X_1)] \in \mathbb{R}^s$ (`\eqref{eq:Ah-Bh}`). -/
noncomputable def additiveMean {Ω : Type*} [MeasurableSpace Ω] {d s : ℕ}
    (P : Measure Ω) (X₀ : Ω → Fin d → ℕ)
    (h : (Fin d → ℕ) → EuclideanSpace ℝ (Fin s)) : EuclideanSpace ℝ (Fin s) :=
  ∫ ω, h (X₀ ω) ∂P

/-- Definitional formula for `additiveMean`. -/
theorem additiveMean_def {Ω : Type*} [MeasurableSpace Ω] {d s : ℕ}
    (P : Measure Ω) (X₀ : Ω → Fin d → ℕ) (h : (Fin d → ℕ) → EuclideanSpace ℝ (Fin s)) :
    additiveMean P X₀ h = ∫ ω, h (X₀ ω) ∂P := (rfl)

/-- Coordinatewise formula $(A_h)_i = \mathbb{E}[h_i(X_1)]$ (`\eqref{eq:Ah-Bh}`). -/
theorem additiveMean_apply {Ω : Type*} [MeasurableSpace Ω] {d s : ℕ}
    {P : Measure Ω} {X₀ : Ω → Fin d → ℕ} {h : (Fin d → ℕ) → EuclideanSpace ℝ (Fin s)}
    (hint : Integrable (fun ω ↦ h (X₀ ω)) P) (i : Fin s) :
    additiveMean P X₀ h i = ∫ ω, h (X₀ ω) i ∂P :=
  ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hint).symm

/-- Increment covariance matrix $\Sigma_h = \mathrm{Cov}(h(X_1)) \in \mathbb{R}^{s \times s}$
(`\eqref{eq:Ah-Bh}`). -/
noncomputable def additiveCovMatrix {Ω : Type*} [MeasurableSpace Ω] {d s : ℕ}
    (P : Measure Ω) (X₀ : Ω → Fin d → ℕ)
    (h : (Fin d → ℕ) → EuclideanSpace ℝ (Fin s)) : Matrix (Fin s) (Fin s) ℝ :=
  TauCeti.covMatrix (P.map (fun ω ↦ h (X₀ ω)))

/-- Definitional formula for `additiveCovMatrix`. -/
theorem additiveCovMatrix_def {Ω : Type*} [MeasurableSpace Ω] {d s : ℕ}
    (P : Measure Ω) (X₀ : Ω → Fin d → ℕ) (h : (Fin d → ℕ) → EuclideanSpace ℝ (Fin s)) :
    additiveCovMatrix P X₀ h = TauCeti.covMatrix (P.map (fun ω ↦ h (X₀ ω))) := (rfl)

/-- Covariance entry formula $(\Sigma_h)_{i,j} = \mathrm{Cov}(h_i(X_1), h_j(X_1))$. -/
theorem additiveCovMatrix_apply_cov {Ω : Type*} [MeasurableSpace Ω] {d s : ℕ}
    {P : Measure Ω} {X₀ : Ω → Fin d → ℕ} {h : (Fin d → ℕ) → EuclideanSpace ℝ (Fin s)}
    (hLp : MemLp (fun ω ↦ h (X₀ ω)) 2 P) (i j : Fin s) :
    additiveCovMatrix P X₀ h i j = cov[fun ω ↦ h (X₀ ω) i, fun ω ↦ h (X₀ ω) j; P] := by
  rw [additiveCovMatrix_def]
  exact ProbabilityTheory.covMatrix_map_apply hLp i j

/-- Entrywise second-moment decomposition $\Sigma_h = B_h - A_h A_h^\top$ (`\eqref{eq:Ah-Bh}`). -/
theorem additiveCovMatrix_apply {Ω : Type*} [MeasurableSpace Ω] {d s : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {X₀ : Ω → Fin d → ℕ}
    {h : (Fin d → ℕ) → EuclideanSpace ℝ (Fin s)}
    (hLp : MemLp (fun ω ↦ h (X₀ ω)) 2 P) (i j : Fin s) :
    additiveCovMatrix P X₀ h i j =
      (∫ ω, h (X₀ ω) i * h (X₀ ω) j ∂P) - additiveMean P X₀ h i * additiveMean P X₀ h j := by
  have hint : Integrable (fun ω ↦ h (X₀ ω)) P := hLp.integrable one_le_two
  have hLpi : MemLp (fun ω ↦ h (X₀ ω) i) 2 P :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hLp
  have hLpj : MemLp (fun ω ↦ h (X₀ ω) j) 2 P :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp' hLp
  rw [additiveCovMatrix_apply_cov hLp i j, ProbabilityTheory.covariance_eq_sub hLpi hLpj,
    additiveMean_apply hint i, additiveMean_apply hint j]
  rfl

/-- Symmetry and positive semidefiniteness of $\Sigma_h = \mathrm{Cov}(h(X_1))$ (L1399). -/
theorem posSemidef_additiveCovMatrix {Ω : Type*} [MeasurableSpace Ω] {d s : ℕ}
    {P : Measure Ω} [IsFiniteMeasure P] {X₀ : Ω → Fin d → ℕ}
    {h : (Fin d → ℕ) → EuclideanSpace ℝ (Fin s)}
    (hLp : MemLp (fun ω ↦ h (X₀ ω)) 2 P) :
    (additiveCovMatrix P X₀ h).PosSemidef := by
  rw [additiveCovMatrix_def]
  exact ProbabilityTheory.posSemidef_covMatrix_map hLp

theorem isSymm_additiveCovMatrix {Ω : Type*} [MeasurableSpace Ω] {d s : ℕ}
    (P : Measure Ω) (X₀ : Ω → Fin d → ℕ) (h : (Fin d → ℕ) → EuclideanSpace ℝ (Fin s)) :
    (additiveCovMatrix P X₀ h).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, additiveCovMatrix_def, TauCeti.covMatrix_apply_comm]

end CoreDefinitions

section LimitConvergence

/-- Lemma `\label{lem:random-index}`: almost sure convergence $Y_n \to Y_{\mathrm{lim}}$ is
preserved under random-index evaluation $Y_{T(k^{(m)})}$ whenever $T(k^{(m)}) \to \infty$ a.s. -/
theorem ae_tendsto_comp_randomIndex {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace E]
    {P : Measure Ω} {d : ℕ} {Y : ℕ → Ω → E} {Y_lim : Ω → E}
    {T : (Fin d → ℕ) → Ω → ℕ} {k : ℕ → Fin d → ℕ}
    (hY : ∀ᵐ ω ∂P, Tendsto (fun n ↦ Y n ω) atTop (𝓝 (Y_lim ω)))
    (hT : ∀ᵐ ω ∂P, Tendsto (fun m ↦ T (k m) ω) atTop atTop) :
    ∀ᵐ ω ∂P, Tendsto (fun m ↦ Y (T (k m) ω) ω) atTop (𝓝 (Y_lim ω)) := by
  filter_upwards [hY, hT] with ω hYω hTω using hYω.comp hTω

/-- Lemma `\label{lem:Sn-N-diverge}` (part 1): coordinatewise strong law of large numbers
$S_n^{[u]} / n \to \mu_u$ almost surely. -/
theorem ae_tendsto_renewalEpoch_div_mean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {X : ℕ → Ω → Fin d → ℕ} (hindep : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) {u : Fin d}
    (hint : Integrable (fun ω ↦ (X 0 ω u : ℝ)) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (renewalEpoch X n ω u : ℝ) / (n : ℝ))
      atTop (𝓝 (coordMean P (X 0) u)) := by
  have := hindep.isProbabilityMeasure
  let ξ : ℕ → Ω → ℝ := fun n ω ↦ (X n ω u : ℝ)
  have hm : Measurable (fun x : Fin d → ℕ ↦ (x u : ℝ)) := measurable_of_countable _
  have hpair : Pairwise fun i j ↦ IndepFun (ξ i) (ξ j) P :=
    fun i j hij ↦ (hindep.indepFun hij).comp hm hm
  have hid_ξ : ∀ n, IdentDistrib (ξ n) (ξ 0) P P := fun n ↦ (hid n).comp hm
  filter_upwards [ProbabilityTheory.strong_law_ae_real ξ hint hpair hid_ξ] with ω hω
  refine hω.congr fun n ↦ ?_
  simp [ξ, renewalEpoch_def, Finset.sum_apply, div_eq_inv_mul]

/-- Lemma `\label{lem:Sn-N-diverge}` (part 2): when $\mu_u > 0$, $S_n^{[u]} \to \infty$ almost
surely. -/
theorem ae_tendsto_renewalEpoch_atTop {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {X : ℕ → Ω → Fin d → ℕ} (hindep : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) {u : Fin d}
    (hint : Integrable (fun ω ↦ (X 0 ω u : ℝ)) P)
    (hpos : 0 < coordMean P (X 0) u) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ renewalEpoch X n ω u) atTop atTop := by
  filter_upwards [ae_tendsto_renewalEpoch_div_mean hindep hid hint] with ω hω
  rw [← tendsto_natCast_atTop_iff (R := ℝ)]
  refine (hω.pos_mul_atTop hpos tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')

/-- Lemma `\label{lem:Sn-N-diverge}` (part 3): for any deterministic sequence $k^{(m)} \in
\mathbb{N}^d$ with $k^{(m)}_u \to \infty$ for all $u$, $N(k^{(m)}) \to \infty$ almost surely. -/
theorem ae_tendsto_multiCount_atTop {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} [NeZero d] {X : ℕ → Ω → Fin d → ℕ} (hindep : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P)
    (hint : ∀ u, Integrable (fun ω ↦ (X 0 ω u : ℝ)) P)
    (hpos : ∀ u, 0 < coordMean P (X 0) u)
    {k : ℕ → Fin d → ℕ} (hk : ∀ u, Tendsto (fun m ↦ k m u) atTop atTop) :
    ∀ᵐ ω ∂P, Tendsto (fun m ↦ multiCount X (k m) ω) atTop atTop := by
  filter_upwards [ae_all_iff.mpr fun u ↦
    ae_tendsto_renewalEpoch_atTop hindep hid (hint u) (hpos u)] with ω hω
  rw [tendsto_atTop_atTop]
  intro n
  have hev : ∀ᶠ m in atTop, ∀ u : Fin d, renewalEpoch X n ω u ≤ k m u :=
    eventually_all.mpr fun u ↦ (hk u).eventually (eventually_ge_atTop _)
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp hev
  refine ⟨m₀, fun m hm ↦ ?_⟩
  have hfin : ∃ r : ℕ, ¬ renewalEpoch X r ω ≤ k m := by
    obtain ⟨r, hr⟩ := (tendsto_atTop_atTop.mp (hω 0)) (k m 0 + 1)
    exact ⟨r, fun hle ↦ by have := (hr r le_rfl).trans (hle 0); omega⟩
  exact (le_multiCount_iff hfin).mpr (hm₀ m hm)

/-- Equation `\eqref{eq:univariate-SLLN}`: univariate renewal strong law
$N^{[u]}(t) / t \to 1 / \mu_u$ almost surely as $t \to \infty$ in $\mathbb{N}$. -/
theorem ae_tendsto_marginalCount_div {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {X : ℕ → Ω → Fin d → ℕ} (hindep : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) {u : Fin d}
    (hint : Integrable (fun ω ↦ (X 0 ω u : ℝ)) P)
    (hpos : 0 < coordMean P (X 0) u) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℕ ↦ (marginalCount X u t ω : ℝ) / (t : ℝ))
      atTop (𝓝 (coordMean P (X 0) u)⁻¹) := by
  have := hindep.isProbabilityMeasure
  have hpair : Pairwise fun i j ↦ IndepFun (coordArr X u i) (coordArr X u j) P :=
    fun _ _ hij ↦ (iIndepFun_coordArr hindep u).indepFun hij
  have hint_c : Integrable (fun ω ↦ (coordArr X u 0 ω : ℝ)) P := by simpa using hint
  have hpos_c : 0 < ∫ ω, (coordArr X u 0 ω : ℝ) ∂P := by simpa using hpos
  have hnat_nnreal : Tendsto (fun t : ℕ ↦ (t : ℝ≥0)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mp tendsto_natCast_atTop_atTop
  filter_upwards [ProbabilityTheory.ae_tendsto_renewalCountNat_div_of_integrable
    hpair (identDistrib_coordArr hid u) hint_c hpos_c] with ω hω
  simpa only [marginalCount_apply, coordMean_apply, coordArr_apply, NNReal.coe_natCast,
    Function.comp_def] using hω.comp hnat_nnreal

private lemma tendsto_finset_inf' {α ι : Type*} {l : Filter α} {s : Finset ι}
    (hs : s.Nonempty) {f : ι → α → ℝ} {g : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun a ↦ s.inf' hs (fun i ↦ f i a)) l (𝓝 (s.inf' hs g)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simpa using hf i (Finset.mem_singleton_self i)
  | cons i t hit hne ih =>
    simp_rw [Finset.inf'_cons hne]
    exact (hf i (Finset.mem_cons_self i t)).min
      (ih fun j hj ↦ hf j (Finset.mem_cons_of_mem hj))

private lemma monotone_map_finset_inf' {α β ι : Type*} [LinearOrder α] [LinearOrder β]
    {g : α → β} (hg : Monotone g) {s : Finset ι} (hs : s.Nonempty) (f : ι → α) :
    g (s.inf' hs f) = s.inf' hs (fun i ↦ g (f i)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simp
  | cons i t hit hne ih =>
    rw [Finset.inf'_cons hne, Finset.inf'_cons hne, hg.map_inf, ih]

private lemma natCast_inf'_div {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (f : ι → ℕ) {c : ℝ} (hc : 0 ≤ c) :
    ((s.inf' hs f : ℕ) : ℝ) / c = s.inf' hs (fun i ↦ (f i : ℝ) / c) := by
  have hmono : Monotone (fun n : ℕ ↦ (n : ℝ) / c) :=
    fun a b hab ↦ div_le_div_of_nonneg_right (Nat.cast_le.mpr hab) hc
  exact monotone_map_finset_inf' hmono hs f

/-- Helper: along $k \stackrel{\lambda}{\to} \infty$, each normalized marginal count
$N^{[u]}(k_u) / |k|_1$ converges almost surely to $\lambda^u / \mu_u$. -/
private lemma ae_tendsto_marginalCount_div_l1Norm {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} {X : ℕ → Ω → Fin d → ℕ} (hindep : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) {u : Fin d}
    (hint : Integrable (fun ω ↦ (X 0 ω u : ℝ)) P)
    (hpos : 0 < coordMean P (X 0) u)
    {lam : Fin d → ℝ} (hlam : IsDirection lam)
    {k : ℕ → Fin d → ℕ} (hk : TendstoAlongDir k lam) :
    ∀ᵐ ω ∂P, Tendsto (fun m ↦ (marginalCount X u (k m u) ω : ℝ) / (l1Norm (k m) : ℝ))
      atTop (𝓝 (lam u / coordMean P (X 0) u)) := by
  have hku : Tendsto (fun m ↦ k m u) atTop atTop := hk.tendsto_coord_atTop hlam u
  filter_upwards [ae_tendsto_marginalCount_div hindep hid hint hpos] with ω hω
  have hprod : Tendsto (fun m ↦
      ((marginalCount X u (k m u) ω : ℝ) / (k m u : ℝ)) *
        ((k m u : ℝ) / (l1Norm (k m) : ℝ)))
      atTop (𝓝 ((coordMean P (X 0) u)⁻¹ * lam u)) :=
    (hω.comp hku).mul (hk.tendsto_div u)
  rw [inv_mul_eq_div] at hprod
  refine hprod.congr' ?_
  filter_upwards [hku.eventually_gt_atTop 0] with m hm
  exact div_mul_div_cancel₀ (Nat.cast_ne_zero.mpr hm.ne')

/-- Proposition `\label{prop:SLLN-N}` (`\eqref{eq:SLLN-N}`): directional strong law of large
numbers $N(k^{(m)}) / |k^{(m)}|_1 \to \mu_\lambda$ almost surely along
$k^{(m)} \stackrel{\lambda}{\to} \infty$. -/
theorem ae_tendsto_multiCount_div_l1Norm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} [NeZero d] {X : ℕ → Ω → Fin d → ℕ} (hindep : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P)
    (hint : ∀ u, Integrable (fun ω ↦ (X 0 ω u : ℝ)) P)
    (hpos : ∀ u, 0 < coordMean P (X 0) u)
    {lam : Fin d → ℝ} (hlam : IsDirection lam)
    {k : ℕ → Fin d → ℕ} (hk : TendstoAlongDir k lam) :
    ∀ᵐ ω ∂P, Tendsto (fun m ↦ (multiCount X (k m) ω : ℝ) / (l1Norm (k m) : ℝ))
      atTop (𝓝 (dirRenewalRate lam (coordMean P (X 0)))) := by
  have := hindep.isProbabilityMeasure
  have hmarg : ∀ u : Fin d, P {ω | X 0 ω u = 0} < 1 := fun u ↦
    measure_coord_eq_zero_lt_one_of_coordMean_pos (hid 0).aemeasurable_fst (hpos u)
  filter_upwards [ae_multiCount_eq_iInf_marginalCount hindep hid hmarg,
    ae_all_iff.mpr fun u ↦
      ae_tendsto_marginalCount_div_l1Norm hindep hid (hint u) (hpos u) hlam hk] with ω hmin hlim
  rw [dirRenewalRate_def]
  refine (tendsto_finset_inf' Finset.univ_nonempty fun u _ ↦ hlim u).congr fun m ↦ ?_
  rw [← natCast_inf'_div Finset.univ_nonempty _ (Nat.cast_nonneg _), ← hmin (k m)]

/-- Case 1 of `\label{prop:SLLN-M}`: when $f(0_d) = 0$, direct dominated convergence by $1$
gives $M(k^{(m)}) / |k^{(m)}|_1 \to \mu_\lambda$. -/
private lemma tendsto_renewalFunc_div_l1Norm_of_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} [NeZero d] {X : ℕ → Ω → Fin d → ℕ} (hindep : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P)
    (hint : ∀ u, Integrable (fun ω ↦ (X 0 ω u : ℝ)) P)
    (hpos : ∀ u, 0 < coordMean P (X 0) u)
    {lam : Fin d → ℝ} (hlam : IsDirection lam)
    {k : ℕ → Fin d → ℕ} (hk : TendstoAlongDir k lam)
    (hzero : P {ω | X 0 ω = 0} = 0) :
    Tendsto (fun m ↦ renewalFunc P X (k m) / (l1Norm (k m) : ℝ))
      atTop (𝓝 (dirRenewalRate lam (coordMean P (X 0)))) := by
  have := hindep.isProbabilityMeasure
  have hXmeas : ∀ n, AEMeasurable (X n) P := fun n ↦ (hid n).aemeasurable_fst
  have hF_meas : ∀ m,
      AEStronglyMeasurable (fun ω ↦ (multiCount X (k m) ω : ℝ) / (l1Norm (k m) : ℝ)) P :=
    fun m ↦ (((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp_aemeasurable
      (aemeasurable_multiCount hXmeas (k m))).div_const _).aestronglyMeasurable
  have hdom : ∀ m, ∀ᵐ ω ∂P, ‖(multiCount X (k m) ω : ℝ) / (l1Norm (k m) : ℝ)‖ ≤ (1 : ℝ) := by
    intro m
    filter_upwards [ae_multiCount_le_l1Norm_of_apply_zero_eq_zero hid hzero] with ω hω
    rw [Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
    rcases eq_or_ne (l1Norm (k m)) 0 with h0 | hne
    · simp [h0]
    · exact (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne))).mpr
        (Nat.cast_le.mpr (hω (k m)))
  have hlim := tendsto_integral_of_dominated_convergence (fun _ : Ω ↦ (1 : ℝ)) hF_meas
    (integrable_const 1) hdom (ae_tendsto_multiCount_div_l1Norm hindep hid hint hpos hlam hk)
  simpa only [integral_div, renewalFunc_apply, integral_const, probReal_univ, one_smul] using hlim

/-- Coordinate integrability and mean scaling $\mu_u^* = \mu_u / (1 - p_0)$ for the embedded
batch-free canonical chain (`\label{prop:SLLN-M}`, Case 2). -/
private lemma integrable_and_coordMean_embeddedPMF {d : ℕ} {f : PMF (Fin d → ℕ)}
    (hf : f 0 < 1) {u : Fin d}
    (hint : Integrable (fun ω : ℕ → Fin d → ℕ ↦ (ω 0 u : ℝ)) (canonicalRenewalMeasure f)) :
    Integrable (fun ω : ℕ → Fin d → ℕ ↦ (ω 0 u : ℝ))
        (canonicalRenewalMeasure (embeddedPMF f hf)) ∧
      coordMean (canonicalRenewalMeasure (embeddedPMF f hf)) (fun ω ↦ ω 0) u =
        coordMean (canonicalRenewalMeasure f) (fun ω ↦ ω 0) u / (1 - (f 0).toReal) := by
  let P_f := canonicalRenewalMeasure f
  let P_star := canonicalRenewalMeasure (embeddedPMF f hf)
  have hlin_eq : ∀ g : PMF (Fin d → ℕ),
      ∫⁻ ω : ℕ → Fin d → ℕ, (ω 0 u : ℝ≥0∞) ∂canonicalRenewalMeasure g =
        ∑' x : Fin d → ℕ, (x u : ℝ≥0∞) * g x := fun g ↦ by
    have hmap := lintegral_map (μ := canonicalRenewalMeasure g)
      (f := fun x : Fin d → ℕ ↦ (x u : ℝ≥0∞)) (measurable_of_countable _) (measurable_pi_apply 0)
    rw [canonicalRenewalMeasure_map_eval] at hmap
    rw [← hmap, lintegral_countable']
    exact tsum_congr fun x ↦ by
      rw [PMF.toMeasure_apply_singleton g x (measurableSet_singleton x)]
  have h1_ne_zero : 1 - f 0 ≠ 0 := (tsub_pos_of_lt hf).ne'
  have h1_inv_lt_top : (1 - f 0)⁻¹ < ⊤ := ENNReal.inv_lt_top.mpr (tsub_pos_of_lt hf)
  have hterm : ∀ x : Fin d → ℕ,
      (x u : ℝ≥0∞) * embeddedPMF f hf x = (1 - f 0)⁻¹ * ((x u : ℝ≥0∞) * f x) := fun x ↦ by
    by_cases hx : x = 0
    · subst hx; simp
    · rw [embeddedPMF_apply_ne_zero f hf hx]; ring
  have hlin_star : ∫⁻ ω, (ω 0 u : ℝ≥0∞) ∂P_star =
      (1 - f 0)⁻¹ * ∫⁻ ω, (ω 0 u : ℝ≥0∞) ∂P_f := by
    rw [hlin_eq, hlin_eq, ← ENNReal.tsum_mul_left]
    exact tsum_congr hterm
  have hfin_f : ∫⁻ ω, (ω 0 u : ℝ≥0∞) ∂P_f < ⊤ := by
    have hen : (fun ω : ℕ → Fin d → ℕ ↦ ‖(ω 0 u : ℝ)‖ₑ) = fun ω ↦ (ω 0 u : ℝ≥0∞) := by
      ext ω; simp
    simpa [HasFiniteIntegral, hen] using hint.2
  have hfin_star : ∫⁻ ω, (ω 0 u : ℝ≥0∞) ∂P_star < ⊤ := by
    rw [hlin_star]; exact ENNReal.mul_lt_top h1_inv_lt_top hfin_f
  have hint_star : Integrable (fun ω : ℕ → Fin d → ℕ ↦ (ω 0 u : ℝ)) P_star := by
    refine ⟨((measurable_of_countable (fun x : Fin d → ℕ ↦ (x u : ℝ))).comp
      (measurable_pi_apply 0)).aestronglyMeasurable, ?_⟩
    have hen : (fun ω : ℕ → Fin d → ℕ ↦ ‖(ω 0 u : ℝ)‖ₑ) = fun ω ↦ (ω 0 u : ℝ≥0∞) := by
      ext ω; simp
    simpa [HasFiniteIntegral, hen] using hfin_star
  refine ⟨hint_star, ?_⟩
  have htoReal : ∀ g : PMF (Fin d → ℕ),
      Integrable (fun ω : ℕ → Fin d → ℕ ↦ (ω 0 u : ℝ)) (canonicalRenewalMeasure g) →
      coordMean (canonicalRenewalMeasure g) (fun ω ↦ ω 0) u =
        (∫⁻ ω, (ω 0 u : ℝ≥0∞) ∂canonicalRenewalMeasure g).toReal := fun g hg ↦ by
    rw [coordMean_apply, integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _) hg.aestronglyMeasurable]
    congr 1; exact lintegral_congr fun _ ↦ by rw [ENNReal.ofReal_natCast]
  rw [htoReal _ hint_star, htoReal _ hint, hlin_star, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_sub_of_le (f.coe_le_one 0) ENNReal.one_ne_top, ENNReal.toReal_one,
    inv_mul_eq_div]

/-- Proposition `\label{prop:SLLN-M}` (`\eqref{eq:SLLN-M}`): directional limit of the multi-time
renewal function $M(k^{(m)}) / |k^{(m)}|_1 \to \mu_\lambda$ along
$k^{(m)} \stackrel{\lambda}{\to} \infty$ (note $\mu_u > 0$ with $d \ge 1$ automatically entails
$f(0_d) < 1$). -/
theorem tendsto_renewalFunc_div_l1Norm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} [NeZero d] {X : ℕ → Ω → Fin d → ℕ} (hindep : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P)
    (hint : ∀ u, Integrable (fun ω ↦ (X 0 ω u : ℝ)) P)
    (hpos : ∀ u, 0 < coordMean P (X 0) u)
    {lam : Fin d → ℝ} (hlam : IsDirection lam)
    {k : ℕ → Fin d → ℕ} (hk : TendstoAlongDir k lam) :
    Tendsto (fun m ↦ renewalFunc P X (k m) / (l1Norm (k m) : ℝ))
      atTop (𝓝 (dirRenewalRate lam (coordMean P (X 0)))) := by
  have := hindep.isProbabilityMeasure
  have hX0 : AEMeasurable (X 0) P := (hid 0).aemeasurable_fst
  by_cases hp0 : pmfSeq P (X 0) 0 = 0
  · -- Case 1 (`f(0_d) = 0`): direct dominated convergence.
    have hz : P {ω | X 0 ω = 0} = 0 := by
      rw [pmfSeq_apply, measureReal_eq_zero_iff] at hp0
      exact hp0
    exact tendsto_renewalFunc_div_l1Norm_of_zero hindep hid hint hpos hlam hk hz
  · -- Case 2 (`f(0_d) > 0`): reduction to the embedded batch-free canonical chain.
    let μX : Measure (Fin d → ℕ) := P.map (X 0)
    have : IsProbabilityMeasure μX := (Measure.isProbabilityMeasure_map_iff hX0).mpr ‹_›
    let f : PMF (Fin d → ℕ) := μX.toPMF
    have hlaw_f : P.map (X 0) = f.toMeasure := μX.toPMF_toMeasure.symm
    have hpmf_eq : pmfSeq P (X 0) = pmfToMultiSeq f := pmfSeq_eq_pmfToMultiSeq hX0 hlaw_f
    have hf0_lt : f 0 < 1 := (pmfToMultiSeq_zero_lt_one_iff f).mp
      (hpmf_eq ▸ pmfSeq_zero_lt_one_of_coordMean_pos hX0 (hpos 0))
    let P_f := canonicalRenewalMeasure f
    let X_can : ℕ → (ℕ → Fin d → ℕ) → Fin d → ℕ := fun n ω ↦ ω n
    have hz_P : P {ω | X 0 ω = 0} < 1 := measure_eq_zero_lt_one_of_coordMean_pos hX0 (hpos 0)
    have hz_Pf : P_f {ω | X_can 0 ω = 0} < 1 := by
      change P_f ((fun ω : ℕ → Fin d → ℕ ↦ ω 0) ⁻¹' {0}) < 1
      rw [← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton 0),
        canonicalRenewalMeasure_map_eval, PMF.toMeasure_apply_singleton f 0
          (measurableSet_singleton 0)]
      exact hf0_lt
    have hM_eq : renewalFunc P X = renewalFunc P_f X_can :=
      renewalFunc_eq_of_eq_pmfSeq hindep hid hz_P
        (iIndepFun_canonicalRenewal f) (identDistrib_canonicalRenewal f) hz_Pf
        (hpmf_eq.trans (pmfSeq_canonicalRenewal f).symm)
    have hid_can : IdentDistrib (X_can 0) (X 0) P_f P :=
      ⟨(measurable_pi_apply 0).aemeasurable, hX0,
        (canonicalRenewalMeasure_map_eval f 0).trans hlaw_f.symm⟩
    have hint_Pf : ∀ u, Integrable (fun ω ↦ (X_can 0 ω u : ℝ)) P_f := fun u ↦
      (hid_can.comp (measurable_of_countable fun x : Fin d → ℕ ↦ (x u : ℝ))).integrable_iff.mpr
        (hint u)
    have hmean_Pf : coordMean P_f (X_can 0) = coordMean P (X 0) := by
      ext u; rw [coordMean_apply, coordMean_apply]
      exact (hid_can.comp (measurable_of_countable fun x : Fin d → ℕ ↦ (x u : ℝ))).integral_eq
    let f_star := embeddedPMF f hf0_lt
    let P_star := canonicalRenewalMeasure f_star
    have hz_star : P_star {ω | X_can 0 ω = 0} = 0 := by
      change P_star ((fun ω : ℕ → Fin d → ℕ ↦ ω 0) ⁻¹' {0}) = 0
      rw [← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton 0),
        canonicalRenewalMeasure_map_eval,
        PMF.toMeasure_apply_singleton f_star 0 (measurableSet_singleton 0),
        embeddedPMF_apply_zero]
    let q₀ : ℝ := 1 - (f 0).toReal
    have hq₀_pos : 0 < q₀ := sub_pos.mpr
      (by simpa [pmfToMultiSeq_apply] using (pmfToMultiSeq_zero_lt_one_iff f).mpr hf0_lt)
    have hint_star : ∀ u, Integrable (fun ω ↦ (X_can 0 ω u : ℝ)) P_star :=
      fun u ↦ (integrable_and_coordMean_embeddedPMF hf0_lt (hint_Pf u)).1
    have hmean_star : ∀ u, coordMean P_star (X_can 0) u = coordMean P (X 0) u / q₀ := fun u ↦ by
      rw [(integrable_and_coordMean_embeddedPMF hf0_lt (hint_Pf u)).2, hmean_Pf]
    have hpos_star : ∀ u, 0 < coordMean P_star (X_can 0) u := fun u ↦ by
      rw [hmean_star u]; exact div_pos (hpos u) hq₀_pos
    have hrate_star : dirRenewalRate lam (coordMean P_star (X_can 0)) =
        q₀ * dirRenewalRate lam (coordMean P (X 0)) := by
      rw [dirRenewalRate_def, dirRenewalRate_def]
      have hmul : Monotone (fun r : ℝ ↦ q₀ * r) := fun a b hab ↦
        mul_le_mul_of_nonneg_left hab hq₀_pos.le
      rw [monotone_map_finset_inf' hmul Finset.univ_nonempty]
      refine Finset.inf'_congr Finset.univ_nonempty rfl fun u _ ↦ ?_
      rw [hmean_star u, div_div_eq_mul_div, mul_comm, mul_div_assoc]
    have hlim_star := tendsto_renewalFunc_div_l1Norm_of_zero
      (iIndepFun_canonicalRenewal f_star) (identDistrib_canonicalRenewal f_star)
      hint_star hpos_star hlam hk hz_star
    rw [hrate_star] at hlim_star
    have hconv := renewalFunc_canonical_eq_embedded f hf0_lt
    have hzero_tail : Tendsto (fun m ↦ ((f 0).toReal / q₀) * (1 / (l1Norm (k m) : ℝ)))
        atTop (𝓝 (((f 0).toReal / q₀) * 0)) :=
      (tendsto_one_div_atTop_nhds_zero_nat.comp hk.tendsto_l1Norm_atTop).const_mul _
    have hcomb := (hlim_star.const_mul q₀⁻¹).add hzero_tail
    have htarget : q₀⁻¹ * (q₀ * dirRenewalRate lam (coordMean P (X 0))) +
        ((f 0).toReal / q₀) * 0 = dirRenewalRate lam (coordMean P (X 0)) := by
      rw [mul_zero, add_zero, ← mul_assoc, inv_mul_cancel₀ hq₀_pos.ne', one_mul]
    rw [htarget] at hcomb
    refine hcomb.congr fun m ↦ ?_
    rw [hM_eq, hconv]
    simp only [add_apply, smul_apply, convConstOne_apply, q₀]
    ring

end LimitConvergence

section CentralLimitTheorems

/-- Equation `\eqref{eq:clt-iid-h}`: multivariate central limit theorem for i.i.d.\ increments
$\frac{1}{\sqrt{n}} \sum_{m=0}^{n-1} (h(X_m) - A_h) \xrightarrow{d} \mathcal{N}_s(0, \Sigma_h)$
(allowing singular $\Sigma_h$). -/
theorem tendstoInDistribution_sum_additive_iid
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {d s : ℕ} {X : ℕ → Ω → Fin d → ℕ}
    (hindep : iIndepFun X P) (hid : ∀ n, IdentDistrib (X n) (X 0) P P)
    {h : (Fin d → ℕ) → EuclideanSpace ℝ (Fin s)}
    (hLp : MemLp (fun ω ↦ h (X 0 ω)) 2 P)
    {Z : Ω' → EuclideanSpace ℝ (Fin s)}
    (hZ : HasLaw Z (multivariateGaussian 0 (additiveCovMatrix P (X 0) h)) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ (√(n : ℝ))⁻¹ •
        ∑ i ∈ Finset.range n, (h (X i ω) - additiveMean P (X 0) h))
      atTop Z (fun _ ↦ P) P' := by
  have hm : Measurable h := measurable_of_countable h
  let Y : ℕ → Ω → EuclideanSpace ℝ (Fin s) := fun n ω ↦ h (X n ω)
  have hY_indep : iIndepFun Y P := hindep.comp (fun _ ↦ h) (fun _ ↦ hm)
  have hY_id : ∀ n, IdentDistrib (Y n) (Y 0) P P := fun n ↦ (hid n).comp hm
  rw [additiveCovMatrix_def] at hZ
  have hclt := ProbabilityTheory.tendstoInDistribution_inv_sqrt_smul_sum_sub_multivariateGaussian
    hY_indep hY_id hLp hZ
  refine hclt.congr (fun n ↦ .of_forall fun ω ↦ ?_) EventuallyEq.rfl
  simp [Y, additiveMean_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    Nat.cast_smul_eq_nsmul]

/-- Lemma `\label{lem:anscombe-multitime}` (`\eqref{eq:anscombe}`): Anscombe random-index central
limit theorem along directional multi-time renewal indices: for i.i.d.\ real $(Y_n)$ with
$\mathbb{E}[Y_0] = 0$ and $\mathbb{E}[Y_0^2] = 1$,
$\frac{1}{\sqrt{|k|_1}} \sum_{i < N(k)} Y_i \xrightarrow{d} \mathcal{N}(0, \mu_\lambda)$. -/
theorem tendstoInDistribution_anscombe_multitime
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {d : ℕ} [NeZero d] {X : ℕ → Ω → Fin d → ℕ}
    (hindep : iIndepFun X P) (hid : ∀ n, IdentDistrib (X n) (X 0) P P)
    (hint : ∀ u, Integrable (fun ω ↦ (X 0 ω u : ℝ)) P)
    (hpos : ∀ u, 0 < coordMean P (X 0) u)
    {lam : Fin d → ℝ} (hlam : IsDirection lam) {k : ℕ → Fin d → ℕ} (hk : TendstoAlongDir k lam)
    {Y : ℕ → Ω → ℝ} (hindep_Y : iIndepFun Y P) (hid_Y : ∀ n, IdentDistrib (Y n) (Y 0) P P)
    (hmean_Y : ∫ ω, Y 0 ω ∂P = 0) (hsq_Y : ∫ ω, (Y 0 ω) ^ 2 ∂P = 1)
    {Z : Ω' → ℝ}
    (hZ : HasLaw Z
      (gaussianReal 0 ⟨dirRenewalRate lam (coordMean P (X 0)),
        (dirRenewalRate_pos hlam hpos).le⟩) P') :
    TendstoInDistribution
      (fun m ω ↦ (∑ i ∈ Finset.range (multiCount X (k m) ω), Y i ω) / √(l1Norm (k m) : ℝ))
      atTop Z (fun _ ↦ P) P' := by
  have hY0_aem : AEMeasurable (Y 0) P := (hid_Y 0).aemeasurable_fst
  have hsq_int : Integrable (fun ω ↦ (Y 0 ω) ^ 2) P := by
    by_contra hnot
    exact one_ne_zero (hsq_Y.symm.trans (integral_undef hnot))
  have hLp_Y : MemLp (Y 0) 2 P :=
    (memLp_two_iff_integrable_sq hY0_aem.aestronglyMeasurable).mpr hsq_int
  have hvar_Y : Var[Y 0; P] = 1 := by
    rw [ProbabilityTheory.variance_of_integral_eq_zero hY0_aem hmean_Y, hsq_Y]
  have hrate_pos : 0 < dirRenewalRate lam (coordMean P (X 0)) := dirRenewalRate_pos hlam hpos
  have hv_eq : NNReal.mk (dirRenewalRate lam (coordMean P (X 0))) hrate_pos.le *
      Var[Y 0; P].toNNReal =
      ⟨dirRenewalRate lam (coordMean P (X 0)), hrate_pos.le⟩ := by
    apply NNReal.coe_injective
    simp [hvar_Y]; rfl
  have hN_aem : ∀ m, AEMeasurable (multiCount X (k m)) P := fun m ↦
    aemeasurable_multiCount (fun n ↦ (hid n).aemeasurable_fst) (k m)
  have hN_meas : ∀ m,
      AEStronglyMeasurable (fun ω ↦ (multiCount X (k m) ω : ℝ) / (l1Norm (k m) : ℝ)) P :=
    fun m ↦ (((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp_aemeasurable (hN_aem m)).div_const
      _).aestronglyMeasurable
  have hNa : TendstoInMeasure P
      (fun m ω ↦ (multiCount X (k m) ω : ℝ) / (l1Norm (k m) : ℝ)) atTop
      (fun _ ↦ dirRenewalRate lam (coordMean P (X 0))) :=
    MeasureTheory.tendstoInMeasure_of_tendsto_ae_filter hN_meas
      (ae_tendsto_multiCount_div_l1Norm hindep hid hint hpos hlam hk)
  have hclt := ProbabilityTheory.tendstoInDistribution_inv_sqrt_stopped_sum_sub_filter
    hrate_pos (hv_eq.symm ▸ hZ) hLp_Y hindep_Y hid_Y hk.tendsto_l1Norm_real_atTop hN_aem hNa
  refine hclt.congr (fun m ↦ .of_forall fun ω ↦ ?_) EventuallyEq.rfl
  simp [hmean_Y, div_eq_inv_mul]

/-- Theorem `\label{thm:clt-additive}` (`\eqref{eq:clt-additive}`): central limit theorem for
multi-time renewal additive functionals
$\frac{1}{\sqrt{|k|_1}} (W_h(k) - N(k) A_h) \xrightarrow{d} \mathcal{N}_s(0, \mu_\lambda \Sigma_h)$
along $k \stackrel{\lambda}{\to} \infty$ (allowing singular $\Sigma_h$). -/
theorem tendstoInDistribution_additiveFunc
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {d s : ℕ} [NeZero d] {X : ℕ → Ω → Fin d → ℕ}
    (hindep : iIndepFun X P) (hid : ∀ n, IdentDistrib (X n) (X 0) P P)
    (hint : ∀ u, Integrable (fun ω ↦ (X 0 ω u : ℝ)) P)
    (hpos : ∀ u, 0 < coordMean P (X 0) u)
    {lam : Fin d → ℝ} (hlam : IsDirection lam) {k : ℕ → Fin d → ℕ} (hk : TendstoAlongDir k lam)
    {h : (Fin d → ℕ) → EuclideanSpace ℝ (Fin s)}
    (hLp : MemLp (fun ω ↦ h (X 0 ω)) 2 P)
    {Z : Ω' → EuclideanSpace ℝ (Fin s)}
    (hZ : HasLaw Z
      (multivariateGaussian 0
        (dirRenewalRate lam (coordMean P (X 0)) • additiveCovMatrix P (X 0) h)) P') :
    TendstoInDistribution
      (fun m ω ↦ (√(l1Norm (k m) : ℝ))⁻¹ •
        (additiveFunc X h (k m) ω - (multiCount X (k m) ω : ℝ) • additiveMean P (X 0) h))
      atTop Z (fun _ ↦ P) P' := by
  have hm : Measurable h := measurable_of_countable h
  let Y : ℕ → Ω → EuclideanSpace ℝ (Fin s) := fun n ω ↦ h (X n ω)
  have hY_indep : iIndepFun Y P := hindep.comp (fun _ ↦ h) (fun _ ↦ hm)
  have hY_id : ∀ n, IdentDistrib (Y n) (Y 0) P P := fun n ↦ (hid n).comp hm
  have hN_aem : ∀ m, AEMeasurable (multiCount X (k m)) P := fun m ↦
    aemeasurable_multiCount (fun n ↦ (hid n).aemeasurable_fst) (k m)
  have hN_meas : ∀ m,
      AEStronglyMeasurable (fun ω ↦ (multiCount X (k m) ω : ℝ) / (l1Norm (k m) : ℝ)) P :=
    fun m ↦ (((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp_aemeasurable (hN_aem m)).div_const
      _).aestronglyMeasurable
  have hNa : TendstoInMeasure P
      (fun m ω ↦ (multiCount X (k m) ω : ℝ) / (l1Norm (k m) : ℝ)) atTop
      (fun _ ↦ dirRenewalRate lam (coordMean P (X 0))) :=
    MeasureTheory.tendstoInMeasure_of_tendsto_ae_filter hN_meas
      (ae_tendsto_multiCount_div_l1Norm hindep hid hint hpos hlam hk)
  rw [additiveCovMatrix_def] at hZ
  have hclt :=
    ProbabilityTheory.tendstoInDistribution_inv_sqrt_smul_stopped_sum_sub_multivariateGaussian
      (X := Y) hZ hLp hY_indep hY_id
      hk.tendsto_l1Norm_real_atTop (dirRenewalRate_pos hlam hpos) hN_aem hNa
  refine hclt.congr (fun m ↦ .of_forall fun ω ↦ ?_) EventuallyEq.rfl
  simp only [Y, additiveFunc_apply, additiveMean_def, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_range, Nat.cast_smul_eq_nsmul]

/-- Centered (`A_h = 0`) specialization of Theorem `\label{thm:clt-additive}` for direct use in
maximum-likelihood score asymptotics. -/
theorem tendstoInDistribution_additiveFunc_of_mean_zero
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {d s : ℕ} [NeZero d] {X : ℕ → Ω → Fin d → ℕ}
    (hindep : iIndepFun X P) (hid : ∀ n, IdentDistrib (X n) (X 0) P P)
    (hint : ∀ u, Integrable (fun ω ↦ (X 0 ω u : ℝ)) P)
    (hpos : ∀ u, 0 < coordMean P (X 0) u)
    {lam : Fin d → ℝ} (hlam : IsDirection lam) {k : ℕ → Fin d → ℕ} (hk : TendstoAlongDir k lam)
    {h : (Fin d → ℕ) → EuclideanSpace ℝ (Fin s)}
    (hLp : MemLp (fun ω ↦ h (X 0 ω)) 2 P) (hmean : additiveMean P (X 0) h = 0)
    {Z : Ω' → EuclideanSpace ℝ (Fin s)}
    (hZ : HasLaw Z
      (multivariateGaussian 0
        (dirRenewalRate lam (coordMean P (X 0)) • additiveCovMatrix P (X 0) h)) P') :
    TendstoInDistribution
      (fun m ω ↦ (√(l1Norm (k m) : ℝ))⁻¹ • additiveFunc X h (k m) ω)
      atTop Z (fun _ ↦ P) P' := by
  simpa only [hmean, smul_zero, sub_zero] using
    tendstoInDistribution_additiveFunc hindep hid hint hpos hlam hk hLp hZ

/-- Active-coordinate reduction in `\label{cor:clt-N-unique}` (L1586--1587, L1619--1626): under a
unique minimizing coordinate $u_\lambda$ (`\eqref{eq:unique-min}`), almost surely eventually
$N(k^{(m)}) = N^{[u_\lambda]}(k^{(m)}_{u_\lambda})$. -/
theorem ae_eventually_multiCount_eq_marginalCount_of_unique_min
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} [NeZero d] {X : ℕ → Ω → Fin d → ℕ}
    (hindep : iIndepFun X P) (hid : ∀ n, IdentDistrib (X n) (X 0) P P)
    (hint : ∀ u, Integrable (fun ω ↦ (X 0 ω u : ℝ)) P)
    (hpos : ∀ u, 0 < coordMean P (X 0) u)
    {lam : Fin d → ℝ} (hlam : IsDirection lam) {k : ℕ → Fin d → ℕ} (hk : TendstoAlongDir k lam)
    {u_lam : Fin d}
    (huniq : ∀ v ≠ u_lam,
      lam u_lam / coordMean P (X 0) u_lam < lam v / coordMean P (X 0) v) :
    ∀ᵐ ω ∂P, ∀ᶠ m : ℕ in atTop,
      multiCount X (k m) ω = marginalCount X u_lam (k m u_lam) ω := by
  have := hindep.isProbabilityMeasure
  have hmarg : ∀ u : Fin d, P {ω | X 0 ω u = 0} < 1 := fun u ↦
    measure_coord_eq_zero_lt_one_of_coordMean_pos (hid 0).aemeasurable_fst (hpos u)
  filter_upwards [ae_multiCount_eq_iInf_marginalCount hindep hid hmarg,
    ae_all_iff.mpr fun v ↦
      ae_tendsto_marginalCount_div_l1Norm hindep hid (hint v) (hpos v) hlam hk] with ω hmin hlim
  have hev_le : ∀ v : Fin d, ∀ᶠ m : ℕ in atTop,
      marginalCount X u_lam (k m u_lam) ω ≤ marginalCount X v (k m v) ω := fun v ↦ by
    by_cases hv : v = u_lam
    · subst hv; exact Eventually.of_forall fun _ ↦ le_rfl
    · have hlt := (hlim u_lam).eventually_lt (hlim v) (huniq v hv)
      filter_upwards [hlt, hk.tendsto_l1Norm_real_atTop.eventually_gt_atTop 0] with m hm hl1
      have hcast : (marginalCount X u_lam (k m u_lam) ω : ℝ) <
          (marginalCount X v (k m v) ω : ℝ) :=
        (div_lt_div_iff_of_pos_right hl1).mp hm
      exact (Nat.cast_lt.mp hcast).le
  filter_upwards [eventually_all.mpr hev_le] with m hm
  rw [hmin (k m)]
  exact le_antisymm (Finset.inf'_le _ (Finset.mem_univ u_lam)) (Finset.le_inf' _ _ fun v _ ↦ hm v)

private lemma tendstoInDistribution_congr_target_law {ι E Ω Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω₁] {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    [MeasurableSpace Ω₂] {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {X : ι → Ω → E} {Z₁ : Ω₁ → E} {Z₂ : Ω₂ → E} {l : Filter ι}
    (hX : TendstoInDistribution X l Z₁ (fun _ ↦ P) P₁) (hZ₂ : AEMeasurable Z₂ P₂)
    (hmap : P₁.map Z₁ = P₂.map Z₂) :
    TendstoInDistribution X l Z₂ (fun _ ↦ P) P₂ := by
  have hpm : (⟨P₁.map Z₁, inferInstance⟩ : ProbabilityMeasure E) = ⟨P₂.map Z₂, inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective hmap
  exact ⟨hX.forall_aemeasurable, hZ₂, hpm ▸ hX.tendsto⟩

/-- Corollary `\label{cor:clt-N-unique}` (part 1, `\eqref{eq:clt-N-unique-centered-ku}`): under a
unique minimizing coordinate $u_\lambda$,
$\frac{N(k) - k_{u_\lambda} / \mu_{u_\lambda}}{\sqrt{|k|_1}} \xrightarrow{d}
\mathcal{N}(0, \lambda^{u_\lambda} \sigma_{u_\lambda}^2 / \mu_{u_\lambda}^3)$,
valid unconditionally for both $\sigma_{u_\lambda}^2 > 0$ and $\sigma_{u_\lambda}^2 = 0$. -/
theorem tendstoInDistribution_multiCount_sub_div_sqrt
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {d : ℕ} [NeZero d] {X : ℕ → Ω → Fin d → ℕ}
    (hindep : iIndepFun X P) (hid : ∀ n, IdentDistrib (X n) (X 0) P P)
    (hLp : ∀ u, MemLp (fun ω ↦ (X 0 ω u : ℝ)) 2 P)
    (hpos : ∀ u, 0 < coordMean P (X 0) u)
    {lam : Fin d → ℝ} (hlam : IsDirection lam) {k : ℕ → Fin d → ℕ} (hk : TendstoAlongDir k lam)
    {u_lam : Fin d}
    (huniq : ∀ v ≠ u_lam,
      lam u_lam / coordMean P (X 0) u_lam < lam v / coordMean P (X 0) v)
    {Z : Ω' → ℝ}
    (hZ : HasLaw Z
      (gaussianReal 0
        ⟨lam u_lam * Var[fun ω ↦ (X 0 ω u_lam : ℝ); P] / (coordMean P (X 0) u_lam) ^ 3,
          div_nonneg (mul_nonneg (hlam.pos u_lam).le (variance_nonneg _ _))
            (pow_nonneg (hpos u_lam).le 3)⟩) P') :
    TendstoInDistribution
      (fun m ω ↦ ((multiCount X (k m) ω : ℝ) - (k m u_lam : ℝ) / coordMean P (X 0) u_lam) /
        √(l1Norm (k m) : ℝ))
      atTop Z (fun _ ↦ P) P' := by
  let μ_u : ℝ := coordMean P (X 0) u_lam
  let σ_sq : ℝ := Var[fun ω ↦ (X 0 ω u_lam : ℝ); P]
  have hμ_pos : 0 < μ_u := hpos u_lam
  have hint : ∀ u, Integrable (fun ω ↦ (X 0 ω u : ℝ)) P := fun u ↦ (hLp u).integrable one_le_two
  have hXmeas : ∀ n, AEMeasurable (X n) P := fun n ↦ (hid n).aemeasurable_fst
  have hY_meas : ∀ m, AEMeasurable
      (fun ω ↦ ((multiCount X (k m) ω : ℝ) - (k m u_lam : ℝ) / μ_u) / √(l1Norm (k m) : ℝ)) P :=
    fun m ↦ ((((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp_aemeasurable
      (aemeasurable_multiCount hXmeas (k m))).sub_const _).div_const _)
  have hev_eq : ∀ᵐ ω ∂P, ∀ᶠ m : ℕ in atTop,
      ((multiCount X (k m) ω : ℝ) - (k m u_lam : ℝ) / μ_u) / √(l1Norm (k m) : ℝ) =
        ((marginalCount X u_lam (k m u_lam) ω : ℝ) - (k m u_lam : ℝ) / μ_u) /
          √(l1Norm (k m) : ℝ) := by
    filter_upwards [ae_eventually_multiCount_eq_marginalCount_of_unique_min
      hindep hid hint hpos hlam hk huniq] with ω hω
    exact hω.mono fun m hm ↦ by rw [hm]
  suffices hmarg_clt : TendstoInDistribution
      (fun m ω ↦ ((marginalCount X u_lam (k m u_lam) ω : ℝ) - (k m u_lam : ℝ) / μ_u) /
        √(l1Norm (k m) : ℝ))
      atTop Z (fun _ ↦ P) P' from
    hmarg_clt.congr_ae_eventually_eq hY_meas hev_eq
  by_cases hvar : σ_sq = 0
  · -- Degenerate zero-variance case (`σ_sq = 0`): deterministic increments `X_n u_lam = m₀` a.s.
    have hae0 : ∀ᵐ ω ∂P, (X 0 ω u_lam : ℝ) = μ_u :=
      ProbabilityTheory.ae_eq_integral_of_variance_eq_zero (hLp u_lam) hvar
    obtain ⟨ω₀, hω₀⟩ := hae0.exists
    let m₀ : ℕ := X 0 ω₀ u_lam
    have hμ_eq : μ_u = (m₀ : ℝ) := hω₀.symm
    have hm₀_pos : 0 < m₀ := Nat.cast_pos.mp (hμ_eq ▸ hμ_pos)
    have hm₀_real_pos : (0 : ℝ) < m₀ := Nat.cast_pos.mpr hm₀_pos
    have hprob0 : P {ω | X 0 ω u_lam ≠ m₀} = 0 := by
      rw [← ae_iff]
      filter_upwards [hae0] with ω hω
      exact Nat.cast_inj.mp (hω.trans hμ_eq)
    have hae_all : ∀ᵐ ω ∂P, ∀ n : ℕ, X n ω u_lam = m₀ := by
      rw [ae_all_iff]; intro n
      have hset : {ω | X n ω u_lam ≠ m₀} = X n ⁻¹' {x : Fin d → ℕ | x u_lam ≠ m₀} := rfl
      have hset0 : {ω | X 0 ω u_lam ≠ m₀} = X 0 ⁻¹' {x : Fin d → ℕ | x u_lam ≠ m₀} := rfl
      rw [ae_iff]
      change P {ω | X n ω u_lam ≠ m₀} = 0
      rw [hset]
      have hmeas_s : MeasurableSet {x : Fin d → ℕ | x u_lam ≠ m₀} :=
        measurable_of_countable _ (measurableSet_singleton m₀).compl
      exact ((hid n).measure_mem_eq hmeas_s).trans (hset0 ▸ hprob0)
    have hae_lim : ∀ᵐ ω ∂P, Tendsto (fun m ↦
        ((marginalCount X u_lam (k m u_lam) ω : ℝ) - (k m u_lam : ℝ) / μ_u) /
          √(l1Norm (k m) : ℝ)) atTop (𝓝 (0 : ℝ)) := by
      filter_upwards [hae_all] with ω hω
      have hS : ∀ n : ℕ, renewalEpoch X n ω u_lam = n * m₀ := fun n ↦ by
        simp [renewalEpoch_def, Finset.sum_apply, hω]
      have hdiv_S : Tendsto (fun n ↦ renewalEpoch X n ω u_lam) atTop atTop := by
        simp_rw [hS]
        exact tendsto_atTop_mono (fun n ↦ Nat.le_mul_of_pos_right n hm₀_pos) tendsto_id
      have hmc_eq : ∀ t : ℕ, marginalCount X u_lam t ω = t / m₀ := fun t ↦ by
        refine Nat.le_antisymm ?_ ?_
        · have hle := (le_marginalCount_iff hdiv_S).mp (le_refl (marginalCount X u_lam t ω))
          rw [hS] at hle
          exact (Nat.le_div_iff_mul_le hm₀_pos).mpr hle
        · rw [le_marginalCount_iff hdiv_S, hS]
          exact Nat.div_mul_le_self t m₀
      have hbd : ∀ t : ℕ, |((t / m₀ : ℕ) : ℝ) - (t : ℝ) / μ_u| ≤ 1 := fun t ↦ by
        have hdm : (m₀ : ℝ) * ((t / m₀ : ℕ) : ℝ) + ((t % m₀ : ℕ) : ℝ) = (t : ℝ) := by
          exact_mod_cast Nat.div_add_mod t m₀
        have hmod_lt : ((t % m₀ : ℕ) : ℝ) < (m₀ : ℝ) :=
          Nat.cast_lt.mpr (Nat.mod_lt t hm₀_pos)
        have hmod_nn : (0 : ℝ) ≤ ((t % m₀ : ℕ) : ℝ) := Nat.cast_nonneg _
        rw [hμ_eq, abs_le]
        refine ⟨?_, ?_⟩
        · rw [neg_le_sub_iff_le_add', div_le_iff₀ hm₀_real_pos]
          linarith
        · rw [sub_le_comm, le_div_iff₀ hm₀_real_pos]
          linarith
      have hupper : Tendsto (fun m ↦ (1 : ℝ) / √(l1Norm (k m) : ℝ)) atTop (𝓝 0) :=
        (tendsto_inv_atTop_zero.comp
          (Real.tendsto_sqrt_atTop.comp hk.tendsto_l1Norm_real_atTop)).congr
          fun m ↦ (one_div _).symm
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hupper
      rw [hmc_eq (k m u_lam), Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact div_le_div_of_nonneg_right (hbd (k m u_lam)) (Real.sqrt_nonneg _)
    have hm_marg : ∀ m, AEMeasurable
        (fun ω ↦ ((marginalCount X u_lam (k m u_lam) ω : ℝ) - (k m u_lam : ℝ) / μ_u) /
          √(l1Norm (k m) : ℝ)) P := fun m ↦ by
      have hN := TauCeti.Probability.aemeasurable_renewalCountNat
        (fun n ↦ (identDistrib_coordArr hid u_lam n).aemeasurable_fst) (k m u_lam : ℝ≥0)
      simp only [marginalCount_apply]
      fun_prop
    have hd0 := tendstoInDistribution_of_ae_tendsto hm_marg aemeasurable_const hae_lim
    have hv0 : (⟨lam u_lam * σ_sq / μ_u ^ 3,
        div_nonneg (mul_nonneg (hlam.pos u_lam).le (variance_nonneg _ _))
          (pow_nonneg (hpos u_lam).le 3)⟩ : ℝ≥0) = 0 := by
      ext; simp [hvar]
    have hmap0 : P.map (fun _ : Ω ↦ (0 : ℝ)) = P'.map Z := by
      rw [Measure.map_const, measure_univ, one_smul, hZ.map_eq]
      change Measure.dirac 0 = gaussianReal 0
        ⟨lam u_lam * σ_sq / μ_u ^ 3,
          div_nonneg (mul_nonneg (hlam.pos u_lam).le (variance_nonneg _ _))
            (pow_nonneg (hpos u_lam).le 3)⟩
      rw [hv0]
      exact (gaussianReal_zero_var 0).symm
    exact tendstoInDistribution_congr_target_law hd0 hZ.aemeasurable hmap0
  · -- Non-degenerate case (`σ_sq ≠ 0`): univariate renewal CLT + Slutsky scale transfer.
    have hσ_pos : 0 < √σ_sq := Real.sqrt_pos.mpr ((variance_nonneg _ _).lt_of_ne' hvar)
    have hμ3_pos : 0 < √(μ_u ^ 3) := Real.sqrt_pos.mpr (pow_pos hμ_pos 3)
    have hvar_c : Var[fun ω ↦ (coordArr X u_lam 0 ω : ℝ); P] ≠ 0 := by simpa using hvar
    have hku_top : Tendsto (fun m ↦ (k m u_lam : ℝ≥0)) atTop atTop :=
      NNReal.tendsto_coe_atTop.mp
        (tendsto_natCast_atTop_atTop.comp (hk.tendsto_coord_atTop hlam u_lam))
    have hstd_clt := (TauCeti.Probability.tendstoInDistribution_renewalCountNat_sub_div
      (HasLaw.id (μ := gaussianReal 0 1)) (iIndepFun_coordArr hindep u_lam)
      (identDistrib_coordArr hid u_lam) hvar_c).comp_tendsto hku_top
    let c : ℕ → ℝ := fun m ↦ (√σ_sq / √(μ_u ^ 3)) * √((k m u_lam : ℝ) / (l1Norm (k m) : ℝ))
    let c_lim : ℝ := (√σ_sq / √(μ_u ^ 3)) * √(lam u_lam)
    have hc_lim : Tendsto c atTop (𝓝 c_lim) :=
      ((Real.continuous_sqrt.tendsto _).comp (hk.tendsto_div u_lam)).const_mul _
    have hc_prob : ∀ ε : ℝ, 0 < ε →
        Tendsto (fun m ↦ P.real {ω : Ω | ε ≤ dist (c m) c_lim}) atTop (𝓝 0) := fun ε hε ↦ by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hc_lim.eventually (Metric.ball_mem_nhds c_lim hε)] with m hm
      rw [Set.eq_empty_of_forall_notMem (s := {ω : Ω | ε ≤ dist (c m) c_lim})
        fun _ hge ↦ not_lt_of_ge hge hm, measureReal_empty]
    have hscaled := hstd_clt.continuous_comp_prodMk_of_tendsto_measure_dist_ge
      (W := fun m (_ : Ω) ↦ c m) (c := c_lim) (g := fun p : ℝ × ℝ ↦ p.2 * p.1)
      (continuous_snd.mul continuous_fst) (fun _ ↦ aemeasurable_const) hc_prob
    have hlaw_c : HasLaw (fun x : ℝ ↦ c_lim * x)
        (gaussianReal 0 ⟨lam u_lam * σ_sq / μ_u ^ 3,
          div_nonneg (mul_nonneg (hlam.pos u_lam).le (variance_nonneg _ _))
            (pow_nonneg (hpos u_lam).le 3)⟩)
        (gaussianReal 0 1) := by
      have hg := gaussianReal_const_mul (HasLaw.id (μ := gaussianReal 0 1)) c_lim
      have hv_eq : NNReal.mk (c_lim ^ 2) (sq_nonneg _) * 1 =
          ⟨lam u_lam * σ_sq / μ_u ^ 3,
            div_nonneg (mul_nonneg (hlam.pos u_lam).le (variance_nonneg _ _))
              (pow_nonneg (hpos u_lam).le 3)⟩ := by
        apply NNReal.coe_injective
        have hsq_σ : √σ_sq ^ 2 = σ_sq := Real.sq_sqrt (variance_nonneg _ _)
        simp only [c_lim, NNReal.coe_mul, NNReal.coe_one, NNReal.coe_mk, mul_pow, div_pow, hsq_σ]
        rw [Real.sq_sqrt (pow_nonneg hμ_pos.le 3), Real.sq_sqrt (hlam.pos u_lam).le]
        dsimp only [σ_sq, μ_u]; ring_nf; rfl
      simpa only [mul_zero, hv_eq, id_eq] using hg
    have hscaled_Z := tendstoInDistribution_congr_target_law hscaled hZ.aemeasurable
      (hlaw_c.map_eq.trans hZ.map_eq.symm)
    have hm_marg : ∀ m, AEMeasurable
        (fun ω ↦ ((marginalCount X u_lam (k m u_lam) ω : ℝ) - (k m u_lam : ℝ) / μ_u) /
          √(l1Norm (k m) : ℝ)) P := fun m ↦ by
      have hN := TauCeti.Probability.aemeasurable_renewalCountNat
        (fun n ↦ (identDistrib_coordArr hid u_lam n).aemeasurable_fst) (k m u_lam : ℝ≥0)
      simp only [marginalCount_apply]
      fun_prop
    refine hscaled_Z.congr' hm_marg ?_ EventuallyEq.rfl
    filter_upwards [(hk.tendsto_coord_atTop hlam u_lam).eventually_gt_atTop 0,
      hk.tendsto_l1Norm_real_atTop.eventually_gt_atTop 0] with m hku_pos hl1_pos
    refine Eventually.of_forall fun ω ↦ ?_
    have hmean_c : P[fun ω' ↦ (coordArr X u_lam 0 ω' : ℝ)] = μ_u := by simp [μ_u]
    have hvar_eq : Var[fun ω' ↦ (coordArr X u_lam 0 ω' : ℝ); P] = σ_sq := by simp [σ_sq]
    have hsqrt_ku : √(k m u_lam : ℝ) ≠ 0 :=
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hku_pos)).ne'
    have hsqrt_l1 : √(l1Norm (k m) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hl1_pos).ne'
    dsimp only [c]
    rw [hmean_c, hvar_eq, NNReal.coe_natCast, ← marginalCount_apply,
      Real.sqrt_div (Nat.cast_nonneg _), Real.sqrt_div (Nat.cast_nonneg _)]
    field_simp [hσ_pos.ne', hμ3_pos.ne', hsqrt_ku, hsqrt_l1]

/-- Equivalence between `\eqref{eq:clt-N-unique-centered-ku}` and `\eqref{eq:clt-N-unique}` under
the deterministic centering condition $k_{u_\lambda} = \lambda^{u_\lambda} |k|_1 +
o(\sqrt{|k|_1})$ (L1606--1614). -/
theorem tendstoInDistribution_multiCount_div_sub_dirRenewalRate_iff
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {d : ℕ} [NeZero d] {X : ℕ → Ω → Fin d → ℕ}
    (hX : ∀ n, AEMeasurable (X n) P)
    {u_lam : Fin d} (hpos : coordMean P (X 0) u_lam ≠ 0)
    {lam : Fin d → ℝ} {k : ℕ → Fin d → ℕ} (hk : TendstoAlongDir k lam)
    (huniq : ∀ v ≠ u_lam,
      lam u_lam / coordMean P (X 0) u_lam < lam v / coordMean P (X 0) v)
    (ho : Tendsto
      (fun m ↦ ((k m u_lam : ℝ) - lam u_lam * (l1Norm (k m) : ℝ)) / √(l1Norm (k m) : ℝ))
      atTop (𝓝 0))
    {Z : Ω' → ℝ} :
    TendstoInDistribution
        (fun m ω ↦ ((multiCount X (k m) ω : ℝ) - (k m u_lam : ℝ) / coordMean P (X 0) u_lam) /
          √(l1Norm (k m) : ℝ))
        atTop Z (fun _ ↦ P) P' ↔
      TendstoInDistribution
        (fun m ω ↦ √(l1Norm (k m) : ℝ) *
          ((multiCount X (k m) ω : ℝ) / (l1Norm (k m) : ℝ) -
            dirRenewalRate lam (coordMean P (X 0))))
        atTop Z (fun _ ↦ P) P' := by
  let μ_u : ℝ := coordMean P (X 0) u_lam
  have hμ_ne : μ_u ≠ 0 := hpos
  let δ : ℕ → ℝ := fun m ↦
    (((k m u_lam : ℝ) - lam u_lam * (l1Norm (k m) : ℝ)) / √(l1Norm (k m) : ℝ)) / μ_u
  have hrate : dirRenewalRate lam (coordMean P (X 0)) = lam u_lam / μ_u :=
    dirRenewalRate_eq_of_unique_min huniq
  have hδ : Tendsto δ atTop (𝓝 0) := by simpa [δ] using ho.div_const μ_u
  have hδ_inm : TendstoInMeasure P (fun m (_ : Ω) ↦ δ m) atTop (fun _ ↦ (0 : ℝ)) :=
    MeasureTheory.tendstoInMeasure_of_tendsto_ae (fun _ ↦ aestronglyMeasurable_const)
      (Eventually.of_forall fun _ ↦ hδ)
  have hδ_neg_inm : TendstoInMeasure P (fun m (_ : Ω) ↦ -δ m) atTop (fun _ ↦ (0 : ℝ)) :=
    MeasureTheory.tendstoInMeasure_of_tendsto_ae (fun _ ↦ aestronglyMeasurable_const)
      (Eventually.of_forall fun _ ↦ by simpa using hδ.neg)
  have hA_meas : ∀ m, AEMeasurable
      (fun ω ↦ ((multiCount X (k m) ω : ℝ) - (k m u_lam : ℝ) / μ_u) / √(l1Norm (k m) : ℝ)) P :=
    fun m ↦ ((((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp_aemeasurable
      (aemeasurable_multiCount hX (k m))).sub_const _).div_const _)
  have hB_meas : ∀ m, AEMeasurable
      (fun ω ↦ √(l1Norm (k m) : ℝ) *
        ((multiCount X (k m) ω : ℝ) / (l1Norm (k m) : ℝ) -
          dirRenewalRate lam (coordMean P (X 0)))) P :=
    fun m ↦ (((((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp_aemeasurable
      (aemeasurable_multiCount hX (k m))).div_const _).sub_const _).const_mul _)
  have halg : ∀ᶠ m : ℕ in atTop, ∀ ω : Ω,
      ((multiCount X (k m) ω : ℝ) - (k m u_lam : ℝ) / μ_u) / √(l1Norm (k m) : ℝ) + δ m =
        √(l1Norm (k m) : ℝ) *
          ((multiCount X (k m) ω : ℝ) / (l1Norm (k m) : ℝ) -
            dirRenewalRate lam (coordMean P (X 0))) := by
    filter_upwards [hk.tendsto_l1Norm_real_atTop.eventually_gt_atTop 0] with m hl1 ω
    have hsqrt_ne : √(l1Norm (k m) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hl1).ne'
    have hsq : √(l1Norm (k m) : ℝ) * √(l1Norm (k m) : ℝ) = (l1Norm (k m) : ℝ) :=
      Real.mul_self_sqrt hl1.le
    rw [hrate]
    dsimp only [δ]
    apply mul_right_cancel₀ hsqrt_ne
    calc
      (((multiCount X (k m) ω : ℝ) - (k m u_lam : ℝ) / μ_u) / √(l1Norm (k m) : ℝ) +
          ((k m u_lam : ℝ) - lam u_lam * (l1Norm (k m) : ℝ)) / √(l1Norm (k m) : ℝ) / μ_u) *
          √(l1Norm (k m) : ℝ)
          = ((multiCount X (k m) ω : ℝ) - (k m u_lam : ℝ) / μ_u) +
              ((k m u_lam : ℝ) - lam u_lam * (l1Norm (k m) : ℝ)) / μ_u := by
            field_simp [hsqrt_ne, hμ_ne]
      _ = (multiCount X (k m) ω : ℝ) - lam u_lam * (l1Norm (k m) : ℝ) / μ_u := by
            field_simp [hμ_ne]; ring
      _ = (l1Norm (k m) : ℝ) *
            ((multiCount X (k m) ω : ℝ) / (l1Norm (k m) : ℝ) - lam u_lam / μ_u) := by
            field_simp [hl1.ne', hμ_ne]
      _ = √(l1Norm (k m) : ℝ) *
            ((multiCount X (k m) ω : ℝ) / (l1Norm (k m) : ℝ) - lam u_lam / μ_u) *
            √(l1Norm (k m) : ℝ) := by
            rw [mul_right_comm, hsq]
  refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
  · have hadd := h1.add_of_tendstoInMeasure_const hδ_inm (fun _ ↦ aemeasurable_const)
    simp only [add_zero] at hadd
    exact hadd.congr' hB_meas (halg.mono fun m hm ↦ .of_forall hm) EventuallyEq.rfl
  · have hadd := h2.add_of_tendstoInMeasure_const hδ_neg_inm (fun _ ↦ aemeasurable_const)
    simp only [add_zero] at hadd
    refine hadd.congr' hA_meas ?_ EventuallyEq.rfl
    filter_upwards [halg] with m hm
    exact .of_forall fun ω ↦ by dsimp only [Pi.add_apply]; linarith [hm ω]

/-- Corollary `\label{cor:clt-N-unique}` (part 2, `\eqref{eq:clt-N-unique}`): when in addition
$k_{u_\lambda} = \lambda^{u_\lambda} |k|_1 + o(\sqrt{|k|_1})$,
$\sqrt{|k|_1} \left(\frac{N(k)}{|k|_1} - \mu_\lambda\right) \xrightarrow{d}
\mathcal{N}(0, \lambda^{u_\lambda} \sigma_{u_\lambda}^2 / \mu_{u_\lambda}^3)$,
valid for both $\sigma_{u_\lambda}^2 > 0$ and $\sigma_{u_\lambda}^2 = 0$. -/
theorem tendstoInDistribution_multiCount_div_sub_dirRenewalRate
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {d : ℕ} [NeZero d] {X : ℕ → Ω → Fin d → ℕ}
    (hindep : iIndepFun X P) (hid : ∀ n, IdentDistrib (X n) (X 0) P P)
    (hLp : ∀ u, MemLp (fun ω ↦ (X 0 ω u : ℝ)) 2 P)
    (hpos : ∀ u, 0 < coordMean P (X 0) u)
    {lam : Fin d → ℝ} (hlam : IsDirection lam) {k : ℕ → Fin d → ℕ} (hk : TendstoAlongDir k lam)
    {u_lam : Fin d}
    (huniq : ∀ v ≠ u_lam,
      lam u_lam / coordMean P (X 0) u_lam < lam v / coordMean P (X 0) v)
    (ho : Tendsto
      (fun m ↦ ((k m u_lam : ℝ) - lam u_lam * (l1Norm (k m) : ℝ)) / √(l1Norm (k m) : ℝ))
      atTop (𝓝 0))
    {Z : Ω' → ℝ}
    (hZ : HasLaw Z
      (gaussianReal 0
        ⟨lam u_lam * Var[fun ω ↦ (X 0 ω u_lam : ℝ); P] / (coordMean P (X 0) u_lam) ^ 3,
          div_nonneg (mul_nonneg (hlam.pos u_lam).le (variance_nonneg _ _))
            (pow_nonneg (hpos u_lam).le 3)⟩) P') :
    TendstoInDistribution
      (fun m ω ↦ √(l1Norm (k m) : ℝ) *
        ((multiCount X (k m) ω : ℝ) / (l1Norm (k m) : ℝ) -
          dirRenewalRate lam (coordMean P (X 0))))
      atTop Z (fun _ ↦ P) P' :=
  (tendstoInDistribution_multiCount_div_sub_dirRenewalRate_iff
    (fun n ↦ (hid n).aemeasurable_fst) (hpos u_lam).ne' hk huniq ho).mp
    (tendstoInDistribution_multiCount_sub_div_sqrt hindep hid hLp hpos hlam hk huniq hZ)

end CentralLimitTheorems

section BalancedDirectionAndRealizability

/-- Remark `\label{rem:nonunique}`: balanced growth direction
$\lambda^u = \mu_u / \sum_{v=1}^d \mu_v$ equalizing all marginal linear trends. -/
noncomputable def balancedDir {d : ℕ} (μ : Fin d → ℝ) (u : Fin d) : ℝ :=
  μ u / ∑ v, μ v

/-- Definitional formula for `balancedDir`. -/
theorem balancedDir_def {d : ℕ} (μ : Fin d → ℝ) :
    balancedDir μ = fun u ↦ μ u / ∑ v, μ v := (rfl)

@[simp] theorem balancedDir_apply {d : ℕ} (μ : Fin d → ℝ) (u : Fin d) :
    balancedDir μ u = μ u / ∑ v, μ v := (rfl)

/-- When $d \ge 1$ and $\mu_u > 0$ for all $u$, `balancedDir μ` is a valid growth direction
(`\label{rem:nonunique}`). -/
theorem isDirection_balancedDir {d : ℕ} [NeZero d] {μ : Fin d → ℝ} (hμ : ∀ u, 0 < μ u) :
    IsDirection (balancedDir μ) := by
  have hsum_pos : 0 < ∑ v, μ v := Finset.sum_pos (fun v _ ↦ hμ v) Finset.univ_nonempty
  rw [isDirection_iff]
  refine ⟨fun u ↦ div_pos (hμ u) hsum_pos, ?_⟩
  simp_rw [balancedDir_apply, ← Finset.sum_div]
  exact div_self hsum_pos.ne'

/-- In the balanced direction (`\label{rem:nonunique}`), every coordinate attains the same ratio
$\lambda^u / \mu_u = (\sum_{v=1}^d \mu_v)^{-1}$, so the minimum in `\eqref{eq:mu-lambda}` is
simultaneously attained at all $d$ coordinates. -/
theorem balancedDir_div_eq {d : ℕ} {μ : Fin d → ℝ} {u : Fin d} (hμ : μ u ≠ 0) :
    balancedDir μ u / μ u = (∑ v, μ v)⁻¹ := by
  rw [balancedDir_apply, div_right_comm, div_self hμ, one_div]

/-- Directional renewal rate along the balanced direction (`\label{rem:nonunique}`):
$\mu_{\lambda_{\mathrm{bal}}} = (\sum_{v=1}^d \mu_v)^{-1}$. -/
theorem dirRenewalRate_balancedDir {d : ℕ} [NeZero d] {μ : Fin d → ℝ} (hμ : ∀ u, 0 < μ u) :
    dirRenewalRate (balancedDir μ) μ = (∑ v, μ v)⁻¹ := by
  rw [dirRenewalRate_def]
  have hconst : (fun u ↦ balancedDir μ u / μ u) = fun _ ↦ (∑ v, μ v)⁻¹ :=
    funext fun u ↦ balancedDir_div_eq (hμ u).ne'
  rw [hconst]
  exact Finset.inf'_const Finset.univ_nonempty _

/-- Domain realizability of `\eqref{eq:lambda-scaling}` and the $o(\sqrt{|k|_1})$ centering
hypothesis of `\label{cor:clt-N-unique}`: for *every* direction $\lambda$ (`IsDirection lam`), the
canonical integer trajectory $k^{(m)}_u = \lfloor m \lambda^u \rfloor$ satisfies both
`TendstoAlongDir` and $(k^{(m)}_u - \lambda^u |k^{(m)}|_1) / \sqrt{|k^{(m)}|_1} \to 0$ for all
$u$. -/
theorem tendstoAlongDir_natFloor {d : ℕ} {lam : Fin d → ℝ} (hlam : IsDirection lam) :
    TendstoAlongDir (fun m u ↦ ⌊(m : ℝ) * lam u⌋₊) lam ∧
      ∀ u : Fin d, Tendsto
        (fun m : ℕ ↦
          ((⌊(m : ℝ) * lam u⌋₊ : ℝ) - lam u * (l1Norm (fun v ↦ ⌊(m : ℝ) * lam v⌋₊) : ℝ)) /
            √(l1Norm (fun v ↦ ⌊(m : ℝ) * lam v⌋₊) : ℝ))
        atTop (𝓝 0) := by
  let k : ℕ → Fin d → ℕ := fun m u ↦ ⌊(m : ℝ) * lam u⌋₊
  have hle_m : ∀ m : ℕ, (l1Norm (k m) : ℝ) ≤ (m : ℝ) := fun m ↦ by
    calc (l1Norm (k m) : ℝ) = ∑ u : Fin d, (⌊(m : ℝ) * lam u⌋₊ : ℝ) := by simp [l1Norm_def, k]
      _ ≤ ∑ u : Fin d, (m : ℝ) * lam u :=
          Finset.sum_le_sum fun u _ ↦ Nat.floor_le (mul_nonneg (Nat.cast_nonneg m) (hlam.pos u).le)
      _ = (m : ℝ) * ∑ u : Fin d, lam u := (Finset.mul_sum _ _ _).symm
      _ = (m : ℝ) := by rw [hlam.sum_eq_one, mul_one]
  have hgt_m : ∀ m : ℕ, (m : ℝ) - (d : ℝ) ≤ (l1Norm (k m) : ℝ) := fun m ↦ by
    have hsum_gt : ∑ u : Fin d, ((m : ℝ) * lam u - 1) ≤ ∑ u : Fin d, (⌊(m : ℝ) * lam u⌋₊ : ℝ) :=
      Finset.sum_le_sum fun u _ ↦ (Nat.sub_one_lt_floor ((m : ℝ) * lam u)).le
    have hlhs : ∑ u : Fin d, ((m : ℝ) * lam u - 1) = (m : ℝ) - (d : ℝ) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hlam.sum_eq_one, mul_one]
      simp
    simpa [l1Norm_def, k, hlhs] using hsum_gt
  have hl1_top : Tendsto (fun m ↦ l1Norm (k m)) atTop atTop := by
    rw [← tendsto_natCast_atTop_iff (R := ℝ)]
    exact tendsto_atTop_mono hgt_m
      (tendsto_atTop_add_const_right atTop (-(d : ℝ)) tendsto_natCast_atTop_atTop)
  have hl1_div_m : Tendsto (fun m : ℕ ↦ (l1Norm (k m) : ℝ) / (m : ℝ)) atTop (𝓝 1) := by
    have hlo : Tendsto (fun m : ℕ ↦ (1 : ℝ) - (d : ℝ) / (m : ℝ)) atTop (𝓝 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (d : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      rw [show (1 : ℝ) - (d : ℝ) / (m : ℝ) = ((m : ℝ) - (d : ℝ)) / (m : ℝ) by
        rw [sub_div, div_self hm_pos.ne']]
      exact div_le_div_of_nonneg_right (hgt_m m) hm_pos.le
    · filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
      exact (div_le_one (Nat.cast_pos.mpr hm)).mpr (hle_m m)
  have hku_div_m : ∀ u : Fin d, Tendsto (fun m : ℕ ↦ (k m u : ℝ) / (m : ℝ)) atTop (𝓝 (lam u)) :=
    fun u ↦ by
      have hlo : Tendsto (fun m : ℕ ↦ lam u - 1 / (m : ℝ)) atTop (𝓝 (lam u)) := by
        simpa only [sub_zero, one_div] using
          (tendsto_const_nhds (x := lam u)).sub tendsto_one_div_atTop_nhds_zero_nat
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
      · filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
        have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
        rw [show lam u - 1 / (m : ℝ) = ((m : ℝ) * lam u - 1) / (m : ℝ) by
          field_simp [hm_pos.ne']]
        exact div_le_div_of_nonneg_right (Nat.sub_one_lt_floor _).le hm_pos.le
      · filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
        have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
        exact (div_le_iff₀ hm_pos).mpr
          ((Nat.floor_le (mul_nonneg hm_pos.le (hlam.pos u).le)).trans_eq (mul_comm _ _))
  have hdir : TendstoAlongDir k lam := by
    refine ⟨hl1_top, fun u ↦ ?_⟩
    have hquot : Tendsto (fun m : ℕ ↦ ((k m u : ℝ) / (m : ℝ)) / ((l1Norm (k m) : ℝ) / (m : ℝ)))
        atTop (𝓝 (lam u / 1)) := (hku_div_m u).div hl1_div_m one_ne_zero
    rw [div_one] at hquot
    refine hquot.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
    exact div_div_div_cancel_right₀ (Nat.cast_ne_zero.mpr hm.ne' : (m : ℝ) ≠ 0) _ _
  refine ⟨hdir, fun u ↦ ?_⟩
  have hupper : Tendsto (fun m : ℕ ↦ ((d : ℝ) + 1) / √(l1Norm (k m) : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv, Function.comp_apply] using (tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp hdir.tendsto_l1Norm_real_atTop)).const_mul ((d : ℝ) + 1)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hupper
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  have hfl_le : (k m u : ℝ) ≤ (m : ℝ) * lam u :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg m) (hlam.pos u).le)
  have hfl_gt : (m : ℝ) * lam u - 1 ≤ (k m u : ℝ) := (Nat.sub_one_lt_floor _).le
  have hlam_le1 : lam u ≤ 1 := hlam.le_one u
  have hlam_pos : 0 ≤ lam u := (hlam.pos u).le
  have hm_l1_nonneg : 0 ≤ (m : ℝ) - (l1Norm (k m) : ℝ) := sub_nonneg.mpr (hle_m m)
  have hm_l1_le : (m : ℝ) - (l1Norm (k m) : ℝ) ≤ (d : ℝ) := by linarith [hgt_m m]
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have h1 : lam u * (l1Norm (k m) : ℝ) ≤ lam u * (m : ℝ) :=
      mul_le_mul_of_nonneg_left (hle_m m) hlam_pos
    linarith
  · have h2 : lam u * ((m : ℝ) - (l1Norm (k m) : ℝ)) ≤ 1 * (d : ℝ) :=
      mul_le_mul hlam_le1 hm_l1_le hm_l1_nonneg zero_le_one
    linarith

end BalancedDirectionAndRealizability

end Papers.arxiv_2606_31455
