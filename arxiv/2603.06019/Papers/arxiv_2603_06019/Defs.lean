module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gang Meng, Yuzhou Tian, Bing Xie, Meirong
   Zhang, "Characterization of Maximizers for Sums of the First Two Eigenvalues of
   Sturm-Liouville Operators", arXiv:2603.06019, https://arxiv.org/abs/2603.06019v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2603_06019/README.md.
-/

public import PaperLib.Analysis.ODE.MeasureDifferential.NodalStructure
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2603_06019.BallVariational

import Mathlib.Topology.Algebra.Order.Field

/-!
# Core Definitions for `L^p` Critical Systems and `p → 1+` Limiting Maximizers

Defines the conjugate exponent `conjExp p = p / (p - 1)`, the canonical exponent sequence
`seqExp k = 1 + 1 / (k + 1) → 1+`, the `L^1` infimum `minEigSumL1 r`, the critical system carrier
`LpCriticalMaximizer p r` (`1 < p < ∞`), the `p → 1+` limiting eigenpair carrier
`LimitingEigenpair r`, and the limiting piecewise-smooth `L^1` maximizer carrier
`LimitingMaximizer r` from `arXiv:2603.06019`.

## Main declarations

* `Papers.arxiv_2603_06019.conjExp`
* `Papers.arxiv_2603_06019.seqExp`
* `Papers.arxiv_2603_06019.minEigSumL1`
* `Papers.arxiv_2603_06019.LpCriticalMaximizer`
* `Papers.arxiv_2603_06019.LpCriticalMaximizer.uFun`
* `Papers.arxiv_2603_06019.LpCriticalMaximizer.hFun`
* `Papers.arxiv_2603_06019.LimitingEigenpair`
* `Papers.arxiv_2603_06019.LimitingMaximizer`

## Source correspondence

* `sum-max-v1.tex`: `\label{Mr1}` and line 353 (`minEigSumL1`),
  Section 2.2 (`\label{Mrp}`, `(E)`, `\label{se3p}`–`\label{H}`, lines 470–542), and Section 3
  (`\label{cons}`, lines 602–950).

## Formalization Notes

None.
-/

open Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal

namespace Papers.arxiv_2603_06019

public section

noncomputable section

/-- Conjugate exponent `p^* = p / (p - 1)` for `p > 1` (`sum-max-v1.tex`, line 482). -/
def conjExp (p : ℝ) : ℝ := p / (p - 1)

theorem conjExp_def (p : ℝ) : conjExp p = p / (p - 1) := by
  unfold conjExp; rfl

theorem one_lt_conjExp {p : ℝ} (hp : 1 < p) : 1 < conjExp p := by
  rw [conjExp_def, one_lt_div (sub_pos.mpr hp)]
  linarith

theorem conjExp_pos {p : ℝ} (hp : 1 < p) : 0 < conjExp p :=
  zero_lt_one.trans (one_lt_conjExp hp)

/-- Canonical sequence `p_k = 1 + 1 / (k + 1) → 1+` used to extract the `p → 1+` limit. -/
def seqExp (k : ℕ) : ℝ := 1 + 1 / ((k : ℝ) + 1)

theorem seqExp_def (k : ℕ) : seqExp k = 1 + 1 / ((k : ℝ) + 1) := by
  unfold seqExp; rfl

theorem one_lt_seqExp (k : ℕ) : 1 < seqExp k := by
  rw [seqExp_def]
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  linarith [one_div_pos.mpr hk]

theorem tendsto_seqExp_nhdsGT_one : Tendsto seqExp atTop (𝓝[>] 1) := by
  have hlim : Tendsto (fun k : ℕ ↦ 1 + 1 / ((k : ℝ) + 1)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (hlim.congr fun k ↦ (seqExp_def k).symm) (Eventually.of_forall one_lt_seqExp)

theorem conjExp_seqExp (k : ℕ) : conjExp (seqExp k) = (k : ℝ) + 2 := by
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  rw [conjExp_def, seqExp_def]
  field_simp [hk.ne']
  ring

theorem tendsto_conjExp_seqExp : Tendsto (fun k ↦ conjExp (seqExp k)) atTop atTop := by
  simp_rw [conjExp_seqExp]
  exact (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds

/-- Infimum `\inf\{\lambda_1(q) + \lambda_2(q) : q \in S_1[r]\}` on the `L^1([0, 1])` sphere
(`sum-max-v1.tex`, Section 1, line 353). -/
def minEigSumL1 (r : ℝ) : ℝ :=
  sInf (potEigSum '' lpSphere 1 r)

theorem minEigSumL1_def (r : ℝ) :
    minEigSumL1 r = sInf (potEigSum '' lpSphere 1 r) := by
  unfold minEigSumL1; rfl

/-- Complete Euler–Lagrange critical system (`(E)`, `\label{se3p}`–`\label{H}`, lines 470–517)
associated to a maximizing potential `q_p ∈ S_p[r]` (`1 < p < ∞`, `r > 0`) for
`\check{\mathbf{M}}_p(r)`. -/
structure LpCriticalMaximizer (p r : ℝ) where
  /-- Exponent bound `1 < p`. -/
  hp : 1 < p
  /-- Radius positivity `0 < r`. -/
  hr : 0 < r
  /-- Maximizing `L^p([0, 1])` potential `q_p ∈ S_p[r]`. -/
  q : Lp ℝ (ENNReal.ofReal p) (volume.restrict (Icc (0 : ℝ) 1))
  /-- Continuous representative `q_p(t)` on `ℝ`. -/
  qCont : ℝ → ℝ
  /-- Ground-state eigenfunction `y_p(t)`. -/
  y : ℝ → ℝ
  /-- Second eigenfunction `z_p(t)`. -/
  z : ℝ → ℝ
  /-- First Dirichlet eigenvalue `\xi_p = \lambda_1(q_p)`. -/
  ξ : ℝ
  /-- Second Dirichlet eigenvalue `\eta_p = \lambda_2(q_p)`. -/
  η : ℝ
  /-- Initial velocity `a_p = y_p'(0) > 0`. -/
  a : ℝ
  /-- Initial velocity `b_p = z_p'(0) > 0`. -/
  b : ℝ
  /-- Unique interior node `\tau_p ∈ (0, 1)` of `z_p`. -/
  τ : ℝ
  /-- `q_p` lies on the `L^p` sphere `S_p[r]`. -/
  hq_sph : q ∈ lpSphere (ENNReal.ofReal p) r
  /-- `q_p` attains `\check{\mathbf{M}}_p(r)`. -/
  hq_max : potEigSum q = maxEigSumLp (ENNReal.ofReal p) r
  /-- `q = qCont` almost everywhere on `[0, 1]`. -/
  hq_ae : (q : ℝ → ℝ) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] qCont
  /-- `\xi_p = \lambda_1(q_p)`. -/
  hξ_eq : ξ = ODE.mdeEigenvalue zero_lt_one
    (have _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
     radonMeasureOfLp q) 0
  /-- `\eta_p = \lambda_2(q_p)`. -/
  hη_eq : η = ODE.mdeEigenvalue zero_lt_one
    (have _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
     radonMeasureOfLp q) 1
  /-- `C^2` regularity of `y_p`. -/
  hy_contDiff : ContDiff ℝ 2 y
  /-- `C^2` regularity of `z_p`. -/
  hz_contDiff : ContDiff ℝ 2 z
  /-- Left Dirichlet boundary condition `y_p(0) = 0`. -/
  hy_bc0 : y 0 = 0
  /-- Right Dirichlet boundary condition `y_p(1) = 0`. -/
  hy_bc1 : y 1 = 0
  /-- Left Dirichlet boundary condition `z_p(0) = 0`. -/
  hz_bc0 : z 0 = 0
  /-- Right Dirichlet boundary condition `z_p(1) = 0`. -/
  hz_bc1 : z 1 = 0
  /-- Linear Sturm–Liouville ODE `y_p'' + \xi_p y_p + q_p y_p = 0`. -/
  hy_ode : ∀ t ∈ Icc (0 : ℝ) 1, deriv (deriv y) t + ξ * y t + qCont t * y t = 0
  /-- Linear Sturm–Liouville ODE `z_p'' + \eta_p z_p + q_p z_p = 0`. -/
  hz_ode : ∀ t ∈ Icc (0 : ℝ) 1, deriv (deriv z) t + η * z t + qCont t * z t = 0
  /-- Potential formula `q_p(t) = -(y_p(t)^2 + z_p(t)^2)^{p^* - 1}`. -/
  hq_formula : ∀ t ∈ Icc (0 : ℝ) 1, qCont t = -((y t ^ 2 + z t ^ 2) ^ (conjExp p - 1))
  /-- Equal `L^2([0, 1])` norms `∫_0^1 y_p^2 = ∫_0^1 z_p^2`. -/
  hl2_eq : ∫ t in Icc (0 : ℝ) 1, y t ^ 2 = ∫ t in Icc (0 : ℝ) 1, z t ^ 2
  /-- `L^{p^*}` normalization `‖y_p^2 + z_p^2‖_{p^*} = r^{p - 1}`. -/
  hlpstar_norm :
    (∫ t in Icc (0 : ℝ) 1, (y t ^ 2 + z t ^ 2) ^ conjExp p) ^ (1 / conjExp p) = r ^ (p - 1)
  /-- Ground-state positivity `y_p(t) > 0` on `(0, 1)`. -/
  hy_pos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < y t
  /-- Unique interior node `\tau_p ∈ (0, 1)`. -/
  hτ_mem : τ ∈ Ioo (0 : ℝ) 1
  /-- `z_p(t) > 0` on `(0, \tau_p)`. -/
  hz_pos : ∀ t ∈ Ioo (0 : ℝ) τ, 0 < z t
  /-- `z_p(t) < 0` on `(\tau_p, 1)`. -/
  hz_neg : ∀ t ∈ Ioo τ (1 : ℝ), z t < 0
  /-- Initial velocity `a_p = y_p'(0)`. -/
  ha_eq : a = deriv y 0
  /-- Positivity `a_p > 0`. -/
  ha_pos : 0 < a
  /-- Initial velocity `b_p = z_p'(0)`. -/
  hb_eq : b = deriv z 0
  /-- Positivity `b_p > 0`. -/
  hb_pos : 0 < b
  /-- Optimal value `\check{\mathbf{M}}_p(r) = \xi_p + \eta_p`. -/
  hsum_eq : maxEigSumLp (ENNReal.ofReal p) r = ξ + η
  /-- Hamiltonian identity `\label{H}` (line 516). -/
  hham : ∀ t ∈ Icc (0 : ℝ) 1,
    (deriv y t) ^ 2 + (deriv z t) ^ 2 + ξ * y t ^ 2 + η * z t ^ 2 -
      (1 / conjExp p) * (y t ^ 2 + z t ^ 2) ^ conjExp p = a ^ 2 + b ^ 2

/-- Sum of squares `u_p(t) := y_p(t)^2 + z_p(t)^2` (`\label{ux}`, line 534). -/
def LpCriticalMaximizer.uFun {p r : ℝ} (c : LpCriticalMaximizer p r) (t : ℝ) : ℝ :=
  c.y t ^ 2 + c.z t ^ 2

theorem LpCriticalMaximizer.uFun_def {p r : ℝ} (c : LpCriticalMaximizer p r) (t : ℝ) :
    c.uFun t = c.y t ^ 2 + c.z t ^ 2 := by
  unfold LpCriticalMaximizer.uFun; rfl

/-- Forcing term `h_p(t) := 2 a_p^2 + 2 b_p^2 - 4 \xi_p y_p(t)^2 - 4 \eta_p z_p(t)^2`
(`\label{kh}`, line 536). -/
def LpCriticalMaximizer.hFun {p r : ℝ} (c : LpCriticalMaximizer p r) (t : ℝ) : ℝ :=
  2 * c.a ^ 2 + 2 * c.b ^ 2 - 4 * c.ξ * c.y t ^ 2 - 4 * c.η * c.z t ^ 2

theorem LpCriticalMaximizer.hFun_def {p r : ℝ} (c : LpCriticalMaximizer p r) (t : ℝ) :
    c.hFun t = 2 * c.a ^ 2 + 2 * c.b ^ 2 - 4 * c.ξ * c.y t ^ 2 - 4 * c.η * c.z t ^ 2 := by
  unfold LpCriticalMaximizer.hFun; rfl

/-- Weak* limiting measure, eigenpair, normalizations, and inhomogeneous MDE extracted along a
subsequence `p_k = seqExp (φ k) → 1+` (`\label{qpw}`–`\label{umu}`, lines 602–800). -/
structure LimitingEigenpair (r : ℝ) where
  /-- Radius positivity `0 < r`. -/
  hr : 0 < r
  /-- Strictly increasing index subsequence `φ : ℕ → ℕ`. -/
  φ : ℕ → ℕ
  /-- Strict monotonicity of `φ`. -/
  hφ : StrictMono φ
  /-- Approximating `L^{p_k}` critical maximizers along `p_k = seqExp (φ k)`. -/
  cSeq : ∀ k : ℕ, LpCriticalMaximizer (seqExp (φ k)) r
  /-- Weak* limiting Radon signed measure `\mu`. -/
  μ : RadonSignedMeasure (Icc (0 : ℝ) 1)
  /-- Nonpositivity `\mu \le 0`. -/
  hμ_nonpos : μ ≤ 0
  /-- Limiting first eigenvalue `\xi = \lambda_1(\mu)`. -/
  ξ : ℝ
  /-- Limiting second eigenvalue `\eta = \lambda_2(\mu)`. -/
  η : ℝ
  /-- Limiting initial velocity `a = y'_+(0) > 0` (`Lemma ucs`, `Remark la9`). -/
  a : ℝ
  /-- Limiting initial velocity `b = z'_+(0) > 0` (`Lemma ucs`, `Remark la9`). -/
  b : ℝ
  /-- Unique interior zero `\tau \in (0, 1)` of `z` (`Remark la9`). -/
  τ : ℝ
  /-- Limiting ground-state eigenfunction `y(t)`. -/
  y : ℝ → ℝ
  /-- Limiting second eigenfunction `z(t)`. -/
  z : ℝ → ℝ
  /-- Right-continuous MDE derivative `y'_+(t)`. -/
  dy : ℝ → ℝ
  /-- Right-continuous MDE derivative `z'_+(t)`. -/
  dz : ℝ → ℝ
  /-- Right-continuous MDE derivative `u'_+(t)` of `u = y^2 + z^2` (`Lemma umu`). -/
  du : ℝ → ℝ
  /-- `\xi = \lambda_1(\mu)`. -/
  hξ_eq : ξ = ODE.mdeEigenvalue zero_lt_one μ 0
  /-- `\eta = \lambda_2(\mu)`. -/
  hη_eq : η = ODE.mdeEigenvalue zero_lt_one μ 1
  /-- Positivity `0 < \xi` (`Remark la9`). -/
  hξ_pos : 0 < ξ
  /-- Strict gap `\xi < \eta` (`Remark la9`). -/
  hξη : ξ < η
  /-- Positivity `0 < a` (`Remark la9`). -/
  ha_pos : 0 < a
  /-- Positivity `0 < b` (`Remark la9`). -/
  hb_pos : 0 < b
  /-- Left Dirichlet condition `y(0) = 0`. -/
  hy_bc0 : y 0 = 0
  /-- Right Dirichlet condition `y(1) = 0`. -/
  hy_bc1 : y 1 = 0
  /-- Initial velocity `dy(0) = a`. -/
  hdy0 : dy 0 = a
  /-- Left Dirichlet condition `z(0) = 0`. -/
  hz_bc0 : z 0 = 0
  /-- Right Dirichlet condition `z(1) = 0`. -/
  hz_bc1 : z 1 = 0
  /-- Initial velocity `dz(0) = b`. -/
  hdz0 : dz 0 = b
  /-- Limiting MDE for `y` (`Lemma ucs`). -/
  hy_mde : ODE.IsMeasureDiffEqSol 0 1 (μ + ξ • ODE.lebesgueIcc 0 1) 0 y dy 0 a
  /-- Limiting MDE for `z` (`Lemma ucs`). -/
  hz_mde : ODE.IsMeasureDiffEqSol 0 1 (μ + η • ODE.lebesgueIcc 0 1) 0 z dz 0 b
  /-- Ground-state positivity `y(t) > 0` on `(0, 1)` (`Remark la9`). -/
  hy_pos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < y t
  /-- Interior node membership `\tau \in (0, 1)` (`Remark la9`). -/
  hτ_mem : τ ∈ Ioo (0 : ℝ) 1
  /-- Zero `z(\tau) = 0` (`Remark la9`). -/
  hz_τ : z τ = 0
  /-- Positivity `z(t) > 0` on `(0, \tau)` (`Remark la9`). -/
  hz_pos : ∀ t ∈ Ioo (0 : ℝ) τ, 0 < z t
  /-- Negativity `z(t) < 0` on `(\tau, 1)` (`Remark la9`). -/
  hz_neg : ∀ t ∈ Ioo τ (1 : ℝ), z t < 0
  /-- Equal `L^2([0, 1])` norms `\int_0^1 y^2 = \int_0^1 z^2` (`Lemma nm1`). -/
  hl2_eq : ∫ t in Icc (0 : ℝ) 1, y t ^ 2 = ∫ t in Icc (0 : ℝ) 1, z t ^ 2
  /-- Pointwise bound `y(t)^2 + z(t)^2 \le 1` on `[0, 1]` (`Lemma nm1`). -/
  hu_le : ∀ t ∈ Icc (0 : ℝ) 1, y t ^ 2 + z t ^ 2 ≤ 1
  /-- Attainment `\|y^2 + z^2\|_\infty = 1` (`Lemma nm1`). -/
  hsup_u : sSup ((fun t ↦ y t ^ 2 + z t ^ 2) '' Icc (0 : ℝ) 1) = 1
  /-- Measure pairing `\int_{[0, 1]} (y^2 + z^2) d\mu = -r` (`Lemma nm1`). -/
  hmde_u : ODE.mdeIntegral μ (fun t ↦ y t ^ 2 + z t ^ 2) (Icc 0 1) = -r
  /-- Total variation `\|\mu\|_{\mathbf{V}} = r` (`Lemma nm1`). -/
  hμ_norm : ‖μ‖ = r
  /-- Inhomogeneous MDE `du' + u d(2\mu) = h dt` (`Lemma umu`). -/
  hu_mde : ODE.IsMeasureDiffEqSol 0 1 ((2 : ℝ) • μ)
    (fun t ↦ 2 * a ^ 2 + 2 * b ^ 2 - 4 * ξ * y t ^ 2 - 4 * η * z t ^ 2)
    (fun t ↦ y t ^ 2 + z t ^ 2) du 0 0
  /-- Weak* convergence `\mu_{p_k} \rightharpoonup \mu`. -/
  hweak_μ : Tendsto (fun k ↦
    ODE.toWeakDualIcc
      (have _ : Fact (1 ≤ ENNReal.ofReal (seqExp (φ k))) :=
         ⟨ENNReal.one_le_ofReal.mpr (one_lt_seqExp (φ k)).le⟩
       radonMeasureOfLp (cSeq k).q))
    atTop (𝓝 (ODE.toWeakDualIcc μ))
  /-- Convergence `\xi_{p_k} \to \xi`. -/
  hξ_lim : Tendsto (fun k ↦ (cSeq k).ξ) atTop (𝓝 ξ)
  /-- Convergence `\eta_{p_k} \to \eta`. -/
  hη_lim : Tendsto (fun k ↦ (cSeq k).η) atTop (𝓝 η)
  /-- Convergence `a_{p_k} \to a` (`Lemma ucs`). -/
  ha_lim : Tendsto (fun k ↦ (cSeq k).a) atTop (𝓝 a)
  /-- Convergence `b_{p_k} \to b` (`Lemma ucs`). -/
  hb_lim : Tendsto (fun k ↦ (cSeq k).b) atTop (𝓝 b)
  /-- Uniform convergence `y_{p_k} \to y` on `[0, 1]` (`Lemma ucs`). -/
  hy_unif : TendstoUniformlyOn (fun k ↦ (cSeq k).y) y atTop (Icc (0 : ℝ) 1)
  /-- Uniform convergence `z_{p_k} \to z` on `[0, 1]` (`Lemma ucs`). -/
  hz_unif : TendstoUniformlyOn (fun k ↦ (cSeq k).z) z atTop (Icc (0 : ℝ) 1)

/-- Limiting `L^1([0, 1])` maximizing potential, eigenfunctions, eigenvalues, nodal structure,
and piecewise `C^\infty` partition as `p → 1+` (`Section 3`, lines 602–950). -/
structure LimitingMaximizer (r : ℝ) where
  /-- Radius positivity `0 < r`. -/
  hr : 0 < r
  /-- Limiting maximizing potential `\check{q} \in S_1[r]` (`Lemma max1`). -/
  q : Lp ℝ 1 (volume.restrict (Icc (0 : ℝ) 1))
  /-- Piecewise `C^\infty` representative of `\check{q}` on `[0, 1]`. -/
  qCont : ℝ → ℝ
  /-- Weak* limiting signed Radon measure `\mu`. -/
  μ : RadonSignedMeasure (Icc (0 : ℝ) 1)
  /-- Absence of singular/Dirac part: `\mu = \check{q} dt` (`Lemma mu`, `Lemma max1`). -/
  hμ_eq : μ = radonMeasureOfLp q
  /-- Absence of point masses `\mu(\{x\}) = 0` for all `x \in [0, 1]` (`Lemma max1`). -/
  hμ_no_atoms : ∀ x : Icc (0 : ℝ) 1, μ {x} = 0
  /-- Nonpositivity `\check{q}(t) \le 0` a.e. on `[0, 1]`. -/
  hq_nonpos : (q : ℝ → ℝ) ≤ᵐ[volume.restrict (Icc (0 : ℝ) 1)] 0
  /-- Sphere membership `\|\check{q}\|_1 = r` (`Lemma nm1`, `Lemma max1`). -/
  hq_sph : q ∈ lpSphere 1 r
  /-- Global maximization `\lambda_1(\check{q}) + \lambda_2(\check{q}) = \check{\mathbf{M}}(r)`. -/
  hq_max : potEigSum q = maxEigSumL1 r
  /-- Almost-everywhere agreement `\check{q} = qCont` on `[0, 1]`. -/
  hq_ae : (q : ℝ → ℝ) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] qCont
  /-- Limiting first eigenfunction `y(t)`. -/
  y : ℝ → ℝ
  /-- Limiting second eigenfunction `z(t)`. -/
  z : ℝ → ℝ
  /-- Continuous derivative `y'(t)` on `[0, 1]`. -/
  dy : ℝ → ℝ
  /-- Continuous derivative `z'(t)` on `[0, 1]`. -/
  dz : ℝ → ℝ
  /-- Limiting first eigenvalue `\xi = \lambda_1(\mu)`. -/
  ξ : ℝ
  /-- Limiting second eigenvalue `\eta = \lambda_2(\mu)`. -/
  η : ℝ
  /-- Limiting initial velocity `a = y'(0) > 0` (`Lemma ucs`, `Remark la9`). -/
  a : ℝ
  /-- Limiting initial velocity `b = z'(0) > 0` (`Lemma ucs`, `Remark la9`). -/
  b : ℝ
  /-- Unique interior zero `\tau \in (0, 1)` of `z` (`Remark la9`). -/
  τ : ℝ
  /-- `\xi = \lambda_1(\mu)`. -/
  hξ_eq : ξ = ODE.mdeEigenvalue zero_lt_one μ 0
  /-- `\eta = \lambda_2(\mu)`. -/
  hη_eq : η = ODE.mdeEigenvalue zero_lt_one μ 1
  /-- Positivity `0 < \xi` (`Remark la9`). -/
  hξ_pos : 0 < ξ
  /-- Strict ordering `\xi < \eta` (`Remark la9`). -/
  hξη : ξ < η
  /-- Positivity `0 < a` (`Remark la9`). -/
  ha_pos : 0 < a
  /-- Positivity `0 < b` (`Remark la9`). -/
  hb_pos : 0 < b
  /-- Left boundary condition `y(0) = 0`. -/
  hy_bc0 : y 0 = 0
  /-- Right boundary condition `y(1) = 0`. -/
  hy_bc1 : y 1 = 0
  /-- Initial velocity `y'(0) = a`. -/
  hdy0 : dy 0 = a
  /-- Left boundary condition `z(0) = 0`. -/
  hz_bc0 : z 0 = 0
  /-- Right boundary condition `z(1) = 0`. -/
  hz_bc1 : z 1 = 0
  /-- Initial velocity `z'(0) = b`. -/
  hdz0 : dz 0 = b
  /-- Differentiability of `y` on `[0, 1]` with derivative `dy`. -/
  hy_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt y (dy t) (Icc 0 1) t
  /-- Differentiability of `z` on `[0, 1]` with derivative `dz`. -/
  hz_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt z (dz t) (Icc 0 1) t
  /-- Continuity of `dy` on `[0, 1]`. -/
  hdy_cont : ContinuousOn dy (Icc (0 : ℝ) 1)
  /-- Continuity of `dz` on `[0, 1]`. -/
  hdz_cont : ContinuousOn dz (Icc (0 : ℝ) 1)
  /-- Limiting MDE for `y` (`Lemma ucs`). -/
  hy_mde : ODE.IsMeasureDiffEqSol 0 1 (μ + ξ • ODE.lebesgueIcc 0 1) 0 y dy 0 a
  /-- Limiting MDE for `z` (`Lemma ucs`). -/
  hz_mde : ODE.IsMeasureDiffEqSol 0 1 (μ + η • ODE.lebesgueIcc 0 1) 0 z dz 0 b
  /-- Ground-state positivity `y(t) > 0` on `(0, 1)` (`Remark la9`). -/
  hy_pos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < y t
  /-- Interior node membership `\tau \in (0, 1)` (`Remark la9`). -/
  hτ_mem : τ ∈ Ioo (0 : ℝ) 1
  /-- Zero `z(\tau) = 0` (`Remark la9`). -/
  hz_τ : z τ = 0
  /-- Positivity `z(t) > 0` on `(0, \tau)` (`Remark la9`). -/
  hz_pos : ∀ t ∈ Ioo (0 : ℝ) τ, 0 < z t
  /-- Negativity `z(t) < 0` on `(\tau, 1)` (`Remark la9`). -/
  hz_neg : ∀ t ∈ Ioo τ (1 : ℝ), z t < 0
  /-- Equal `L^2([0, 1])` norms `\int_0^1 y^2 = \int_0^1 z^2` (`Lemma nm1`). -/
  hl2_eq : ∫ t in Icc (0 : ℝ) 1, y t ^ 2 = ∫ t in Icc (0 : ℝ) 1, z t ^ 2
  /-- Upper bound `y(t)^2 + z(t)^2 \le 1` on `[0, 1]` (`Lemma nm1`). -/
  hu_le : ∀ t ∈ Icc (0 : ℝ) 1, y t ^ 2 + z t ^ 2 ≤ 1
  /-- Attainment `\sup_{t \in [0, 1]} (y(t)^2 + z(t)^2) = 1` (`Lemma nm1`). -/
  hsup_u : sSup ((fun t ↦ y t ^ 2 + z t ^ 2) '' Icc (0 : ℝ) 1) = 1
  /-- Pairing `\int_{[0, 1]} (y^2 + z^2) d\mu = -r` (`Lemma nm1`). -/
  hmde_u : ODE.mdeIntegral μ (fun t ↦ y t ^ 2 + z t ^ 2) (Icc 0 1) = -r
  /-- Total variation `\|\mu\| = r` (`Lemma nm1`). -/
  hμ_norm : ‖μ‖ = r
  /-- Hamiltonian conservation `y'^2 + z'^2 + \xi y^2 + \eta z^2 = a^2 + b^2` on `[0, 1]`. -/
  henergy : ∀ t ∈ Icc (0 : ℝ) 1, dy t ^ 2 + dz t ^ 2 + ξ * y t ^ 2 + η * z t ^ 2 = a ^ 2 + b ^ 2
  /-- Explicit piecewise formula for `qCont` (`Lemma cst`, `Lemma smty`, `Lemma mu`). -/
  hq_formula : ∀ t ∈ Icc (0 : ℝ) 1,
    qCont t = if y t ^ 2 + z t ^ 2 < 1 then 0
      else a ^ 2 + b ^ 2 - 2 * η + 2 * (η - ξ) * y t ^ 2
  /-- `Lemma cst`: on open subintervals of `I_0`, `\mu = 0` and `y, z` are `C^\infty` linear ODE
  solutions. -/
  hI0_ode : ∀ {α β : ℝ}, α < β →
    Ioo α β ⊆ {t ∈ Icc (0 : ℝ) 1 | y t ^ 2 + z t ^ 2 < 1} →
    (∀ S, MeasurableSet S → S ⊆ Ioo α β → μ {x : Icc (0 : ℝ) 1 | x.1 ∈ S} = 0) ∧
      ContDiffOn ℝ ∞ y (Ioo α β) ∧ ContDiffOn ℝ ∞ z (Ioo α β) ∧
      (∀ t ∈ Ioo α β, deriv (deriv y) t + ξ * y t = 0) ∧
      (∀ t ∈ Ioo α β, deriv (deriv z) t + η * z t = 0)
  /-- `Lemma smty`: on open subintervals of `I_1`, `\mu` has density `q` and `y` solves the cubic
  NLS ODE. -/
  hI1_nls : ∀ {α β : ℝ}, α < β →
    Ioo α β ⊆ {t ∈ Icc (0 : ℝ) 1 | y t ^ 2 + z t ^ 2 = 1} →
    (∀ S, MeasurableSet S → S ⊆ Ioo α β →
      μ {x : Icc (0 : ℝ) 1 | x.1 ∈ S} =
        ∫ s in S, (a ^ 2 + b ^ 2 - 2 * η + 2 * (η - ξ) * y s ^ 2)) ∧
      ContDiffOn ℝ ∞ y (Ioo α β) ∧ ContDiffOn ℝ ∞ z (Ioo α β) ∧
      (∀ t ∈ Ioo α β,
        deriv (deriv y) t + (ξ + a ^ 2 + b ^ 2 - 2 * η) * y t + 2 * (η - ξ) * y t ^ 3 = 0) ∧
      (∀ t ∈ Ioo α β, a ^ 2 + b ^ 2 - 2 * η + 2 * (η - ξ) * y t ^ 2 ≤ 0)
  /-- Number of subintervals in the finite `I_0` / `I_1` partition (`Lemma mu`). -/
  m : ℕ
  /-- Partition grid `0 = t_0 < t_1 < \dots < t_m = 1` (`Lemma mu`). -/
  t : Fin (m + 1) → ℝ
  /-- Positivity `0 < m`. -/
  hm_pos : 0 < m
  /-- Strict monotonicity of the partition nodes `t`. -/
  ht_mono : StrictMono t
  /-- Left endpoint `t 0 = 0`. -/
  ht0 : t 0 = 0
  /-- Right endpoint `t m = 1`. -/
  htm : t (Fin.last m) = 1
  /-- Piecewise `C^\infty` structure of `\check{q}` on each `(t_j, t_{j+1})` (`Lemma mu`,
  `Lemma max1`). -/
  hpart : ∀ j : Fin m, ContDiffOn ℝ ∞ qCont (Ioo (t j.castSucc) (t j.succ)) ∧
    ((∀ s ∈ Ioo (t j.castSucc) (t j.succ), y s ^ 2 + z s ^ 2 < 1 ∧ qCont s = 0) ∨
      (Ioo (t j.castSucc) (t j.succ) ⊆ interior {s ∈ Icc (0 : ℝ) 1 | y s ^ 2 + z s ^ 2 = 1} ∧
        ∀ s ∈ Ioo (t j.castSucc) (t j.succ),
          qCont s = a ^ 2 + b ^ 2 - 2 * η + 2 * (η - ξ) * y s ^ 2 ∧ qCont s ≤ 0))

end

end

end Papers.arxiv_2603_06019
