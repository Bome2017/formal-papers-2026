module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artur Kawalec, "On the series expansion of
   k-free Dirichlet series and its analytical continuation", arXiv:2603.22775,
   https://arxiv.org/abs/2603.22775v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ArithmeticFunction.PowerFreeDirichlet
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.NumberTheory.Harmonic.ZetaAsymp
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import PaperLib.NumberTheory.Harmonic.LogarithmicBound
import PaperLib.NumberTheory.Harmonic.EulerConstant
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Tactic.Positivity

/-!
# Definitions, Laurent Expansion, and Elementary Estimates for $k$-Free Dirichlet Series

This module defines the $k$-free zeta ratio $\zeta(s)/\zeta(ks)$, its regular part at the simple
pole $s = 1$, its Taylor/Laurent coefficients $\gamma_n^{M,k}$ (`gammaMK`), the Stieltjes auxiliary
constants $B_m$, $c_j$, $y_m$, and the finite partial sums $S_{k,m}(x)$ and Dirichlet partial sums,
and proves the elementary Section 1 relations from `arXiv:2603.22775v1` (Eqs. (1)–(21), (33),
(40), (43)).

## Main declarations

- `Papers.arxiv_2603_22775.kFreeZetaRatio`: $\zeta(s)/\zeta(ks)$.
- `Papers.arxiv_2603_22775.kFreeRegularPart`: analytic continuation across $s = 1$ of
  $\zeta(s)/\zeta(ks) - 1 / (\zeta(k)(s - 1))$.
- `Papers.arxiv_2603_22775.gammaMK`, `Papers.arxiv_2603_22775.gammaMKReal`: the Laurent
  expansion coefficients $\gamma_n^{M,k}$ at $s = 1$.
- `Papers.arxiv_2603_22775.gammaMK_zero`: closed-form formula Eq. (19),
  $\gamma_0^{M,k} = \gamma/\zeta(k) - k \zeta'(k)/\zeta(k)^2$.
- `Papers.arxiv_2603_22775.kFreeZetaRatio_laurent_eventuallyEq`: convergent Laurent expansion
  Eq. (4) in a neighborhood of $s = 1$.
- `Papers.arxiv_2603_22775.tendsto_gammaMK_zero_atTop`: Eq. (14),
  $\lim_{k \to \infty} \gamma_0^{M,k} = \gamma$.
- `Papers.arxiv_2603_22775.constB`, `stieltjesCoeffC`, `stieltjesCoeffY`,
  `kFreePartialLogSum`, `kFreePartialDirichlet`: auxiliary constants and partial sums.

## Source correspondence

- `k_free_mu_v1_22mar26_final2.tex`:
  - Section 1 (Introduction), Eqs. (1)–(21).
  - Section 2 (Proof of Theorem 1), Eqs. (33), (40), (43).

## Formalization Notes

- In Eq. (4) / line 66, the paper states that the radius of convergence of the Laurent series
  around $s = 1$ is $R = 1 + 2/k$ due to the first trivial zero $ks = -2$. However, nontrivial
  zeros $\rho$ of $\zeta$ produce poles at $s = \rho/k$, and for large $k$ (e.g. $k \ge 40$ for
  $\rho_1 \approx 1/2 + 14.1347i$), $|\rho/k - 1| < 1 + 2/k$.
- In Eq. (12) / line 119 (and Wolf's Eq. (10)), the error term in $\sum_{n \le x} \mu^{(k)}(n)/n
  = \gamma^{M,k} + \zeta(k)^{-1}\log x + O(1/x)$ cannot be $O(1/x)$ (proven in `Errata.lean`).
-/

public section

open Filter Finset MeasureTheory PaperLib
open scoped ArithmeticFunction Topology

namespace Papers.arxiv_2603_22775

/-! ### Core definitions for Sections 1 and 2 -/

/-- The $k$-free Dirichlet ratio $\zeta(s)/\zeta(ks)$ (Eq. (1)). -/
noncomputable def kFreeZetaRatio (k : ℕ) (s : ℂ) : ℂ :=
  riemannZeta s / riemannZeta ((k : ℂ) * s)

theorem kFreeZetaRatio_def (k : ℕ) (s : ℂ) :
    kFreeZetaRatio k s = riemannZeta s / riemannZeta ((k : ℂ) * s) := by rfl

/-- Regular part of $\zeta(s)/\zeta(ks) - \frac{1}{\zeta(k)(s - 1)}$ extended continuously across
the removable singularity $s = 1$ (Eq. (4), Eq. (21)). -/
noncomputable def kFreeRegularPart (k : ℕ) (s : ℂ) : ℂ :=
  if s = 1 then
    (Real.eulerMascheroniConstant : ℂ) / riemannZeta (k : ℂ) -
      (k : ℂ) * deriv riemannZeta (k : ℂ) / (riemannZeta (k : ℂ)) ^ 2
  else
    kFreeZetaRatio k s - 1 / (riemannZeta (k : ℂ) * (s - 1))

theorem kFreeRegularPart_of_ne_one {k : ℕ} {s : ℂ} (hs : s ≠ 1) :
    kFreeRegularPart k s = kFreeZetaRatio k s - 1 / (riemannZeta (k : ℂ) * (s - 1)) := by
  simp [kFreeRegularPart, hs]

@[simp]
theorem kFreeRegularPart_one (k : ℕ) :
    kFreeRegularPart k 1 =
      (Real.eulerMascheroniConstant : ℂ) / riemannZeta (k : ℂ) -
        (k : ℂ) * deriv riemannZeta (k : ℂ) / (riemannZeta (k : ℂ)) ^ 2 := by
  simp [kFreeRegularPart]

/-- The $n$-th generalized Stieltjes-type Laurent coefficient $\gamma_n^{M,k}$ of
$\zeta(s)/\zeta(ks)$ at $s = 1$ (Eq. (4), Eq. (21)). -/
noncomputable def gammaMK (k n : ℕ) : ℂ :=
  iteratedDeriv n (kFreeRegularPart k) 1

theorem gammaMK_def (k n : ℕ) : gammaMK k n = iteratedDeriv n (kFreeRegularPart k) 1 := by rfl

/-- Real part of $\gamma_n^{M,k}$. -/
noncomputable def gammaMKReal (k n : ℕ) : ℝ :=
  (gammaMK k n).re

theorem gammaMKReal_def (k n : ℕ) : gammaMKReal k n = (gammaMK k n).re := by rfl

/-- Auxiliary boundary constant $B_m = 1/\Re(\zeta(k))$ if $m = 0$, else $0$ (Eq. (33)). -/
noncomputable def constB (k m : ℕ) : ℝ :=
  if m = 0 then 1 / (riemannZeta (k : ℂ)).re else 0

@[simp]
theorem constB_zero (k : ℕ) : constB k 0 = 1 / (riemannZeta (k : ℂ)).re := by
  simp [constB]

@[simp]
theorem constB_succ (k m : ℕ) : constB k (m + 1) = 0 := by
  simp [constB]

/-- Integral coefficients $c_j = (-1)^j \int_1^\infty \frac{\log^j t}{t^2} f_k(t)\,dt$
(Eq. (40)). -/
noncomputable def stieltjesCoeffC (k j : ℕ) : ℝ :=
  (-1 : ℝ) ^ j * ∫ t in Set.Ioi (1 : ℝ), (Real.log t) ^ j / t ^ 2 * Nat.powerFreeError k t

theorem stieltjesCoeffC_def (k j : ℕ) :
    stieltjesCoeffC k j =
      (-1 : ℝ) ^ j * ∫ t in Set.Ioi (1 : ℝ),
        (Real.log t) ^ j / t ^ 2 * Nat.powerFreeError k t := by rfl

/-- Combined Taylor coefficients $y_0 = c_0$ and $y_m = m c_{m-1} + c_m$ for $m \ge 1$
(Eq. (43)). -/
noncomputable def stieltjesCoeffY (k m : ℕ) : ℝ :=
  if m = 0 then stieltjesCoeffC k 0 else (m : ℝ) * stieltjesCoeffC k (m - 1) + stieltjesCoeffC k m

@[simp]
theorem stieltjesCoeffY_zero (k : ℕ) : stieltjesCoeffY k 0 = stieltjesCoeffC k 0 := by
  simp [stieltjesCoeffY]

@[simp]
theorem stieltjesCoeffY_succ (k m : ℕ) :
    stieltjesCoeffY k (m + 1) =
      ((m + 1 : ℕ) : ℝ) * stieltjesCoeffC k m + stieltjesCoeffC k (m + 1) := by
  simp [stieltjesCoeffY]

/-- Weighted $k$-free logarithmic partial sum
$\sum_{j=1}^{\lfloor x \rfloor} \mu^{(k)}(j) \log^m(j) / j$. -/
noncomputable def kFreePartialLogSum (k m : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 ⌊x⌋₊,
    (ArithmeticFunction.powerFreeInd k j : ℝ) * (Real.log j) ^ m / (j : ℝ)

theorem kFreePartialLogSum_def (k m : ℕ) (x : ℝ) :
    kFreePartialLogSum k m x =
      ∑ j ∈ Finset.Icc 1 ⌊x⌋₊,
        (ArithmeticFunction.powerFreeInd k j : ℝ) * (Real.log j) ^ m / (j : ℝ) := by rfl

/-- Partial Dirichlet sum $\sum_{n=1}^{\lfloor x \rfloor} \mu^{(k)}(n) / n^s$. -/
noncomputable def kFreePartialDirichlet (k : ℕ) (s : ℂ) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.powerFreeInd k n : ℂ) / (n : ℂ) ^ s

theorem kFreePartialDirichlet_def (k : ℕ) (s : ℂ) (x : ℝ) :
    kFreePartialDirichlet k s x =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.powerFreeInd k n : ℂ) / (n : ℂ) ^ s := by rfl

/-! ### Analyticity and Laurent series of `kFreeRegularPart` at `s = 1` -/

private lemma natCast_mul_one_ne_one {k : ℕ} (hk : 2 ≤ k) : (k : ℂ) * 1 ≠ 1 := by
  rw [mul_one]
  intro h
  have hre := congr_arg Complex.re h
  rw [Complex.natCast_re, Complex.one_re] at hre
  have : (2 : ℝ) ≤ k := by exact_mod_cast hk
  linarith

private lemma riemannZeta_natCast_ne_zero {k : ℕ} (hk : 2 ≤ k) :
    riemannZeta (k : ℂ) ≠ 0 :=
  riemannZeta_ne_zero_of_one_lt_re (by rw [Complex.natCast_re]; exact_mod_cast (by omega : 1 < k))

/-- Near $s = 1$, $s \mapsto \zeta(ks)$ is analytic and nonzero, and
$s \mapsto \frac{1}{\zeta(ks)}$ has derivative $-k \zeta'(k)/\zeta(k)^2$ at $s = 1$ (Eq. (17)). -/
theorem hasDerivAt_inv_riemannZeta_mul {k : ℕ} (hk : 2 ≤ k) :
    HasDerivAt (fun s : ℂ ↦ (riemannZeta ((k : ℂ) * s))⁻¹)
      (-((k : ℂ) * deriv riemannZeta (k : ℂ) / (riemannZeta (k : ℂ)) ^ 2)) 1 := by
  have hk_ne1 : (k : ℂ) * 1 ≠ 1 := natCast_mul_one_ne_one hk
  have hdiff_zeta : HasDerivAt riemannZeta (deriv riemannZeta (k : ℂ)) ((k : ℂ) * 1) := by
    rw [mul_one]
    exact (differentiableAt_riemannZeta (by simpa using hk_ne1)).hasDerivAt
  have hmul : HasDerivAt (fun s : ℂ ↦ (k : ℂ) * s) (k : ℂ) 1 := by
    simpa using (hasDerivAt_id (1 : ℂ)).const_mul (k : ℂ)
  have hcomp : HasDerivAt (fun s : ℂ ↦ riemannZeta ((k : ℂ) * s))
      (deriv riemannZeta (k : ℂ) * (k : ℂ)) 1 :=
    hdiff_zeta.comp 1 hmul
  have hne : riemannZeta ((k : ℂ) * 1) ≠ 0 := by
    rw [mul_one]; exact riemannZeta_natCast_ne_zero hk
  convert hcomp.inv hne using 1
  rw [mul_one]
  ring

/-- Limit of `kFreeRegularPart k s` as $s \to 1$ ($s \ne 1$), establishing Eq. (18)-(19). -/
theorem tendsto_kFreeRegularPart_nhdsNE_one {k : ℕ} (hk : 2 ≤ k) :
    Tendsto (kFreeRegularPart k) (𝓝[≠] (1 : ℂ)) (𝓝 (kFreeRegularPart k 1)) := by
  have hζk : riemannZeta (k : ℂ) ≠ 0 := riemannZeta_natCast_ne_zero hk
  have hev : kFreeRegularPart k =ᶠ[𝓝[≠] (1 : ℂ)] fun s ↦
      ((riemannZeta ((k : ℂ) * s))⁻¹ - (riemannZeta (k : ℂ))⁻¹) / (s - 1) +
        riemannZeta₀ s / riemannZeta ((k : ℂ) * s) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs1 : s ≠ 1 := hs
    rw [kFreeRegularPart_of_ne_one hs1, kFreeZetaRatio_def, riemannZeta_eq_inv_sub_add hs1]
    rw [one_div, mul_inv]
    ring
  refine Tendsto.congr' hev.symm ?_
  have hd : Tendsto (fun s : ℂ ↦
      ((riemannZeta ((k : ℂ) * s))⁻¹ - (riemannZeta (k : ℂ))⁻¹) / (s - 1))
      (𝓝[≠] (1 : ℂ))
      (𝓝 (-((k : ℂ) * deriv riemannZeta (k : ℂ) / (riemannZeta (k : ℂ)) ^ 2))) := by
    have hinv := (hasDerivAt_inv_riemannZeta_mul hk).tendsto_slope
    refine hinv.congr fun s ↦ ?_
    simp [slope_def_field, mul_one]
  have hζ0 : Tendsto (fun s : ℂ ↦ riemannZeta₀ s / riemannZeta ((k : ℂ) * s))
      (𝓝[≠] (1 : ℂ)) (𝓝 ((Real.eulerMascheroniConstant : ℂ) / riemannZeta (k : ℂ))) := by
    have hc1 : ContinuousAt riemannZeta₀ 1 := differentiable_riemannZeta₀.continuous.continuousAt
    have hc2 : ContinuousAt (fun s : ℂ ↦ riemannZeta ((k : ℂ) * s)) 1 :=
      ((differentiableAt_riemannZeta (natCast_mul_one_ne_one hk)).continuousAt).comp
        (show ContinuousAt (fun s : ℂ ↦ (k : ℂ) * s) 1 from
          (continuous_const.mul continuous_id).continuousAt)
    have hlim1 : Tendsto riemannZeta₀ (𝓝[≠] (1 : ℂ)) (𝓝 (Real.eulerMascheroniConstant : ℂ)) := by
      simpa [riemannZeta₀_one] using hc1.tendsto.mono_left nhdsWithin_le_nhds
    have hlim2 : Tendsto (fun s : ℂ ↦ riemannZeta ((k : ℂ) * s)) (𝓝[≠] (1 : ℂ))
        (𝓝 (riemannZeta (k : ℂ))) := by
      simpa [mul_one] using hc2.tendsto.mono_left nhdsWithin_le_nhds
    exact hlim1.div hlim2 hζk
  rw [kFreeRegularPart_one]
  convert hd.add hζ0 using 2
  ring

/-- For $k \ge 2$, `kFreeRegularPart k` is analytic at $s = 1$. -/
theorem analyticAt_kFreeRegularPart {k : ℕ} (hk : 2 ≤ k) :
    AnalyticAt ℂ (kFreeRegularPart k) 1 := by
  have hk_ne1 : (k : ℂ) * 1 ≠ 1 := natCast_mul_one_ne_one hk
  have hcont_mul : ContinuousAt (fun s : ℂ ↦ riemannZeta ((k : ℂ) * s)) 1 :=
    ((differentiableAt_riemannZeta hk_ne1).continuousAt).comp
      (show ContinuousAt (fun s : ℂ ↦ (k : ℂ) * s) 1 from
        (continuous_const.mul continuous_id).continuousAt)
  have hne_nhds : ∀ᶠ s in 𝓝 (1 : ℂ), riemannZeta ((k : ℂ) * s) ≠ 0 :=
    hcont_mul.preimage_mem_nhds (isOpen_ne.mem_nhds (by
      simpa [mul_one] using riemannZeta_natCast_ne_zero hk))
  have hball : ∃ r > 0, Metric.ball (1 : ℂ) r ⊆
      {s : ℂ | riemannZeta ((k : ℂ) * s) ≠ 0 ∧ (k : ℂ) * s ≠ 1} := by
    have hne1_nhds : ∀ᶠ s in 𝓝 (1 : ℂ), (k : ℂ) * s ≠ 1 := by
      have hc : ContinuousAt (fun s : ℂ ↦ (k : ℂ) * s) 1 :=
        (continuous_const.mul continuous_id).continuousAt
      exact hc.preimage_mem_nhds (isOpen_ne.mem_nhds hk_ne1)
    exact Metric.eventually_nhds_iff_ball.mp (hne_nhds.and hne1_nhds)
  obtain ⟨r, hr, hsub⟩ := hball
  have hdiff_off : ∀ᶠ s in 𝓝[≠] (1 : ℂ), DifferentiableAt ℂ (kFreeRegularPart k) s := by
    have hmem : Metric.ball (1 : ℂ) r ∈ 𝓝[≠] (1 : ℂ) :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds 1 hr)
    filter_upwards [hmem, self_mem_nhdsWithin] with s hsball hs1
    have hs1' : s ≠ 1 := hs1
    obtain ⟨hζks, hks1⟩ := hsub hsball
    have hd1 : DifferentiableAt ℂ (fun z ↦ riemannZeta z / riemannZeta ((k : ℂ) * z)) s := by
      refine (differentiableAt_riemannZeta hs1').div ?_ hζks
      exact (differentiableAt_riemannZeta hks1).comp s (differentiableAt_id.const_mul (k : ℂ))
    have hd2 : DifferentiableAt ℂ (fun z : ℂ ↦ 1 / (riemannZeta (k : ℂ) * (z - 1))) s := by
      refine differentiableAt_const _ |>.div ?_ (mul_ne_zero (riemannZeta_natCast_ne_zero hk)
        (sub_ne_zero.mpr hs1'))
      exact (differentiableAt_id.sub (differentiableAt_const 1)).const_mul _
    have hdiff_s : DifferentiableAt ℂ
        (fun z ↦ kFreeZetaRatio k z - 1 / (riemannZeta (k : ℂ) * (z - 1))) s := hd1.sub hd2
    have hev : (fun z ↦ kFreeZetaRatio k z - 1 / (riemannZeta (k : ℂ) * (z - 1))) =ᶠ[𝓝 s]
        kFreeRegularPart k := by
      filter_upwards [isOpen_ne.mem_nhds hs1'] with z hz
      exact (kFreeRegularPart_of_ne_one (k := k) hz).symm
    exact hdiff_s.congr_of_eventuallyEq hev.symm
  have hlim : Tendsto (kFreeRegularPart k) (𝓝[≠] (1 : ℂ)) (𝓝 (kFreeRegularPart k 1)) :=
    tendsto_kFreeRegularPart_nhdsNE_one hk
  exact Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hdiff_off
    (continuousWithinAt_compl_self.mp hlim)

/-- Closed-form formula Eq. (19) for the 0-th coefficient:
$\gamma_0^{M,k} = \gamma/\zeta(k) - k \zeta'(k)/\zeta(k)^2$. -/
theorem gammaMK_zero (k : ℕ) :
    gammaMK k 0 =
      (Real.eulerMascheroniConstant : ℂ) / riemannZeta (k : ℂ) -
        (k : ℂ) * deriv riemannZeta (k : ℂ) / (riemannZeta (k : ℂ)) ^ 2 := by
  rw [gammaMK_def, iteratedDeriv_zero, kFreeRegularPart_one]

/-- Convergent Laurent series expansion Eq. (4): for $k \ge 2$, in a neighborhood of $s = 1$,
$\frac{\zeta(s)}{\zeta(ks)} = \frac{1}{\zeta(k)(s - 1)} + \sum_{n=0}^{\infty} \gamma_n^{M,k}
\frac{(s - 1)^n}{n!}$. -/
theorem kFreeZetaRatio_laurent_eventuallyEq {k : ℕ} (hk : 2 ≤ k) :
    ∀ᶠ s in 𝓝[≠] (1 : ℂ),
      kFreeZetaRatio k s =
        1 / (riemannZeta (k : ℂ) * (s - 1)) +
          ∑' n : ℕ, gammaMK k n * (s - 1) ^ n / (n.factorial : ℂ) := by
  have han : AnalyticAt ℂ (kFreeRegularPart k) 1 := analyticAt_kFreeRegularPart hk
  obtain ⟨r, hr⟩ := han.hasFPowerSeriesAt
  have hmem : Metric.eball (1 : ℂ) r ∈ 𝓝[≠] (1 : ℂ) :=
    nhdsWithin_le_nhds (Metric.eball_mem_nhds 1 hr.r_pos)
  filter_upwards [hmem, self_mem_nhdsWithin] with s hs_ball hs1
  have hs_reg := kFreeRegularPart_of_ne_one (k := k) hs1
  have hy : s - 1 ∈ Metric.eball (0 : ℂ) r := by
    simpa [Metric.mem_eball, eDist_eq_eNorm_sub] using hs_ball
  have hhas := hr.hasSum hy
  have hadd : 1 + (s - 1) = s := by ring
  rw [hadd] at hhas
  have hsum_s : kFreeRegularPart k s =
      ∑' n : ℕ, gammaMK k n * (s - 1) ^ n / (n.factorial : ℂ) := by
    rw [← hhas.tsum_eq]
    refine tsum_congr fun n ↦ ?_
    simp only [FormalMultilinearSeries.ofScalars, smul_apply,
      ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.prod_ofFn, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, gammaMK_def]
    ring
  rw [← hsum_s, hs_reg]
  ring

/-! ### Section 1 elementary identities and $k \to \infty$ limits -/

/-- Harmonic series asymptotic Eq. (8)-(9):
$(\sum_{n=1}^N 1/n - \log N - \gamma) = O(1/N)$. -/
theorem harmonic_sub_log_sub_eulerMascheroni_isBigO :
    (fun N : ℕ ↦ (∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ)) - Real.log N -
        Real.eulerMascheroniConstant) =O[atTop] fun N : ℕ ↦ (1 : ℝ) / (N : ℝ) := by
  have h := Real.isBigO_harmonic_sub_log_sub_eulerMascheroni
  refine h.congr' (Eventually.of_forall fun N ↦ ?_) (Eventually.of_forall fun N ↦ ?_)
  · dsimp only
    rw [← Real.sum_Icc_one_div_eq_harmonic]
  · simp [Real.rpow_neg_one, one_div]

/-- Eq. (7): the $k$-free harmonic sum is bounded above by the full harmonic sum, and strictly so
for $x \ge 2^k$. -/
theorem kFreePartialLogSum_zero_le_harmonic (k : ℕ) (x : ℝ) :
    kFreePartialLogSum k 0 x ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (1 : ℝ) / (n : ℝ) := by
  rw [kFreePartialLogSum_def]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  have hle : (ArithmeticFunction.powerFreeInd k n : ℝ) ≤ 1 := by
    exact_mod_cast ArithmeticFunction.powerFreeInd_le_one k n
  simpa using div_le_div_of_nonneg_right hle (Nat.cast_nonneg n)

theorem kFreePartialLogSum_zero_lt_harmonic {k : ℕ} {x : ℝ}
    (hx : (2 : ℝ) ^ k ≤ x) :
    kFreePartialLogSum k 0 x < ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (1 : ℝ) / (n : ℝ) := by
  rw [kFreePartialLogSum_def]
  refine Finset.sum_lt_sum (fun n _ ↦ ?_) ?_
  · have hle : (ArithmeticFunction.powerFreeInd k n : ℝ) ≤ 1 := by
      exact_mod_cast ArithmeticFunction.powerFreeInd_le_one k n
    simpa using div_le_div_of_nonneg_right hle (Nat.cast_nonneg n)
  · refine ⟨2 ^ k, Finset.mem_Icc.mpr ⟨Nat.one_le_pow k 2 (by norm_num), ?_⟩, ?_⟩
    · have hx0 : 0 ≤ x := le_trans (by positivity) hx
      refine (Nat.le_floor_iff hx0).mpr ?_
      exact_mod_cast hx
    · have hnot : ¬ Nat.IsKFree k (2 ^ k) := by
        rw [Nat.isKFree_iff]
        push Not
        exact ⟨2, Nat.prime_two, dvd_rfl⟩
      rw [ArithmeticFunction.powerFreeInd_apply_of_not_isKFree hnot]
      simp

/-- Eq. (6): $\sum_{n \le x} \mu^{(k)}(n)/n = O(\log x)$. -/
theorem kFreePartialLogSum_zero_isBigO_log (k : ℕ) :
    (fun x : ℝ ↦ kFreePartialLogSum k 0 x) =O[atTop] Real.log := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨2, Filter.eventually_atTop.mpr ⟨Real.exp 1, fun x hx ↦ ?_⟩⟩
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx
  have h1x : 1 ≤ ⌊x⌋₊ := by
    refine (Nat.le_floor_iff hxpos.le).mpr ?_
    rw [Nat.cast_one]
    exact (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans hx
  have hle1 : kFreePartialLogSum k 0 x ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (1 : ℝ) / (n : ℝ) :=
    kFreePartialLogSum_zero_le_harmonic k x
  have hle2 : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (1 : ℝ) / (n : ℝ) ≤ 1 + Real.log (⌊x⌋₊ : ℝ) :=
    Real.sum_Icc_one_div_le_one_add_log h1x
  have hlog_le : Real.log (⌊x⌋₊ : ℝ) ≤ Real.log x :=
    Real.log_le_log (Nat.cast_pos.mpr h1x) (Nat.floor_le hxpos.le)
  have h1_le_log : 1 ≤ Real.log x := by
    calc
      1 = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log x := Real.log_le_log (Real.exp_pos 1) hx
  have hnn : 0 ≤ kFreePartialLogSum k 0 x := by
    rw [kFreePartialLogSum_def]
    exact Finset.sum_nonneg fun n _ ↦ by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnn, abs_of_nonneg (by linarith)]
  linarith

/-- Eq. (20): $\zeta'(k) = -\sum_{n=1}^{\infty} \frac{\log n}{n^k}$ for $k \ge 2$. -/
theorem deriv_riemannZeta_natCast_eq_neg_tsum {k : ℕ} (hk : 2 ≤ k) :
    deriv riemannZeta (k : ℂ) = -∑' n : ℕ, (Real.log n : ℂ) / (n : ℂ) ^ k := by
  have hk1 : (1 : ℝ) < (k : ℂ).re := by
    rw [Complex.natCast_re]; exact_mod_cast (by omega : 1 < k)
  have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have heq : Set.EqOn riemannZeta (LSeries 1) {z : ℂ | 1 < z.re} :=
    fun z hz ↦ (LSeries_one_eq_riemannZeta hz).symm
  have hderiv : deriv riemannZeta (k : ℂ) = deriv (LSeries 1) (k : ℂ) :=
    Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_of_mem (hopen.mem_nhds hk1) heq)
  rw [hderiv, LSeries_deriv (by rw [LSeries.abscissaOfAbsConv_one]; exact_mod_cast hk1), LSeries]
  congr 1
  refine tsum_congr fun n ↦ ?_
  by_cases hn : n = 0
  · simp [hn]
  · simp only [LSeries.term, hn, ↓reduceIte, LSeries.logMul, Pi.one_apply, mul_one]
    rw [Complex.ofReal_log (Nat.cast_nonneg n), Complex.ofReal_natCast, Complex.cpow_natCast]

/-- Eq. (15): for fixed $x \in \mathbb{R}$, $\sum_{n \le x} \mu^{(k)}(n)/n = \sum_{n \le x} 1/n$
for all sufficiently large $k$, so
$\lim_{k \to \infty} \sum_{n \le x} \mu^{(k)}(n)/n = \sum_{n \le x} 1/n$. -/
theorem tendsto_kFreePartialLogSum_zero_in_k (x : ℝ) :
    Tendsto (fun k : ℕ ↦ kFreePartialLogSum k 0 x) atTop
      (𝓝 (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (1 : ℝ) / (n : ℝ))) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (⌊x⌋₊ + 1)] with k hk
  rw [kFreePartialLogSum_def]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have hnx : n ≤ ⌊x⌋₊ := (Finset.mem_Icc.mp hn).2
  have hpf : Nat.IsKFree k n := by
    rw [Nat.isKFree_iff]
    intro p hp hdvd
    have h2k : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
    have hpk_le : p ^ k ≤ n := Nat.le_of_dvd (by omega) hdvd
    have hgt : k < 2 ^ k := Nat.lt_two_pow_self
    omega
  rw [ArithmeticFunction.powerFreeInd_apply_of_isKFree hpf]
  simp

/-- Eq. (14): $\lim_{k \to \infty} \gamma_0^{M,k} = \gamma$. -/
theorem tendsto_gammaMK_zero_atTop :
    Tendsto (fun k : ℕ ↦ gammaMK k 0) atTop (𝓝 (Real.eulerMascheroniConstant : ℂ)) := by
  have hs2 : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2) := by
    have h1 : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) := by
      simp [one_div]
    exact h1.comp_injective (add_left_injective 2)
  have h_zeta : Tendsto (fun k : ℕ ↦ riemannZeta (k : ℂ)) atTop (𝓝 1) := by
    have hsum : Tendsto (fun k : ℕ ↦ ∑' n : ℕ, (1 / (n + 2 : ℂ) ^ k)) atTop (𝓝 0) := by
      have hbound : ∀ k : ℕ, 2 ≤ k → ‖∑' n : ℕ, (1 / (n + 2 : ℂ) ^ k)‖ ≤
          (1 / 2 : ℝ) ^ (k - 2) * ∑' n : ℕ, (1 / ((n + 2 : ℕ) : ℝ) ^ 2) := fun k hk ↦ by
        have hterm : ∀ n : ℕ, ‖1 / (n + 2 : ℂ) ^ k‖ ≤
            (1 / 2 : ℝ) ^ (k - 2) * (1 / ((n + 2 : ℕ) : ℝ) ^ 2) := fun n ↦ by
          have hcast : (n + 2 : ℂ) = ((n + 2 : ℕ) : ℂ) := by push_cast; rfl
          rw [norm_div, norm_one, norm_pow, hcast, Complex.norm_natCast]
          have hpow_eq : ((n + 2 : ℕ) : ℝ) ^ k =
              ((n + 2 : ℕ) : ℝ) ^ (k - 2) * ((n + 2 : ℕ) : ℝ) ^ 2 := by
            rw [← pow_add, Nat.sub_add_cancel hk]
          have hge2 : (2 : ℝ) ^ (k - 2) ≤ ((n + 2 : ℕ) : ℝ) ^ (k - 2) :=
            pow_le_pow_left₀ (by norm_num) (by exact_mod_cast (by omega : 2 ≤ n + 2)) (k - 2)
          have hinv_le : (((n + 2 : ℕ) : ℝ) ^ (k - 2))⁻¹ ≤ (1 / 2 : ℝ) ^ (k - 2) := by
            simpa [one_div, inv_pow] using
              inv_anti₀ (by positivity : (0 : ℝ) < 2 ^ (k - 2)) hge2
          have hpos2 : (0 : ℝ) ≤ 1 / ((n + 2 : ℕ) : ℝ) ^ 2 := by positivity
          have hlhs : 1 / ((n + 2 : ℕ) : ℝ) ^ k =
              (((n + 2 : ℕ) : ℝ) ^ (k - 2))⁻¹ * (1 / ((n + 2 : ℕ) : ℝ) ^ 2) := by
            rw [hpow_eq]; field_simp
          rw [hlhs]
          exact mul_le_mul_of_nonneg_right hinv_le hpos2
        have hsk : Summable (fun n : ℕ ↦ ‖1 / (n + 2 : ℂ) ^ k‖) :=
          (hs2.mul_left ((1 / 2 : ℝ) ^ (k - 2))).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
        calc
          ‖∑' n : ℕ, (1 / (n + 2 : ℂ) ^ k)‖ ≤ ∑' n : ℕ, ‖1 / (n + 2 : ℂ) ^ k‖ :=
            norm_tsum_le_tsum_norm hsk
          _ ≤ ∑' n : ℕ, ((1 / 2 : ℝ) ^ (k - 2) * (1 / ((n + 2 : ℕ) : ℝ) ^ 2)) :=
            hsk.tsum_le_tsum hterm (hs2.mul_left _)
          _ = (1 / 2 : ℝ) ^ (k - 2) * ∑' n : ℕ, (1 / ((n + 2 : ℕ) : ℝ) ^ 2) := tsum_mul_left
      have htend_rhs : Tendsto
          (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k - 2) * ∑' n : ℕ, (1 / ((n + 2 : ℕ) : ℝ) ^ 2))
          atTop (𝓝 0) := by
        have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
          (by norm_num : (1 / 2 : ℝ) < 1)).comp (tendsto_sub_atTop_nat 2)).mul_const
          (∑' n : ℕ, (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2)
        rw [zero_mul] at h
        exact h
      refine squeeze_zero_norm' ?_ htend_rhs
      filter_upwards [Filter.eventually_ge_atTop 2] with k hk
      exact hbound k hk
    have hadd : Tendsto (fun k : ℕ ↦ 1 + ∑' n : ℕ, (1 / (n + 2 : ℂ) ^ k)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add hsum
    rw [add_zero] at hadd
    refine hadd.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with k hk
    rw [zeta_nat_eq_tsum_of_gt_one (by omega : 1 < k)]
    have hs : Summable (fun n : ℕ ↦ 1 / (n : ℂ) ^ k) := by
      have h1 : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ k) := by
        simpa [one_div] using Real.summable_nat_pow_inv.mpr (by omega : 1 < k)
      refine Summable.of_norm (h1.congr fun n ↦ ?_)
      simp
    rw [← hs.sum_add_tsum_nat_add 2]
    have h01 : ∑ i ∈ Finset.range 2, (1 / (i : ℂ) ^ k) = 1 := by
      have hr : Finset.range 2 = {0, 1} := by decide
      rw [hr, Finset.sum_pair (by decide)]
      simp [zero_pow (by omega : k ≠ 0)]
    rw [h01]
    congr 1
    refine tsum_congr fun n ↦ ?_
    push_cast; ring_nf
  have h_kderiv : Tendsto (fun k : ℕ ↦ (k : ℂ) * deriv riemannZeta (k : ℂ)) atTop (𝓝 0) := by
    have hlog_le : ∀ n : ℕ, Real.log (n + 2 : ℝ) ≤ (n + 2 : ℝ) := fun n ↦ by
      have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (n + 2 : ℝ))
      linarith
    have hbound : ∀ k : ℕ, 4 ≤ k → ‖(k : ℂ) * deriv riemannZeta (k : ℂ)‖ ≤
        (k : ℝ) * (1 / 2 : ℝ) ^ (k - 3) * ∑' n : ℕ, (1 / ((n + 2 : ℕ) : ℝ) ^ 2) := fun k hk ↦ by
      rw [deriv_riemannZeta_natCast_eq_neg_tsum (by omega), norm_mul, norm_neg,
        Complex.norm_natCast]
      have hterm_norm : ∀ n : ℕ, ‖(Real.log (n + 2 : ℕ) : ℂ) / ((n + 2 : ℕ) : ℂ) ^ k‖ ≤
          (1 / 2 : ℝ) ^ (k - 3) * (1 / ((n + 2 : ℕ) : ℝ) ^ 2) := fun n ↦ by
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n + 2))),
          norm_pow, Complex.norm_natCast]
        have hlog : Real.log ((n + 2 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by
          simpa using hlog_le n
        have hpow_eq : ((n + 2 : ℕ) : ℝ) ^ k =
            ((n + 2 : ℕ) : ℝ) ^ (k - 3) * ((n + 2 : ℕ) : ℝ) ^ 3 := by
          rw [← pow_add, Nat.sub_add_cancel (by omega)]
        have hdiv1 : Real.log ((n + 2 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) ^ k ≤
            ((n + 2 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) ^ k :=
          div_le_div_of_nonneg_right hlog (by positivity)
        have hdiv2 : ((n + 2 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) ^ k =
            (((n + 2 : ℕ) : ℝ) ^ (k - 3))⁻¹ * (1 / ((n + 2 : ℕ) : ℝ) ^ 2) := by
          rw [hpow_eq]; field_simp
        have hge2 : (2 : ℝ) ^ (k - 3) ≤ ((n + 2 : ℕ) : ℝ) ^ (k - 3) :=
          pow_le_pow_left₀ (by norm_num) (by exact_mod_cast (by omega : 2 ≤ n + 2)) (k - 3)
        have hinv_le : (((n + 2 : ℕ) : ℝ) ^ (k - 3))⁻¹ ≤ (1 / 2 : ℝ) ^ (k - 3) := by
          simpa [one_div, inv_pow] using
            inv_anti₀ (by positivity : (0 : ℝ) < 2 ^ (k - 3)) hge2
        refine hdiv1.trans (hdiv2 ▸ ?_)
        exact mul_le_mul_of_nonneg_right hinv_le (by positivity)
      have hs_all : Summable (fun n : ℕ ↦ ‖(Real.log n : ℂ) / (n : ℂ) ^ k‖) := by
        rw [← summable_nat_add_iff 2]
        refine (hs2.mul_left ((1 / 2 : ℝ) ^ (k - 3))).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
          fun n ↦ hterm_norm n
      have htsum_split : ∑' n : ℕ, (Real.log n : ℂ) / (n : ℂ) ^ k =
          ∑' n : ℕ, (Real.log (n + 2 : ℕ) : ℂ) / ((n + 2 : ℕ) : ℂ) ^ k := by
        have hss : Summable (fun n : ℕ ↦ (Real.log n : ℂ) / (n : ℂ) ^ k) :=
          Summable.of_norm hs_all
        rw [← hss.sum_add_tsum_nat_add 2]
        have h01 : ∑ i ∈ Finset.range 2, (Real.log i : ℂ) / (i : ℂ) ^ k = 0 := by
          have hr : Finset.range 2 = {0, 1} := by decide
          rw [hr, Finset.sum_pair (by decide)]
          simp
        rw [h01, zero_add]
      rw [htsum_split]
      have hs_shift : Summable (fun n : ℕ ↦ ‖(Real.log (n + 2 : ℕ) : ℂ) /
          ((n + 2 : ℕ) : ℂ) ^ k‖) :=
        (hs2.mul_left _).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_norm
      have h1 := norm_tsum_le_tsum_norm hs_shift
      have h2 : ∑' n : ℕ, ‖(Real.log (n + 2 : ℕ) : ℂ) / ((n + 2 : ℕ) : ℂ) ^ k‖ ≤
          (1 / 2 : ℝ) ^ (k - 3) * ∑' n : ℕ, (1 / ((n + 2 : ℕ) : ℝ) ^ 2) := by
        calc
          ∑' n : ℕ, ‖(Real.log (n + 2 : ℕ) : ℂ) / ((n + 2 : ℕ) : ℂ) ^ k‖
              ≤ ∑' n : ℕ, ((1 / 2 : ℝ) ^ (k - 3) * (1 / ((n + 2 : ℕ) : ℝ) ^ 2)) :=
                  hs_shift.tsum_le_tsum hterm_norm (hs2.mul_left _)
          _ = (1 / 2 : ℝ) ^ (k - 3) * ∑' n : ℕ, (1 / ((n + 2 : ℕ) : ℝ) ^ 2) := tsum_mul_left
      calc
        (k : ℝ) * ‖∑' n : ℕ, (Real.log (n + 2 : ℕ) : ℂ) / ((n + 2 : ℕ) : ℂ) ^ k‖
            ≤ (k : ℝ) * ((1 / 2 : ℝ) ^ (k - 3) * ∑' n : ℕ, (1 / ((n + 2 : ℕ) : ℝ) ^ 2)) :=
              mul_le_mul_of_nonneg_left (h1.trans h2) (Nat.cast_nonneg k)
        _ = (k : ℝ) * (1 / 2 : ℝ) ^ (k - 3) * ∑' n : ℕ, (1 / ((n + 2 : ℕ) : ℝ) ^ 2) := by ring
    have hpow_zero : Tendsto (fun k : ℕ ↦ (k : ℝ) * (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_self_mul_const_pow_of_abs_lt_one (r := (1 / 2 : ℝ))
        (by norm_num : |(1 / 2 : ℝ)| < 1)
    have hpow_shift : Tendsto (fun k : ℕ ↦ (k : ℝ) * (1 / 2 : ℝ) ^ (k - 3)) atTop (𝓝 0) := by
      have h8 := (hpow_zero.const_mul (8 : ℝ))
      rw [mul_zero] at h8
      refine h8.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 3] with k hk
      have hpow_eq : (1 / 2 : ℝ) ^ (k - 3) = 8 * (1 / 2 : ℝ) ^ k := by
        have h3 : (1 / 2 : ℝ) ^ 3 * (1 / 2 : ℝ) ^ (k - 3) = (1 / 2 : ℝ) ^ k := by
          rw [← pow_add, Nat.add_sub_of_le hk]
        linarith
      rw [hpow_eq]; ring
    have htend_rhs2 : Tendsto
        (fun k : ℕ ↦ (k : ℝ) * (1 / 2 : ℝ) ^ (k - 3) *
          ∑' n : ℕ, (1 / ((n + 2 : ℕ) : ℝ) ^ 2))
        atTop (𝓝 0) := by
      have h := hpow_shift.mul_const (∑' n : ℕ, (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2)
      rw [zero_mul] at h
      exact h
    refine squeeze_zero_norm' ?_ htend_rhs2
    filter_upwards [Filter.eventually_ge_atTop 4] with k hk
    exact hbound k hk
  have h_gamma : Tendsto (fun k : ℕ ↦ (Real.eulerMascheroniConstant : ℂ) / riemannZeta (k : ℂ) -
      (k : ℂ) * deriv riemannZeta (k : ℂ) / (riemannZeta (k : ℂ)) ^ 2) atTop
      (𝓝 ((Real.eulerMascheroniConstant : ℂ) / 1 - 0 / (1 : ℂ) ^ 2)) :=
    (tendsto_const_nhds.div h_zeta one_ne_zero).sub
      (h_kderiv.div (h_zeta.pow 2) (by norm_num))
  simp only [div_one, one_pow, sub_zero] at h_gamma
  exact h_gamma.congr fun k ↦ (gammaMK_zero k).symm

end Papers.arxiv_2603_22775
