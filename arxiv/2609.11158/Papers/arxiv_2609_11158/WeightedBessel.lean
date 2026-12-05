module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: O. Kounchev, H. Render, "On the
   log-concavity of the composite Bessel function $x^αJ_{ν}\left( βx^γ\right) $",
   arXiv:2609.11158, https://arxiv.org/abs/2609.11158v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.BesselProduct
public import Papers.arxiv_2609_11158.LaguerreDeterminant

/-!
# Weighted Bessel Function and Small-Argument Laguerre Asymptotics

This module develops under standard Lean axioms the analytic theory of the weighted Bessel
function
$$\mathcal{J}_\nu(x) = 2^\nu \Gamma(\nu + 1) x^{-\nu} J_\nu(x)$$
and the composite Bessel function
$$J_{\alpha, \beta, \gamma, \nu}(x) = x^\alpha J_\nu(\beta x^\gamma),$$
culminating in the complete small-argument asymptotics of the Laguerre determinant
$v(J_{\alpha, \beta, \gamma, \nu})(x)$ as $x \to 0^+$ across all parameter regimes and the sign
analysis of $v(\mathcal{J}_\nu(\beta x^\gamma))(x)$ near $0^+$ for $\gamma \in (0, 1 / 2)$.

## Main declarations

* `CompositeBessel.compositeBesselJ`, `CompositeBessel.weightedBesselJ`: the composite Bessel
  function $J_{\alpha, \beta, \gamma, \nu}(x) = x^\alpha J_\nu(\beta x^\gamma)$ and the entire
  even weighted Bessel function $\mathcal{J}_\nu(x) = \Gamma(\nu + 1)\,{}_0\tilde{F}_1(; \nu + 1;
  -x^2 / 4)$.
* `CompositeBessel.weightedBesselJ_neg`, `CompositeBessel.even_weightedBesselJ`,
  `CompositeBessel.weightedBesselJ_zero`, `CompositeBessel.analyticAt_weightedBesselJ`,
  `CompositeBessel.contDiff_weightedBesselJ`, `CompositeBessel.weightedBesselJ_eq_mul_besselJ`,
  `CompositeBessel.hasSum_weightedBesselJ`,
  `CompositeBessel.compositeBesselJ_eq_mul_weightedBesselJ`: parity, normalization at $0$, real
  analyticity and $C^\infty$ smoothness, positive-ray representation, power series, and the
  factorization $J_{\alpha, \beta, \gamma, \nu}(x) = \frac{\beta^\nu x^{\alpha + \nu \gamma}}{2^\nu
  \Gamma(\nu + 1)} \mathcal{J}_\nu(\beta x^\gamma)$.
* `CompositeBessel.besselJNormalized_zero_of_ne_neg_nat`,
  `CompositeBessel.deriv_besselJNormalized_zero_real`,
  `CompositeBessel.deriv_deriv_besselJNormalized_zero_real`,
  `CompositeBessel.laguerreDet_besselJNormalized_zero`,
  `CompositeBessel.laguerreDet_weightedBesselJ_comp`,
  `CompositeBessel.laguerreDet_compositeBesselJ_eq`: origin jet and Laguerre determinant of
  `Real.besselJNormalized`, together with exact positive-ray formulas for
  $v(\mathcal{J}_\nu(\beta x^\gamma))$ and $v(J_{\alpha, \beta, \gamma, \nu})$.
* `CompositeBessel.tendsto_rpow_neg_mul_laguerreDet_compositeBesselJ`,
  `CompositeBessel.isEquivalent_laguerreDet_compositeBesselJ_of_add_ne_zero`,
  `CompositeBessel.tendsto_rpow_neg_mul_laguerreDet_compositeBesselJ_of_add_eq_zero`,
  `CompositeBessel.isEquivalent_laguerreDet_compositeBesselJ_of_add_eq_zero`,
  `CompositeBessel.tendsto_laguerreDet_compositeBesselJ_of_add_eq_zero_of_half`,
  `CompositeBessel.isEquivalent_laguerreDet_compositeBesselJ_of_add_eq_zero_of_half`,
  `CompositeBessel.tendsto_laguerreDet_compositeBesselJ_half_nhdsGT_zero`: small-argument scaled
  limits and `Asymptotics.IsEquivalent` expansions of $v(J_{\alpha, \beta, \gamma, \nu})(x)$ as
  $x \to 0^+$ in all three regimes ($\alpha + \nu \gamma \ne 0$; $\alpha + \nu \gamma = 0$ with
  $\gamma \ne 1 / 2$; $\alpha + \nu \gamma = 0$ with $\gamma = 1 / 2$), plus the vanishing limit
  at $\alpha = 1 / 2$ for $\nu > 1 / (2 \gamma)$.
* `CompositeBessel.eventually_laguerreDet_weightedBesselJ_neg_nhdsGT_zero`,
  `CompositeBessel.exists_pos_laguerreDet_weightedBesselJ_neg`,
  `CompositeBessel.eventually_laguerreDet_weightedBesselJ_pos_nhdsGT_zero_of_lt_neg_one`,
  `CompositeBessel.counterexample_corollary_weightedBesselJ_neg_three_halves`: sign of
  $v(\mathcal{J}_\nu(\beta x^\gamma))(x)$ near $0^+$ for $\gamma \in (0, 1 / 2)$ when $\nu > -1$
  versus $\nu < -1$, together with a concrete sign-reversal witness at $\nu = -3 / 2$.

## Source correspondence

Corresponds to `ArticleKounchevRender2026Version___6__ARXIV.tex`
(`arXiv:2609.11158v1`, O. Kounchev and H. Render, *On the log-concavity of the composite Bessel
function $x^\alpha J_\nu(\beta x^\gamma)$*):

* Section 1 and Section 5 (`eqJid`, lines 159--187 and 819--848):
  `CompositeBessel.compositeBesselJ`, `CompositeBessel.weightedBesselJ`,
  `CompositeBessel.weightedBesselJ_neg`, `CompositeBessel.even_weightedBesselJ`,
  `CompositeBessel.weightedBesselJ_zero`, `CompositeBessel.analyticAt_weightedBesselJ`,
  `CompositeBessel.contDiff_weightedBesselJ`, `CompositeBessel.weightedBesselJ_eq_mul_besselJ`,
  `CompositeBessel.hasSum_weightedBesselJ`,
  `CompositeBessel.compositeBesselJ_eq_mul_weightedBesselJ`.
* Section 4 (proof of Theorem `ThmMainIB`, lines 809--813):
  `CompositeBessel.tendsto_laguerreDet_compositeBesselJ_half_nhdsGT_zero`.
* Section 5 (`PropAsym0`, `asym1`, `asym2`, `asym3`, `eqcj1`, `vuF`, lines 850--1019):
  `CompositeBessel.laguerreDet_besselJNormalized_zero`,
  `CompositeBessel.laguerreDet_weightedBesselJ_comp`,
  `CompositeBessel.laguerreDet_compositeBesselJ_eq`,
  `CompositeBessel.tendsto_rpow_neg_mul_laguerreDet_compositeBesselJ`,
  `CompositeBessel.isEquivalent_laguerreDet_compositeBesselJ_of_add_ne_zero`,
  `CompositeBessel.tendsto_rpow_neg_mul_laguerreDet_compositeBesselJ_of_add_eq_zero`,
  `CompositeBessel.isEquivalent_laguerreDet_compositeBesselJ_of_add_eq_zero`,
  `CompositeBessel.tendsto_laguerreDet_compositeBesselJ_of_add_eq_zero_of_half`,
  `CompositeBessel.isEquivalent_laguerreDet_compositeBesselJ_of_add_eq_zero_of_half`.
* Section 5 (Corollary 18, lines 1023--1027):
  `CompositeBessel.eventually_laguerreDet_weightedBesselJ_neg_nhdsGT_zero`,
  `CompositeBessel.exists_pos_laguerreDet_weightedBesselJ_neg`,
  `CompositeBessel.eventually_laguerreDet_weightedBesselJ_pos_nhdsGT_zero_of_lt_neg_one`,
  `CompositeBessel.counterexample_corollary_weightedBesselJ_neg_three_halves`.

## Formalization Notes

* In `arXiv:2609.11158v1`, Section 5, Corollary 18 (lines 1023--1027), the statement asserts that
  $v(\mathcal{J}_\nu(\beta x^\gamma))$ takes negative values near $0$ whenever $\gamma \in (0,
  1 / 2)$ under the paper's standing assumption $\nu \notin \{-1, -2, \dots\}$ (Section 1, line
  142) and $\beta, \gamma > 0$. By Proposition 17(2) (`PropAsym0`, `asym2`),
  $v(\mathcal{J}_\nu(\beta x^\gamma))(x)$ is asymptotic near $0^+$ to
  $x^{2\gamma - 2} \frac{2\gamma - 1}{\nu + 1} \frac{\gamma \beta^2}{2}$, whose sign for
  $\gamma \in (0, 1 / 2)$ matches the sign of $-(\nu + 1)^{-1}$. Thus negativity near $0^+$ holds
  when $\nu > -1$ (`CompositeBessel.eventually_laguerreDet_weightedBesselJ_neg_nhdsGT_zero` and
  `CompositeBessel.exists_pos_laguerreDet_weightedBesselJ_neg`), whereas for $\nu < -1$ with
  $\nu \notin \{-1, -2, \dots\}$ the sign reverses to strict positivity near $0^+$
  (`CompositeBessel.eventually_laguerreDet_weightedBesselJ_pos_nhdsGT_zero_of_lt_neg_one`), as
  witnessed at $\nu = -3 / 2$, $\beta = 1$, $\gamma = 1 / 4$
  (`CompositeBessel.counterexample_corollary_weightedBesselJ_neg_three_halves`).
-/

@[expose] public section

open Set Filter Asymptotics
open scoped Topology ContDiff

namespace CompositeBessel

/-! ### 1. Composite Bessel function and weighted Bessel function -/

/-- The composite Bessel function
$J_{\alpha, \beta, \gamma, \nu}(x) = x^\alpha J_\nu(\beta x^\gamma)$ for real parameters
$\alpha, \beta, \gamma, \nu$ and real argument $x$. -/
noncomputable def compositeBesselJ (α β γ ν x : ℝ) : ℝ :=
  x ^ α * Real.besselJ ν (β * x ^ γ)

/-- Definitional unfolding of `compositeBesselJ`. -/
lemma compositeBesselJ_def (α β γ ν x : ℝ) :
    compositeBesselJ α β γ ν x = x ^ α * Real.besselJ ν (β * x ^ γ) :=
  rfl

@[simp, grind =]
theorem compositeBesselJ_zero_left (β γ ν x : ℝ) :
    compositeBesselJ 0 β γ ν x = Real.besselJ ν (β * x ^ γ) := by
  rw [compositeBesselJ_def, Real.rpow_zero, one_mul]

/-- At $(\alpha, \beta, \gamma) = (0, 1, 1)$, `compositeBesselJ` reduces to `Real.besselJ`. -/
theorem compositeBesselJ_zero_one_one (ν x : ℝ) :
    compositeBesselJ 0 1 1 ν x = Real.besselJ ν x := by
  simp

/-- For $\beta > 0$, `compositeBesselJ α β γ ν` is $C^\infty$ on $(0, \infty)$. -/
theorem contDiffOn_compositeBesselJ (α : ℝ) {β : ℝ} (γ ν : ℝ) (hβ : 0 < β) :
    ContDiffOn ℝ ∞ (compositeBesselJ α β γ ν) (Ioi 0) := by
  have hfun : compositeBesselJ α β γ ν =
      fun x : ℝ ↦ x ^ α * Real.besselJ ν (β * x ^ γ) :=
    funext (compositeBesselJ_def α β γ ν)
  rw [hfun]
  have hpowα : ContDiffOn ℝ ∞ (fun x : ℝ ↦ x ^ α) (Ioi 0) := fun x (hx : 0 < x) ↦
    (contDiffAt_id.rpow_const_of_ne hx.ne').contDiffWithinAt
  have hpowγ : ContDiffOn ℝ ∞ (fun x : ℝ ↦ β * x ^ γ) (Ioi 0) := fun x (hx : 0 < x) ↦
    (contDiffAt_const.mul (contDiffAt_id.rpow_const_of_ne hx.ne')).contDiffWithinAt
  exact hpowα.mul ((Real.contDiffOn_besselJ ν).comp hpowγ fun x (hx : 0 < x) ↦
    mul_pos hβ (Real.rpow_pos_of_pos hx γ))

/-- The entire even weighted Bessel function
$\mathcal{J}_\nu(x) = \mathrm{besselJNormalized}\,\nu\,(x^2)
= \Gamma(\nu + 1)\,{}_0\tilde{F}_1(; \nu + 1; -x^2 / 4)$, agreeing with
$2^\nu \Gamma(\nu + 1) x^{-\nu} J_\nu(x)$ for $x > 0$. -/
noncomputable def weightedBesselJ (ν x : ℝ) : ℝ :=
  Real.besselJNormalized ν (x ^ 2)

/-- Definitional unfolding of `weightedBesselJ`. -/
lemma weightedBesselJ_def (ν x : ℝ) :
    weightedBesselJ ν x = Real.besselJNormalized ν (x ^ 2) :=
  rfl

@[simp, grind =]
theorem weightedBesselJ_neg (ν x : ℝ) :
    weightedBesselJ ν (-x) = weightedBesselJ ν x := by
  rw [weightedBesselJ_def, weightedBesselJ_def, neg_sq]

/-- `weightedBesselJ ν` is an even function on $\mathbb{R}$ for every $\nu \in \mathbb{R}$. -/
theorem even_weightedBesselJ (ν : ℝ) : Function.Even (weightedBesselJ ν) :=
  fun x ↦ weightedBesselJ_neg ν x

@[simp, grind =]
theorem weightedBesselJ_neg_one (x : ℝ) : weightedBesselJ (-1) x = 0 := by
  rw [weightedBesselJ_def, Real.besselJNormalized_neg_one]

private lemma complex_ne_neg_nat_of_real {ν : ℝ} (hν : ∀ k : ℕ, ν + 1 ≠ -(k : ℝ)) :
    ∀ k : ℕ, (ν : ℂ) + 1 ≠ -(k : ℂ) := by
  intro k hk
  apply hν k
  have hre := congrArg Complex.re hk
  simpa using hre

/-- Normalization `Real.besselJNormalized ν 0 = 1` whenever $\nu + 1 \notin -\mathbb{N}$. -/
theorem besselJNormalized_zero_of_ne_neg_nat {ν : ℝ} (hν : ∀ k : ℕ, ν + 1 ≠ -(k : ℝ)) :
    Real.besselJNormalized ν 0 = 1 := by
  rw [Real.besselJNormalized_eq_re, Complex.ofReal_zero,
    Complex.besselJNormalized_zero (complex_ne_neg_nat_of_real hν), Complex.one_re]

/-- Normalization `weightedBesselJ ν 0 = 1` whenever $\nu + 1 \notin -\mathbb{N}$. -/
theorem weightedBesselJ_zero {ν : ℝ} (hν : ∀ k : ℕ, ν + 1 ≠ -(k : ℝ)) :
    weightedBesselJ ν 0 = 1 := by
  rw [weightedBesselJ_def, sq, zero_mul, besselJNormalized_zero_of_ne_neg_nat hν]

@[simp, grind =]
theorem weightedBesselJ_zero_of_neg_one_lt {ν : ℝ} (hν : -1 < ν) :
    weightedBesselJ ν 0 = 1 := by
  rw [weightedBesselJ_def, sq, zero_mul, Real.besselJNormalized_zero hν]

/-- Real analyticity of `Real.besselJNormalized ν` at every $w \in \mathbb{R}$. -/
theorem analyticAt_besselJNormalized (ν w : ℝ) :
    AnalyticAt ℝ (Real.besselJNormalized ν) w := by
  have hfun : Real.besselJNormalized ν =
      fun y : ℝ ↦ Real.Gamma (ν + 1) * Real.besselJOrderReduced ν y :=
    funext (Real.besselJNormalized_def ν)
  rw [hfun]
  exact analyticAt_const.mul (Real.analyticAt_besselJOrderReduced ν w)

/-- Global $C^\infty$ smoothness of `Real.besselJNormalized ν` on $\mathbb{R}$. -/
@[fun_prop]
theorem contDiff_besselJNormalized (ν : ℝ) :
    ContDiff ℝ ∞ (Real.besselJNormalized ν) :=
  AnalyticOnNhd.contDiff fun w _ ↦ analyticAt_besselJNormalized ν w

/-- Real analyticity of `weightedBesselJ ν` at every $x \in \mathbb{R}$. -/
theorem analyticAt_weightedBesselJ (ν x : ℝ) :
    AnalyticAt ℝ (weightedBesselJ ν) x := by
  have hfun : weightedBesselJ ν = Real.besselJNormalized ν ∘ fun y : ℝ ↦ y ^ 2 :=
    funext (weightedBesselJ_def ν)
  rw [hfun]
  exact AnalyticAt.comp_of_eq (analyticAt_besselJNormalized ν (x ^ 2)) (by fun_prop) rfl

/-- Global $C^\infty$ smoothness of `weightedBesselJ ν` on $\mathbb{R}$. -/
@[fun_prop]
theorem contDiff_weightedBesselJ (ν : ℝ) : ContDiff ℝ ∞ (weightedBesselJ ν) :=
  AnalyticOnNhd.contDiff fun x _ ↦ analyticAt_weightedBesselJ ν x

/-- Positive-ray identity $\mathcal{J}_\nu(x) = 2^\nu \Gamma(\nu + 1) x^{-\nu} J_\nu(x)$ valid for
all $\nu \in \mathbb{R}$ and $x > 0$. -/
theorem weightedBesselJ_eq_mul_besselJ (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    weightedBesselJ ν x = 2 ^ ν * Real.Gamma (ν + 1) * x ^ (-ν) * Real.besselJ ν x := by
  rw [weightedBesselJ_def, Real.besselJNormalized_def, Real.besselJ_eq_rpow_mul_besselJOrderReduced,
    Real.div_rpow hx.le zero_le_two]
  have h2 : (2 : ℝ) ^ ν ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two ν).ne'
  have hxpow : x ^ (-ν) * x ^ ν = 1 := by
    rw [← Real.rpow_add hx, neg_add_cancel, Real.rpow_zero]
  calc
    Real.Gamma (ν + 1) * Real.besselJOrderReduced ν (x ^ 2)
        = (2 ^ ν / 2 ^ ν) * (x ^ (-ν) * x ^ ν) * Real.Gamma (ν + 1) *
            Real.besselJOrderReduced ν (x ^ 2) := by
          rw [div_self h2, hxpow, one_mul, one_mul]
    _ = 2 ^ ν * Real.Gamma (ν + 1) * x ^ (-ν) *
          (x ^ ν / 2 ^ ν * Real.besselJOrderReduced ν (x ^ 2)) := by ring

/-- Power-series expansion
$\mathcal{J}_\nu(x) = \sum_{k=0}^\infty \frac{\Gamma(\nu + 1) (-1)^k}{\Gamma(\nu + k + 1) k!}
(x / 2)^{2k}$ for all $\nu, x \in \mathbb{R}$. -/
theorem hasSum_weightedBesselJ (ν x : ℝ) :
    HasSum (fun k : ℕ ↦
      Real.Gamma (ν + 1) * (-1 : ℝ) ^ k / (Real.Gamma (ν + (k : ℝ) + 1) * (k.factorial : ℝ)) *
        (x / 2) ^ (2 * k))
      (weightedBesselJ ν x) := by
  have hc := Complex.reCLM.hasSum (Complex.hasSum_besselJNormalized (ν : ℂ) ((x : ℂ) ^ 2))
  have hsum : Complex.reCLM (Complex.besselJNormalized (ν : ℂ) ((x : ℂ) ^ 2)) =
      weightedBesselJ ν x := by
    rw [weightedBesselJ_def, Real.besselJNormalized_eq_re, Complex.ofReal_pow]
    rfl
  rw [hsum] at hc
  refine hc.congr_fun fun k ↦ ?_
  have hcast :
      Complex.Gamma ((ν : ℂ) + 1) / (k.factorial * Complex.Gamma ((ν : ℂ) + 1 + k)) *
          (-((x : ℂ) ^ 2) / 4) ^ k =
        ((Real.Gamma (ν + 1) * (-1 : ℝ) ^ k /
          (Real.Gamma (ν + (k : ℝ) + 1) * (k.factorial : ℝ)) *
            (x / 2) ^ (2 * k) : ℝ) : ℂ) := by
    have hG1 : Complex.Gamma ((ν : ℂ) + 1) = (Real.Gamma (ν + 1) : ℂ) := by
      rw [show (ν : ℂ) + 1 = ((ν + 1 : ℝ) : ℂ) by push_cast; ring, Complex.Gamma_ofReal]
    have hGk : Complex.Gamma ((ν : ℂ) + 1 + k) = (Real.Gamma (ν + (k : ℝ) + 1) : ℂ) := by
      rw [show (ν : ℂ) + 1 + (k : ℂ) = ((ν + (k : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
        Complex.Gamma_ofReal]
    have hpow : (-((x : ℂ) ^ 2) / 4) ^ k = (((-1 : ℝ) ^ k * (x / 2) ^ (2 * k) : ℝ) : ℂ) := by
      rw [show -((x : ℂ) ^ 2) / 4 = (((-1 : ℝ) * (x / 2) ^ 2 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_pow, mul_pow, ← pow_mul]
    rw [hG1, hGk, hpow]
    push_cast
    ring
  rw [hcast]
  exact Complex.ofReal_re _

/-- Factorization $J_{\alpha, \beta, \gamma, \nu}(x) =
\frac{\beta^\nu x^{\alpha + \nu \gamma}}{2^\nu \Gamma(\nu + 1)} \mathcal{J}_\nu(\beta x^\gamma)$
for $\beta > 0$, $x > 0$, and $\nu + 1 \notin -\mathbb{N}$. -/
theorem compositeBesselJ_eq_mul_weightedBesselJ (α : ℝ) {β : ℝ} (γ : ℝ) {ν x : ℝ}
    (hβ : 0 < β) (hx : 0 < x) (hν : ∀ k : ℕ, ν + 1 ≠ -(k : ℝ)) :
    compositeBesselJ α β γ ν x =
      β ^ ν * x ^ (α + ν * γ) / (2 ^ ν * Real.Gamma (ν + 1)) *
        weightedBesselJ ν (β * x ^ γ) := by
  have hxγ : 0 < x ^ γ := Real.rpow_pos_of_pos hx γ
  have hβx : 0 < β * x ^ γ := mul_pos hβ hxγ
  have h2 : (2 : ℝ) ^ ν ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two ν).ne'
  have hG : Real.Gamma (ν + 1) ≠ 0 := Real.Gamma_ne_zero hν
  have hβpow : β ^ ν * β ^ (-ν) = 1 := by
    rw [← Real.rpow_add hβ, add_neg_cancel, Real.rpow_zero]
  have hxpow : x ^ (α + ν * γ) * (x ^ γ) ^ (-ν) = x ^ α := by
    rw [← Real.rpow_mul hx.le, ← Real.rpow_add hx,
      show α + ν * γ + γ * (-ν) = α by ring]
  rw [compositeBesselJ_def, weightedBesselJ_eq_mul_besselJ ν hβx,
    Real.mul_rpow hβ.le hxγ.le]
  calc
    x ^ α * Real.besselJ ν (β * x ^ γ)
        = (2 ^ ν * Real.Gamma (ν + 1)) / (2 ^ ν * Real.Gamma (ν + 1)) *
            (β ^ ν * β ^ (-ν)) * (x ^ (α + ν * γ) * (x ^ γ) ^ (-ν)) *
              Real.besselJ ν (β * x ^ γ) := by
          rw [div_self (mul_ne_zero h2 hG), hβpow, hxpow, one_mul, one_mul]
    _ = β ^ ν * x ^ (α + ν * γ) / (2 ^ ν * Real.Gamma (ν + 1)) *
          (2 ^ ν * Real.Gamma (ν + 1) * (β ^ (-ν) * (x ^ γ) ^ (-ν)) *
            Real.besselJ ν (β * x ^ γ)) := by ring

/-! ### 2. Origin derivatives of `Real.besselJNormalized` and exact positive-ray identities -/

private lemma hasDerivAt_besselJNormalized_real (ν w : ℝ) :
    HasDerivAt (Real.besselJNormalized ν)
      (deriv (Complex.besselJNormalized (ν : ℂ)) (w : ℂ)).re w := by
  have hc := Complex.reCLM.hasFDerivAt.comp_hasDerivAt w
    ((Complex.differentiable_besselJNormalized (ν : ℂ) (w : ℂ)).hasDerivAt.comp_ofReal)
  exact hc.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
    dsimp only [Function.comp_apply, Complex.reCLM_apply]
    exact Real.besselJNormalized_eq_re ν y)

private lemma deriv_besselJNormalized_eq_re (ν w : ℝ) :
    deriv (Real.besselJNormalized ν) w =
      (deriv (Complex.besselJNormalized (ν : ℂ)) (w : ℂ)).re :=
  (hasDerivAt_besselJNormalized_real ν w).deriv

private lemma deriv_deriv_besselJNormalized_eq_re (ν w : ℝ) :
    deriv (deriv (Real.besselJNormalized ν)) w =
      (deriv (deriv (Complex.besselJNormalized (ν : ℂ))) (w : ℂ)).re := by
  have hd : DifferentiableAt ℂ (deriv (Complex.besselJNormalized (ν : ℂ))) (w : ℂ) :=
    (Complex.analyticAt_besselJNormalized (ν : ℂ) (w : ℂ)).deriv.differentiableAt
  have hc := Complex.reCLM.hasFDerivAt.comp_hasDerivAt w (hd.hasDerivAt.comp_ofReal)
  exact (hc.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
    dsimp only [Function.comp_apply, Complex.reCLM_apply]
    exact deriv_besselJNormalized_eq_re ν y)).deriv

/-- Real-axis second-order differential equation
$w F_\nu''(w) + (\nu + 1) F_\nu'(w) + \tfrac{1}{4} F_\nu(w) = 0$ for
$F_\nu = \mathrm{Real.besselJNormalized}\,\nu$. -/
theorem besselJNormalized_ode_real (ν w : ℝ) :
    w * deriv (deriv (Real.besselJNormalized ν)) w +
      (ν + 1) * deriv (Real.besselJNormalized ν) w +
        (1 / 4) * Real.besselJNormalized ν w = 0 := by
  have h := congrArg Complex.re (Complex.besselJNormalized_ode (ν : ℂ) (w : ℂ))
  rw [show (ν : ℂ) + 1 = ((ν + 1 : ℝ) : ℂ) by push_cast; ring,
    show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by push_cast; ring,
    Complex.add_re, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
    Complex.re_ofReal_mul, Complex.zero_re, ← deriv_deriv_besselJNormalized_eq_re,
    ← deriv_besselJNormalized_eq_re, ← Real.besselJNormalized_eq_re] at h
  exact h

/-- First derivative of `Real.besselJNormalized ν` at $0$:
$F_\nu'(0) = -(4 (\nu + 1))^{-1}$ whenever $\nu + 1 \notin -\mathbb{N}$. -/
theorem deriv_besselJNormalized_zero_real {ν : ℝ} (hν : ∀ k : ℕ, ν + 1 ≠ -(k : ℝ)) :
    deriv (Real.besselJNormalized ν) 0 = -(4 * (ν + 1))⁻¹ := by
  rw [deriv_besselJNormalized_eq_re, Complex.ofReal_zero,
    Complex.deriv_besselJNormalized_zero (complex_ne_neg_nat_of_real hν),
    show -(4 * ((ν : ℂ) + 1))⁻¹ = ((-(4 * (ν + 1))⁻¹ : ℝ) : ℂ) by push_cast; ring,
    Complex.ofReal_re]

/-- Second derivative of `Real.besselJNormalized ν` at $0$:
$F_\nu''(0) = (16 (\nu + 1) (\nu + 2))^{-1}$ whenever $\nu + 1 \notin -\mathbb{N}$. -/
theorem deriv_deriv_besselJNormalized_zero_real {ν : ℝ} (hν : ∀ k : ℕ, ν + 1 ≠ -(k : ℝ)) :
    deriv (deriv (Real.besselJNormalized ν)) 0 = (16 * (ν + 1) * (ν + 2))⁻¹ := by
  let F := Real.besselJNormalized ν
  have hF_an : AnalyticAt ℝ F 0 := analyticAt_besselJNormalized ν 0
  have hd0 : DifferentiableAt ℝ F 0 := hF_an.differentiableAt
  have hd1 : DifferentiableAt ℝ (deriv F) 0 := hF_an.deriv.differentiableAt
  have hd2 : DifferentiableAt ℝ (deriv (deriv F)) 0 := hF_an.deriv.deriv.differentiableAt
  have hlin : HasDerivAt (fun w : ℝ ↦
      w * deriv (deriv F) w + (ν + 1) * deriv F w + (1 / 4) * F w)
      ((1 * deriv (deriv F) 0 + 0 * deriv (deriv (deriv F)) 0) +
        (ν + 1) * deriv (deriv F) 0 + (1 / 4) * deriv F 0) 0 :=
    (((hasDerivAt_id 0).mul hd2.hasDerivAt).add
      (hd1.hasDerivAt.const_mul (ν + 1))).add (hd0.hasDerivAt.const_mul (1 / 4))
  have hzero : HasDerivAt (fun w : ℝ ↦
      w * deriv (deriv F) w + (ν + 1) * deriv F w + (1 / 4) * F w) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun w ↦ besselJNormalized_ode_real ν w)
  have heq : (1 * deriv (deriv F) 0 + 0 * deriv (deriv (deriv F)) 0) +
      (ν + 1) * deriv (deriv F) 0 + (1 / 4) * deriv F 0 = 0 :=
    hlin.unique hzero
  have hν1 : ν + 1 ≠ 0 := by simpa using hν 0
  have hν2 : ν + 2 ≠ 0 := by
    intro h2
    apply hν 1
    push_cast
    linarith
  change deriv (deriv F) 0 = (16 * (ν + 1) * (ν + 2))⁻¹
  have hdF0 : deriv F 0 = -(4 * (ν + 1))⁻¹ := deriv_besselJNormalized_zero_real hν
  have h16 : (1 / 4 : ℝ) * -(4 * (ν + 1))⁻¹ = -(16 * (ν + 1))⁻¹ := by
    field_simp [hν1]
    ring
  rw [hdF0, h16] at heq
  have hmul : (ν + 2) * deriv (deriv F) 0 = (16 * (ν + 1))⁻¹ := by linarith
  calc
    deriv (deriv F) 0 = (ν + 2)⁻¹ * ((ν + 2) * deriv (deriv F) 0) := by field_simp [hν2]
    _ = (ν + 2)⁻¹ * (16 * (ν + 1))⁻¹ := by rw [hmul]
    _ = (16 * (ν + 1) * (ν + 2))⁻¹ := by field_simp [hν1, hν2]

/-- Laguerre determinant of `Real.besselJNormalized ν` at $0$:
$v(F_\nu)(0) = (16 (\nu + 1)^2 (\nu + 2))^{-1}$ whenever $\nu + 1 \notin -\mathbb{N}$. -/
theorem laguerreDet_besselJNormalized_zero {ν : ℝ} (hν : ∀ k : ℕ, ν + 1 ≠ -(k : ℝ)) :
    laguerreDet (Real.besselJNormalized ν) 0 = (16 * (ν + 1) ^ 2 * (ν + 2))⁻¹ := by
  have hν1 : ν + 1 ≠ 0 := by simpa using hν 0
  have hν2 : ν + 2 ≠ 0 := by
    intro h2
    apply hν 1
    push_cast
    linarith
  rw [laguerreDet_def, besselJNormalized_zero_of_ne_neg_nat hν,
    deriv_besselJNormalized_zero_real hν, deriv_deriv_besselJNormalized_zero_real hν]
  field_simp [hν1, hν2]
  ring

private lemma continuous_deriv_besselJNormalized (ν : ℝ) :
    Continuous (deriv (Real.besselJNormalized ν)) :=
  continuous_iff_continuousAt.mpr fun w ↦ (analyticAt_besselJNormalized ν w).deriv.continuousAt

private lemma continuous_laguerreDet_besselJNormalized (ν : ℝ) :
    Continuous (laguerreDet (Real.besselJNormalized ν)) := by
  have h0 : Continuous (Real.besselJNormalized ν) := (contDiff_besselJNormalized ν).continuous
  have h1 : Continuous (deriv (Real.besselJNormalized ν)) := continuous_deriv_besselJNormalized ν
  have h2 : Continuous (deriv (deriv (Real.besselJNormalized ν))) :=
    continuous_iff_continuousAt.mpr fun w ↦
      (analyticAt_besselJNormalized ν w).deriv.deriv.continuousAt
  have hfun : laguerreDet (Real.besselJNormalized ν) = fun w ↦
      deriv (Real.besselJNormalized ν) w ^ 2 -
        deriv (deriv (Real.besselJNormalized ν)) w * Real.besselJNormalized ν w :=
    funext (laguerreDet_def (Real.besselJNormalized ν))
  rw [hfun]
  exact (h1.pow 2).sub (h2.mul h0)

/-- Exact positive-ray formula for $v(\mathcal{J}_\nu(\beta t^\gamma))(x)$ expressed via
$F_\nu = \mathrm{Real.besselJNormalized}\,\nu$ at $w(x) = \beta^2 x^{2\gamma}$ for $x > 0$. -/
theorem laguerreDet_weightedBesselJ_comp (β γ ν : ℝ) {x : ℝ} (hx : 0 < x) :
    laguerreDet (fun t ↦ weightedBesselJ ν (β * t ^ γ)) x =
      4 * γ ^ 2 * β ^ 4 * x ^ (4 * γ - 2) *
          laguerreDet (Real.besselJNormalized ν) (β ^ 2 * x ^ (2 * γ)) -
        2 * γ * (2 * γ - 1) * β ^ 2 * x ^ (2 * γ - 2) *
          deriv (Real.besselJNormalized ν) (β ^ 2 * x ^ (2 * γ)) *
            Real.besselJNormalized ν (β ^ 2 * x ^ (2 * γ)) := by
  let φ : ℝ → ℝ := fun t ↦ β ^ 2 * t ^ (2 * γ)
  have heq : EqOn (fun t ↦ weightedBesselJ ν (β * t ^ γ))
      (fun t ↦ Real.besselJNormalized ν (φ t)) (Ioi 0) := by
    intro t (ht : 0 < t)
    dsimp only [φ]
    rw [weightedBesselJ_def]
    congr 1
    rw [mul_pow, ← Real.rpow_natCast (t ^ γ) 2, ← Real.rpow_mul ht.le]
    ring_nf
  have hφ_c2 : ContDiffAt ℝ 2 φ x :=
    contDiffAt_const.mul (contDiffAt_id.rpow_const_of_ne hx.ne')
  have hF_c2 : ContDiffAt ℝ 2 (Real.besselJNormalized ν) (φ x) :=
    ((contDiff_besselJNormalized ν).contDiffAt).of_le (by simp)
  have hdφ : deriv φ = fun y ↦ β ^ 2 * ((2 * γ) * y ^ (2 * γ - 1)) := by
    ext y
    dsimp only [φ]
    rw [deriv_const_mul_field, Real.deriv_rpow_const']
  have hddφ : deriv (deriv φ) x = 2 * γ * (2 * γ - 1) * β ^ 2 * x ^ (2 * γ - 2) := by
    rw [hdφ, deriv_const_mul_field, deriv_const_mul_field, Real.deriv_rpow_const]
    ring_nf
  have hsqφ : deriv φ x ^ 2 = 4 * γ ^ 2 * β ^ 4 * x ^ (4 * γ - 2) := by
    rw [hdφ]
    have hxsq : (x ^ (2 * γ - 1)) ^ 2 = x ^ (4 * γ - 2) := by
      rw [← Real.rpow_natCast (x ^ (2 * γ - 1)) 2, ← Real.rpow_mul hx.le]
      ring_nf
    calc
      (β ^ 2 * (2 * γ * x ^ (2 * γ - 1))) ^ 2
          = 4 * γ ^ 2 * β ^ 4 * (x ^ (2 * γ - 1)) ^ 2 := by ring
      _ = 4 * γ ^ 2 * β ^ 4 * x ^ (4 * γ - 2) := by rw [hxsq]
  rw [heq.laguerreDet_eq isOpen_Ioi hx, laguerreDet_comp_fun_of_contDiffAt hF_c2 hφ_c2,
    hsqφ, hddφ]

/-- Factored form $v(\mathcal{J}_\nu(\beta t^\gamma))(x) = x^{2\gamma - 2} R(x)$ on $(0, \infty)$
for $x > 0$. -/
theorem laguerreDet_weightedBesselJ_comp_eq_rpow_mul (β γ ν : ℝ) {x : ℝ} (hx : 0 < x) :
    laguerreDet (fun t ↦ weightedBesselJ ν (β * t ^ γ)) x =
      x ^ (2 * γ - 2) *
        (4 * γ ^ 2 * β ^ 4 * x ^ (2 * γ) *
            laguerreDet (Real.besselJNormalized ν) (β ^ 2 * x ^ (2 * γ)) -
          2 * γ * (2 * γ - 1) * β ^ 2 *
            deriv (Real.besselJNormalized ν) (β ^ 2 * x ^ (2 * γ)) *
              Real.besselJNormalized ν (β ^ 2 * x ^ (2 * γ))) := by
  have hxpow : x ^ (4 * γ - 2) = x ^ (2 * γ - 2) * x ^ (2 * γ) := by
    rw [← Real.rpow_add hx]
    ring_nf
  rw [laguerreDet_weightedBesselJ_comp β γ ν hx, hxpow]
  ring

/-- Exact positive-ray decomposition of $v(J_{\alpha, \beta, \gamma, \nu})(x)$ in terms of
$\mathcal{J}_\nu(\beta x^\gamma)$ and $v(\mathcal{J}_\nu(\beta t^\gamma))(x)$ for $\beta > 0$,
$x > 0$, and $\nu + 1 \notin -\mathbb{N}$. -/
theorem laguerreDet_compositeBesselJ_eq (α : ℝ) {β : ℝ} (γ : ℝ) {ν x : ℝ}
    (hβ : 0 < β) (hx : 0 < x) (hν : ∀ k : ℕ, ν + 1 ≠ -(k : ℝ)) :
    laguerreDet (compositeBesselJ α β γ ν) x =
      (β ^ (2 * ν) / (2 ^ (2 * ν) * Real.Gamma (ν + 1) ^ 2)) *
        ((α + ν * γ) * x ^ (2 * α + 2 * ν * γ - 2) * weightedBesselJ ν (β * x ^ γ) ^ 2 +
          x ^ (2 * α + 2 * ν * γ) *
            laguerreDet (fun t ↦ weightedBesselJ ν (β * t ^ γ)) x) := by
  let c : ℝ := β ^ ν / (2 ^ ν * Real.Gamma (ν + 1))
  have heq : EqOn (compositeBesselJ α β γ ν)
      (fun t ↦ c * (t ^ (α + ν * γ) * weightedBesselJ ν (β * t ^ γ))) (Ioi 0) := by
    intro t (ht : 0 < t)
    rw [compositeBesselJ_eq_mul_weightedBesselJ α γ hβ ht hν]
    dsimp only [c]
    ring
  have hf_c2 : ContDiffAt ℝ 2 (fun t : ℝ ↦ t ^ (α + ν * γ)) x :=
    contDiffAt_id.rpow_const_of_ne hx.ne'
  have hg_c2 : ContDiffAt ℝ 2 (fun t : ℝ ↦ weightedBesselJ ν (β * t ^ γ)) x :=
    (((contDiff_weightedBesselJ ν).contDiffAt).of_le (by simp)).comp x
      (contDiffAt_const.mul (contDiffAt_id.rpow_const_of_ne hx.ne'))
  have hc_sq : c ^ 2 = β ^ (2 * ν) / (2 ^ (2 * ν) * Real.Gamma (ν + 1) ^ 2) := by
    dsimp only [c]
    rw [div_pow, mul_pow, ← Real.rpow_natCast (β ^ ν) 2, ← Real.rpow_mul hβ.le,
      ← Real.rpow_natCast (2 ^ ν) 2, ← Real.rpow_mul zero_le_two]
    ring_nf
  have hx_sq : (x ^ (α + ν * γ)) ^ 2 = x ^ (2 * α + 2 * ν * γ) := by
    rw [← Real.rpow_natCast (x ^ (α + ν * γ)) 2, ← Real.rpow_mul hx.le]
    ring_nf
  rw [heq.laguerreDet_eq isOpen_Ioi hx, laguerreDet_const_mul,
    laguerreDet_mul_of_contDiffAt hf_c2 hg_c2, laguerreDet_rpow (α + ν * γ) hx,
    hc_sq, hx_sq, show 2 * (α + ν * γ) - 2 = 2 * α + 2 * ν * γ - 2 by ring]

/-! ### 3. Small-argument asymptotics of `laguerreDet (compositeBesselJ α β γ ν)` -/

private lemma tendsto_rpow_nhdsGT_zero {p : ℝ} (hp : 0 < p) :
    Tendsto (fun x : ℝ ↦ x ^ p) (𝓝[>] 0) (𝓝 0) := by
  have hcont : ContinuousAt (fun x : ℝ ↦ x ^ p) 0 :=
    Real.continuousAt_rpow_const 0 p (Or.inr hp.le)
  simpa [Real.zero_rpow hp.ne'] using hcont.tendsto.mono_left nhdsWithin_le_nhds

private lemma tendsto_mul_rpow_nhdsGT_zero (c : ℝ) {p : ℝ} (hp : 0 < p) :
    Tendsto (fun x : ℝ ↦ c * x ^ p) (𝓝[>] 0) (𝓝 0) := by
  simpa using tendsto_const_nhds.mul (tendsto_rpow_nhdsGT_zero hp)

private lemma isEquivalent_rpow_mul_const_of_tendsto {u : ℝ → ℝ} {p c : ℝ}
    (ht : Tendsto (fun x ↦ x ^ (-p) * u x) (𝓝[>] 0) (𝓝 c)) (hc : c ≠ 0) :
    u ~[𝓝[>] (0 : ℝ)] fun x ↦ x ^ p * c := by
  refine isEquivalent_of_tendsto_one ?_
  have hdiv : Tendsto (fun x ↦ (x ^ (-p) * u x) / c) (𝓝[>] 0) (𝓝 1) := by
    simpa [div_self hc] using ht.div_const c
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  have hx_ne : x ^ p ≠ 0 := (Real.rpow_pos_of_pos hx p).ne'
  have hx_inv : x ^ (-p) * x ^ p = 1 := by
    rw [← Real.rpow_add hx, neg_add_cancel, Real.rpow_zero]
  change (x ^ (-p) * u x) / c = u x / (x ^ p * c)
  field_simp [hc, hx_ne]
  linear_combination u x * hx_inv

/-- Scaled right-hand limit at $0$ of $v(\mathcal{J}_\nu(\beta t^\gamma))(x)$ for $\gamma > 0$
and $\nu + 1 \notin -\mathbb{N}$:
$\lim_{x \to 0^+} x^{-(2\gamma - 2)} v(\mathcal{J}_\nu(\beta t^\gamma))(x)
= \frac{2\gamma - 1}{\nu + 1} \frac{\gamma \beta^2}{2}$. -/
theorem tendsto_rpow_neg_mul_laguerreDet_weightedBesselJ (β : ℝ) {γ ν : ℝ}
    (hγ : 0 < γ) (hν : ∀ k : ℕ, ν + 1 ≠ -(k : ℝ)) :
    Tendsto (fun x ↦ x ^ (-(2 * γ - 2)) *
        laguerreDet (fun t ↦ weightedBesselJ ν (β * t ^ γ)) x)
      (𝓝[>] 0) (𝓝 (((2 * γ - 1) / (ν + 1)) * (γ * β ^ 2 / 2))) := by
  let F := Real.besselJNormalized ν
  let w : ℝ → ℝ := fun x ↦ β ^ 2 * x ^ (2 * γ)
  have hw : Tendsto w (𝓝[>] 0) (𝓝 0) :=
    tendsto_mul_rpow_nhdsGT_zero (β ^ 2) (by positivity)
  have hF0 : Tendsto (fun x ↦ F (w x)) (𝓝[>] 0) (𝓝 1) := by
    rw [← besselJNormalized_zero_of_ne_neg_nat hν]
    exact (((contDiff_besselJNormalized ν).continuous.tendsto 0).comp hw)
  have hdF0 : Tendsto (fun x ↦ deriv F (w x)) (𝓝[>] 0) (𝓝 (-(4 * (ν + 1))⁻¹)) := by
    rw [← deriv_besselJNormalized_zero_real hν]
    exact (((continuous_deriv_besselJNormalized ν).tendsto 0).comp hw)
  have hvF0 : Tendsto (fun x ↦ laguerreDet F (w x)) (𝓝[>] 0)
      (𝓝 ((16 * (ν + 1) ^ 2 * (ν + 2))⁻¹)) := by
    rw [← laguerreDet_besselJNormalized_zero hν]
    exact (((continuous_laguerreDet_besselJNormalized ν).tendsto 0).comp hw)
  have ht1 : Tendsto (fun x ↦ 4 * γ ^ 2 * β ^ 4 * x ^ (2 * γ) * laguerreDet F (w x))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using
      ((tendsto_const_nhds.mul (tendsto_rpow_nhdsGT_zero (by positivity : 0 < 2 * γ))).mul hvF0)
  have ht2 : Tendsto (fun x ↦ 2 * γ * (2 * γ - 1) * β ^ 2 * deriv F (w x) * F (w x))
      (𝓝[>] 0) (𝓝 (2 * γ * (2 * γ - 1) * β ^ 2 * (-(4 * (ν + 1))⁻¹) * 1)) :=
    (tendsto_const_nhds.mul hdF0).mul hF0
  have hν1 : ν + 1 ≠ 0 := by simpa using hν 0
  have hlim_eq : 0 - 2 * γ * (2 * γ - 1) * β ^ 2 * (-(4 * (ν + 1))⁻¹) * 1 =
      ((2 * γ - 1) / (ν + 1)) * (γ * β ^ 2 / 2) := by
    field_simp [hν1]
    ring
  have hsub := ht1.sub ht2
  rw [hlim_eq] at hsub
  refine hsub.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  rw [laguerreDet_weightedBesselJ_comp_eq_rpow_mul β γ ν hx, ← mul_assoc,
    ← Real.rpow_add hx, neg_add_cancel, Real.rpow_zero, one_mul]

/-- Scaled small-argument limit of $v(J_{\alpha, \beta, \gamma, \nu})(x)$ as $x \to 0^+$ for
$\beta > 0$, $\gamma > 0$, and $\nu + 1 \notin -\mathbb{N}$:
$\lim_{x \to 0^+} x^{-(2\alpha + 2\nu\gamma - 2)} v(J_{\alpha, \beta, \gamma, \nu})(x)
= \frac{(\alpha + \nu \gamma) \beta^{2\nu}}{2^{2\nu} \Gamma(\nu + 1)^2}$. -/
theorem tendsto_rpow_neg_mul_laguerreDet_compositeBesselJ (α : ℝ) {β γ ν : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hν : ∀ k : ℕ, ν + 1 ≠ -(k : ℝ)) :
    Tendsto (fun x ↦ x ^ (-(2 * α + 2 * ν * γ - 2)) *
        laguerreDet (compositeBesselJ α β γ ν) x)
      (𝓝[>] 0) (𝓝 (((α + ν * γ) * β ^ (2 * ν)) / (2 ^ (2 * ν) * Real.Gamma (ν + 1) ^ 2))) := by
  have hwJ : Tendsto (fun x ↦ weightedBesselJ ν (β * x ^ γ)) (𝓝[>] 0) (𝓝 1) := by
    have hinner : Tendsto (fun x : ℝ ↦ β * x ^ γ) (𝓝[>] 0) (𝓝 0) :=
      tendsto_mul_rpow_nhdsGT_zero β hγ
    rw [← weightedBesselJ_zero hν]
    exact (((contDiff_weightedBesselJ ν).continuous.tendsto 0).comp hinner)
  have hrem : Tendsto (fun x ↦ x ^ (2 * γ) *
      (x ^ (-(2 * γ - 2)) * laguerreDet (fun t ↦ weightedBesselJ ν (β * t ^ γ)) x))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_rpow_nhdsGT_zero (by positivity : 0 < 2 * γ)).mul
      (tendsto_rpow_neg_mul_laguerreDet_weightedBesselJ β hγ hν)
  have hcomb : Tendsto (fun x ↦
      (β ^ (2 * ν) / (2 ^ (2 * ν) * Real.Gamma (ν + 1) ^ 2)) *
        ((α + ν * γ) * weightedBesselJ ν (β * x ^ γ) ^ 2 +
          x ^ (2 * γ) * (x ^ (-(2 * γ - 2)) *
            laguerreDet (fun t ↦ weightedBesselJ ν (β * t ^ γ)) x)))
      (𝓝[>] 0)
      (𝓝 ((β ^ (2 * ν) / (2 ^ (2 * ν) * Real.Gamma (ν + 1) ^ 2)) *
        ((α + ν * γ) * 1 ^ 2 + 0))) :=
    tendsto_const_nhds.mul ((tendsto_const_nhds.mul (hwJ.pow 2)).add hrem)
  have hlim_eq : (β ^ (2 * ν) / (2 ^ (2 * ν) * Real.Gamma (ν + 1) ^ 2)) *
      ((α + ν * γ) * 1 ^ 2 + 0) =
      ((α + ν * γ) * β ^ (2 * ν)) / (2 ^ (2 * ν) * Real.Gamma (ν + 1) ^ 2) := by ring
  rw [hlim_eq] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  rw [laguerreDet_compositeBesselJ_eq α γ hβ hx hν]
  have hp1 : x ^ (-(2 * α + 2 * ν * γ - 2)) * x ^ (2 * α + 2 * ν * γ - 2) = 1 := by
    rw [← Real.rpow_add hx, neg_add_cancel, Real.rpow_zero]
  have hp2 : x ^ (-(2 * α + 2 * ν * γ - 2)) * x ^ (2 * α + 2 * ν * γ) =
      x ^ (2 * γ) * x ^ (-(2 * γ - 2)) := by
    rw [← Real.rpow_add hx, ← Real.rpow_add hx]
    ring_nf
  calc
    (β ^ (2 * ν) / (2 ^ (2 * ν) * Real.Gamma (ν + 1) ^ 2)) *
        ((α + ν * γ) * weightedBesselJ ν (β * x ^ γ) ^ 2 +
          x ^ (2 * γ) * (x ^ (-(2 * γ - 2)) *
            laguerreDet (fun t ↦ weightedBesselJ ν (β * t ^ γ)) x))
        = (β ^ (2 * ν) / (2 ^ (2 * ν) * Real.Gamma (ν + 1) ^ 2)) *
            ((α + ν * γ) * (x ^ (-(2 * α + 2 * ν * γ - 2)) * x ^ (2 * α + 2 * ν * γ - 2)) *
                weightedBesselJ ν (β * x ^ γ) ^ 2 +
              (x ^ (-(2 * α + 2 * ν * γ - 2)) * x ^ (2 * α + 2 * ν * γ)) *
                laguerreDet (fun t ↦ weightedBesselJ ν (β * t ^ γ)) x) := by
          rw [hp1, hp2]
          ring
    _ = x ^ (-(2 * α + 2 * ν * γ - 2)) *
          ((β ^ (2 * ν) / (2 ^ (2 * ν) * Real.Gamma (ν + 1) ^ 2)) *
            ((α + ν * γ) * x ^ (2 * α + 2 * ν * γ - 2) * weightedBesselJ ν (β * x ^ γ) ^ 2 +
              x ^ (2 * α + 2 * ν * γ) *
                laguerreDet (fun t ↦ weightedBesselJ ν (β * t ^ γ)) x)) := by ring

/-- Small-argument asymptotic equivalence of $v(J_{\alpha, \beta, \gamma, \nu})(x)$ as $x \to 0^+$
when $\beta > 0$, $\gamma > 0$, $\nu + 1 \notin -\mathbb{N}$, and $\alpha + \nu \gamma \ne 0$:
$$v(J_{\alpha, \beta, \gamma, \nu})(x) \sim x^{2\alpha + 2\nu\gamma - 2}
\frac{(\alpha + \nu \gamma) \beta^{2\nu}}{2^{2\nu} \Gamma(\nu + 1)^2}.$$ -/
theorem isEquivalent_laguerreDet_compositeBesselJ_of_add_ne_zero {α β γ ν : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hν : ∀ k : ℕ, ν + 1 ≠ -(k : ℝ)) (hα : α + ν * γ ≠ 0) :
    laguerreDet (compositeBesselJ α β γ ν) ~[𝓝[>] (0 : ℝ)]
      fun x ↦ x ^ (2 * α + 2 * ν * γ - 2) *
        (((α + ν * γ) * β ^ (2 * ν)) / (2 ^ (2 * ν) * Real.Gamma (ν + 1) ^ 2)) := by
  refine isEquivalent_rpow_mul_const_of_tendsto
    (tendsto_rpow_neg_mul_laguerreDet_compositeBesselJ α hβ hγ hν) ?_
  have hβpow : β ^ (2 * ν) ≠ 0 := (Real.rpow_pos_of_pos hβ (2 * ν)).ne'
  have h2pow : (2 : ℝ) ^ (2 * ν) ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two (2 * ν)).ne'
  have hG : Real.Gamma (ν + 1) ^ 2 ≠ 0 := pow_ne_zero 2 (Real.Gamma_ne_zero hν)
  exact div_ne_zero (mul_ne_zero hα hβpow) (mul_ne_zero h2pow hG)

/-- Scaled small-argument limit of $v(J_{\alpha, \beta, \gamma, \nu})(x)$ as $x \to 0^+$ when
$\beta > 0$, $\gamma > 0$, $\nu + 1 \notin -\mathbb{N}$, and $\alpha + \nu \gamma = 0$:
$$\lim_{x \to 0^+} x^{-(2\gamma - 2)} v(J_{\alpha, \beta, \gamma, \nu})(x)
= \frac{2\gamma - 1}{\nu + 1} \frac{\gamma \beta^{2\nu + 2}}{2^{2\nu + 1} \Gamma(\nu + 1)^2}.$$ -/
theorem tendsto_rpow_neg_mul_laguerreDet_compositeBesselJ_of_add_eq_zero {α β γ ν : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hν : ∀ k : ℕ, ν + 1 ≠ -(k : ℝ)) (hα : α + ν * γ = 0) :
    Tendsto (fun x ↦ x ^ (-(2 * γ - 2)) * laguerreDet (compositeBesselJ α β γ ν) x)
      (𝓝[>] 0)
      (𝓝 (((2 * γ - 1) / (ν + 1)) *
        ((γ * β ^ (2 * ν + 2)) / (2 ^ (2 * ν + 1) * Real.Gamma (ν + 1) ^ 2)))) := by
  have ht := (tendsto_const_nhds (x := β ^ (2 * ν) / (2 ^ (2 * ν) * Real.Gamma (ν + 1) ^ 2))).mul
    (tendsto_rpow_neg_mul_laguerreDet_weightedBesselJ β hγ hν)
  have hlim_eq : (β ^ (2 * ν) / (2 ^ (2 * ν) * Real.Gamma (ν + 1) ^ 2)) *
      (((2 * γ - 1) / (ν + 1)) * (γ * β ^ 2 / 2)) =
      ((2 * γ - 1) / (ν + 1)) *
        ((γ * β ^ (2 * ν + 2)) / (2 ^ (2 * ν + 1) * Real.Gamma (ν + 1) ^ 2)) := by
    have hβpow : β ^ (2 * ν + 2) = β ^ (2 * ν) * β ^ 2 := by
      rw [Real.rpow_add hβ, Real.rpow_ofNat]
    have h2pow : (2 : ℝ) ^ (2 * ν + 1) = (2 : ℝ) ^ (2 * ν) * 2 :=
      Real.rpow_add_one two_ne_zero (2 * ν)
    rw [hβpow, h2pow]
    ring
  rw [hlim_eq] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  rw [laguerreDet_compositeBesselJ_eq α γ hβ hx hν, hα, zero_mul, zero_mul, zero_add,
    show 2 * α + 2 * ν * γ = 2 * (α + ν * γ) by ring, hα, mul_zero, Real.rpow_zero, one_mul]
  ring

/-- Small-argument asymptotic equivalence of $v(J_{\alpha, \beta, \gamma, \nu})(x)$ as $x \to 0^+$
when $\beta > 0$, $\gamma > 0$, $\nu + 1 \notin -\mathbb{N}$, $\alpha + \nu \gamma = 0$, and
$\gamma \ne 1 / 2$:
$$v(J_{\alpha, \beta, \gamma, \nu})(x) \sim x^{2\gamma - 2}
\frac{2\gamma - 1}{\nu + 1} \frac{\gamma \beta^{2\nu + 2}}{2^{2\nu + 1} \Gamma(\nu + 1)^2}.$$ -/
theorem isEquivalent_laguerreDet_compositeBesselJ_of_add_eq_zero {α β γ ν : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hν : ∀ k : ℕ, ν + 1 ≠ -(k : ℝ))
    (hα : α + ν * γ = 0) (hγ_ne : γ ≠ 1 / 2) :
    laguerreDet (compositeBesselJ α β γ ν) ~[𝓝[>] (0 : ℝ)]
      fun x ↦ x ^ (2 * γ - 2) *
        (((2 * γ - 1) / (ν + 1)) *
          ((γ * β ^ (2 * ν + 2)) / (2 ^ (2 * ν + 1) * Real.Gamma (ν + 1) ^ 2))) := by
  refine isEquivalent_rpow_mul_const_of_tendsto
    (tendsto_rpow_neg_mul_laguerreDet_compositeBesselJ_of_add_eq_zero hβ hγ hν hα) ?_
  have h2γ : 2 * γ - 1 ≠ 0 := fun h ↦ hγ_ne (by linarith)
  have hν1 : ν + 1 ≠ 0 := by simpa using hν 0
  have hβpow : β ^ (2 * ν + 2) ≠ 0 := (Real.rpow_pos_of_pos hβ (2 * ν + 2)).ne'
  have h2pow : (2 : ℝ) ^ (2 * ν + 1) ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two (2 * ν + 1)).ne'
  have hG : Real.Gamma (ν + 1) ^ 2 ≠ 0 := pow_ne_zero 2 (Real.Gamma_ne_zero hν)
  exact mul_ne_zero (div_ne_zero h2γ hν1)
    (div_ne_zero (mul_ne_zero hγ.ne' hβpow) (mul_ne_zero h2pow hG))

/-- Right-hand limit at $0$ of $v(J_{\alpha, \beta, \gamma, \nu})(x)$ when $\beta > 0$,
$\nu + 1 \notin -\mathbb{N}$, $\alpha + \nu \gamma = 0$, and $\gamma = 1 / 2$:
$$\lim_{x \to 0^+} v(J_{\alpha, \beta, \gamma, \nu})(x)
= \frac{1}{(\nu + 1)^2 (\nu + 2)} \frac{\beta^{2\nu + 4}}{2^{2\nu + 4} \Gamma(\nu + 1)^2}.$$ -/
theorem tendsto_laguerreDet_compositeBesselJ_of_add_eq_zero_of_half {α β γ ν : ℝ}
    (hβ : 0 < β) (hν : ∀ k : ℕ, ν + 1 ≠ -(k : ℝ))
    (hα : α + ν * γ = 0) (hγ_half : γ = 1 / 2) :
    Tendsto (laguerreDet (compositeBesselJ α β γ ν))
      (𝓝[>] 0)
      (𝓝 ((1 / ((ν + 1) ^ 2 * (ν + 2))) *
        (β ^ (2 * ν + 4) / (2 ^ (2 * ν + 4) * Real.Gamma (ν + 1) ^ 2)))) := by
  have hw : Tendsto (fun x : ℝ ↦ β ^ 2 * x) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.rpow_one] using tendsto_mul_rpow_nhdsGT_zero (β ^ 2) zero_lt_one
  have hvF0 : Tendsto (fun x ↦ laguerreDet (Real.besselJNormalized ν) (β ^ 2 * x))
      (𝓝[>] 0) (𝓝 ((16 * (ν + 1) ^ 2 * (ν + 2))⁻¹)) := by
    rw [← laguerreDet_besselJNormalized_zero hν]
    exact (((continuous_laguerreDet_besselJNormalized ν).tendsto 0).comp hw)
  have ht := (tendsto_const_nhds (x :=
      (β ^ (2 * ν) / (2 ^ (2 * ν) * Real.Gamma (ν + 1) ^ 2)) * β ^ 4)).mul hvF0
  have hlim_eq : ((β ^ (2 * ν) / (2 ^ (2 * ν) * Real.Gamma (ν + 1) ^ 2)) * β ^ 4) *
      (16 * (ν + 1) ^ 2 * (ν + 2))⁻¹ =
      (1 / ((ν + 1) ^ 2 * (ν + 2))) *
        (β ^ (2 * ν + 4) / (2 ^ (2 * ν + 4) * Real.Gamma (ν + 1) ^ 2)) := by
    have hν1 : ν + 1 ≠ 0 := by simpa using hν 0
    have hν2 : ν + 2 ≠ 0 := by
      intro h2
      apply hν 1
      push_cast
      linarith
    have h2pow_ne : (2 : ℝ) ^ (2 * ν) ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two (2 * ν)).ne'
    have hG : Real.Gamma (ν + 1) ^ 2 ≠ 0 := pow_ne_zero 2 (Real.Gamma_ne_zero hν)
    have hβpow : β ^ (2 * ν + 4) = β ^ (2 * ν) * β ^ 4 := by
      rw [Real.rpow_add hβ, Real.rpow_ofNat]
    have h2pow : (2 : ℝ) ^ (2 * ν + 4) = (2 : ℝ) ^ (2 * ν) * 16 := by
      rw [Real.rpow_add zero_lt_two, show (2 : ℝ) ^ (4 : ℝ) = 16 by norm_num]
    rw [hβpow, h2pow]
    field_simp [hν1, hν2, h2pow_ne, hG]
  rw [hlim_eq] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  rw [laguerreDet_compositeBesselJ_eq α γ hβ hx hν, hα, zero_mul, zero_mul, zero_add,
    show 2 * α + 2 * ν * γ = 2 * (α + ν * γ) by ring, hα, mul_zero, Real.rpow_zero, one_mul,
    laguerreDet_weightedBesselJ_comp β γ ν hx, hγ_half,
    show (4 : ℝ) * (1 / 2) ^ 2 = 1 by norm_num,
    show (4 : ℝ) * (1 / 2) - 2 = 0 by norm_num,
    show (2 : ℝ) * (1 / 2) = 1 by norm_num,
    sub_self, Real.rpow_zero, Real.rpow_one]
  ring

/-- Small-argument asymptotic equivalence of $v(J_{\alpha, \beta, \gamma, \nu})(x)$ as $x \to 0^+$
when $\beta > 0$, $\nu + 1 \notin -\mathbb{N}$, $\alpha + \nu \gamma = 0$, and $\gamma = 1 / 2$:
$$v(J_{\alpha, \beta, \gamma, \nu})(x) \sim
\frac{1}{(\nu + 1)^2 (\nu + 2)} \frac{\beta^{2\nu + 4}}{2^{2\nu + 4} \Gamma(\nu + 1)^2}.$$ -/
theorem isEquivalent_laguerreDet_compositeBesselJ_of_add_eq_zero_of_half {α β γ ν : ℝ}
    (hβ : 0 < β) (hν : ∀ k : ℕ, ν + 1 ≠ -(k : ℝ))
    (hα : α + ν * γ = 0) (hγ_half : γ = 1 / 2) :
    laguerreDet (compositeBesselJ α β γ ν) ~[𝓝[>] (0 : ℝ)]
      fun _ ↦ (1 / ((ν + 1) ^ 2 * (ν + 2))) *
        (β ^ (2 * ν + 4) / (2 ^ (2 * ν + 4) * Real.Gamma (ν + 1) ^ 2)) := by
  have hν1 : ν + 1 ≠ 0 := by simpa using hν 0
  have hν2 : ν + 2 ≠ 0 := by
    intro h2
    apply hν 1
    push_cast
    linarith
  have hβpow : β ^ (2 * ν + 4) ≠ 0 := (Real.rpow_pos_of_pos hβ (2 * ν + 4)).ne'
  have h2pow : (2 : ℝ) ^ (2 * ν + 4) ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two (2 * ν + 4)).ne'
  have hG : Real.Gamma (ν + 1) ^ 2 ≠ 0 := pow_ne_zero 2 (Real.Gamma_ne_zero hν)
  have hc : (1 / ((ν + 1) ^ 2 * (ν + 2))) *
      (β ^ (2 * ν + 4) / (2 ^ (2 * ν + 4) * Real.Gamma (ν + 1) ^ 2)) ≠ 0 :=
    mul_ne_zero (one_div_ne_zero (mul_ne_zero (pow_ne_zero 2 hν1) hν2))
      (div_ne_zero hβpow (mul_ne_zero h2pow hG))
  exact (isEquivalent_const_iff_tendsto hc).mpr
    (tendsto_laguerreDet_compositeBesselJ_of_add_eq_zero_of_half hβ hν hα hγ_half)

/-- For $\beta > 0$, $\gamma > 0$, and $\nu > 1 / (2 \gamma)$, the Laguerre determinant
$v(J_{1/2, \beta, \gamma, \nu})(x)$ converges to $0$ as $x \to 0^+$. -/
theorem tendsto_laguerreDet_compositeBesselJ_half_nhdsGT_zero {β γ ν : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hν_gt : 1 / (2 * γ) < ν) :
    Tendsto (laguerreDet (compositeBesselJ (1 / 2) β γ ν)) (𝓝[>] 0) (𝓝 0) := by
  have hν_pos : 0 < ν := lt_trans (by positivity) hν_gt
  have hν : ∀ k : ℕ, ν + 1 ≠ -(k : ℝ) := by
    intro k hk
    linarith [Nat.cast_nonneg (α := ℝ) k]
  let p : ℝ := 2 * (1 / 2) + 2 * ν * γ - 2
  have hp_pos : 0 < p := by
    have hmul : 1 < ν * (2 * γ) := (div_lt_iff₀ (by positivity : 0 < 2 * γ)).mp hν_gt
    dsimp only [p]
    linarith
  have hprod := (tendsto_rpow_nhdsGT_zero hp_pos).mul
    (tendsto_rpow_neg_mul_laguerreDet_compositeBesselJ (1 / 2) hβ hγ hν)
  rw [zero_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  rw [← mul_assoc, ← Real.rpow_add hx, add_neg_cancel, Real.rpow_zero, one_mul]

/-! ### 4. Sign of $v(\mathcal{J}_\nu(\beta x^\gamma))$ near $0^+$ for $\gamma \in (0, 1 / 2)$ -/

/-- When $\beta > 0$, $\gamma \in (0, 1 / 2)$, and $\nu > -1$, the Laguerre determinant
$v(\mathcal{J}_\nu(\beta t^\gamma))(x)$ is strictly negative for all sufficiently small $x > 0$. -/
theorem eventually_laguerreDet_weightedBesselJ_neg_nhdsGT_zero {β γ ν : ℝ}
    (hβ : 0 < β) (hγ_pos : 0 < γ) (hγ_lt : γ < 1 / 2) (hν : -1 < ν) :
    ∀ᶠ x in 𝓝[>] (0 : ℝ), laguerreDet (fun t ↦ weightedBesselJ ν (β * t ^ γ)) x < 0 := by
  have hν_nat : ∀ k : ℕ, ν + 1 ≠ -(k : ℝ) := by
    intro k hk
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hlim_neg : ((2 * γ - 1) / (ν + 1)) * (γ * β ^ 2 / 2) < 0 :=
    mul_neg_of_neg_of_pos
      (div_neg_of_neg_of_pos (by linarith) (by linarith))
      (by positivity)
  have hev := (tendsto_rpow_neg_mul_laguerreDet_weightedBesselJ β hγ_pos hν_nat).eventually
    (gt_mem_nhds hlim_neg)
  filter_upwards [self_mem_nhdsWithin, hev] with x (hx : 0 < x) hx_neg
  have hx_pos : 0 < x ^ (2 * γ - 2) := Real.rpow_pos_of_pos hx (2 * γ - 2)
  have hmul := mul_neg_of_pos_of_neg hx_pos hx_neg
  rwa [← mul_assoc, ← Real.rpow_add hx, add_neg_cancel, Real.rpow_zero, one_mul] at hmul

/-- Under $\beta > 0$, $\gamma \in (0, 1 / 2)$, and $\nu > -1$, there exists $x > 0$ at which
$v(\mathcal{J}_\nu(\beta t^\gamma))(x) < 0$. -/
theorem exists_pos_laguerreDet_weightedBesselJ_neg {β γ ν : ℝ}
    (hβ : 0 < β) (hγ_pos : 0 < γ) (hγ_lt : γ < 1 / 2) (hν : -1 < ν) :
    ∃ x > 0, laguerreDet (fun t ↦ weightedBesselJ ν (β * t ^ γ)) x < 0 := by
  have hev : ∀ᶠ x in 𝓝[>] (0 : ℝ),
      0 < x ∧ laguerreDet (fun t ↦ weightedBesselJ ν (β * t ^ γ)) x < 0 := by
    filter_upwards [self_mem_nhdsWithin,
      eventually_laguerreDet_weightedBesselJ_neg_nhdsGT_zero hβ hγ_pos hγ_lt hν] with x hx hneg
    exact ⟨hx, hneg⟩
  obtain ⟨x, hx, hneg⟩ := hev.exists
  exact ⟨x, hx, hneg⟩

/-- Sign-reversal complement: when $\beta > 0$, $\gamma \in (0, 1 / 2)$, $\nu < -1$, and
$\nu + 1 \notin -\mathbb{N}$, the Laguerre determinant $v(\mathcal{J}_\nu(\beta t^\gamma))(x)$ is
strictly positive for all sufficiently small $x > 0$. -/
theorem eventually_laguerreDet_weightedBesselJ_pos_nhdsGT_zero_of_lt_neg_one {β γ ν : ℝ}
    (hβ : 0 < β) (hγ_pos : 0 < γ) (hγ_lt : γ < 1 / 2)
    (hν_lt : ν < -1) (hν : ∀ k : ℕ, ν + 1 ≠ -(k : ℝ)) :
    ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < laguerreDet (fun t ↦ weightedBesselJ ν (β * t ^ γ)) x := by
  have hlim_pos : 0 < ((2 * γ - 1) / (ν + 1)) * (γ * β ^ 2 / 2) :=
    mul_pos
      (div_pos_of_neg_of_neg (by linarith) (by linarith))
      (by positivity)
  have hev := (tendsto_rpow_neg_mul_laguerreDet_weightedBesselJ β hγ_pos hν).eventually
    (lt_mem_nhds hlim_pos)
  filter_upwards [self_mem_nhdsWithin, hev] with x (hx : 0 < x) hx_pos
  have hpow_pos : 0 < x ^ (2 * γ - 2) := Real.rpow_pos_of_pos hx (2 * γ - 2)
  have hmul := mul_pos hpow_pos hx_pos
  rwa [← mul_assoc, ← Real.rpow_add hx, add_neg_cancel, Real.rpow_zero, one_mul] at hmul

/-- Concrete sign-reversal witness at $\nu = -3 / 2$, $\beta = 1$, and $\gamma = 1 / 4$: all
standing parameter conditions ($\beta > 0$, $\gamma \in (0, 1 / 2)$, and
$\nu + 1 \notin -\mathbb{N}$) hold, yet $v(\mathcal{J}_{-3/2}(t^{1/4}))(x) > 0$ for all
sufficiently small $x > 0$. -/
theorem counterexample_corollary_weightedBesselJ_neg_three_halves :
    (0 : ℝ) < 1 ∧ (1 / 4 : ℝ) ∈ Set.Ioo 0 (1 / 2) ∧
      (∀ k : ℕ, (-3 / 2 : ℝ) + 1 ≠ -(k : ℝ)) ∧
      ∀ᶠ x in 𝓝[>] (0 : ℝ),
        0 < laguerreDet (fun t ↦ weightedBesselJ (-3 / 2) (1 * t ^ (1 / 4 : ℝ))) x := by
  have hν : ∀ k : ℕ, (-3 / 2 : ℝ) + 1 ≠ -(k : ℝ) := by
    intro k hk
    have h2 : ((2 * k : ℕ) : ℝ) = ((1 : ℕ) : ℝ) := by
      push_cast
      linarith
    have hk_nat : 2 * k = 1 := Nat.cast_injective h2
    omega
  refine ⟨by norm_num, ⟨by norm_num, by norm_num⟩, hν, ?_⟩
  exact eventually_laguerreDet_weightedBesselJ_pos_nhdsGT_zero_of_lt_neg_one
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hν

end CompositeBessel

end
