module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Meikle, Adri Olde Daalhuis,
   "Second-Order Linear $q$-Difference Equations", arXiv:2611.12688 (v1),
   https://arxiv.org/abs/2611.12688v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import PaperLib.Analysis.QCalculus.Basic
public import PaperLib.Analysis.QCalculus.QBinomial
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.SpecialFunctions.QPochhammer

/-!
# Core Definitions for Second-Order Linear $q$-Difference Equations

This module defines the canonical analytic kernels, $q$-theta and $q$-periodic bridge functions,
$q$-Laplace transforms, recurrence coefficients, $q$-Borel transforms, $q$-hyperterminant
functions, exact resummations, remainders, universal $q$-periodic difference functions, and
bilateral basic hypergeometric series studied in `arXiv:2611.12688v1` ("Second-Order Linear
$q$-Difference Equations" by Daniel Meikle and Adri Olde Daalhuis).

## Main declarations

* `qHat`, `qNormConst`, `qExpKernel`, `qExpKernelLog`, `qThetaFn`, `kappaE`, `kappaELog`,
  `kappaTheta`, `qPeriodicP`, `qPeriodicPLog`, `aTilde`, `qPochhammerInt`, `qPsi02`:
  core special-function kernels and $q$-symbols built on `TauCeti.qPochhammer`,
  `TauCeti.qPochhammerInf`, and `TauCeti.qTheta`.
* `qLaplaceE`, `qLaplaceELog`, `qLaplaceTheta`, `qLaplaceDiscrete`: the two continuous and one
  discrete $q$-Laplace transforms.
* `cCoeff`, `dCoeff`, `betaCoeff`, `alphaCoeff`, `stokesMult`: formal series coefficients,
  Wronskian coefficients, and Stokes multiplier $K(q)$.
* `uSol`, `qBorelSeries`, `qBorelMerom`, `vHyperE`, `vHyperTheta`, `vHyperDiscrete`,
  `ySolE`, `ySolTheta`, `ySolDiscrete`, `remainderE`, `remainderTheta`, `remainderDiscrete`,
  `pUniversalC`, `pUniversalD`, `uKumE`, `uKumTheta`, `uKumDiscrete`, `ismailLiF`:
  resummations, remainders, universal difference functions, and ${}_2\phi_0$ / ${}_0\psi_2$
  specializations.

## Source correspondence

* `main.tex` (`arXiv:2611.12688v1`):
  - §1.1 (`\eqref{Eq}`, `\eqref{Thetaq}`, `\eqref{X}`): `qHat`, `qNormConst`, `qExpKernel`,
    `qThetaFn`, `kappaE`, `kappaTheta`, `qPochhammerInt`.
  - §1.2 (`\eqref{originaly}`, `\eqref{cnrecurrence}`, `\eqref{qBorel}`): `cCoeff`,
    `qBorelSeries`.
  - §1.3 & §8 (`\eqref{Pqc1}`, `\eqref{Pqd1a}`, `\eqref{Pqd1}`, `\eqref{Pqc0}`): `pUniversalC`,
    `pUniversalD`.
  - §2 (`\eqref{defPq}`, `\eqref{qLaplace1}`, `\eqref{qLaplace2}`): `qPeriodicP`, `qLaplaceE`,
    `qLaplaceTheta`, `qLaplaceDiscrete`.
  - §4–§7 (`\eqref{uexpansion}`, `\eqref{wronskianu}`, `\eqref{vne}`, `\eqref{vnl}`,
    `\eqref{BorelLaplace}`, `\eqref{qborel}`, `\eqref{Kq}`, `\eqref{Remainder}`): `dCoeff`,
    `uSol`, `betaCoeff`, `alphaCoeff`, `vHyperE`, `vHyperTheta`, `vHyperDiscrete`, `qBorelMerom`,
    `stokesMult`, `ySolE`, `ySolTheta`, `ySolDiscrete`, `remainderE`, `remainderTheta`,
    `remainderDiscrete`.
  - §10 (`\eqref{2phi0BorelLaplaceK}`, `\eqref{2phi0BorelLaplaceL}`, `\eqref{psi02}`):
    `twoPhi0ACoeff`, `twoPhi0BCoeff`, `uKumE`, `uKumTheta`, `uKumDiscrete`, `qPsi02`, `ismailLiF`.
  - Appendix A (`\eqref{tan}`): `aTilde`.
-/

public section

namespace Papers.arxiv_2611_12688

open Complex MeasureTheory
open scoped BigOperators

/-! ### Special-function kernels and $q$-theta definitions -/

/-- The dual nome $\hat{q} = \exp(2\pi^2 / \ln q)$ for $0 < q < 1$. -/
noncomputable def qHat (q : ℝ) : ℝ := Real.exp (2 * Real.pi ^ 2 / Real.log q)

/-- Defining formula for `qHat`. -/
theorem qHat_def (q : ℝ) : qHat q = Real.exp (2 * Real.pi ^ 2 / Real.log q) := by
  unfold qHat; rfl

/-- Normalization constant $C_q = 1 / \sqrt{-2\pi \ln q}$ for the $E$-kernel. -/
noncomputable def qNormConst (q : ℝ) : ℝ := 1 / Real.sqrt (-2 * Real.pi * Real.log q)

/-- Defining formula for `qNormConst`. -/
theorem qNormConst_def (q : ℝ) : qNormConst q = 1 / Real.sqrt (-2 * Real.pi * Real.log q) := by
  unfold qNormConst; rfl

/-- The $q$-exponential kernel $\mathrm{E}_q(t) = \exp((\ln(t/\sqrt{q}))^2 / (2 \ln q))$. -/
noncomputable def qExpKernel (q : ℝ) (t : ℂ) : ℂ :=
  Complex.exp ((Complex.log (t / (Real.sqrt q : ℂ))) ^ 2 / (2 * (Real.log q : ℂ)))

/-- Defining formula for `qExpKernel`. -/
theorem qExpKernel_def (q : ℝ) (t : ℂ) :
    qExpKernel q t =
      Complex.exp ((Complex.log (t / (Real.sqrt q : ℂ))) ^ 2 / (2 * (Real.log q : ℂ))) := by
  unfold qExpKernel; rfl

/-- Logarithmic-cover version of $\mathrm{E}_q(e^w)$ for tracking analytic continuation across
Riemann sheets ($w \mapsto w + 2\pi i$). -/
noncomputable def qExpKernelLog (q : ℝ) (w : ℂ) : ℂ :=
  Complex.exp ((w - Complex.log (Real.sqrt q : ℂ)) ^ 2 / (2 * (Real.log q : ℂ)))

/-- Defining formula for `qExpKernelLog`. -/
theorem qExpKernelLog_def (q : ℝ) (w : ℂ) :
    qExpKernelLog q w =
      Complex.exp ((w - Complex.log (Real.sqrt q : ℂ)) ^ 2 / (2 * (Real.log q : ℂ))) := by
  unfold qExpKernelLog; rfl

/-- The Jacobi theta function $\theta_q(t) = (q, -t, -q/t; q)_\infty$, constructed directly from
`TauCeti.qPochhammerInf` and `TauCeti.qTheta`. -/
noncomputable def qThetaFn (q t : ℂ) : ℂ :=
  TauCeti.qPochhammerInf q q * TauCeti.qTheta q (-t)

/-- Defining formula for `qThetaFn`. -/
theorem qThetaFn_def (q t : ℂ) :
    qThetaFn q t = TauCeti.qPochhammerInf q q * TauCeti.qTheta q (-t) := by
  unfold qThetaFn; rfl

/-- The continuous $E$-weight $\kappa_E(t) = C_q \mathrm{E}_q(t)$. -/
noncomputable def kappaE (q : ℝ) (t : ℂ) : ℂ := (qNormConst q : ℂ) * qExpKernel q t

/-- Defining formula for `kappaE`. -/
theorem kappaE_def (q : ℝ) (t : ℂ) :
    kappaE q t = (qNormConst q : ℂ) * qExpKernel q t := by
  unfold kappaE; rfl

/-- Logarithmic-cover version of $\kappa_E(e^w)$. -/
noncomputable def kappaELog (q : ℝ) (w : ℂ) : ℂ := (qNormConst q : ℂ) * qExpKernelLog q w

/-- Defining formula for `kappaELog`. -/
theorem kappaELog_def (q : ℝ) (w : ℂ) :
    kappaELog q w = (qNormConst q : ℂ) * qExpKernelLog q w := by
  unfold kappaELog; rfl

/-- The continuous $\theta$-weight $\kappa_\theta(t) = -1 / (\ln(q) \theta_q(t))$. -/
noncomputable def kappaTheta (q : ℝ) (t : ℂ) : ℂ :=
  (-1 / (Real.log q : ℂ)) / qThetaFn (q : ℂ) t

/-- Defining formula for `kappaTheta`. -/
theorem kappaTheta_def (q : ℝ) (t : ℂ) :
    kappaTheta q t = (-1 / (Real.log q : ℂ)) / qThetaFn (q : ℂ) t := by
  unfold kappaTheta; rfl

/-- The $q$-periodic bridge function
$\mathcal{P}_q(t) = -\ln(q) C_q \mathrm{E}_q(t) \theta_q(t)$. -/
noncomputable def qPeriodicP (q : ℝ) (t : ℂ) : ℂ :=
  -(Real.log q : ℂ) * (qNormConst q : ℂ) * qExpKernel q t * qThetaFn (q : ℂ) t

/-- Defining formula for `qPeriodicP`. -/
theorem qPeriodicP_def (q : ℝ) (t : ℂ) :
    qPeriodicP q t =
      -(Real.log q : ℂ) * (qNormConst q : ℂ) * qExpKernel q t * qThetaFn (q : ℂ) t := by
  unfold qPeriodicP; rfl

/-- Logarithmic-cover version of $\mathcal{P}_q(e^w)$. -/
noncomputable def qPeriodicPLog (q : ℝ) (w : ℂ) : ℂ :=
  -(Real.log q : ℂ) * (qNormConst q : ℂ) * qExpKernelLog q w * qThetaFn (q : ℂ) (Complex.exp w)

/-- Defining formula for `qPeriodicPLog`. -/
theorem qPeriodicPLog_def (q : ℝ) (w : ℂ) :
    qPeriodicPLog q w =
      -(Real.log q : ℂ) * (qNormConst q : ℂ) * qExpKernelLog q w *
        qThetaFn (q : ℂ) (Complex.exp w) := by
  unfold qPeriodicPLog; rfl

/-- Fourier coefficients $\widetilde{a}_n = \sum_{m=0}^\infty (-1)^m \hat{q}^{m(m+2n+1)}$ in the
reciprocal expansion of $\mathcal{P}_q(q^t)$. -/
noncomputable def aTilde (q : ℝ) (n : ℕ) : ℝ :=
  ∑' m : ℕ, (-1 : ℝ) ^ m * (qHat q) ^ (m * (m + 2 * n + 1))

/-- Defining formula for `aTilde`. -/
theorem aTilde_def (q : ℝ) (n : ℕ) :
    aTilde q n = ∑' m : ℕ, (-1 : ℝ) ^ m * (qHat q) ^ (m * (m + 2 * n + 1)) := by
  unfold aTilde; rfl

/-- Integer-order $q$-Pochhammer symbol $(a; q)_n$ extending `TauCeti.qPochhammer` to
$n \in \mathbb{Z}$ via $(a; q)_{-m} = \prod_{j=1}^m (1 - a q^{-j})^{-1}$ (matching
$(a; q)_n = (a; q)_\infty / (a q^n; q)_\infty$, including $(0; q)_n = 1$ for all
$n \in \mathbb{Z}$). -/
noncomputable def qPochhammerInt (a q : ℂ) : ℤ → ℂ
  | Int.ofNat n => TauCeti.qPochhammer a q n
  | Int.negSucc m =>
      (∏ j ∈ Finset.range (m + 1), (1 - a * q ^ (-((j + 1 : ℕ) : ℤ))))⁻¹

@[simp]
theorem qPochhammerInt_natCast (a q : ℂ) (n : ℕ) :
    qPochhammerInt a q (n : ℤ) = TauCeti.qPochhammer a q n := by
  unfold qPochhammerInt; rfl

@[simp]
theorem qPochhammerInt_zero (a q : ℂ) : qPochhammerInt a q 0 = 1 := by
  unfold qPochhammerInt; simp

@[simp]
theorem qPochhammerInt_zero_left (q : ℂ) (n : ℤ) : qPochhammerInt 0 q n = 1 := by
  cases n with
  | ofNat m => simp [qPochhammerInt]
  | negSucc m => simp [qPochhammerInt]

theorem qPochhammerInt_negSucc (a q : ℂ) (m : ℕ) :
    qPochhammerInt a q (Int.negSucc m) =
      (∏ j ∈ Finset.range (m + 1), (1 - a * q ^ (-((j + 1 : ℕ) : ℤ))))⁻¹ := by
  unfold qPochhammerInt; rfl

theorem qPochhammerInt_neg_nat {a q : ℂ} (ha : a ≠ 0) (hq : q ≠ 0) {n : ℕ} (hn : n ≠ 0) :
    qPochhammerInt a q (-(n : ℤ)) =
      ((-q / a) ^ n * q ^ (n.choose 2)) / TauCeti.qPochhammer (q / a) q n := by
  cases n with
  | zero => exact (hn rfl).elim
  | succ m =>
    have hfac : ∀ j ∈ Finset.range (m + 1),
        (1 - a * q ^ (-((j + 1 : ℕ) : ℤ))) =
          ((-a / q) * q ^ (-(j : ℤ))) * (1 - q / a * q ^ j) := fun j _ ↦ by
      have hexp : -((j + 1 : ℕ) : ℤ) = -(j : ℤ) + (-1 : ℤ) := by push_cast; ring
      rw [hexp, zpow_add₀ hq, zpow_neg_one, ← zpow_natCast q j, zpow_neg]
      field_simp [ha, hq, zpow_ne_zero j hq]; ring
    have hqprod : (∏ x ∈ Finset.range (m + 1), q ^ (-(x : ℤ))) =
        q ^ (-(((m + 1).choose 2 : ℕ) : ℤ)) := by
      have hsum : ∀ k : ℕ, (∏ x ∈ Finset.range k, q ^ (-(x : ℤ))) =
          q ^ (-((k.choose 2 : ℕ) : ℤ)) := fun k ↦ by
        induction k with
        | zero => simp
        | succ k ihk =>
          rw [Finset.prod_range_succ, ihk, ← zpow_add₀ hq]
          congr 1; rw [Nat.choose_succ_succ, Nat.choose_one_right]; push_cast; ring
      exact hsum (m + 1)
    change (∏ j ∈ Finset.range (m + 1), (1 - a * q ^ (-((j + 1 : ℕ) : ℤ))))⁻¹ = _
    rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_range, hqprod, ← TauCeti.qPochhammer_def,
      mul_inv, mul_inv, zpow_neg, inv_inv, zpow_natCast, div_pow, div_pow,
      neg_pow a (m + 1), neg_pow q (m + 1)]
    have h1 : ((-1 : ℂ) ^ (m + 1))⁻¹ = (-1 : ℂ) ^ (m + 1) :=
      inv_eq_of_mul_eq_one_right (by rw [← mul_pow, neg_mul_neg, one_mul, one_pow])
    rw [inv_div, div_eq_mul_inv _ (TauCeti.qPochhammer (q / a) q (m + 1))]
    congr 1
    rw [div_eq_mul_inv, mul_inv, h1]
    field_simp [ha, hq]

/-- The bilateral basic hypergeometric series ${}_0\psi_2(-; a, b; q, z)$:
$\sum_{n=-\infty}^\infty \frac{q^{2\binom{n}{2}} z^n}{(a; q)_n (b; q)_n}$. -/
noncomputable def qPsi02 (a b q z : ℂ) : ℂ :=
  ∑' n : ℤ, q ^ (n * (n - 1)) * z ^ n / (qPochhammerInt a q n * qPochhammerInt b q n)

/-- Defining formula for `qPsi02`. -/
theorem qPsi02_def (a b q z : ℂ) :
    qPsi02 a b q z =
      ∑' n : ℤ, q ^ (n * (n - 1)) * z ^ n / (qPochhammerInt a q n * qPochhammerInt b q n) := by
  unfold qPsi02; rfl

/-! ### The three $q$-Laplace transforms -/

/-- The continuous $q$-Laplace transform $\mathcal{L}_{q,E} B(z)$ using kernel $\mathrm{E}_q$. -/
noncomputable def qLaplaceE (q : ℝ) (B : ℂ → ℂ) (z : ℂ) : ℂ :=
  (qNormConst q : ℂ) * ∫ t in Set.Ioi (0 : ℝ), B (t : ℂ) * qExpKernel q ((t : ℂ) / z) / (t : ℂ)

/-- Defining formula for `qLaplaceE`. -/
theorem qLaplaceE_def (q : ℝ) (B : ℂ → ℂ) (z : ℂ) :
    qLaplaceE q B z =
      (qNormConst q : ℂ) *
        ∫ t in Set.Ioi (0 : ℝ), B (t : ℂ) * qExpKernel q ((t : ℂ) / z) / (t : ℂ) := by
  unfold qLaplaceE; rfl

/-- Logarithmic-cover version of $\mathcal{L}_{q,E} B(e^w)$ for analytic continuation. -/
noncomputable def qLaplaceELog (q : ℝ) (B : ℂ → ℂ) (w : ℂ) : ℂ :=
  (qNormConst q : ℂ) *
    ∫ t in Set.Ioi (0 : ℝ), B (t : ℂ) * qExpKernelLog q ((Real.log t : ℂ) - w) / (t : ℂ)

/-- Defining formula for `qLaplaceELog`. -/
theorem qLaplaceELog_def (q : ℝ) (B : ℂ → ℂ) (w : ℂ) :
    qLaplaceELog q B w =
      (qNormConst q : ℂ) *
        ∫ t in Set.Ioi (0 : ℝ),
          B (t : ℂ) * qExpKernelLog q ((Real.log t : ℂ) - w) / (t : ℂ) := by
  unfold qLaplaceELog; rfl

/-- The continuous $q$-Laplace transform $\mathcal{L}_{q,\theta} B(z)$ using $\theta_q$. -/
noncomputable def qLaplaceTheta (q : ℝ) (B : ℂ → ℂ) (z : ℂ) : ℂ :=
  (-1 / (Real.log q : ℂ)) *
    ∫ t in Set.Ioi (0 : ℝ), B (t : ℂ) / (qThetaFn (q : ℂ) ((t : ℂ) / z) * (t : ℂ))

/-- Defining formula for `qLaplaceTheta`. -/
theorem qLaplaceTheta_def (q : ℝ) (B : ℂ → ℂ) (z : ℂ) :
    qLaplaceTheta q B z =
      (-1 / (Real.log q : ℂ)) *
        ∫ t in Set.Ioi (0 : ℝ), B (t : ℂ) / (qThetaFn (q : ℂ) ((t : ℂ) / z) * (t : ℂ)) := by
  unfold qLaplaceTheta; rfl

/-- The discrete $q$-Laplace transform $\mathcal{L}_{q,\lambda} B(z)$. -/
noncomputable def qLaplaceDiscrete (q : ℝ) (lam : ℂ) (B : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑' n : ℤ, B ((q : ℂ) ^ n * lam) / qThetaFn (q : ℂ) ((q : ℂ) ^ n * lam / z)

/-- Defining formula for `qLaplaceDiscrete`. -/
theorem qLaplaceDiscrete_def (q : ℝ) (lam : ℂ) (B : ℂ → ℂ) (z : ℂ) :
    qLaplaceDiscrete q lam B z =
      ∑' n : ℤ, B ((q : ℂ) ^ n * lam) / qThetaFn (q : ℂ) ((q : ℂ) ^ n * lam / z) := by
  unfold qLaplaceDiscrete; rfl

/-! ### Recurrence sequences for the $q$-difference equation and Wronskian -/

/-- Recurrence coefficients $c_n$ of the formal divergent solution
$\hat{y}(z) = \sum_{n=0}^\infty c_n q^{-\binom{n}{2}} (-qz)^n$. -/
noncomputable def cCoeff (q : ℂ) (a b : ℕ → ℂ) : ℕ → ℂ
  | 0 => 1
  | n + 1 =>
      (1 - q ^ (n + 1))⁻¹ *
        (cCoeff q a b n -
          ∑ m : Fin (n + 1),
            cCoeff q a b m.1 * (-1 : ℂ) ^ (n + 1 - m.1) *
              q ^ ((n + 1).choose 2 - m.1.choose 2) *
              (a (n + 1 - m.1) - b (n + 1 - m.1) * q ^ m.1))

@[simp]
theorem cCoeff_zero (q : ℂ) (a b : ℕ → ℂ) : cCoeff q a b 0 = 1 := by
  unfold cCoeff; rfl

theorem cCoeff_succ (q : ℂ) (a b : ℕ → ℂ) (n : ℕ) :
    cCoeff q a b (n + 1) =
      (1 - q ^ (n + 1))⁻¹ *
        (cCoeff q a b n -
          ∑ m ∈ Finset.range (n + 1),
            cCoeff q a b m * (-1 : ℂ) ^ (n + 1 - m) *
              q ^ ((n + 1).choose 2 - m.choose 2) *
              (a (n + 1 - m) - b (n + 1 - m) * q ^ m)) := by
  rw [cCoeff.eq_2, Finset.sum_fin_eq_sum_range]
  refine congr_arg (fun s ↦ (1 - q ^ (n + 1))⁻¹ * (cCoeff q a b n - s)) ?_
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  simp [Finset.mem_range.mp hm]

/-- Taylor coefficients $d_n$ of the analytic factor $u(z) = \sum_{n=0}^\infty d_n z^n$ in the
convergent second solution $y_u(z) = \kappa(e^{\pi i} q^2 z) u(z)$. -/
noncomputable def dCoeff (q : ℂ) (a b : ℕ → ℂ) : ℕ → ℂ
  | 0 => 1
  | n + 1 =>
      (q ^ (2 * (n + 1)) / (1 - q ^ (n + 1))) *
        ∑ k : Fin (n + 1),
          q ^ (-(k.1 : ℤ)) * dCoeff q a b k.1 * (a (n + 1 - k.1) + q ^ (k.1 + 1) * b (n - k.1))

@[simp]
theorem dCoeff_zero (q : ℂ) (a b : ℕ → ℂ) : dCoeff q a b 0 = 1 := by
  unfold dCoeff; rfl

theorem dCoeff_succ (q : ℂ) (a b : ℕ → ℂ) (n : ℕ) :
    dCoeff q a b (n + 1) =
      (q ^ (2 * (n + 1)) / (1 - q ^ (n + 1))) *
        ∑ k ∈ Finset.range (n + 1),
          q ^ (-(k : ℤ)) * dCoeff q a b k * (a (n + 1 - k) + q ^ (k + 1) * b (n - k)) := by
  rw [dCoeff.eq_2, Finset.sum_fin_eq_sum_range]
  refine congr_arg (fun s ↦ (q ^ (2 * (n + 1)) / (1 - q ^ (n + 1))) * s) ?_
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  simp [Finset.mem_range.mp hk]

/-- Taylor coefficients $\beta_n$ of the Wronskian product
$\beta(z) = \prod_{j=1}^\infty b(z q^j)$. -/
noncomputable def betaCoeff (q : ℂ) (b : ℕ → ℂ) : ℕ → ℂ
  | 0 => 1
  | n + 1 =>
      (q ^ (n + 1) / (1 - q ^ (n + 1))) *
        ∑ k : Fin (n + 1), betaCoeff q b k.1 * b (n + 1 - k.1)

@[simp]
theorem betaCoeff_zero (q : ℂ) (b : ℕ → ℂ) : betaCoeff q b 0 = 1 := by
  unfold betaCoeff; rfl

theorem betaCoeff_succ (q : ℂ) (b : ℕ → ℂ) (n : ℕ) :
    betaCoeff q b (n + 1) =
      (q ^ (n + 1) / (1 - q ^ (n + 1))) *
        ∑ k ∈ Finset.range (n + 1), betaCoeff q b k * b (n + 1 - k) := by
  rw [betaCoeff.eq_2, Finset.sum_fin_eq_sum_range]
  refine congr_arg (fun s ↦ (q ^ (n + 1) / (1 - q ^ (n + 1))) * s) ?_
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  simp [Finset.mem_range.mp hk]

/-- Taylor coefficients $\alpha_n$ of
$\beta(qz) / (u(qz) u(z)) = \sum_{n=0}^\infty \alpha_n z^n$. -/
noncomputable def alphaCoeff (q : ℂ) (a b : ℕ → ℂ) : ℕ → ℂ
  | 0 => 1
  | n + 1 =>
      betaCoeff q b (n + 1) * q ^ (n + 1) -
        ∑ m : Fin (n + 1),
          alphaCoeff q a b m.1 *
            ∑ k ∈ Finset.range (n + 2 - m.1),
              dCoeff q a b k * dCoeff q a b (n + 1 - m.1 - k) * q ^ k

@[simp]
theorem alphaCoeff_zero (q : ℂ) (a b : ℕ → ℂ) : alphaCoeff q a b 0 = 1 := by
  unfold alphaCoeff; rfl

theorem alphaCoeff_succ (q : ℂ) (a b : ℕ → ℂ) (n : ℕ) :
    alphaCoeff q a b (n + 1) =
      betaCoeff q b (n + 1) * q ^ (n + 1) -
        ∑ m ∈ Finset.range (n + 1),
          alphaCoeff q a b m *
            ∑ k ∈ Finset.range (n + 2 - m),
              dCoeff q a b k * dCoeff q a b (n + 1 - m - k) * q ^ k := by
  rw [alphaCoeff.eq_2, Finset.sum_fin_eq_sum_range]
  refine congr_arg (fun s ↦ betaCoeff q b (n + 1) * q ^ (n + 1) - s) ?_
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  simp [Finset.mem_range.mp hm]

/-! ### Analytic functions, $q$-hyperterminants, resummations, and remainders -/

/-- The analytic factor $u(z) = \sum_{n=0}^\infty d_n z^n$ of the convergent second solution. -/
noncomputable def uSol (q : ℂ) (a b : ℕ → ℂ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, dCoeff q a b n * z ^ n

/-- Defining formula for `uSol`. -/
theorem uSol_def (q : ℂ) (a b : ℕ → ℂ) (z : ℂ) :
    uSol q a b z = ∑' n : ℕ, dCoeff q a b n * z ^ n := by
  unfold uSol; rfl

/-- The Stokes multiplier $K(q) = \sum_{n=0}^\infty \alpha_n (-1)^n q^{\frac{1}{2}n(n-5)}$. -/
noncomputable def stokesMult (q : ℂ) (a b : ℕ → ℂ) : ℂ :=
  ∑' n : ℕ, alphaCoeff q a b n * (-1 : ℂ) ^ n * q ^ (((n : ℤ) * ((n : ℤ) - 5)) / 2)

/-- Defining formula for `stokesMult`. -/
theorem stokesMult_def (q : ℂ) (a b : ℕ → ℂ) :
    stokesMult q a b =
      ∑' n : ℕ, alphaCoeff q a b n * (-1 : ℂ) ^ n * q ^ (((n : ℤ) * ((n : ℤ) - 5)) / 2) := by
  unfold stokesMult; rfl

/-- Power-series representation $B_q(t) = \sum_{n=0}^\infty c_n (-qt)^n$ of the $q$-Borel
transform on the disk $|tq| < 1$. -/
noncomputable def qBorelSeries (q : ℂ) (a b : ℕ → ℂ) (t : ℂ) : ℂ :=
  ∑' n : ℕ, cCoeff q a b n * (-q * t) ^ n

/-- Defining formula for `qBorelSeries`. -/
theorem qBorelSeries_def (q : ℂ) (a b : ℕ → ℂ) (t : ℂ) :
    qBorelSeries q a b t = ∑' n : ℕ, cCoeff q a b n * (-q * t) ^ n := by
  unfold qBorelSeries; rfl

/-- Meromorphic continuation of the $q$-Borel transform $B_q(t)$ with simple poles at
$t = -q^{-m-1}$. -/
noncomputable def qBorelMerom (q : ℂ) (a b : ℕ → ℂ) (t : ℂ) : ℂ :=
  ∑' l : ℕ,
    t ^ l * q ^ (((l : ℤ) * ((l : ℤ) - 3)) / 2 - 1) *
      ∑ m ∈ Finset.range (l + 1),
        dCoeff q a b m * alphaCoeff q a b (l - m) / (t + q ^ (-(m + 1 : ℤ)))

/-- Defining formula for `qBorelMerom`. -/
theorem qBorelMerom_def (q : ℂ) (a b : ℕ → ℂ) (t : ℂ) :
    qBorelMerom q a b t =
      ∑' l : ℕ,
        t ^ l * q ^ (((l : ℤ) * ((l : ℤ) - 3)) / 2 - 1) *
          ∑ m ∈ Finset.range (l + 1),
            dCoeff q a b m * alphaCoeff q a b (l - m) / (t + q ^ (-(m + 1 : ℤ))) := by
  unfold qBorelMerom; rfl

/-- The $E$-type $q$-hyperterminant function $v_{n,E}(z)$. -/
noncomputable def vHyperE (q : ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  (q : ℂ) ^ (((n : ℤ) * ((n : ℤ) - 5)) / 2) *
    ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ ((n : ℤ) - 1) * kappaE q ((t : ℂ) / ((q : ℂ) * z)) /
      (1 + (t : ℂ))

/-- Defining formula for `vHyperE`. -/
theorem vHyperE_def (q : ℝ) (n : ℕ) (z : ℂ) :
    vHyperE q n z =
      (q : ℂ) ^ (((n : ℤ) * ((n : ℤ) - 5)) / 2) *
        ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ ((n : ℤ) - 1) * kappaE q ((t : ℂ) / ((q : ℂ) * z)) /
          (1 + (t : ℂ)) := by
  unfold vHyperE; rfl

/-- The $\theta$-type $q$-hyperterminant function $v_{n,\theta}(z)$. -/
noncomputable def vHyperTheta (q : ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  (q : ℂ) ^ (((n : ℤ) * ((n : ℤ) - 5)) / 2) *
    ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ ((n : ℤ) - 1) * kappaTheta q ((t : ℂ) / ((q : ℂ) * z)) /
      (1 + (t : ℂ))

/-- Defining formula for `vHyperTheta`. -/
theorem vHyperTheta_def (q : ℝ) (n : ℕ) (z : ℂ) :
    vHyperTheta q n z =
      (q : ℂ) ^ (((n : ℤ) * ((n : ℤ) - 5)) / 2) *
        ∫ t in Set.Ioi (0 : ℝ),
          (t : ℂ) ^ ((n : ℤ) - 1) * kappaTheta q ((t : ℂ) / ((q : ℂ) * z)) /
            (1 + (t : ℂ)) := by
  unfold vHyperTheta; rfl

/-- The discrete $\lambda$-type $q$-hyperterminant function $v_{n,\lambda}(z)$. -/
noncomputable def vHyperDiscrete (q : ℝ) (lam : ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  (q : ℂ) ^ (((n : ℤ) * ((n : ℤ) - 5)) / 2) *
    ∑' m : ℤ,
      lam ^ n * (q : ℂ) ^ (m * (n : ℤ)) /
        ((1 + lam * (q : ℂ) ^ m) *
          qThetaFn (q : ℂ) (lam * (q : ℂ) ^ m / ((q : ℂ) * z)))

/-- Defining formula for `vHyperDiscrete`. -/
theorem vHyperDiscrete_def (q : ℝ) (lam : ℂ) (n : ℕ) (z : ℂ) :
    vHyperDiscrete q lam n z =
      (q : ℂ) ^ (((n : ℤ) * ((n : ℤ) - 5)) / 2) *
        ∑' m : ℤ,
          lam ^ n * (q : ℂ) ^ (m * (n : ℤ)) /
            ((1 + lam * (q : ℂ) ^ m) *
              qThetaFn (q : ℂ) (lam * (q : ℂ) ^ m / ((q : ℂ) * z))) := by
  unfold vHyperDiscrete; rfl

/-- The $E$-resummation solution $y_E(z) = (\mathcal{L}_{q,E} B_q)(z)$. -/
noncomputable def ySolE (q : ℝ) (a b : ℕ → ℂ) (z : ℂ) : ℂ :=
  qLaplaceE q (qBorelMerom (q : ℂ) a b) z

/-- Defining formula for `ySolE`. -/
theorem ySolE_def (q : ℝ) (a b : ℕ → ℂ) (z : ℂ) :
    ySolE q a b z = qLaplaceE q (qBorelMerom (q : ℂ) a b) z := by
  unfold ySolE; rfl

/-- The $\theta$-resummation solution $y_\theta(z) = (\mathcal{L}_{q,\theta} B_q)(z)$. -/
noncomputable def ySolTheta (q : ℝ) (a b : ℕ → ℂ) (z : ℂ) : ℂ :=
  qLaplaceTheta q (qBorelMerom (q : ℂ) a b) z

/-- Defining formula for `ySolTheta`. -/
theorem ySolTheta_def (q : ℝ) (a b : ℕ → ℂ) (z : ℂ) :
    ySolTheta q a b z = qLaplaceTheta q (qBorelMerom (q : ℂ) a b) z := by
  unfold ySolTheta; rfl

/-- The discrete $\lambda$-resummation solution
$y_\lambda(z) = (\mathcal{L}_{q,\lambda} B_q)(z)$. -/
noncomputable def ySolDiscrete (q : ℝ) (lam : ℂ) (a b : ℕ → ℂ) (z : ℂ) : ℂ :=
  qLaplaceDiscrete q lam (qBorelMerom (q : ℂ) a b) z

/-- Defining formula for `ySolDiscrete`. -/
theorem ySolDiscrete_def (q : ℝ) (lam : ℂ) (a b : ℕ → ℂ) (z : ℂ) :
    ySolDiscrete q lam a b z = qLaplaceDiscrete q lam (qBorelMerom (q : ℂ) a b) z := by
  unfold ySolDiscrete; rfl

/-- Remainder $R_{N,E}(z)$ of truncating the formal series after $N$ terms for $y_E$. -/
noncomputable def remainderE (q : ℝ) (a b : ℕ → ℂ) (N : ℕ) (z : ℂ) : ℂ :=
  ySolE q a b z -
    ∑ n ∈ Finset.range N,
      cCoeff (q : ℂ) a b n * (q : ℂ) ^ (-(n.choose 2 : ℤ)) * (-(q : ℂ) * z) ^ n

/-- Defining formula for `remainderE`. -/
theorem remainderE_def (q : ℝ) (a b : ℕ → ℂ) (N : ℕ) (z : ℂ) :
    remainderE q a b N z =
      ySolE q a b z -
        ∑ n ∈ Finset.range N,
          cCoeff (q : ℂ) a b n * (q : ℂ) ^ (-(n.choose 2 : ℤ)) * (-(q : ℂ) * z) ^ n := by
  unfold remainderE; rfl

/-- Remainder $R_{N,\theta}(z)$ of truncating the formal series after $N$ terms for $y_\theta$. -/
noncomputable def remainderTheta (q : ℝ) (a b : ℕ → ℂ) (N : ℕ) (z : ℂ) : ℂ :=
  ySolTheta q a b z -
    ∑ n ∈ Finset.range N,
      cCoeff (q : ℂ) a b n * (q : ℂ) ^ (-(n.choose 2 : ℤ)) * (-(q : ℂ) * z) ^ n

/-- Defining formula for `remainderTheta`. -/
theorem remainderTheta_def (q : ℝ) (a b : ℕ → ℂ) (N : ℕ) (z : ℂ) :
    remainderTheta q a b N z =
      ySolTheta q a b z -
        ∑ n ∈ Finset.range N,
          cCoeff (q : ℂ) a b n * (q : ℂ) ^ (-(n.choose 2 : ℤ)) * (-(q : ℂ) * z) ^ n := by
  unfold remainderTheta; rfl

/-- Remainder $R_{N,\lambda}(z)$ of truncating the formal series after $N$ terms for
$y_\lambda$. -/
noncomputable def remainderDiscrete (q : ℝ) (lam : ℂ) (a b : ℕ → ℂ) (N : ℕ) (z : ℂ) : ℂ :=
  ySolDiscrete q lam a b z -
    ∑ n ∈ Finset.range N,
      cCoeff (q : ℂ) a b n * (q : ℂ) ^ (-(n.choose 2 : ℤ)) * (-(q : ℂ) * z) ^ n

/-- Defining formula for `remainderDiscrete`. -/
theorem remainderDiscrete_def (q : ℝ) (lam : ℂ) (a b : ℕ → ℂ) (N : ℕ) (z : ℂ) :
    remainderDiscrete q lam a b N z =
      ySolDiscrete q lam a b z -
        ∑ n ∈ Finset.range N,
          cCoeff (q : ℂ) a b n * (q : ℂ) ^ (-(n.choose 2 : ℤ)) * (-(q : ℂ) * z) ^ n := by
  unfold remainderDiscrete; rfl

/-- The universal $q$-periodic function $P_q^{(c)}(z)$ governing $y_\theta(z) - y_E(z)$. -/
noncomputable def pUniversalC (q : ℝ) (z : ℂ) : ℂ :=
  (-2 * Real.pi / (Real.log q : ℂ)) *
    ∑' n : ℕ,
      (-1 : ℂ) ^ (n + 1) * (qHat q : ℂ) ^ ((n + 1) ^ 2) *
        Complex.sin (2 * Real.pi * (n + 1 : ℂ) * (Complex.log z / (Real.log q : ℂ))) /
        Complex.sinh ((n + 1 : ℂ) * (Real.log (qHat q) : ℂ))

/-- Defining formula for `pUniversalC`. -/
theorem pUniversalC_def (q : ℝ) (z : ℂ) :
    pUniversalC q z =
      (-2 * Real.pi / (Real.log q : ℂ)) *
        ∑' n : ℕ,
          (-1 : ℂ) ^ (n + 1) * (qHat q : ℂ) ^ ((n + 1) ^ 2) *
            Complex.sin (2 * Real.pi * (n + 1 : ℂ) * (Complex.log z / (Real.log q : ℂ))) /
            Complex.sinh ((n + 1 : ℂ) * (Real.log (qHat q) : ℂ)) := by
  unfold pUniversalC; rfl

/-- The universal $q$-periodic function $P_q^{(d)}(z; \lambda)$ governing
$y_\theta(z) - y_\lambda(z)$. -/
noncomputable def pUniversalD (q : ℝ) (z lam : ℂ) : ℂ :=
  lam * deriv (qThetaFn (q : ℂ)) lam / qThetaFn (q : ℂ) lam -
    lam * deriv (qThetaFn (q : ℂ)) (lam / z) / (z * qThetaFn (q : ℂ) (lam / z)) +
    Complex.log z / (Real.log q : ℂ)

/-- Defining formula for `pUniversalD`. -/
theorem pUniversalD_def (q : ℝ) (z lam : ℂ) :
    pUniversalD q z lam =
      lam * deriv (qThetaFn (q : ℂ)) lam / qThetaFn (q : ℂ) lam -
        lam * deriv (qThetaFn (q : ℂ)) (lam / z) / (z * qThetaFn (q : ℂ) (lam / z)) +
        Complex.log z / (Real.log q : ℂ) := by
  unfold pUniversalD; rfl

/-- Polynomial coefficient sequence $a_m$ for the canonical form of `\eqref{2phi0diffeq}`:
$a(z) = 1 - (a + b) z$. -/
noncomputable def twoPhi0ACoeff (a b : ℂ) : ℕ → ℂ
  | 0 => 1
  | 1 => -(a + b)
  | _ + 2 => 0

@[simp]
theorem twoPhi0ACoeff_zero (a b : ℂ) : twoPhi0ACoeff a b 0 = 1 := by
  unfold twoPhi0ACoeff; rfl

@[simp]
theorem twoPhi0ACoeff_one (a b : ℂ) : twoPhi0ACoeff a b 1 = -(a + b) := by
  unfold twoPhi0ACoeff; rfl

@[simp]
theorem twoPhi0ACoeff_add_two (a b : ℂ) (m : ℕ) : twoPhi0ACoeff a b (m + 2) = 0 := by
  unfold twoPhi0ACoeff; rfl

/-- Polynomial coefficient sequence $b_m$ for the canonical form of `\eqref{2phi0diffeq}`:
$b(z) = 1 - a b z$. -/
noncomputable def twoPhi0BCoeff (a b : ℂ) : ℕ → ℂ
  | 0 => 1
  | 1 => -(a * b)
  | _ + 2 => 0

@[simp]
theorem twoPhi0BCoeff_zero (a b : ℂ) : twoPhi0BCoeff a b 0 = 1 := by
  unfold twoPhi0BCoeff; rfl

@[simp]
theorem twoPhi0BCoeff_one (a b : ℂ) : twoPhi0BCoeff a b 1 = -(a * b) := by
  unfold twoPhi0BCoeff; rfl

@[simp]
theorem twoPhi0BCoeff_add_two (a b : ℂ) (m : ℕ) : twoPhi0BCoeff a b (m + 2) = 0 := by
  unfold twoPhi0BCoeff; rfl

/-- The $q$-Kummer $E$-resummation $\mathrm{U}_{q,E}(a, b; x)$ of ${}_2\phi_0(a, b; -; q, x)$,
defined via the meromorphic continuation `qBorelMerom` of ${}_2\phi_1(a, b; 0; q, -t)$
(`\eqref{2phi0BorelLaplaceK}`). -/
noncomputable def uKumE (q : ℝ) (a b x : ℂ) : ℂ :=
  qLaplaceE q
    (fun t ↦ qBorelMerom (q : ℂ) (twoPhi0ACoeff a b) (twoPhi0BCoeff a b) (t / (q : ℂ))) x

/-- Defining formula for `uKumE`. -/
theorem uKumE_def (q : ℝ) (a b x : ℂ) :
    uKumE q a b x =
      qLaplaceE q
        (fun t ↦ qBorelMerom (q : ℂ) (twoPhi0ACoeff a b) (twoPhi0BCoeff a b) (t / (q : ℂ))) x := by
  unfold uKumE; rfl

/-- The $q$-Kummer $\theta$-resummation $\mathrm{U}_{q,\theta}(a, b; x)$ of
${}_2\phi_0(a, b; -; q, x)$, defined via the meromorphic continuation `qBorelMerom` of
${}_2\phi_1(a, b; 0; q, -t)$ (`\eqref{2phi0BorelLaplaceK}`). -/
noncomputable def uKumTheta (q : ℝ) (a b x : ℂ) : ℂ :=
  qLaplaceTheta q
    (fun t ↦ qBorelMerom (q : ℂ) (twoPhi0ACoeff a b) (twoPhi0BCoeff a b) (t / (q : ℂ))) x

/-- Defining formula for `uKumTheta`. -/
theorem uKumTheta_def (q : ℝ) (a b x : ℂ) :
    uKumTheta q a b x =
      qLaplaceTheta q
        (fun t ↦ qBorelMerom (q : ℂ) (twoPhi0ACoeff a b) (twoPhi0BCoeff a b) (t / (q : ℂ))) x := by
  unfold uKumTheta; rfl

/-- The $q$-Kummer $\lambda$-resummation $\mathrm{U}_{q,\lambda}(a, b; x)$ of
${}_2\phi_0(a, b; -; q, x)$, defined via the meromorphic continuation `qBorelMerom` of
${}_2\phi_1(a, b; 0; q, -t)$ (`\eqref{2phi0BorelLaplaceL}`). -/
noncomputable def uKumDiscrete (q : ℝ) (lam a b x : ℂ) : ℂ :=
  qLaplaceDiscrete q lam
    (fun t ↦ qBorelMerom (q : ℂ) (twoPhi0ACoeff a b) (twoPhi0BCoeff a b) (t / (q : ℂ))) x

/-- Defining formula for `uKumDiscrete`. -/
theorem uKumDiscrete_def (q : ℝ) (lam a b x : ℂ) :
    uKumDiscrete q lam a b x =
      qLaplaceDiscrete q lam
        (fun t ↦ qBorelMerom (q : ℂ) (twoPhi0ACoeff a b) (twoPhi0BCoeff a b) (t / (q : ℂ))) x := by
  unfold uKumDiscrete; rfl

/-- The Ismail--Li one-parameter family $F_q(z; s)$ generalizing Ramanujan's function
$A_q(z) = F_q(z; 0)$. -/
noncomputable def ismailLiF (q z s : ℂ) : ℂ :=
  Complex.exp (Real.pi * Complex.I * s) *
    ∑' n : ℤ,
      (-1 : ℂ) ^ n * q ^ ((n + s) ^ 2) * z ^ (n + s) /
        QCalculus.complexQPochhammer q q (n + s)

/-- Defining formula for `ismailLiF`. -/
theorem ismailLiF_def (q z s : ℂ) :
    ismailLiF q z s =
      Complex.exp (Real.pi * Complex.I * s) *
        ∑' n : ℤ,
          (-1 : ℂ) ^ n * q ^ ((n + s) ^ 2) * z ^ (n + s) /
            QCalculus.complexQPochhammer q q (n + s) := by
  unfold ismailLiF; rfl

end Papers.arxiv_2611_12688
