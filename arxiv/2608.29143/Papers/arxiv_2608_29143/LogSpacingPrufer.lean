module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Laura Battagliola, Oscar Peralta,
   "Least Variability in a Polynomial-Square Class of Rational Kernels", arXiv:2608.29143,
   https://arxiv.org/abs/2608.29143. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.GenLaguerre
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Logarithmic Laguerre Zero Spacing, Prüfer-Angle Engine, and Large-Degree Comparison

This module formalizes under standard Lean axioms the logarithmic zero-spacing infrastructure
for classical Laguerre polynomials $L_n = L_n^{(0)}$: adjacent relative zero gaps $\gamma_{j,n}$,
minimal adjacent relative gaps $\Delta_n$, logarithmic zero gaps, the hyperbolic bridge
$\Delta_n = \sinh^2(\ell_n / 2)$, the logarithmic normal form ODE $w_n'' + W_n w_n = 0$, the
global branch-cut-free Prüfer-angle engine, the universal lower bound
$\ell_n \ge \pi / (n + 1/2)$, and the large-degree strict comparison
$\ell_{n+1} < \pi / (n + 1/2) \le \ell_n$ for all $n \ge 5$.

## Main declarations

* `Papers.arxiv_2608_29143.adjLeftIdx`,
  `Papers.arxiv_2608_29143.adjRightIdx`, `Papers.arxiv_2608_29143.adjGap`,
  `Papers.arxiv_2608_29143.minAdjGap`, `Papers.arxiv_2608_29143.logLaguerreGap`,
  `Papers.arxiv_2608_29143.minLogLaguerreGap`, `Papers.arxiv_2608_29143.adjGap_eq_sinh_sq`,
  `Papers.arxiv_2608_29143.minAdjGap_eq_sinh_sq`,
  `Papers.arxiv_2608_29143.minAdjGap_lt_iff_minLogLaguerreGap_lt`: adjacent relative gaps,
  logarithmic gaps, and the hyperbolic bridge $\Delta_n = \sinh^2(\ell_n / 2)$.
* `Papers.arxiv_2608_29143.logLaguerreFun`, `Papers.arxiv_2608_29143.logLaguerrePotential`,
  `Papers.arxiv_2608_29143.logLaguerreFun_eq_zero_iff`,
  `Papers.arxiv_2608_29143.deriv_logLaguerreFun_ne_zero_of_eq_zero`,
  `Papers.arxiv_2608_29143.second_deriv_logLaguerreFun_add`,
  `Papers.arxiv_2608_29143.logLaguerrePotential_le`,
  `Papers.arxiv_2608_29143.logLaguerrePotential_eq_iff`: logarithmic normal form
  $w_n''(s) + W_n(s) w_n(s) = 0$ and the sharp potential bound $W_n(s) \le (n + 1/2)^2$.
* `Papers.arxiv_2608_29143.pruferRadius`, `Papers.arxiv_2608_29143.pruferIntegrand`,
  `Papers.arxiv_2608_29143.pruferAngle`, `Papers.arxiv_2608_29143.hasDerivAt_pruferAngle`,
  `Papers.arxiv_2608_29143.deriv_logLaguerreFun_eq_prufer`,
  `Papers.arxiv_2608_29143.mul_logLaguerreFun_eq_prufer`,
  `Papers.arxiv_2608_29143.exists_le_logLaguerrePotential_of_consecutive_zeros`,
  `Papers.arxiv_2608_29143.minLogLaguerreGap_ge`, `Papers.arxiv_2608_29143.minAdjGap_ge`:
  global Prüfer-angle representation and universal lower bounds $\ell_n \ge \pi / (n + 1/2)$ and
  $\Delta_n \ge \sinh^2(\pi / (2n + 1))$.
* `Papers.arxiv_2608_29143.sq_lt_logLaguerrePotential_succ_iff`,
  `Papers.arxiv_2608_29143.log_sub_log_potential_interval`,
  `Papers.arxiv_2608_29143.two_pi_div_lt_log_potential_interval`,
  `Papers.arxiv_2608_29143.minLogLaguerreGap_succ_lt_of_five_le`,
  `Papers.arxiv_2608_29143.minLogLaguerreGap_succ_lt_of_five_le'`: strict comparison
  $\ell_{n+1} < \pi / (n + 1/2) \le \ell_n$ for all $n \ge 5$.

## Source correspondence

* `main-square-class_CME.tex` (arXiv:2608.29143, Section 6):
  - –: `adjGap`, `minAdjGap`, `logLaguerreGap`,
    `minLogLaguerreGap`, `adjGap_eq_sinh_sq`, `minAdjGap_eq_sinh_sq`,
    `minAdjGap_lt_iff_minLogLaguerreGap_lt`.
  - : `logLaguerreFun`, `logLaguerrePotential`, `logLaguerreFun_eq_zero_iff`,
    `deriv_logLaguerreFun_ne_zero_of_eq_zero`, `second_deriv_logLaguerreFun_add`,
    `logLaguerrePotential_le`, `logLaguerrePotential_eq_iff`.
  -  and : `exists_le_logLaguerrePotential_of_consecutive_zeros`,
    `minLogLaguerreGap_ge`, `minAdjGap_ge`.
  - : `sq_lt_logLaguerrePotential_succ_iff`,
    `log_sub_log_potential_interval`, `two_pi_div_lt_log_potential_interval`,
    `minLogLaguerreGap_succ_lt_of_five_le`, `minLogLaguerreGap_succ_lt_of_five_le'`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Filter MeasureTheory Polynomial Set
open scoped Topology

namespace Papers.arxiv_2608_29143

/-! ### Section 1: Adjacent Relative Gaps, Logarithmic Gaps, and Hyperbolic Bridge -/

/-- Left endpoint index `j` in `Fin n` for an adjacent zero pair `j : Fin (n - 1)`. -/
def adjLeftIdx {n : ℕ} (j : Fin (n - 1)) : Fin n :=
  ⟨j.val, by omega⟩

/-- Right endpoint index `j + 1` in `Fin n` for an adjacent zero pair `j : Fin (n - 1)`. -/
def adjRightIdx {n : ℕ} (j : Fin (n - 1)) : Fin n :=
  ⟨j.val + 1, by omega⟩

/-- Coordinate projection for `adjLeftIdx`. -/
@[simp]
theorem adjLeftIdx_val {n : ℕ} (j : Fin (n - 1)) : (adjLeftIdx j).val = j.val :=
  rfl

/-- Coordinate projection for `adjRightIdx`. -/
@[simp]
theorem adjRightIdx_val {n : ℕ} (j : Fin (n - 1)) : (adjRightIdx j).val = j.val + 1 :=
  rfl

/-- Strict order `adjLeftIdx j < adjRightIdx j` in `Fin n`. -/
theorem adjLeftIdx_lt_adjRightIdx {n : ℕ} (j : Fin (n - 1)) :
    adjLeftIdx j < adjRightIdx j :=
  Fin.mk_lt_mk.mpr (Nat.lt_succ_self j.val)

/-- Adjacent relative zero gap $\gamma_{j,n} = (x_{j+1,n} - x_{j,n})^2 / (4 x_{j,n} x_{j+1,n})$
for the `j`-th adjacent pair of zeros of $L_n$. -/
noncomputable def adjGap (n : ℕ) (j : Fin (n - 1)) : ℝ :=
  (Polynomial.genLaguerreZero 0 n (adjRightIdx j) -
    Polynomial.genLaguerreZero 0 n (adjLeftIdx j)) ^ 2 /
    (4 * Polynomial.genLaguerreZero 0 n (adjLeftIdx j) *
      Polynomial.genLaguerreZero 0 n (adjRightIdx j))

/-- Definitional expansion of `adjGap`. -/
theorem adjGap_def (n : ℕ) (j : Fin (n - 1)) :
    adjGap n j =
      (Polynomial.genLaguerreZero 0 n (adjRightIdx j) -
        Polynomial.genLaguerreZero 0 n (adjLeftIdx j)) ^ 2 /
        (4 * Polynomial.genLaguerreZero 0 n (adjLeftIdx j) *
          Polynomial.genLaguerreZero 0 n (adjRightIdx j)) :=
  rfl

/-- Every adjacent relative zero gap $\gamma_{j,n}$ is strictly positive. -/
theorem adjGap_pos (n : ℕ) (j : Fin (n - 1)) : 0 < adjGap n j := by
  rw [adjGap_def]
  have hx : 0 < Polynomial.genLaguerreZero 0 n (adjLeftIdx j) :=
    Polynomial.genLaguerreZero_pos (by norm_num) n (adjLeftIdx j)
  have hy : 0 < Polynomial.genLaguerreZero 0 n (adjRightIdx j) :=
    Polynomial.genLaguerreZero_pos (by norm_num) n (adjRightIdx j)
  have hlt : Polynomial.genLaguerreZero 0 n (adjLeftIdx j) <
      Polynomial.genLaguerreZero 0 n (adjRightIdx j) :=
    Polynomial.strictMono_genLaguerreZero (by norm_num) n (adjLeftIdx_lt_adjRightIdx j)
  have hsub : 0 < Polynomial.genLaguerreZero 0 n (adjRightIdx j) -
      Polynomial.genLaguerreZero 0 n (adjLeftIdx j) := sub_pos.mpr hlt
  positivity

/-- Minimal adjacent relative zero gap $\Delta_n$ for $n \ge 2$ (and $0$ for $n < 2$). -/
noncomputable def minAdjGap (n : ℕ) : ℝ :=
  if h : 2 ≤ n then
    (Finset.univ : Finset (Fin (n - 1))).inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (adjGap n)
  else 0

/-- Definitional expansion of `minAdjGap`. -/
theorem minAdjGap_def (n : ℕ) :
    minAdjGap n =
      if h : 2 ≤ n then
        (Finset.univ : Finset (Fin (n - 1))).inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (adjGap n)
      else 0 :=
  rfl

/-- For $n \ge 2$, $\Delta_n$ is attained by some adjacent index `j : Fin (n - 1)`. -/
theorem exists_minAdjGap_eq {n : ℕ} (hn : 2 ≤ n) :
    ∃ j : Fin (n - 1), minAdjGap n = adjGap n j := by
  rw [minAdjGap_def, dite_eq_left hn]
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' (s := (Finset.univ : Finset (Fin (n - 1))))
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (adjGap n)
  exact ⟨j, hj⟩

/-- For $n \ge 2$, the minimal adjacent relative zero gap $\Delta_n$ is strictly positive. -/
theorem minAdjGap_pos {n : ℕ} (hn : 2 ≤ n) : 0 < minAdjGap n := by
  obtain ⟨j, hj⟩ := exists_minAdjGap_eq hn
  rw [hj]
  exact adjGap_pos n j

/-- For $n \ge 2$, $\Delta_n \le \gamma_{j,n}$ for every adjacent index `j`. -/
theorem minAdjGap_le {n : ℕ} (hn : 2 ≤ n) (j : Fin (n - 1)) : minAdjGap n ≤ adjGap n j := by
  rw [minAdjGap_def, dite_eq_left hn]
  exact Finset.inf'_le (adjGap n) (Finset.mem_univ j)

/-- For $n \ge 2$, $\Delta_n$ equals the infimum of the range of `adjGap n`. -/
theorem minAdjGap_eq_sInf {n : ℕ} (hn : 2 ≤ n) :
    minAdjGap n = sInf (Set.range (adjGap n)) := by
  obtain ⟨j₀, hj₀⟩ := exists_minAdjGap_eq hn
  refine le_antisymm (le_csInf ⟨adjGap n j₀, Set.mem_range_self j₀⟩ ?_)
    (csInf_le ⟨minAdjGap n, ?_⟩ ⟨j₀, hj₀.symm⟩)
  · rintro x ⟨j, rfl⟩; exact minAdjGap_le hn j
  · rintro x ⟨j, rfl⟩; exact minAdjGap_le hn j

/-- Logarithmic gap $z_{j+1,n} - z_{j,n} = \log x_{j+1,n} - \log x_{j,n}$ between consecutive
zeros of $L_n$. -/
noncomputable def logLaguerreGap (n : ℕ) (j : Fin (n - 1)) : ℝ :=
  Real.log (Polynomial.genLaguerreZero 0 n (adjRightIdx j)) -
    Real.log (Polynomial.genLaguerreZero 0 n (adjLeftIdx j))

/-- Definitional expansion of `logLaguerreGap`. -/
theorem logLaguerreGap_def (n : ℕ) (j : Fin (n - 1)) :
    logLaguerreGap n j =
      Real.log (Polynomial.genLaguerreZero 0 n (adjRightIdx j)) -
        Real.log (Polynomial.genLaguerreZero 0 n (adjLeftIdx j)) :=
  rfl

/-- Every logarithmic zero gap $z_{j+1,n} - z_{j,n}$ is strictly positive. -/
theorem logLaguerreGap_pos (n : ℕ) (j : Fin (n - 1)) : 0 < logLaguerreGap n j := by
  rw [logLaguerreGap_def, sub_pos]
  exact Real.log_lt_log (Polynomial.genLaguerreZero_pos (by norm_num) n (adjLeftIdx j))
    (Polynomial.strictMono_genLaguerreZero (by norm_num) n (adjLeftIdx_lt_adjRightIdx j))

/-- Minimal logarithmic zero gap $\ell_n$ for $n \ge 2$ (and $0$ for $n < 2$). -/
noncomputable def minLogLaguerreGap (n : ℕ) : ℝ :=
  if h : 2 ≤ n then
    (Finset.univ : Finset (Fin (n - 1))).inf'
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (logLaguerreGap n)
  else 0

/-- Definitional expansion of `minLogLaguerreGap`. -/
theorem minLogLaguerreGap_def (n : ℕ) :
    minLogLaguerreGap n =
      if h : 2 ≤ n then
        (Finset.univ : Finset (Fin (n - 1))).inf'
          ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (logLaguerreGap n)
      else 0 :=
  rfl

/-- For $n \ge 2$, $\ell_n$ is attained by some adjacent index `j : Fin (n - 1)`. -/
theorem exists_minLogLaguerreGap_eq {n : ℕ} (hn : 2 ≤ n) :
    ∃ j : Fin (n - 1), minLogLaguerreGap n = logLaguerreGap n j := by
  rw [minLogLaguerreGap_def, dite_eq_left hn]
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' (s := (Finset.univ : Finset (Fin (n - 1))))
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (logLaguerreGap n)
  exact ⟨j, hj⟩

/-- For $n \ge 2$, the minimal logarithmic zero gap $\ell_n$ is strictly positive. -/
theorem minLogLaguerreGap_pos {n : ℕ} (hn : 2 ≤ n) : 0 < minLogLaguerreGap n := by
  obtain ⟨j, hj⟩ := exists_minLogLaguerreGap_eq hn
  rw [hj]
  exact logLaguerreGap_pos n j

/-- For $n \ge 2$, $\ell_n \le z_{j+1,n} - z_{j,n}$ for every adjacent index `j`. -/
theorem minLogLaguerreGap_le {n : ℕ} (hn : 2 ≤ n) (j : Fin (n - 1)) :
    minLogLaguerreGap n ≤ logLaguerreGap n j := by
  rw [minLogLaguerreGap_def, dite_eq_left hn]
  exact Finset.inf'_le (logLaguerreGap n) (Finset.mem_univ j)

/-- Algebraic-hyperbolic identity for $0 < x < y$:
$(y - x)^2 / (4 x y) = \sinh^2((\log y - \log x) / 2)$. -/
theorem adjGap_eq_sinh_sq {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    (y - x) ^ 2 / (4 * x * y) = Real.sinh ((Real.log y - Real.log x) / 2) ^ 2 := by
  have hy : 0 < y := hx.trans hxy
  rw [Real.sinh_eq, div_pow,
    sub_sq (Real.exp ((Real.log y - Real.log x) / 2)) (Real.exp (-((Real.log y - Real.log x) / 2)))]
  have h1 : Real.exp ((Real.log y - Real.log x) / 2) ^ 2 = y / x := by
    rw [← Real.exp_nat_mul]; ring_nf; rw [Real.exp_sub, Real.exp_log hy, Real.exp_log hx]; ring
  have h2 : Real.exp (-((Real.log y - Real.log x) / 2)) ^ 2 = x / y := by
    rw [← Real.exp_nat_mul]; ring_nf
    rw [← sub_eq_neg_add, Real.exp_sub, Real.exp_log hx, Real.exp_log hy]; ring
  have h3 : Real.exp ((Real.log y - Real.log x) / 2) *
      Real.exp (-((Real.log y - Real.log x) / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [h1, h2, mul_assoc 2, h3]
  field_simp
  ring

private lemma sinh_half_sq_strictMonoOn :
    StrictMonoOn (fun u : ℝ ↦ Real.sinh (u / 2) ^ 2) (Set.Ici 0) := by
  intro u hu v hv huv
  have hu0 : 0 ≤ Real.sinh (u / 2) := Real.sinh_nonneg_iff.mpr (by linarith [Set.mem_Ici.mp hu])
  have huv_sinh : Real.sinh (u / 2) < Real.sinh (v / 2) := Real.sinh_strictMono (by linarith)
  nlinarith

/-- Bridge between minimal relative gap and minimal logarithmic gap:
$\Delta_n = \sinh^2(\ell_n / 2)$ for all $n \ge 2$. -/
theorem minAdjGap_eq_sinh_sq {n : ℕ} (hn : 2 ≤ n) :
    minAdjGap n = Real.sinh (minLogLaguerreGap n / 2) ^ 2 := by
  have hterm : ∀ j : Fin (n - 1), adjGap n j = Real.sinh (logLaguerreGap n j / 2) ^ 2 := fun j ↦
    adjGap_eq_sinh_sq (Polynomial.genLaguerreZero_pos (by norm_num) n (adjLeftIdx j))
      (Polynomial.strictMono_genLaguerreZero (by norm_num) n (adjLeftIdx_lt_adjRightIdx j))
  obtain ⟨j₁, hj₁⟩ := exists_minAdjGap_eq hn
  obtain ⟨j₂, hj₂⟩ := exists_minLogLaguerreGap_eq hn
  refine le_antisymm ?_ ?_
  · rw [hj₂, ← hterm j₂]; exact minAdjGap_le hn j₂
  · rw [hj₁, hterm j₁]
    exact sinh_half_sq_strictMonoOn.monotoneOn
      (Set.mem_Ici.mpr (minLogLaguerreGap_pos hn).le)
      (Set.mem_Ici.mpr (logLaguerreGap_pos n j₁).le) (minLogLaguerreGap_le hn j₁)

/-- Strict monotonicity equivalence $\Delta_m < \Delta_n \iff \ell_m < \ell_n$ for $m, n \ge 2$. -/
theorem minAdjGap_lt_iff_minLogLaguerreGap_lt {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    minAdjGap m < minAdjGap n ↔ minLogLaguerreGap m < minLogLaguerreGap n := by
  rw [minAdjGap_eq_sinh_sq hm, minAdjGap_eq_sinh_sq hn]
  exact sinh_half_sq_strictMonoOn.lt_iff_lt
    (Set.mem_Ici.mpr (minLogLaguerreGap_pos hm).le)
    (Set.mem_Ici.mpr (minLogLaguerreGap_pos hn).le)

/-! ### Section 2: Logarithmic Normal Form -/

/-- Logarithmic-coordinate Laguerre eigenfunction
$w_n(s) = \exp(-e^s / 2) L_n(e^s)$ for $s \in \mathbb{R}$. -/
noncomputable def logLaguerreFun (n : ℕ) (s : ℝ) : ℝ :=
  Real.exp (-Real.exp s / 2) * (Polynomial.genLaguerre ℝ 0 n).eval (Real.exp s)

/-- Definitional expansion of `logLaguerreFun`. -/
theorem logLaguerreFun_def (n : ℕ) (s : ℝ) :
    logLaguerreFun n s =
      Real.exp (-Real.exp s / 2) * (Polynomial.genLaguerre ℝ 0 n).eval (Real.exp s) :=
  rfl

/-- Effective logarithmic potential
$W_n(s) = (n + 1/2) e^s - e^{2s} / 4$ for $s \in \mathbb{R}$. -/
noncomputable def logLaguerrePotential (n : ℕ) (s : ℝ) : ℝ :=
  ((n : ℝ) + 1 / 2) * Real.exp s - Real.exp (2 * s) / 4

/-- Definitional expansion of `logLaguerrePotential`. -/
theorem logLaguerrePotential_def (n : ℕ) (s : ℝ) :
    logLaguerrePotential n s = ((n : ℝ) + 1 / 2) * Real.exp s - Real.exp (2 * s) / 4 :=
  rfl

/-- The zeros of $w_n(s)$ are precisely $z_{r,n} = \log x_{r,n}$ for `r : Fin n`. -/
theorem logLaguerreFun_eq_zero_iff (n : ℕ) (s : ℝ) :
    logLaguerreFun n s = 0 ↔ ∃ r : Fin n, s = Real.log (Polynomial.genLaguerreZero 0 n r) := by
  rw [logLaguerreFun_def, mul_eq_zero, or_iff_right (Real.exp_pos _).ne']
  rw [← IsRoot.def, ← Polynomial.mem_roots (Polynomial.genLaguerre_ne_zero ℝ 0 n),
    Polynomial.mem_roots_genLaguerre_iff_exists_genLaguerreZero (by norm_num : (-1 : ℝ) < 0) n]
  constructor
  · rintro ⟨r, hr⟩; exact ⟨r, by rw [hr, Real.log_exp]⟩
  · rintro ⟨r, rfl⟩
    exact ⟨r, (Real.exp_log (Polynomial.genLaguerreZero_pos (by norm_num : (-1 : ℝ) < 0) n r)).symm⟩

private noncomputable def logLaguerreDerivExpr (n : ℕ) (s : ℝ) : ℝ :=
  Real.exp (-Real.exp s / 2) *
    (Real.exp s * (Polynomial.genLaguerre ℝ 0 n).derivative.eval (Real.exp s) -
      Real.exp s / 2 * (Polynomial.genLaguerre ℝ 0 n).eval (Real.exp s))

private lemma hasDerivAt_logLaguerreFun (n : ℕ) (s : ℝ) :
    HasDerivAt (logLaguerreFun n) (logLaguerreDerivExpr n s) s := by
  have ht : HasDerivAt Real.exp (Real.exp s) s := Real.hasDerivAt_exp s
  have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-Real.exp x / 2))
      (Real.exp (-Real.exp s / 2) * (-Real.exp s / 2)) s := by
    have h1 : (fun x : ℝ ↦ Real.exp (-Real.exp x / 2)) =
        fun x : ℝ ↦ Real.exp (Real.exp x * (-1 / 2)) := by ext x; ring_nf
    rw [h1]
    refine (ht.mul_const (-1 / 2)).exp.congr_deriv ?_
    ring_nf
  have hpoly : HasDerivAt (fun x : ℝ ↦ (Polynomial.genLaguerre ℝ 0 n).eval (Real.exp x))
      ((Polynomial.genLaguerre ℝ 0 n).derivative.eval (Real.exp s) * Real.exp s) s :=
    ((Polynomial.genLaguerre ℝ 0 n).hasDerivAt (Real.exp s)).comp s ht
  refine (hexp.mul hpoly).congr_deriv ?_
  rw [logLaguerreDerivExpr]
  ring

private lemma deriv_logLaguerreFun_eq (n : ℕ) (s : ℝ) :
    deriv (logLaguerreFun n) s = logLaguerreDerivExpr n s :=
  (hasDerivAt_logLaguerreFun n s).deriv

/-- Every zero of $w_n$ is simple: $w_n(s) = 0 \implies w_n'(s) \ne 0$. -/
theorem deriv_logLaguerreFun_ne_zero_of_eq_zero {n : ℕ} {s : ℝ}
    (hs : logLaguerreFun n s = 0) : deriv (logLaguerreFun n) s ≠ 0 := by
  have hL0 : (Polynomial.genLaguerre ℝ 0 n).eval (Real.exp s) = 0 := by
    rw [logLaguerreFun_def] at hs
    exact (mul_eq_zero.mp hs).resolve_left (Real.exp_pos _).ne'
  obtain ⟨u, v, huv⟩ := Polynomial.separable_genLaguerre (by norm_num : (-1 : ℝ) < 0) n
  have huv_eval := congrArg (eval (Real.exp s)) huv
  simp only [eval_add, eval_mul, eval_one, hL0, mul_zero, zero_add] at huv_eval
  have hL1 : (Polynomial.genLaguerre ℝ 0 n).derivative.eval (Real.exp s) ≠ 0 := by
    intro hzero; rw [hzero, mul_zero] at huv_eval; exact zero_ne_one huv_eval
  rw [deriv_logLaguerreFun_eq, logLaguerreDerivExpr, hL0, mul_zero, sub_zero]
  exact mul_ne_zero (Real.exp_pos _).ne' (mul_ne_zero (Real.exp_pos _).ne' hL1)

private lemma hasDerivAt_deriv_logLaguerreFun (n : ℕ) (s : ℝ) :
    HasDerivAt (deriv (logLaguerreFun n))
      (-logLaguerrePotential n s * logLaguerreFun n s) s := by
  have hfun : deriv (logLaguerreFun n) = logLaguerreDerivExpr n :=
    funext (deriv_logLaguerreFun_eq n)
  rw [hfun]
  set L := Polynomial.genLaguerre ℝ 0 n
  have ht : HasDerivAt Real.exp (Real.exp s) s := Real.hasDerivAt_exp s
  have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-Real.exp x / 2))
      (Real.exp (-Real.exp s / 2) * (-Real.exp s / 2)) s := by
    have h1 : (fun x : ℝ ↦ Real.exp (-Real.exp x / 2)) =
        fun x : ℝ ↦ Real.exp (Real.exp x * (-1 / 2)) := by ext x; ring_nf
    rw [h1]
    refine (ht.mul_const (-1 / 2)).exp.congr_deriv ?_
    ring_nf
  have hL0 : HasDerivAt (fun x : ℝ ↦ L.eval (Real.exp x))
      (L.derivative.eval (Real.exp s) * Real.exp s) s :=
    (L.hasDerivAt (Real.exp s)).comp s ht
  have hL1 : HasDerivAt (fun x : ℝ ↦ L.derivative.eval (Real.exp x))
      (L.derivative.derivative.eval (Real.exp s) * Real.exp s) s :=
    (L.derivative.hasDerivAt (Real.exp s)).comp s ht
  have hbr : HasDerivAt
      (fun x : ℝ ↦ Real.exp x * L.derivative.eval (Real.exp x) -
        Real.exp x / 2 * L.eval (Real.exp x))
      ((Real.exp s * L.derivative.eval (Real.exp s) +
        Real.exp s * (L.derivative.derivative.eval (Real.exp s) * Real.exp s)) -
        ((Real.exp s / 2) * L.eval (Real.exp s) +
          (Real.exp s / 2) * (L.derivative.eval (Real.exp s) * Real.exp s))) s :=
    (ht.mul hL1).sub ((ht.div_const 2).mul hL0)
  refine (hexp.mul hbr).congr_deriv ?_
  have hode := congrArg (eval (Real.exp s)) (Polynomial.genLaguerre_ode ℝ 0 n)
  simp only [eval_add, eval_mul, eval_sub, eval_C, eval_X, eval_zero, zero_add] at hode
  have hode' : Real.exp s * L.derivative.derivative.eval (Real.exp s) +
      (1 - Real.exp s) * L.derivative.eval (Real.exp s) +
      (n : ℝ) * L.eval (Real.exp s) = 0 := hode
  have hexp2 : Real.exp (2 * s) = Real.exp s * Real.exp s := by
    rw [show 2 * s = s + s by ring, Real.exp_add]
  rw [logLaguerrePotential_def, logLaguerreFun_def, hexp2]
  dsimp only [L] at hode' ⊢
  linear_combination Real.exp (-Real.exp s / 2) * Real.exp s * hode'

/-- Logarithmic normal form ODE: $w_n''(s) + W_n(s) w_n(s) = 0$ for all $s \in \mathbb{R}$. -/
theorem second_deriv_logLaguerreFun_add (n : ℕ) (s : ℝ) :
    deriv (deriv (logLaguerreFun n)) s + logLaguerrePotential n s * logLaguerreFun n s = 0 := by
  rw [(hasDerivAt_deriv_logLaguerreFun n s).deriv]
  ring

/-- Universal upper bound $W_n(s) \le (n + 1/2)^2$ on the effective potential. -/
theorem logLaguerrePotential_le (n : ℕ) (s : ℝ) :
    logLaguerrePotential n s ≤ ((n : ℝ) + 1 / 2) ^ 2 := by
  have hexp2 : Real.exp (2 * s) = Real.exp s ^ 2 := by
    rw [show 2 * s = s + s by ring, Real.exp_add, sq]
  rw [logLaguerrePotential_def, hexp2]
  nlinarith [sq_nonneg (Real.exp s - (2 * (n : ℝ) + 1))]

/-- Equality $W_n(s) = (n + 1/2)^2$ holds if and only if $e^s = 2n + 1$. -/
theorem logLaguerrePotential_eq_iff (n : ℕ) (s : ℝ) :
    logLaguerrePotential n s = ((n : ℝ) + 1 / 2) ^ 2 ↔ Real.exp s = 2 * (n : ℝ) + 1 := by
  have hexp2 : Real.exp (2 * s) = Real.exp s ^ 2 := by
    rw [show 2 * s = s + s by ring, Real.exp_add, sq]
  rw [logLaguerrePotential_def, hexp2]
  have hid : ((n : ℝ) + 1 / 2) ^ 2 - (((n : ℝ) + 1 / 2) * Real.exp s - Real.exp s ^ 2 / 4) =
      (Real.exp s - (2 * (n : ℝ) + 1)) ^ 2 / 4 := by ring
  constructor
  · intro heq
    have hsq : (Real.exp s - (2 * (n : ℝ) + 1)) ^ 2 = 0 := by linarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · intro heq; rw [heq]; ring

/-! ### Section 3: Global Prüfer-Angle Engine and Universal Gap Lower Bound -/

/-- Prüfer radial amplitude $r(s) = \sqrt{w_n'(s)^2 + k^2 w_n(s)^2}$. -/
noncomputable def pruferRadius (n : ℕ) (k s : ℝ) : ℝ :=
  √(deriv (logLaguerreFun n) s ^ 2 + k ^ 2 * logLaguerreFun n s ^ 2)

/-- For $k > 0$, the Prüfer radius $r(s)$ is strictly positive for all $s \in \mathbb{R}$. -/
theorem pruferRadius_pos (n : ℕ) {k : ℝ} (hk : 0 < k) (s : ℝ) :
    0 < pruferRadius n k s := by
  rw [pruferRadius, Real.sqrt_pos]
  by_cases hw : logLaguerreFun n s = 0
  · have hd : deriv (logLaguerreFun n) s ≠ 0 := deriv_logLaguerreFun_ne_zero_of_eq_zero hw
    positivity
  · positivity

private lemma pruferRadius_sq (n : ℕ) (k s : ℝ) :
    pruferRadius n k s ^ 2 = deriv (logLaguerreFun n) s ^ 2 + k ^ 2 * logLaguerreFun n s ^ 2 := by
  rw [pruferRadius, Real.sq_sqrt (by positivity)]

/-- Integrand $k (w_n'(u)^2 + W_n(u) w_n(u)^2) / (w_n'(u)^2 + k^2 w_n(u)^2)$ for the
branch-cut-free Prüfer angle. -/
noncomputable def pruferIntegrand (n : ℕ) (k u : ℝ) : ℝ :=
  k * (deriv (logLaguerreFun n) u ^ 2 + logLaguerrePotential n u * logLaguerreFun n u ^ 2) /
    (deriv (logLaguerreFun n) u ^ 2 + k ^ 2 * logLaguerreFun n u ^ 2)

/-- Branch-cut-free global Prüfer angle $\theta(s)$ for $w_n$ with parameter $k > 0$. -/
noncomputable def pruferAngle (n : ℕ) (k s : ℝ) : ℝ :=
  Complex.arg
      ⟨deriv (logLaguerreFun n) 0 / pruferRadius n k 0,
        k * logLaguerreFun n 0 / pruferRadius n k 0⟩ +
    ∫ u in (0 : ℝ)..s, pruferIntegrand n k u

private lemma continuous_logLaguerreFun (n : ℕ) : Continuous (logLaguerreFun n) :=
  continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_logLaguerreFun n s).continuousAt

private lemma continuous_deriv_logLaguerreFun (n : ℕ) : Continuous (deriv (logLaguerreFun n)) :=
  continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_deriv_logLaguerreFun n s).continuousAt

private lemma continuous_logLaguerrePotential (n : ℕ) : Continuous (logLaguerrePotential n) := by
  unfold logLaguerrePotential
  fun_prop

private lemma continuous_pruferIntegrand (n : ℕ) {k : ℝ} (hk : 0 < k) :
    Continuous (pruferIntegrand n k) := by
  unfold pruferIntegrand
  refine Continuous.div ?_ ?_ fun u ↦ ?_
  · exact continuous_const.mul ((continuous_deriv_logLaguerreFun n).pow 2 |>.add
      ((continuous_logLaguerrePotential n).mul ((continuous_logLaguerreFun n).pow 2)))
  · exact (continuous_deriv_logLaguerreFun n).pow 2 |>.add
      (continuous_const.mul ((continuous_logLaguerreFun n).pow 2))
  · have hr := pruferRadius_pos n hk u
    rw [← pruferRadius_sq]
    exact (pow_pos hr 2).ne'

/-- The Prüfer angle $\theta(s)$ is differentiable everywhere with derivative
`pruferIntegrand n k s`. -/
theorem hasDerivAt_pruferAngle (n : ℕ) {k : ℝ} (hk : 0 < k) (s : ℝ) :
    HasDerivAt (pruferAngle n k) (pruferIntegrand n k s) s := by
  unfold pruferAngle
  have hint : HasDerivAt (fun x : ℝ ↦ ∫ u in (0 : ℝ)..x, pruferIntegrand n k u)
      (pruferIntegrand n k s) s :=
    intervalIntegral.integral_hasDerivAt_right
      ((continuous_pruferIntegrand n hk).intervalIntegrable 0 s)
      ((continuous_pruferIntegrand n hk).stronglyMeasurableAtFilter volume (𝓝 s))
      (continuous_pruferIntegrand n hk).continuousAt
  exact hint.const_add _

private lemma hasDerivAt_pruferRadius (n : ℕ) {k : ℝ} (hk : 0 < k) (s : ℝ) :
    HasDerivAt (pruferRadius n k)
      (deriv (logLaguerreFun n) s * logLaguerreFun n s *
        (k ^ 2 - logLaguerrePotential n s) / pruferRadius n k s) s := by
  have hw := hasDerivAt_logLaguerreFun n s
  have hdw := hasDerivAt_deriv_logLaguerreFun n s
  rw [← deriv_logLaguerreFun_eq] at hw
  have hq := (hdw.pow 2).add ((hw.pow 2).const_mul (k ^ 2))
  have hq_pos : deriv (logLaguerreFun n) s ^ 2 + k ^ 2 * logLaguerreFun n s ^ 2 ≠ 0 := by
    rw [← pruferRadius_sq]
    exact (pow_pos (pruferRadius_pos n hk s) 2).ne'
  refine (hq.sqrt hq_pos).congr_deriv ?_
  rw [pruferRadius]
  simp only [Pi.add_apply, Pi.pow_apply]
  have hr_ne : √(deriv (logLaguerreFun n) s ^ 2 + k ^ 2 * logLaguerreFun n s ^ 2) ≠ 0 :=
    (pruferRadius_pos n hk s).ne'
  field_simp
  ring

private lemma prufer_unit_circle (n : ℕ) {k : ℝ} (hk : 0 < k) (s : ℝ) :
    deriv (logLaguerreFun n) s / pruferRadius n k s = Real.cos (pruferAngle n k s) ∧
      k * logLaguerreFun n s / pruferRadius n k s = Real.sin (pruferAngle n k s) := by
  set w := logLaguerreFun n
  set dw := deriv (logLaguerreFun n)
  set r := pruferRadius n k
  set θ := pruferAngle n k
  set u₁ : ℝ → ℝ := fun x ↦ dw x / r x
  set u₂ : ℝ → ℝ := fun x ↦ k * w x / r x
  set Φ : ℝ → ℝ := fun x ↦ (u₁ x - Real.cos (θ x)) ^ 2 + (u₂ x - Real.sin (θ x)) ^ 2
  have hderiv_Φ : ∀ x : ℝ, HasDerivAt Φ 0 x := by
    intro x
    have hr_pos : 0 < r x := pruferRadius_pos n hk x
    have hr_ne : r x ≠ 0 := hr_pos.ne'
    have hr_sq : r x ^ 2 = dw x ^ 2 + k ^ 2 * w x ^ 2 := pruferRadius_sq n k x
    have hw_x := hasDerivAt_logLaguerreFun n x
    rw [← deriv_logLaguerreFun_eq] at hw_x
    have hdw_x := hasDerivAt_deriv_logLaguerreFun n x
    have hr_x := hasDerivAt_pruferRadius n hk x
    have hθ_x := hasDerivAt_pruferAngle n hk x
    have hu₁ : HasDerivAt u₁ (-pruferIntegrand n k x * u₂ x) x := by
      refine (hdw_x.div hr_x hr_ne).congr_deriv ?_
      dsimp only [dw, w, r, u₁, u₂]
      have hr_ne' : pruferRadius n k x ≠ 0 := hr_ne
      have hr_sq' : pruferRadius n k x ^ 2 =
          deriv (logLaguerreFun n) x ^ 2 + k ^ 2 * logLaguerreFun n x ^ 2 := hr_sq
      have hden : deriv (logLaguerreFun n) x ^ 2 + k ^ 2 * logLaguerreFun n x ^ 2 ≠ 0 :=
        (hr_sq' ▸ pow_pos hr_pos 2).ne'
      have hden2 : logLaguerreFun n x ^ 2 * k ^ 2 + deriv (logLaguerreFun n) x ^ 2 ≠ 0 := by
        rwa [add_comm, mul_comm (logLaguerreFun n x ^ 2)]
      rw [pruferIntegrand, hr_sq']
      field_simp
      rw [hr_sq']
      ring
    have hu₂ : HasDerivAt u₂ (pruferIntegrand n k x * u₁ x) x := by
      refine ((hw_x.const_mul k).div hr_x hr_ne).congr_deriv ?_
      dsimp only [dw, w, r, u₁, u₂]
      have hr_ne' : pruferRadius n k x ≠ 0 := hr_ne
      have hr_sq' : pruferRadius n k x ^ 2 =
          deriv (logLaguerreFun n) x ^ 2 + k ^ 2 * logLaguerreFun n x ^ 2 := hr_sq
      have hden : deriv (logLaguerreFun n) x ^ 2 + k ^ 2 * logLaguerreFun n x ^ 2 ≠ 0 :=
        (hr_sq' ▸ pow_pos hr_pos 2).ne'
      have hden2 : logLaguerreFun n x ^ 2 * k ^ 2 + deriv (logLaguerreFun n) x ^ 2 ≠ 0 := by
        rwa [add_comm, mul_comm (logLaguerreFun n x ^ 2)]
      rw [pruferIntegrand, hr_sq']
      field_simp
      rw [hr_sq']
      ring
    have hcos : HasDerivAt (fun t ↦ Real.cos (θ t)) (-Real.sin (θ x) * pruferIntegrand n k x) x :=
      (Real.hasDerivAt_cos (θ x)).comp x hθ_x
    have hsin : HasDerivAt (fun t ↦ Real.sin (θ t)) (Real.cos (θ x) * pruferIntegrand n k x) x :=
      (Real.hasDerivAt_sin (θ x)).comp x hθ_x
    refine ((hu₁.sub hcos).pow 2 |>.add ((hu₂.sub hsin).pow 2)).congr_deriv ?_
    dsimp only [Pi.sub_apply]
    ring
  have hΦ_const : ∀ x : ℝ, Φ x = Φ 0 :=
    fun x ↦ is_const_of_deriv_eq_zero (fun t ↦ (hderiv_Φ t).differentiableAt)
      (fun t ↦ (hderiv_Φ t).deriv) x 0
  have hΦ_zero : Φ 0 = 0 := by
    have hr0_pos : 0 < r 0 := pruferRadius_pos n hk 0
    have hr0_sq : r 0 ^ 2 = dw 0 ^ 2 + k ^ 2 * w 0 ^ 2 := pruferRadius_sq n k 0
    set z₀ : ℂ := ⟨dw 0 / r 0, k * w 0 / r 0⟩
    have hnsq : Complex.normSq z₀ = 1 := by
      rw [Complex.normSq_mk]
      field_simp [hr0_pos.ne']
      linarith
    have hnorm : ‖z₀‖ = 1 := by rw [Complex.norm_def, hnsq, Real.sqrt_one]
    have hz₀_ne : z₀ ≠ 0 := fun h ↦ by simp [h] at hnorm
    have hθ0 : θ 0 = z₀.arg := by simp [θ, pruferAngle, z₀, dw, w, r]
    have hcos0 : Real.cos (θ 0) = u₁ 0 := by rw [hθ0, Complex.cos_arg hz₀_ne, hnorm, div_one]
    have hsin0 : Real.sin (θ 0) = u₂ 0 := by rw [hθ0, Complex.sin_arg, hnorm, div_one]
    simp [Φ, hcos0, hsin0]
  have hΦ_s : Φ s = 0 := (hΦ_const s).trans hΦ_zero
  have hsum : (u₁ s - Real.cos (θ s)) ^ 2 = 0 ∧ (u₂ s - Real.sin (θ s)) ^ 2 = 0 :=
    (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp hΦ_s
  exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp hsum.1), sub_eq_zero.mp (sq_eq_zero_iff.mp hsum.2)⟩

/-- Prüfer cosine representation: $w_n'(s) = r(s) \cos \theta(s)$ for all $s \in \mathbb{R}$. -/
theorem deriv_logLaguerreFun_eq_prufer (n : ℕ) {k : ℝ} (hk : 0 < k) (s : ℝ) :
    deriv (logLaguerreFun n) s = pruferRadius n k s * Real.cos (pruferAngle n k s) := by
  have hr_ne : pruferRadius n k s ≠ 0 := (pruferRadius_pos n hk s).ne'
  rw [← (prufer_unit_circle n hk s).1]
  field_simp

/-- Prüfer sine representation: $k w_n(s) = r(s) \sin \theta(s)$ for all $s \in \mathbb{R}$. -/
theorem mul_logLaguerreFun_eq_prufer (n : ℕ) {k : ℝ} (hk : 0 < k) (s : ℝ) :
    k * logLaguerreFun n s = pruferRadius n k s * Real.sin (pruferAngle n k s) := by
  have hr_ne : pruferRadius n k s ≠ 0 := (pruferRadius_pos n hk s).ne'
  rw [← (prufer_unit_circle n hk s).2]
  field_simp

/-- Zero characterization via Prüfer angle: $w_n(s) = 0 \iff \sin \theta(s) = 0$. -/
theorem logLaguerreFun_eq_zero_iff_sin_prufer (n : ℕ) {k : ℝ} (hk : 0 < k) (s : ℝ) :
    logLaguerreFun n s = 0 ↔ Real.sin (pruferAngle n k s) = 0 := by
  have hr_ne : pruferRadius n k s ≠ 0 := (pruferRadius_pos n hk s).ne'
  constructor
  · intro hs
    have hmul := mul_logLaguerreFun_eq_prufer n hk s
    rw [hs, mul_zero] at hmul
    exact (mul_eq_zero.mp hmul.symm).resolve_left hr_ne
  · intro hsin
    have hmul := mul_logLaguerreFun_eq_prufer n hk s
    rw [hsin, mul_zero] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left hk.ne'

private lemma pruferIntegrand_eq_of_zero {n : ℕ} {k s : ℝ} (hk : 0 < k)
    (hs : logLaguerreFun n s = 0) : pruferIntegrand n k s = k := by
  have hd : deriv (logLaguerreFun n) s ≠ 0 := deriv_logLaguerreFun_ne_zero_of_eq_zero hs
  rw [pruferIntegrand, hs]
  field_simp
  ring

private lemma pruferAngle_sub_of_consecutive_zeros (n : ℕ) {k a b : ℝ} (hk : 0 < k)
    (hab : a < b) (ha : logLaguerreFun n a = 0) (hb : logLaguerreFun n b = 0)
    (hno : ∀ s ∈ Set.Ioo a b, logLaguerreFun n s ≠ 0) :
    pruferAngle n k b - pruferAngle n k a = Real.pi := by
  set θ := pruferAngle n k
  have hcont : Continuous θ :=
    continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_pruferAngle n hk s).continuousAt
  obtain ⟨ma, hma⟩ := Real.sin_eq_zero_iff.mp ((logLaguerreFun_eq_zero_iff_sin_prufer n hk a).mp ha)
  obtain ⟨mb, hmb⟩ := Real.sin_eq_zero_iff.mp ((logLaguerreFun_eq_zero_iff_sin_prufer n hk b).mp hb)
  have hma' : (ma : ℝ) * Real.pi = θ a := hma
  have hmb' : (mb : ℝ) * Real.pi = θ b := hmb
  have hderiv_a : HasDerivAt θ k a := by
    simpa [pruferIntegrand_eq_of_zero hk ha] using hasDerivAt_pruferAngle n hk a
  have hderiv_b : HasDerivAt θ k b := by
    simpa [pruferIntegrand_eq_of_zero hk hb] using hasDerivAt_pruferAngle n hk b
  obtain ⟨δ₁, hδ₁, hs₁_gt⟩ : ∃ δ₁ > 0, ∀ s ∈ Set.Ioo a (a + δ₁), θ a < θ s := by
    have htend : Tendsto (fun s ↦ (θ s - θ a) / (s - a)) (𝓝[>] a) (𝓝 k) := by
      have h1 := hasDerivWithinAt_iff_tendsto_slope.mp
        (hderiv_a.hasDerivWithinAt (s := Set.Ioi a))
      have hset : Set.Ioi a \ {a} = Set.Ioi a := by
        ext x; simp only [Set.mem_sdiff, Set.mem_Ioi, Set.mem_singleton_iff, and_iff_left_iff_imp]
        intro h; exact h.ne'
      rw [hset] at h1
      rwa [show slope θ a = fun s ↦ (θ s - θ a) / (s - a) from
        funext (slope_def_field θ a)] at h1
    obtain ⟨δ₁, hδ₁, hpos⟩ := Metric.tendsto_nhdsWithin_nhds.mp htend (k / 2) (by positivity)
    refine ⟨δ₁, hδ₁, fun s hs ↦ ?_⟩
    have hdist : dist s a < δ₁ := by
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have habs := hpos hs.1 hdist
    rw [Real.dist_eq, abs_lt] at habs
    have hsa : 0 < s - a := sub_pos.mpr hs.1
    have hpos_q : 0 < (θ s - θ a) / (s - a) := by linarith
    linarith [(div_pos_iff_of_pos_right hsa).mp hpos_q]
  obtain ⟨δ₂, hδ₂, hs₂_lt⟩ : ∃ δ₂ > 0, ∀ s ∈ Set.Ioo (b - δ₂) b, θ s < θ b := by
    have htend : Tendsto (fun s ↦ (θ s - θ b) / (s - b)) (𝓝[<] b) (𝓝 k) := by
      have h1 := hasDerivWithinAt_iff_tendsto_slope.mp
        (hderiv_b.hasDerivWithinAt (s := Set.Iio b))
      have hset : Set.Iio b \ {b} = Set.Iio b := by
        ext x; simp only [Set.mem_sdiff, Set.mem_Iio, Set.mem_singleton_iff, and_iff_left_iff_imp]
        intro h; exact h.ne
      rw [hset] at h1
      rwa [show slope θ b = fun s ↦ (θ s - θ b) / (s - b) from
        funext (slope_def_field θ b)] at h1
    obtain ⟨δ₂, hδ₂, hpos⟩ := Metric.tendsto_nhdsWithin_nhds.mp htend (k / 2) (by positivity)
    refine ⟨δ₂, hδ₂, fun s hs ↦ ?_⟩
    have hdist : dist s b < δ₂ := by
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have habs := hpos hs.2 hdist
    rw [Real.dist_eq, abs_lt] at habs
    have hsb : s - b < 0 := sub_neg.mpr hs.2
    have hpos_q : 0 < (θ s - θ b) / (s - b) := by linarith
    by_contra! hge
    have hle : (θ s - θ b) / (s - b) ≤ 0 :=
      div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hge) hsb.le
    linarith
  set s₁ := a + min ((b - a) / 2) (δ₁ / 2)
  have hs₁_Ioo : s₁ ∈ Set.Ioo a b := by
    have hmin_pos : 0 < min ((b - a) / 2) (δ₁ / 2) := lt_min (by linarith) (by linarith)
    exact ⟨by linarith, by linarith [min_le_left ((b - a) / 2) (δ₁ / 2)]⟩
  have hs₁_θ : θ a < θ s₁ := hs₁_gt s₁ ⟨by
    have : 0 < min ((b - a) / 2) (δ₁ / 2) := lt_min (by linarith) (by linarith)
    linarith, by linarith [min_le_right ((b - a) / 2) (δ₁ / 2)]⟩
  have hθ_gt_Ioo : ∀ s ∈ Set.Ioo a b, θ a < θ s := by
    intro s hs
    by_contra! hle
    by_cases heq : θ s = θ a
    · refine hno s hs ((logLaguerreFun_eq_zero_iff_sin_prufer n hk s).mpr ?_)
      change Real.sin (θ s) = 0; rw [heq, ← hma']; exact Real.sin_int_mul_pi ma
    have hlt : θ s < θ a := lt_of_le_of_ne hle heq
    rcases lt_trichotomy s s₁ with hss₁ | rfl | hs₁s
    · obtain ⟨c, hc, hca⟩ := intermediate_value_Icc hss₁.le hcont.continuousOn ⟨hlt.le, hs₁_θ.le⟩
      have hcs : c ≠ s := fun h ↦ by subst h; linarith
      have hcs₁ : c ≠ s₁ := fun h ↦ by subst h; linarith
      have hc_Ioo : c ∈ Set.Ioo a b :=
        ⟨hs.1.trans (lt_of_le_of_ne hc.1 hcs.symm), (lt_of_le_of_ne hc.2 hcs₁).trans hs₁_Ioo.2⟩
      refine hno c hc_Ioo ((logLaguerreFun_eq_zero_iff_sin_prufer n hk c).mpr ?_)
      change Real.sin (θ c) = 0; rw [hca, ← hma']; exact Real.sin_int_mul_pi ma
    · linarith
    · obtain ⟨c, hc, hca⟩ := intermediate_value_Icc' hs₁s.le hcont.continuousOn ⟨hlt.le, hs₁_θ.le⟩
      have hcs₁ : c ≠ s₁ := fun h ↦ by subst h; linarith
      have hcs : c ≠ s := fun h ↦ by subst h; linarith
      have hc_Ioo : c ∈ Set.Ioo a b :=
        ⟨hs₁_Ioo.1.trans (lt_of_le_of_ne hc.1 hcs₁.symm), (lt_of_le_of_ne hc.2 hcs).trans hs.2⟩
      refine hno c hc_Ioo ((logLaguerreFun_eq_zero_iff_sin_prufer n hk c).mpr ?_)
      change Real.sin (θ c) = 0; rw [hca, ← hma']; exact Real.sin_int_mul_pi ma
  set s₂ := b - min ((b - a) / 2) (δ₂ / 2)
  have hs₂_Ioo : s₂ ∈ Set.Ioo a b := by
    have hmin_pos : 0 < min ((b - a) / 2) (δ₂ / 2) := lt_min (by linarith) (by linarith)
    exact ⟨by linarith [min_le_left ((b - a) / 2) (δ₂ / 2)], by linarith⟩
  have hs₂_θ_lt : θ s₂ < θ b := hs₂_lt s₂ ⟨by
    linarith [min_le_right ((b - a) / 2) (δ₂ / 2)], by
    have : 0 < min ((b - a) / 2) (δ₂ / 2) := lt_min (by linarith) (by linarith)
    linarith⟩
  have hθ_ab : θ a < θ b := (hθ_gt_Ioo s₂ hs₂_Ioo).trans hs₂_θ_lt
  have hma_lt_mb : ma < mb := by
    have hmul : (ma : ℝ) * Real.pi < (mb : ℝ) * Real.pi := by linarith
    exact_mod_cast (mul_lt_mul_iff_left₀ Real.pi_pos).mp hmul
  have hmb_le : mb ≤ ma + 1 := by
    by_contra! hgt
    have h1 : (ma : ℝ) * Real.pi < ((ma + 1 : ℤ) : ℝ) * Real.pi := by
      push_cast; nlinarith [Real.pi_pos]
    have h2 : ((ma + 1 : ℤ) : ℝ) * Real.pi < (mb : ℝ) * Real.pi := by
      have hle' : ((ma + 2 : ℤ) : ℝ) ≤ (mb : ℝ) := by exact_mod_cast (by omega : ma + 2 ≤ mb)
      push_cast at hle' ⊢
      nlinarith [Real.pi_pos]
    have hmem : ((ma + 1 : ℤ) : ℝ) * Real.pi ∈ Set.Ioo (θ a) (θ b) := by
      rw [← hma', ← hmb']
      exact ⟨h1, h2⟩
    obtain ⟨c, hc, hcm⟩ := intermediate_value_Ioo hab.le hcont.continuousOn hmem
    refine hno c hc ((logLaguerreFun_eq_zero_iff_sin_prufer n hk c).mpr ?_)
    change Real.sin (θ c) = 0; rw [hcm]; exact Real.sin_int_mul_pi (ma + 1)
  have hmb_eq : mb = ma + 1 := by omega
  rw [← hmb', ← hma', hmb_eq]
  push_cast
  ring

private lemma integral_lt_of_continuousOn_of_lt {f g : ℝ → ℝ} {a b x₀ : ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hg : ContinuousOn g (Set.Icc a b))
    (hle : ∀ x ∈ Set.Icc a b, f x ≤ g x)
    (hx₀ : x₀ ∈ Set.Ioo a b) (hlt : f x₀ < g x₀) :
    ∫ x in a..b, f x < ∫ x in a..b, g x := by
  set h : ℝ → ℝ := fun x ↦ g x - f x
  have hh_cont : ContinuousOn h (Set.Icc a b) := hg.sub hf
  have hh_x₀ : 0 < h x₀ := sub_pos.mpr hlt
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.continuousAt_iff.mp
    (hh_cont.continuousAt (Icc_mem_nhds hx₀.1 hx₀.2)) (h x₀ / 2) (by linarith)
  set δ := min (δ₁ / 2) (min ((x₀ - a) / 2) ((b - x₀) / 2))
  have hδ_pos : 0 < δ := lt_min (by linarith) (lt_min (by linarith [hx₀.1]) (by linarith [hx₀.2]))
  set c := x₀ - δ
  set d := x₀ + δ
  have hac : a < c := by
    linarith [min_le_right (δ₁ / 2) (min ((x₀ - a) / 2) ((b - x₀) / 2)),
      min_le_left ((x₀ - a) / 2) ((b - x₀) / 2)]
  have hdb : d < b := by
    linarith [min_le_right (δ₁ / 2) (min ((x₀ - a) / 2) ((b - x₀) / 2)),
      min_le_right ((x₀ - a) / 2) ((b - x₀) / 2)]
  have hcd : c < d := by linarith
  have hint_ac : IntervalIntegrable h volume a c :=
    ContinuousOn.intervalIntegrable_of_Icc hac.le
      (hh_cont.mono fun x hx ↦ ⟨hx.1, hx.2.trans (hcd.trans hdb).le⟩)
  have hint_cd : IntervalIntegrable h volume c d :=
    ContinuousOn.intervalIntegrable_of_Icc hcd.le
      (hh_cont.mono fun x hx ↦ ⟨hac.le.trans hx.1, hx.2.trans hdb.le⟩)
  have hint_db : IntervalIntegrable h volume d b :=
    ContinuousOn.intervalIntegrable_of_Icc hdb.le
      (hh_cont.mono fun x hx ↦ ⟨(hac.trans hcd).le.trans hx.1, hx.2⟩)
  have hI1 : 0 ≤ ∫ x in a..c, h x :=
    intervalIntegral.integral_nonneg hac.le
      fun x hx ↦ sub_nonneg.mpr (hle x ⟨hx.1, hx.2.trans (hcd.trans hdb).le⟩)
  have hI3 : 0 ≤ ∫ x in d..b, h x :=
    intervalIntegral.integral_nonneg hdb.le
      fun x hx ↦ sub_nonneg.mpr (hle x ⟨(hac.trans hcd).le.trans hx.1, hx.2⟩)
  have hI2 : (h x₀ / 2) * (d - c) ≤ ∫ x in c..d, h x := by
    have hlow : ∀ x ∈ Set.Icc c d, h x₀ / 2 ≤ h x := by
      intro x hx
      have hdist : dist x x₀ < δ₁ := by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [hx.1, min_le_left (δ₁ / 2) (min ((x₀ - a) / 2) ((b - x₀) / 2))],
          by linarith [hx.2, min_le_left (δ₁ / 2) (min ((x₀ - a) / 2) ((b - x₀) / 2))]⟩
      have habs := hball hdist
      rw [Real.dist_eq, abs_lt] at habs
      linarith
    have hmono_int := intervalIntegral.integral_mono_on hcd.le intervalIntegrable_const hint_cd hlow
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono_int
    linarith
  have hpos_int : 0 < ∫ x in a..b, h x := by
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals hint_ac hint_cd
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (hint_ac.trans hint_cd) hint_db
    have hprod : 0 < (h x₀ / 2) * (d - c) := by positivity
    linarith
  have hsub_eq : (∫ x in a..b, h x) = (∫ x in a..b, g x) - (∫ x in a..b, f x) :=
    intervalIntegral.integral_sub
      (ContinuousOn.intervalIntegrable_of_Icc (hac.trans (hcd.trans hdb)).le hg)
      (ContinuousOn.intervalIntegrable_of_Icc (hac.trans (hcd.trans hdb)).le hf)
  linarith

/-- Intervalwise potential bound: between any two consecutive zeros $a < b$ of $w_n$, there exists
$s \in [a, b]$ with $\pi^2 / (b - a)^2 \le W_n(s)$. -/
theorem exists_le_logLaguerrePotential_of_consecutive_zeros (n : ℕ) {a b : ℝ} (hab : a < b)
    (ha : logLaguerreFun n a = 0) (hb : logLaguerreFun n b = 0)
    (hno : ∀ s ∈ Set.Ioo a b, logLaguerreFun n s ≠ 0) :
    ∃ s ∈ Set.Icc a b, Real.pi ^ 2 / (b - a) ^ 2 ≤ logLaguerrePotential n s := by
  by_contra! hlt
  set k := Real.pi / (b - a)
  have hk : 0 < k := div_pos Real.pi_pos (sub_pos.mpr hab)
  have hk_sq : k ^ 2 = Real.pi ^ 2 / (b - a) ^ 2 := by simp only [k, div_pow]
  have hle : ∀ s ∈ Set.Icc a b, pruferIntegrand n k s ≤ k := by
    intro s hs
    have hW : logLaguerrePotential n s < k ^ 2 := hk_sq ▸ hlt s hs
    have hden : 0 < deriv (logLaguerreFun n) s ^ 2 + k ^ 2 * logLaguerreFun n s ^ 2 := by
      rw [← pruferRadius_sq]; exact pow_pos (pruferRadius_pos n hk s) 2
    rw [pruferIntegrand, div_le_iff₀ hden]
    have hmul := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hW.le (sq_nonneg (logLaguerreFun n s))) hk.le
    rw [mul_add, mul_add]
    linarith
  set mid := (a + b) / 2
  have hmid_Ioo : mid ∈ Set.Ioo a b := by dsimp only [mid]; exact ⟨by linarith, by linarith⟩
  have hmid_lt : pruferIntegrand n k mid < k := by
    have hW : logLaguerrePotential n mid < k ^ 2 :=
      hk_sq ▸ hlt mid (Set.Ioo_subset_Icc_self hmid_Ioo)
    have hw_ne : logLaguerreFun n mid ≠ 0 := hno mid hmid_Ioo
    have hden : 0 < deriv (logLaguerreFun n) mid ^ 2 + k ^ 2 * logLaguerreFun n mid ^ 2 := by
      rw [← pruferRadius_sq]; exact pow_pos (pruferRadius_pos n hk mid) 2
    rw [pruferIntegrand, div_lt_iff₀ hden]
    have hmul := mul_lt_mul_of_pos_left
      (mul_lt_mul_of_pos_right hW (sq_pos_iff.mpr hw_ne)) hk
    rw [mul_add, mul_add]
    linarith
  have hint_lt : ∫ s in a..b, pruferIntegrand n k s < ∫ _s in a..b, k :=
    integral_lt_of_continuousOn_of_lt (continuous_pruferIntegrand n hk).continuousOn
      continuousOn_const hle hmid_Ioo hmid_lt
  have hftc : (∫ s in a..b, pruferIntegrand n k s) = pruferAngle n k b - pruferAngle n k a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hasDerivAt_pruferAngle n hk s)
      ((continuous_pruferIntegrand n hk).intervalIntegrable a b)
  have hdiff : pruferAngle n k b - pruferAngle n k a = Real.pi :=
    pruferAngle_sub_of_consecutive_zeros n hk hab ha hb hno
  have hconst_int : (∫ _s in a..b, k) = Real.pi := by
    simp [k, intervalIntegral.integral_const, smul_eq_mul, (sub_pos.mpr hab).ne']
  linarith

/-- Universal lower bound on the minimal logarithmic gap:
$\pi / (n + 1/2) \le \ell_n$ for all $n \ge 2$. -/
theorem minLogLaguerreGap_ge {n : ℕ} (hn : 2 ≤ n) :
    Real.pi / ((n : ℝ) + 1 / 2) ≤ minLogLaguerreGap n := by
  obtain ⟨j, hj⟩ := exists_minLogLaguerreGap_eq hn
  rw [hj]
  set x := Polynomial.genLaguerreZero 0 n (adjLeftIdx j)
  set y := Polynomial.genLaguerreZero 0 n (adjRightIdx j)
  have hx : 0 < x := Polynomial.genLaguerreZero_pos (by norm_num) n (adjLeftIdx j)
  have hxy : x < y := Polynomial.strictMono_genLaguerreZero (by norm_num) n
    (adjLeftIdx_lt_adjRightIdx j)
  set a := Real.log x
  set b := Real.log y
  have hab : a < b := Real.log_lt_log hx hxy
  have ha : logLaguerreFun n a = 0 := (logLaguerreFun_eq_zero_iff n a).mpr ⟨adjLeftIdx j, rfl⟩
  have hb : logLaguerreFun n b = 0 := (logLaguerreFun_eq_zero_iff n b).mpr ⟨adjRightIdx j, rfl⟩
  have hno : ∀ s ∈ Set.Ioo a b, logLaguerreFun n s ≠ 0 := by
    intro s hs hzero
    obtain ⟨r, rfl⟩ := (logLaguerreFun_eq_zero_iff n s).mp hzero
    have hr_pos : 0 < Polynomial.genLaguerreZero 0 n r :=
      Polynomial.genLaguerreZero_pos (by norm_num) n r
    have hi1 : adjLeftIdx j < r :=
      (Polynomial.strictMono_genLaguerreZero (by norm_num) n).lt_iff_lt.mp
        ((Real.log_lt_log_iff hx hr_pos).mp hs.1)
    have hi2 : r < adjRightIdx j :=
      (Polynomial.strictMono_genLaguerreZero (by norm_num) n).lt_iff_lt.mp
        ((Real.log_lt_log_iff hr_pos (hx.trans hxy)).mp hs.2)
    have hv1 : j.val < r.val := hi1
    have hv2 : r.val < j.val + 1 := hi2
    omega
  obtain ⟨s, _, hs⟩ := exists_le_logLaguerrePotential_of_consecutive_zeros n hab ha hb hno
  have hsq : Real.pi ^ 2 / (b - a) ^ 2 ≤ ((n : ℝ) + 1 / 2) ^ 2 :=
    hs.trans (logLaguerrePotential_le n s)
  have hba : 0 < b - a := sub_pos.mpr hab
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 / 2 := by positivity
  rw [logLaguerreGap_def]
  change Real.pi / ((n : ℝ) + 1 / 2) ≤ b - a
  rw [div_le_iff₀ hn_pos]
  have hpi2 : Real.pi ^ 2 ≤ ((n : ℝ) + 1 / 2) ^ 2 * (b - a) ^ 2 := by
    rwa [div_le_iff₀ (sq_pos_of_pos hba)] at hsq
  have hprod_nonneg : 0 ≤ ((n : ℝ) + 1 / 2) * (b - a) := by positivity
  nlinarith [Real.pi_pos]

/-- Universal lower bound on the minimal relative gap:
$\sinh^2(\pi / (2n + 1)) \le \Delta_n$ for all $n \ge 2$. -/
theorem minAdjGap_ge {n : ℕ} (hn : 2 ≤ n) :
    Real.sinh (Real.pi / (2 * (n : ℝ) + 1)) ^ 2 ≤ minAdjGap n := by
  rw [minAdjGap_eq_sinh_sq hn]
  have hlow := minLogLaguerreGap_ge hn
  have hdiv : Real.pi / (2 * (n : ℝ) + 1) = (Real.pi / ((n : ℝ) + 1 / 2)) / 2 := by
    field_simp
  have hle : Real.pi / (2 * (n : ℝ) + 1) ≤ minLogLaguerreGap n / 2 := by linarith
  have hsinh_nonneg : 0 ≤ Real.sinh (Real.pi / (2 * (n : ℝ) + 1)) :=
    Real.sinh_nonneg_iff.mpr (by positivity)
  have hsinh_lt : Real.sinh (Real.pi / (2 * (n : ℝ) + 1)) ≤
      Real.sinh (minLogLaguerreGap n / 2) :=
    Real.sinh_strictMono.monotone hle
  nlinarith

/-! ### Section 4: Large-Degree Comparison (`n ≥ 5`) -/

/-- Super-critical potential locus for $W_{n+1}$ against $k^2 = (n + 1/2)^2$:
$k^2 < W_{n+1}(s)$ if and only if $s \in (\log t_-, \log t_+)$, where
$t_\pm = 2 (k + 1 \pm \sqrt{2k + 1})$. -/
theorem sq_lt_logLaguerrePotential_succ_iff {k : ℝ} (hk : 0 < k) {n : ℕ}
    (hkn : k = (n : ℝ) + 1 / 2) (s : ℝ) :
    k ^ 2 < logLaguerrePotential (n + 1) s ↔
      s ∈ Set.Ioo (Real.log (2 * (k + 1 - √(2 * k + 1))))
        (Real.log (2 * (k + 1 + √(2 * k + 1)))) := by
  set t₁ := 2 * (k + 1 - √(2 * k + 1))
  set t₂ := 2 * (k + 1 + √(2 * k + 1))
  have hrad_nonneg : 0 ≤ 2 * k + 1 := by linarith
  have hsqrt_lt : √(2 * k + 1) < k + 1 := by
    have h1 : √(2 * k + 1) ^ 2 < (k + 1) ^ 2 := by rw [Real.sq_sqrt hrad_nonneg]; nlinarith
    nlinarith [Real.sqrt_nonneg (2 * k + 1)]
  have ht₁_pos : 0 < t₁ := by linarith
  have ht₂_pos : 0 < t₂ := by linarith [Real.sqrt_nonneg (2 * k + 1)]
  have ht₁₂ : t₁ < t₂ := by linarith [Real.sqrt_pos.mpr (by linarith : 0 < 2 * k + 1)]
  have hexp2 : Real.exp (2 * s) = Real.exp s ^ 2 := by
    rw [show 2 * s = s + s by ring, Real.exp_add, sq]
  have hfac : logLaguerrePotential (n + 1) s - k ^ 2 =
      (Real.exp s - t₁) * (t₂ - Real.exp s) / 4 := by
    rw [logLaguerrePotential_def, hexp2]
    have hn1 : ((n + 1 : ℕ) : ℝ) + 1 / 2 = k + 1 := by push_cast; linarith
    rw [hn1]
    have hsq : √(2 * k + 1) ^ 2 = 2 * k + 1 := Real.sq_sqrt hrad_nonneg
    calc (k + 1) * Real.exp s - Real.exp s ^ 2 / 4 - k ^ 2
        = (k + 1) * Real.exp s - Real.exp s ^ 2 / 4 - ((k + 1) ^ 2 - (2 * k + 1)) := by ring
      _ = (k + 1) * Real.exp s - Real.exp s ^ 2 / 4 - ((k + 1) ^ 2 - √(2 * k + 1) ^ 2) := by
          rw [hsq]
      _ = (Real.exp s - t₁) * (t₂ - Real.exp s) / 4 := by simp only [t₁, t₂]; ring
  rw [Set.mem_Ioo, Real.log_lt_iff_lt_exp ht₁_pos, Real.lt_log_iff_exp_lt ht₂_pos]
  constructor
  · intro hlt
    have hprod : 0 < (Real.exp s - t₁) * (t₂ - Real.exp s) := by linarith
    rcases mul_pos_iff.mp hprod with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨by linarith, by linarith⟩
    · linarith
  · rintro ⟨h1, h2⟩
    have hprod : 0 < (Real.exp s - t₁) * (t₂ - Real.exp s) := mul_pos (by linarith) (by linarith)
    linarith

/-- Logarithmic length of the super-critical interval:
$\log t_+ - \log t_- = 2 \log ((k + 1 + \sqrt{2k + 1}) / k)$ for $k > 0$. -/
theorem log_sub_log_potential_interval {k : ℝ} (hk : 0 < k) :
    Real.log (2 * (k + 1 + √(2 * k + 1))) - Real.log (2 * (k + 1 - √(2 * k + 1))) =
      2 * Real.log ((k + 1 + √(2 * k + 1)) / k) := by
  have hrad_nonneg : 0 ≤ 2 * k + 1 := by linarith
  have hsqrt_lt : √(2 * k + 1) < k + 1 := by
    have h1 : √(2 * k + 1) ^ 2 < (k + 1) ^ 2 := by rw [Real.sq_sqrt hrad_nonneg]; nlinarith
    nlinarith [Real.sqrt_nonneg (2 * k + 1)]
  have ht₁_pos : 0 < 2 * (k + 1 - √(2 * k + 1)) := by linarith
  have ht₂_pos : 0 < 2 * (k + 1 + √(2 * k + 1)) := by linarith [Real.sqrt_nonneg (2 * k + 1)]
  have hratio_pos : 0 < (k + 1 + √(2 * k + 1)) / k := by positivity
  have hpow2 : (2 : ℝ) * Real.log ((k + 1 + √(2 * k + 1)) / k) =
      Real.log (((k + 1 + √(2 * k + 1)) / k) ^ 2) := by
    rw [Real.log_pow]; norm_num
  rw [← Real.log_div ht₂_pos.ne' ht₁_pos.ne', hpow2]
  congr 1
  have hsq : √(2 * k + 1) ^ 2 = 2 * k + 1 := Real.sq_sqrt hrad_nonneg
  have halg : 2 * (k + 1 + √(2 * k + 1)) * k ^ 2 =
      (k + 1 + √(2 * k + 1)) ^ 2 * (2 * (k + 1 - √(2 * k + 1))) := by
    calc 2 * (k + 1 + √(2 * k + 1)) * k ^ 2
        = 2 * (k + 1 + √(2 * k + 1)) * ((k + 1) ^ 2 - (2 * k + 1)) := by ring
      _ = 2 * (k + 1 + √(2 * k + 1)) * ((k + 1) ^ 2 - √(2 * k + 1) ^ 2) := by rw [hsq]
      _ = (k + 1 + √(2 * k + 1)) ^ 2 * (2 * (k + 1 - √(2 * k + 1))) := by ring
  rw [div_pow, div_eq_div_iff ht₁_pos.ne' (pow_ne_zero 2 hk.ne')]
  exact halg

private lemma half_log_one_add_div_one_sub_gt {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    u + u ^ 3 / 3 < (1 / 2) * Real.log ((1 + u) / (1 - u)) := by
  set g : ℝ → ℝ := fun x ↦ (1 / 2) * Real.log ((1 + x) / (1 - x)) - (x + x ^ 3 / 3)
  have hderiv : ∀ x ∈ Set.Ico 0 1, HasDerivAt g (x ^ 4 / (1 - x ^ 2)) x := by
    intro x hx
    have h1px : 0 < 1 + x := by linarith [hx.1]
    have h1mx : 0 < 1 - x := by linarith [hx.2]
    have hdiv : HasDerivAt (fun t : ℝ ↦ (1 + t) / (1 - t)) (2 / (1 - x) ^ 2) x := by
      refine (((hasDerivAt_id x).const_add 1).div
        ((hasDerivAt_id x).const_sub 1) h1mx.ne').congr_deriv ?_
      simp only [id_eq]; ring
    have hlog : HasDerivAt (fun t : ℝ ↦ Real.log ((1 + t) / (1 - t))) (2 / (1 - x ^ 2)) x := by
      refine (hdiv.log (div_pos h1px h1mx).ne').congr_deriv ?_
      have h1mx2 : 1 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
      field_simp; ring
    have hpoly : HasDerivAt (fun t : ℝ ↦ t + t ^ 3 / 3) (1 + x ^ 2) x := by
      convert (hasDerivAt_id x).add (((hasDerivAt_id x).pow 3).div_const 3) using 1
      · ext t; simp
      · norm_num
    refine ((hlog.const_mul (1 / 2)).sub hpoly).congr_deriv ?_
    have h1mx2 : 1 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
    field_simp; ring
  have hmono : StrictMonoOn g (Set.Ico 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ico 0 1)
      (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt) fun x hx ↦ ?_
    rw [interior_Ico] at hx
    rw [(hderiv x ⟨hx.1.le, hx.2⟩).deriv]
    exact div_pos (pow_pos hx.1 4) (by nlinarith [hx.1, hx.2])
  have hg0 : g 0 = 0 := by simp [g]
  have hlt := hmono (Set.left_mem_Ico.mpr zero_lt_one) ⟨hu0.le, hu1⟩ hu0
  rw [hg0] at hlt
  exact sub_pos.mp hlt

private lemma potential_half_length_gt_inv_sqrt {k : ℝ} (hk : 0 < k) :
    1 / √(2 * k + 1) < Real.log ((k + 1 + √(2 * k + 1)) / k) := by
  have hrad_pos : 0 < 2 * k + 1 := by linarith
  have hsqrt_pos : 0 < √(2 * k + 1) := Real.sqrt_pos.mpr hrad_pos
  have hsqrt_lt : √(2 * k + 1) < k + 1 := by
    have h1 : √(2 * k + 1) ^ 2 < (k + 1) ^ 2 := by rw [Real.sq_sqrt hrad_pos.le]; nlinarith
    nlinarith
  set u := √(2 * k + 1) / (k + 1)
  have hu0 : 0 < u := div_pos hsqrt_pos (by linarith)
  have hu1 : u < 1 := (div_lt_one (by linarith)).mpr hsqrt_lt
  have hartanh := half_log_one_add_div_one_sub_gt hu0 hu1
  have hu_lt : u < (1 / 2) * Real.log ((1 + u) / (1 - u)) := by linarith [pow_pos hu0 3]
  have hlog_eq : (1 / 2) * Real.log ((1 + u) / (1 - u)) =
      Real.log ((k + 1 + √(2 * k + 1)) / k) := by
    have h1 : (1 + u) / (1 - u) = (k + 1 + √(2 * k + 1)) / (k + 1 - √(2 * k + 1)) := by
      simp only [u]; field_simp [show k + 1 ≠ 0 by linarith]
    rw [h1]
    have hht := log_sub_log_potential_interval hk
    have ht₁_pos : 0 < 2 * (k + 1 - √(2 * k + 1)) := by linarith
    have ht₂_pos : 0 < 2 * (k + 1 + √(2 * k + 1)) := by linarith
    have hdiv : Real.log (2 * (k + 1 + √(2 * k + 1))) -
        Real.log (2 * (k + 1 - √(2 * k + 1))) =
        Real.log ((k + 1 + √(2 * k + 1)) / (k + 1 - √(2 * k + 1))) := by
      rw [← Real.log_div ht₂_pos.ne' ht₁_pos.ne']; congr 1; field_simp
    linarith
  have hinv_lt : 1 / √(2 * k + 1) < u := by
    rw [div_lt_div_iff₀ hsqrt_pos (by linarith : 0 < k + 1), one_mul, ← sq,
      Real.sq_sqrt hrad_pos.le]
    linarith
  linarith

/-- For all $k \ge 11 / 2$, the super-critical interval has length strictly exceeding
$2 \pi / k$. -/
theorem two_pi_div_lt_log_potential_interval {k : ℝ} (hk : 11 / 2 ≤ k) :
    2 * Real.pi / k <
      Real.log (2 * (k + 1 + √(2 * k + 1))) - Real.log (2 * (k + 1 - √(2 * k + 1))) := by
  have hk_pos : 0 < k := by linarith
  rw [log_sub_log_potential_interval hk_pos]
  set f : ℝ → ℝ := fun x ↦ Real.log ((x + 1 + √(2 * x + 1)) / x)
  set h : ℝ → ℝ := fun x ↦ x * f x
  have hderiv_f : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt f (-1 / (x * √(2 * x + 1))) x := by
    intro x hx
    have hx_pos : 0 < x := Set.mem_Ioi.mp hx
    have hrad_pos : 0 < 2 * x + 1 := by linarith
    have hsqrt_pos : 0 < √(2 * x + 1) := Real.sqrt_pos.mpr hrad_pos
    have hnum_pos : 0 < x + 1 + √(2 * x + 1) := by linarith
    have hsqrt_d : HasDerivAt (fun t : ℝ ↦ √(2 * t + 1)) (1 / √(2 * x + 1)) x := by
      have h1 : HasDerivAt (fun t : ℝ ↦ 2 * t + 1) (2 * 1) x :=
        ((hasDerivAt_id x).const_mul 2).add_const 1
      refine (HasDerivAt.sqrt h1 hrad_pos.ne').congr_deriv ?_
      field_simp
    have hq_d : HasDerivAt (fun t : ℝ ↦ (t + 1 + √(2 * t + 1)) / t)
        (-(x + 1 + √(2 * x + 1)) / (x ^ 2 * √(2 * x + 1))) x := by
      refine ((((hasDerivAt_id x).add_const 1).add hsqrt_d).div
        (hasDerivAt_id x) hx_pos.ne').congr_deriv ?_
      simp only [Pi.add_apply, id_eq]
      have hsq : √(2 * x + 1) ^ 2 = 2 * x + 1 := Real.sq_sqrt hrad_pos.le
      field_simp
      nlinarith [hsq]
    refine (hq_d.log (div_pos hnum_pos hx_pos).ne').congr_deriv ?_
    field_simp
  have hderiv_h : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt h (f x - 1 / √(2 * x + 1)) x := by
    intro x hx
    have hx_pos : 0 < x := Set.mem_Ioi.mp hx
    have hsqrt_pos : 0 < √(2 * x + 1) := Real.sqrt_pos.mpr (by linarith)
    refine ((hasDerivAt_id x).mul (hderiv_f x hx)).congr_deriv ?_
    simp only [id_eq]
    field_simp
    ring
  have hmono_h : StrictMonoOn h (Set.Ioi (0 : ℝ)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
      (fun x hx ↦ (hderiv_h x hx).continuousAt.continuousWithinAt) fun x hx ↦ ?_
    rw [interior_Ioi] at hx
    rw [(hderiv_h x hx).deriv]
    exact sub_pos.mpr (potential_half_length_gt_inv_sqrt hx)
  have hh_base : Real.pi < h (11 / 2) := by
    have h12 : √(2 * (11 / 2 : ℝ) + 1) = 2 * √3 := by
      rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by positivity)]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    set u₀ : ℝ := 4 * √3 / 13
    have hu₀_pos : 0 < u₀ := by positivity
    have hu₀_lt : u₀ < 1 := by
      have hsq : (4 * √3) ^ 2 < 13 ^ 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      rw [div_lt_one (by norm_num)]
      nlinarith [Real.sqrt_nonneg 3]
    have hartanh := half_log_one_add_div_one_sub_gt hu₀_pos hu₀_lt
    have hf_eq : f (11 / 2) = (1 / 2) * Real.log ((1 + u₀) / (1 - u₀)) := by
      have h1 : (1 + u₀) / (1 - u₀) =
          ((11 / 2 : ℝ) + 1 + √(2 * (11 / 2 : ℝ) + 1)) /
            ((11 / 2 : ℝ) + 1 - √(2 * (11 / 2 : ℝ) + 1)) := by
        rw [h12]; simp only [u₀]; field_simp; ring
      rw [h1]
      have hht := log_sub_log_potential_interval (by norm_num : (0 : ℝ) < 11 / 2)
      have hsqrt12_lt : √(2 * (11 / 2 : ℝ) + 1) < 4 :=
        (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 4)).mpr (by norm_num)
      have ht₁_pos : 0 < 2 * ((11 / 2 : ℝ) + 1 - √(2 * (11 / 2 : ℝ) + 1)) := by linarith
      have ht₂_pos : 0 < 2 * ((11 / 2 : ℝ) + 1 + √(2 * (11 / 2 : ℝ) + 1)) := by positivity
      have hdiv : Real.log (2 * ((11 / 2 : ℝ) + 1 + √(2 * (11 / 2 : ℝ) + 1))) -
          Real.log (2 * ((11 / 2 : ℝ) + 1 - √(2 * (11 / 2 : ℝ) + 1))) =
          Real.log (((11 / 2 : ℝ) + 1 + √(2 * (11 / 2 : ℝ) + 1)) /
            ((11 / 2 : ℝ) + 1 - √(2 * (11 / 2 : ℝ) + 1))) := by
        rw [← Real.log_div ht₂_pos.ne' ht₁_pos.ne']; congr 1; field_simp
      have hf11 : f (11 / 2) =
          Real.log (((11 / 2 : ℝ) + 1 + √(2 * (11 / 2 : ℝ) + 1)) / (11 / 2)) := rfl
      linarith
    have hnum_gt : (22 / 7 : ℝ) < (11 / 2 : ℝ) * (u₀ + u₀ ^ 3 / 3) := by
      have hcub : u₀ ^ 3 = 192 * √3 / 2197 := by
        have hsq : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        calc u₀ ^ 3 = (4 * √3) ^ 3 / 13 ^ 3 := by simp [u₀, div_pow]
          _ = 64 * (√3 ^ 2 * √3) / 2197 := by ring
          _ = 192 * √3 / 2197 := by rw [hsq]; ring
      have hsimp : (11 / 2 : ℝ) * (u₀ + u₀ ^ 3 / 3) = 4070 * √3 / 2197 := by
        rw [hcub]; simp only [u₀]; ring
      rw [hsimp, div_lt_div_iff₀ (by norm_num) (by norm_num)]
      have hsq_cmp : (22 * 2197 : ℝ) ^ 2 < (4070 * 7 * √3) ^ 2 := by
        have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        calc (22 * 2197 : ℝ) ^ 2 = 2336175556 := by norm_num
          _ < 2435040300 := by norm_num
          _ = (4070 * 7) ^ 2 * 3 := by norm_num
          _ = (4070 * 7) ^ 2 * √3 ^ 2 := by rw [h3]
          _ = (4070 * 7 * √3) ^ 2 := by ring
      nlinarith [Real.sqrt_nonneg 3]
    have hpi_lt : Real.pi < 22 / 7 := lt_trans Real.pi_lt_d4 (by norm_num)
    have hh11 : (11 / 2 : ℝ) * (u₀ + u₀ ^ 3 / 3) < h (11 / 2) := by
      rw [show h (11 / 2) = (11 / 2 : ℝ) * f (11 / 2) from rfl, hf_eq]
      nlinarith
    linarith
  have hh_le : h (11 / 2) ≤ h k :=
    hmono_h.monotoneOn (by norm_num : (11 / 2 : ℝ) ∈ Set.Ioi 0) hk_pos hk
  have hpi_lt_h : Real.pi < k * f k := lt_of_lt_of_le hh_base hh_le
  rw [div_lt_iff₀ hk_pos]
  change 2 * Real.pi < 2 * f k * k
  linarith

/-- For every $n \ge 5$, the minimal logarithmic gap of $L_{n+1}$ satisfies
$\ell_{n+1} < \pi / (n + 1/2)$. -/
theorem minLogLaguerreGap_succ_lt_of_five_le {n : ℕ} (hn : 5 ≤ n) :
    minLogLaguerreGap (n + 1) < Real.pi / ((n : ℝ) + 1 / 2) := by
  set k : ℝ := (n : ℝ) + 1 / 2
  have hk_ge : 11 / 2 ≤ k := by
    have hn' : (5 : ℝ) ≤ n := by exact_mod_cast hn
    dsimp only [k]; linarith
  have hk_pos : 0 < k := by dsimp only [k]; positivity
  set t₁ := 2 * (k + 1 - √(2 * k + 1))
  set t₂ := 2 * (k + 1 + √(2 * k + 1))
  set a₀ := Real.log t₁
  set b₀ := Real.log t₂
  have hlen : 2 * Real.pi / k < b₀ - a₀ := two_pi_div_lt_log_potential_interval hk_ge
  set δ := (b₀ - a₀ - 2 * Real.pi / k) / 3
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  set A := a₀ + δ
  set B := b₀ - δ
  have haA : a₀ < A := by dsimp only [A]; linarith
  have hBb : B < b₀ := by dsimp only [B]; linarith
  have hAB_len : 2 * Real.pi / k < B - A := by dsimp only [A, B, δ]; linarith
  have hAB_lt : A < B := by
    have h2pi_pos : 0 < 2 * Real.pi / k := div_pos (by positivity) hk_pos
    linarith
  have hW_gt : ∀ s ∈ Set.Icc A B, k ^ 2 < logLaguerrePotential (n + 1) s := fun s hs ↦
    (sq_lt_logLaguerrePotential_succ_iff hk_pos rfl s).mpr ⟨haA.trans_le hs.1, hs.2.trans_lt hBb⟩
  set w := logLaguerreFun (n + 1)
  set θ := pruferAngle (n + 1) k
  have hθ_deriv : ∀ s : ℝ, HasDerivAt θ (pruferIntegrand (n + 1) k s) s :=
    hasDerivAt_pruferAngle (n + 1) hk_pos
  have hθ_ge : ∀ s ∈ Set.Icc A B, k ≤ pruferIntegrand (n + 1) k s := by
    intro s hs
    have hW := hW_gt s hs
    have hden : 0 < deriv w s ^ 2 + k ^ 2 * w s ^ 2 := by
      rw [← pruferRadius_sq]; exact pow_pos (pruferRadius_pos (n + 1) hk_pos s) 2
    rw [pruferIntegrand, le_div_iff₀ hden]
    have hmul := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hW.le (sq_nonneg (w s))) hk_pos.le
    rw [mul_add, mul_add]
    linarith
  have hex_nonzero : ∀ x y : ℝ, x < y → ∃ s₀ ∈ Set.Ioo x y, w s₀ ≠ 0 := by
    intro x y hxy
    by_contra! hzero
    set mid := (x + y) / 2
    have hmid_Ioo : mid ∈ Set.Ioo x y := by dsimp only [mid]; exact ⟨by linarith, by linarith⟩
    have hd_ne : deriv w mid ≠ 0 := deriv_logLaguerreFun_ne_zero_of_eq_zero (hzero mid hmid_Ioo)
    have hev : w =ᶠ[𝓝 mid] fun _ : ℝ ↦ (0 : ℝ) :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds hmid_Ioo.1 hmid_Ioo.2) hzero
    exact hd_ne (by rw [hev.deriv_eq]; simp)
  have hθ_int_gt : ∀ x y : ℝ, A ≤ x → x < y → y ≤ B → k * (y - x) < θ y - θ x := by
    intro x y hAx hxy hyB
    obtain ⟨s₀, hs₀, hw_ne⟩ := hex_nonzero x y hxy
    have hW := hW_gt s₀ ⟨hAx.trans hs₀.1.le, hs₀.2.le.trans hyB⟩
    have hden : 0 < deriv w s₀ ^ 2 + k ^ 2 * w s₀ ^ 2 := by
      rw [← pruferRadius_sq]; exact pow_pos (pruferRadius_pos (n + 1) hk_pos s₀) 2
    have hlt_s₀ : k < pruferIntegrand (n + 1) k s₀ := by
      rw [pruferIntegrand, lt_div_iff₀ hden]
      have hmul := mul_lt_mul_of_pos_left
        (mul_lt_mul_of_pos_right hW (sq_pos_iff.mpr hw_ne)) hk_pos
      rw [mul_add, mul_add]
      linarith
    have hint_lt : ∫ _s in x..y, k < ∫ s in x..y, pruferIntegrand (n + 1) k s :=
      integral_lt_of_continuousOn_of_lt continuousOn_const
        (continuous_pruferIntegrand (n + 1) hk_pos).continuousOn
        (fun s hs ↦ hθ_ge s ⟨hAx.trans hs.1, hs.2.trans hyB⟩) hs₀ hlt_s₀
    have hftc : (∫ s in x..y, pruferIntegrand (n + 1) k s) = θ y - θ x :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hθ_deriv s)
        ((continuous_pruferIntegrand (n + 1) hk_pos).intervalIntegrable x y)
    have hconst : (∫ _s in x..y, k) = k * (y - x) := by
      simp [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    linarith
  have hθ_AB : 2 * Real.pi < θ B - θ A := by
    have h1 := hθ_int_gt A B le_rfl hAB_lt le_rfl
    have h2 : 2 * Real.pi < (B - A) * k := (div_lt_iff₀ hk_pos).mp hAB_len
    linarith
  have hθ_mono : StrictMonoOn θ (Set.Icc A B) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc A B)
      (fun s _ ↦ (hθ_deriv s).continuousAt.continuousWithinAt) fun s hs ↦ ?_
    rw [interior_Icc] at hs
    rw [(hθ_deriv s).deriv]
    exact hk_pos.trans_le (hθ_ge s (Set.Ioo_subset_Icc_self hs))
  set m : ℤ := ⌊θ A / Real.pi⌋ + 1
  have hm_lo : θ A < (m : ℝ) * Real.pi := by
    have h1 : θ A / Real.pi < (m : ℝ) := by
      push_cast [m]; exact Int.lt_floor_add_one (θ A / Real.pi)
    exact (div_lt_iff₀ Real.pi_pos).mp h1
  have hm_hi : ((m + 1 : ℤ) : ℝ) * Real.pi < θ B := by
    have h1 : ((m - 1 : ℤ) : ℝ) ≤ θ A / Real.pi := by
      have hm1 : m - 1 = ⌊θ A / Real.pi⌋ := by omega
      rw [hm1]; exact Int.floor_le (θ A / Real.pi)
    have h2 : ((m - 1 : ℤ) : ℝ) * Real.pi ≤ θ A := (le_div_iff₀ Real.pi_pos).mp h1
    push_cast at h2 ⊢; linarith
  have hm_step : (m : ℝ) * Real.pi < ((m + 1 : ℤ) : ℝ) * Real.pi := by
    push_cast; linarith [Real.pi_pos]
  have hθ_cont : Continuous θ :=
    continuous_iff_continuousAt.mpr fun s ↦ (hθ_deriv s).continuousAt
  obtain ⟨c, hc_Icc, hc_eq⟩ := intermediate_value_Icc hAB_lt.le hθ_cont.continuousOn
    ⟨hm_lo.le, hm_step.le.trans hm_hi.le⟩
  obtain ⟨d, hd_Icc, hd_eq⟩ := intermediate_value_Icc hAB_lt.le hθ_cont.continuousOn
    ⟨hm_lo.le.trans hm_step.le, hm_hi.le⟩
  have hcd : c < d := by
    by_contra! hdc
    have hle := hθ_mono.monotoneOn hd_Icc hc_Icc hdc
    rw [hc_eq, hd_eq] at hle
    linarith
  have hc_zero : w c = 0 := by
    refine (logLaguerreFun_eq_zero_iff_sin_prufer (n + 1) hk_pos c).mpr ?_
    change Real.sin (θ c) = 0; rw [hc_eq]; exact Real.sin_int_mul_pi m
  have hd_zero : w d = 0 := by
    refine (logLaguerreFun_eq_zero_iff_sin_prufer (n + 1) hk_pos d).mpr ?_
    change Real.sin (θ d) = 0; rw [hd_eq]; exact Real.sin_int_mul_pi (m + 1)
  have hno_cd : ∀ s ∈ Set.Ioo c d, w s ≠ 0 := by
    intro s hs hw_s
    have hs_Icc : s ∈ Set.Icc A B := ⟨hc_Icc.1.trans hs.1.le, hs.2.le.trans hd_Icc.2⟩
    have hlt1 : (m : ℝ) * Real.pi < θ s := hc_eq ▸ hθ_mono hc_Icc hs_Icc hs.1
    have hlt2 : θ s < ((m + 1 : ℤ) : ℝ) * Real.pi := hd_eq ▸ hθ_mono hs_Icc hd_Icc hs.2
    obtain ⟨r, hr⟩ := Real.sin_eq_zero_iff.mp
      ((logLaguerreFun_eq_zero_iff_sin_prufer (n + 1) hk_pos s).mp hw_s)
    have hmr1 : m < r := by
      have : (m : ℝ) * Real.pi < (r : ℝ) * Real.pi := by linarith
      exact_mod_cast (mul_lt_mul_iff_left₀ Real.pi_pos).mp this
    have hmr2 : r < m + 1 := by
      have : (r : ℝ) * Real.pi < ((m + 1 : ℤ) : ℝ) * Real.pi := by linarith
      exact_mod_cast (mul_lt_mul_iff_left₀ Real.pi_pos).mp this
    omega
  have hdc_lt : d - c < Real.pi / k := by
    have h1 := hθ_int_gt c d hc_Icc.1 hcd hd_Icc.2
    have h2 : θ d - θ c = Real.pi := by rw [hd_eq, hc_eq]; push_cast; ring
    rw [lt_div_iff₀ hk_pos]; linarith
  obtain ⟨r₁, rfl⟩ := (logLaguerreFun_eq_zero_iff (n + 1) c).mp hc_zero
  obtain ⟨r₂, rfl⟩ := (logLaguerreFun_eq_zero_iff (n + 1) d).mp hd_zero
  have hr₁₂ : r₁ < r₂ := by
    have hexp_lt : Polynomial.genLaguerreZero 0 (n + 1) r₁ <
        Polynomial.genLaguerreZero 0 (n + 1) r₂ := by
      rw [← Real.exp_log (Polynomial.genLaguerreZero_pos (by norm_num) (n + 1) r₁),
        ← Real.exp_log (Polynomial.genLaguerreZero_pos (by norm_num) (n + 1) r₂)]
      exact Real.exp_lt_exp.mpr hcd
    exact (Polynomial.strictMono_genLaguerreZero (by norm_num) (n + 1)).lt_iff_lt.mp hexp_lt
  have hr₂_eq : r₂.val = r₁.val + 1 := by
    by_contra! hne
    have hlt_succ : r₁.val + 1 < r₂.val := by have : r₁.val < r₂.val := hr₁₂; omega
    set r₃ : Fin (n + 1) := ⟨r₁.val + 1, by omega⟩
    have hs₃_Ioo : Real.log (Polynomial.genLaguerreZero 0 (n + 1) r₃) ∈
        Set.Ioo (Real.log (Polynomial.genLaguerreZero 0 (n + 1) r₁))
          (Real.log (Polynomial.genLaguerreZero 0 (n + 1) r₂)) :=
      ⟨Real.log_lt_log (Polynomial.genLaguerreZero_pos (by norm_num) (n + 1) r₁)
        (Polynomial.strictMono_genLaguerreZero (by norm_num) (n + 1)
          (Fin.mk_lt_mk.mpr (Nat.lt_succ_self r₁.val))),
        Real.log_lt_log (Polynomial.genLaguerreZero_pos (by norm_num) (n + 1) r₃)
        (Polynomial.strictMono_genLaguerreZero (by norm_num) (n + 1)
          (Fin.mk_lt_mk.mpr hlt_succ))⟩
    exact hno_cd _ hs₃_Ioo ((logLaguerreFun_eq_zero_iff (n + 1) _).mpr ⟨r₃, rfl⟩)
  set j : Fin ((n + 1) - 1) := ⟨r₁.val, by omega⟩
  have hgap_eq : Real.log (Polynomial.genLaguerreZero 0 (n + 1) r₂) -
      Real.log (Polynomial.genLaguerreZero 0 (n + 1) r₁) = logLaguerreGap (n + 1) j := by
    rw [logLaguerreGap_def]
    have hl : adjLeftIdx j = r₁ := by ext; simp [j]
    have hr : adjRightIdx j = r₂ := by ext; simp [j, hr₂_eq]
    rw [hl, hr]
  exact (minLogLaguerreGap_le (by omega : 2 ≤ n + 1) j).trans_lt (hgap_eq ▸ hdc_lt)

/-- For every $n \ge 5$, $\ell_{n+1} < \ell_n$. -/
theorem minLogLaguerreGap_succ_lt_of_five_le' {n : ℕ} (hn : 5 ≤ n) :
    minLogLaguerreGap (n + 1) < minLogLaguerreGap n :=
  (minLogLaguerreGap_succ_lt_of_five_le hn).trans_le (minLogLaguerreGap_ge (by omega))

end Papers.arxiv_2608_29143
