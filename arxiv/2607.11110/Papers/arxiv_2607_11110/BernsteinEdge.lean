module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aruzhan Tleubek, Salah A Faroughi, "Neural
   Discovery of Memory and Nonlocal Kernels in Integro-Differential Equations with Constrained
   Kolmogorov--Arnold Networks", arXiv:2607.11110 (v1), https://arxiv.org/abs/2607.11110v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.BarronRidge
public import PaperLib.Analysis.Matrix.DissipativeExponential
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.RingTheory.Polynomial.Bernstein

import PaperLib.Analysis.Polynomial.Bernstein
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Convex.Deriv

/-!
# Bernstein Edge Functions and Differentiable Constrained Reparameterization

Formalizes the univariate Bernstein polynomial edge functions, exact first- and second-order
forward-difference derivative identities, sufficient coefficient shape constraints for positivity,
boundedness in $(0, 1)$, monotonicity, and convexity on $[0, 1]$, and the unconstrained-to-valid
differentiable coefficient reparameterization of Monotone--Convex Kolmogorov--Arnold Networks
(MC-KAN) from `arXiv:2607.11110v1` under standard Lean axioms.

## Main declarations

- **Bernstein edge polynomial and evaluation**: `bernsteinEdgePoly`, `bernsteinEdge`,
  `bernsteinEdge_apply`, `bernsteinEdge_eq_sum_choose`, `bernsteinEdge_zero`, `bernsteinEdge_one`,
  `contDiff_bernsteinEdge`, `differentiable_bernsteinEdge`, `log_bernsteinPolynomial_eval`.
- **Forward-difference derivative formulas**: `derivative_bernsteinEdgePoly`,
  `deriv_bernsteinEdge`, `deriv2_bernsteinEdge`.
- **Coefficient constraints and shape guarantees**: `HasNonnegSecondDiff`,
  `IsDecreasingConvexCoeff`, `IsIncreasingConvexCoeff`, `bernsteinEdge_mem_Ioo`,
  `deriv_bernsteinEdge_nonpos`, `antitoneOn_bernsteinEdge`, `deriv_bernsteinEdge_nonneg`,
  `monotoneOn_bernsteinEdge`, `deriv2_bernsteinEdge_nonneg`, `convexOn_bernsteinEdge`.
- **Differentiable constrained reparameterization**: `bernsteinIncrement`, `bernsteinDecGap`,
  `bernsteinLevel`, `bernsteinFloor`, `bernsteinGapSum`, `bernsteinScaledGap`,
  `reparamDecCoeff`, `reverseCoeff`, `reparamIncCoeff`, `strictAnti_reparamDecCoeff`,
  `isDecreasingConvexCoeff_reparamDecCoeff`, `isIncreasingConvexCoeff_reverseCoeff`,
  `isIncreasingConvexCoeff_reparamIncCoeff`, `sigmoid_mem_Ioo`, `sigmoid_mem_Ioc`.

## Source correspondence

- Bernstein edge parameterization and basis (`\label{eq:edge-bernstein}`,
  `main_arxiv_v1.tex:348-357`): `bernsteinEdgePoly`,
  `bernsteinEdge`, `bernsteinEdge_eq_sum_choose`.
- First- and second-order derivative formulas (`\label{eq:derivative}`,
  `main_arxiv_v1.tex:361-368`): `derivative_bernsteinEdgePoly`,
  `deriv_bernsteinEdge`, `deriv2_bernsteinEdge`.
- Sufficient Bernstein coefficient constraints (`\label{tab:constraints}`,
  `main_arxiv_v1.tex:373-395`): `HasNonnegSecondDiff`, `IsDecreasingConvexCoeff`,
  `IsIncreasingConvexCoeff`, `bernsteinEdge_mem_Ioo`, `antitoneOn_bernsteinEdge`,
  `monotoneOn_bernsteinEdge`, `convexOn_bernsteinEdge`.
- Differentiable coefficient and exponent reparameterization and log-space basis formula
  (`\label{sec-appendix:implementation}`, `main_arxiv_v1.tex:1207-1321`): `bernsteinIncrement`,
  `bernsteinDecGap`, `bernsteinLevel`, `bernsteinFloor`, `bernsteinGapSum`,
  `bernsteinScaledGap`, `reparamDecCoeff`, `reverseCoeff`, `reparamIncCoeff`,
  `sigmoid_mem_Ioo`, `sigmoid_mem_Ioc`, `log_bernsteinPolynomial_eval`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_11110

open scoped ContDiff Polynomial

/-! ### Bernstein Edge Polynomial and Evaluation -/

/-- The univariate Bernstein edge polynomial $\sum_{k=0}^{N} c_k B_{k,N}(X) \in \mathbb{R}[X]$ of
degree $N$ with control coefficients $c : \mathrm{Fin}(N + 1) \to \mathbb{R}$. -/
noncomputable def bernsteinEdgePoly (N : ℕ) (c : Fin (N + 1) → ℝ) : ℝ[X] :=
  ∑ k : Fin (N + 1), Polynomial.C (c k) * bernsteinPolynomial ℝ N k

/-- Explicit sum expansion of `bernsteinEdgePoly`. -/
theorem bernsteinEdgePoly_def (N : ℕ) (c : Fin (N + 1) → ℝ) :
    bernsteinEdgePoly N c =
      ∑ k : Fin (N + 1), Polynomial.C (c k) * bernsteinPolynomial ℝ N k := by rfl

/-- The scalar Bernstein edge function $\phi(z) = \sum_{k=0}^{N} c_k B_{k,N}(z)$ evaluated at
$z \in \mathbb{R}$. -/
noncomputable def bernsteinEdge (N : ℕ) (c : Fin (N + 1) → ℝ) (z : ℝ) : ℝ :=
  (bernsteinEdgePoly N c).eval z

/-- Polynomial evaluation representation of `bernsteinEdge`. -/
theorem bernsteinEdge_def (N : ℕ) (c : Fin (N + 1) → ℝ) (z : ℝ) :
    bernsteinEdge N c z = (bernsteinEdgePoly N c).eval z := by rfl

/-- Pointwise expansion of `bernsteinEdge` as a linear combination of Bernstein basis values. -/
@[simp, grind =]
theorem bernsteinEdge_apply (N : ℕ) (c : Fin (N + 1) → ℝ) (z : ℝ) :
    bernsteinEdge N c z =
      ∑ k : Fin (N + 1), c k * (bernsteinPolynomial ℝ N k).eval z := by
  rw [bernsteinEdge_def, bernsteinEdgePoly_def, ← Polynomial.coe_evalRingHom, map_sum]
  simp

/-- Explicit binomial-power expansion
$\phi(z) = \sum_{k=0}^{N} c_k \binom{N}{k} z^k (1 - z)^{N - k}$ of `bernsteinEdge`. -/
theorem bernsteinEdge_eq_sum_choose (N : ℕ) (c : Fin (N + 1) → ℝ) (z : ℝ) :
    bernsteinEdge N c z =
      ∑ k : Fin (N + 1),
        c k * ((N.choose k : ℝ) * z ^ (k : ℕ) * (1 - z) ^ (N - (k : ℕ))) := by
  rw [bernsteinEdge_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [bernsteinPolynomial]

/-- Left-endpoint interpolation $\phi(0) = c_0$ of a Bernstein edge function. -/
theorem bernsteinEdge_zero (N : ℕ) (c : Fin (N + 1) → ℝ) :
    bernsteinEdge N c 0 = c 0 := by
  rw [bernsteinEdge_apply]
  have hterm : ∀ k : Fin (N + 1),
      c k * (bernsteinPolynomial ℝ N k).eval 0 = if k = 0 then c 0 else 0 := fun k ↦ by
    rw [bernsteinPolynomial.eval_at_0]
    by_cases hk : k = 0
    · subst hk; simp
    · have hkval : (k : ℕ) ≠ 0 := fun h ↦ hk (Fin.ext h)
      simp [hk, hkval]
  simp [hterm]

/-- Right-endpoint interpolation $\phi(1) = c_N$ of a Bernstein edge function for $N \ge 1$. -/
theorem bernsteinEdge_one {N : ℕ} (hN : 1 ≤ N) (c : Fin (N + 1) → ℝ) :
    bernsteinEdge N c 1 = c (Fin.last N) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hN)
  rw [bernsteinEdge_apply, Fin.sum_univ_castSucc]
  have hlow : ∀ k : Fin (m + 1),
      c k.castSucc * (bernsteinPolynomial ℝ (m + 1) k.castSucc).eval 1 = 0 := fun k ↦ by
    have hk : (k.castSucc : ℕ) ≠ m + 1 := by
      rw [Fin.val_castSucc]
      exact ne_of_lt k.isLt
    rw [bernsteinPolynomial.eval_at_1, ite_eq_right_iff.mpr (fun h ↦ absurd h hk), mul_zero]
  rw [Finset.sum_eq_zero fun k _ ↦ hlow k, zero_add]
  simp [bernsteinPolynomial.eval_at_1]

/-- Smoothness ($C^\infty$) of `bernsteinEdge N c` on $\mathbb{R}$. -/
theorem contDiff_bernsteinEdge (N : ℕ) (c : Fin (N + 1) → ℝ) :
    ContDiff ℝ ∞ (bernsteinEdge N c) := by
  have heq : bernsteinEdge N c = fun z : ℝ ↦ Polynomial.aeval z (bernsteinEdgePoly N c) := by
    ext z
    rw [bernsteinEdge_def]
    simp
  rw [heq]
  exact (bernsteinEdgePoly N c).contDiff_aeval ∞

/-- Global differentiability of `bernsteinEdge N c` on $\mathbb{R}$. -/
theorem differentiable_bernsteinEdge (N : ℕ) (c : Fin (N + 1) → ℝ) :
    Differentiable ℝ (bernsteinEdge N c) := by
  exact (bernsteinEdgePoly N c).differentiable

/-- Log-space evaluation identity
$\log B_{k,n}(t) = \log\binom{n}{k} + k \log t + (n - k) \log(1 - t)$ for $k \le n$ and
$t \in (0, 1)$. -/
theorem log_bernsteinPolynomial_eval {n k : ℕ} (hkn : k ≤ n) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) :
    Real.log ((bernsteinPolynomial ℝ n k).eval t) =
      Real.log (n.choose k) + (k : ℝ) * Real.log t + ((n - k : ℕ) : ℝ) * Real.log (1 - t) := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have hch : (0 : ℝ) < n.choose k := Nat.cast_pos.mpr (Nat.choose_pos hkn)
  have htk : 0 < t ^ k := pow_pos ht0 k
  have h1tk : 0 < (1 - t) ^ (n - k) := pow_pos h1t (n - k)
  have heval : (bernsteinPolynomial ℝ n k).eval t =
      (n.choose k : ℝ) * t ^ k * (1 - t) ^ (n - k) := by
    simp [bernsteinPolynomial]
  rw [heval, Real.log_mul (mul_pos hch htk).ne' h1tk.ne', Real.log_mul hch.ne' htk.ne',
    Real.log_pow, Real.log_pow]

/-! ### First and Second Derivative Forward-Difference Identities -/

/-- Algebraic derivative of `bernsteinEdgePoly N c` in terms of first forward differences of the
Bernstein control coefficients. -/
theorem derivative_bernsteinEdgePoly (N : ℕ) (c : Fin (N + 1) → ℝ) :
    (bernsteinEdgePoly N c).derivative =
      (N : ℝ[X]) * ∑ k : Fin N,
        Polynomial.C (c ⟨k.1 + 1, by omega⟩ - c ⟨k.1, by omega⟩) *
          bernsteinPolynomial ℝ (N - 1) k.1 := by
  cases N with
  | zero =>
    simp [bernsteinEdgePoly_def, bernsteinPolynomial]
  | succ m =>
    let cNat : ℕ → ℝ := fun k ↦ if hk : k < m + 2 then c ⟨k, hk⟩ else 0
    have hpoly : bernsteinEdgePoly (m + 1) c =
        ∑ k ∈ Finset.range (m + 2),
          Polynomial.C (cNat k) * bernsteinPolynomial ℝ (m + 1) k := by
      rw [bernsteinEdgePoly_def, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [cNat, k.isLt]
    rw [hpoly, Polynomial.derivative_sum]
    have hterm : ∀ k : ℕ,
        (Polynomial.C (cNat k) * bernsteinPolynomial ℝ (m + 1) k).derivative =
          ((m + 1 : ℕ) : ℝ[X]) *
            (Polynomial.C (cNat k) * Polynomial.bernsteinInt ℝ m ((k : ℤ) - 1) -
              Polynomial.C (cNat k) * Polynomial.bernsteinInt ℝ m (k : ℤ)) := fun k ↦ by
      rw [Polynomial.derivative_C_mul, ← Polynomial.bernsteinInt_natCast ℝ (m + 1) k,
        Polynomial.derivative_bernsteinInt]
      simp only [Nat.add_sub_cancel]
      ring
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib]
    congr 1
    have h1 : ∑ k ∈ Finset.range (m + 2),
          Polynomial.C (cNat k) * Polynomial.bernsteinInt ℝ m ((k : ℤ) - 1) =
        ∑ k ∈ Finset.range (m + 1),
          Polynomial.C (cNat (k + 1)) * bernsteinPolynomial ℝ m k := by
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_sub,
        Polynomial.bernsteinInt_of_neg ℝ m (by omega : (-1 : ℤ) < 0), mul_zero, add_zero]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [add_sub_cancel_right]
    have h2 : ∑ k ∈ Finset.range (m + 2),
          Polynomial.C (cNat k) * Polynomial.bernsteinInt ℝ m (k : ℤ) =
        ∑ k ∈ Finset.range (m + 1),
          Polynomial.C (cNat k) * bernsteinPolynomial ℝ m k := by
      rw [Finset.sum_range_succ,
        Polynomial.bernsteinInt_of_gt ℝ (by omega : (m : ℤ) < ((m + 1 : ℕ) : ℤ)),
        mul_zero, add_zero]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [Polynomial.bernsteinInt_natCast]
    rw [h1, h2, ← Finset.sum_sub_distrib, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk1 : k.1 + 1 < m + 2 := by omega
    have hk0 : k.1 < m + 2 := by omega
    simp [cNat, hk1, hk0, sub_mul]

/-- First-derivative identity
$\phi'(z) = N \sum_{k=0}^{N-1} (c_{k+1} - c_k) B_{k,N-1}(z)$ for a Bernstein edge function. -/
theorem deriv_bernsteinEdge (N : ℕ) (c : Fin (N + 1) → ℝ) (z : ℝ) :
    deriv (bernsteinEdge N c) z =
      (N : ℝ) * ∑ k : Fin N,
        (c ⟨k.1 + 1, by omega⟩ - c ⟨k.1, by omega⟩) *
          (bernsteinPolynomial ℝ (N - 1) k.1).eval z := by
  change deriv (fun w ↦ (bernsteinEdgePoly N c).eval w) z = _
  rw [(bernsteinEdgePoly N c).deriv, derivative_bernsteinEdgePoly, Polynomial.eval_mul,
    Polynomial.eval_natCast, ← Polynomial.coe_evalRingHom, map_sum]
  simp

/-- Second-derivative identity
$\phi''(z) = N(N - 1) \sum_{k=0}^{N-2} (c_{k+2} - 2 c_{k+1} + c_k) B_{k,N-2}(z)$ for a Bernstein
edge function. -/
theorem deriv2_bernsteinEdge (N : ℕ) (c : Fin (N + 1) → ℝ) (z : ℝ) :
    deriv (deriv (bernsteinEdge N c)) z =
      (N : ℝ) * ((N : ℝ) - 1) * ∑ k : Fin (N - 1),
        (c ⟨k.1 + 2, by omega⟩ - 2 * c ⟨k.1 + 1, by omega⟩ + c ⟨k.1, by omega⟩) *
          (bernsteinPolynomial ℝ (N - 2) k.1).eval z := by
  rcases N with _ | _ | m
  · have h0 : deriv (bernsteinEdge 0 c) = fun _ ↦ (0 : ℝ) := by
      ext w; simp [deriv_bernsteinEdge]
    simp [h0]
  · have h1 : deriv (bernsteinEdge 1 c) = fun _ ↦ c 1 - c 0 := by
      ext w
      simp [deriv_bernsteinEdge, bernsteinPolynomial]
    simp [h1]
  · let d : Fin (m + 2) → ℝ := fun j ↦ c ⟨j.1 + 1, by omega⟩ - c ⟨j.1, by omega⟩
    have hd : deriv (bernsteinEdge (m + 2) c) =
        fun w ↦ ((m + 2 : ℕ) : ℝ) * bernsteinEdge (m + 1) d w := by
      ext w
      rw [deriv_bernsteinEdge, bernsteinEdge_apply]
      rfl
    rw [hd, deriv_const_mul _ ((differentiable_bernsteinEdge (m + 1) d).differentiableAt),
      deriv_bernsteinEdge]
    have hcast : ((m + 2 : ℕ) : ℝ) - 1 = ((m + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hcast, ← mul_assoc]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    dsimp [d]
    ring

/-! ### Coefficient Shape Conditions and Sufficiency Theorems -/

/-- Nonnegativity of all second forward differences $c_{k+2} - 2 c_{k+1} + c_k \ge 0$ for
$k = 0, \dots, N - 2$. -/
def HasNonnegSecondDiff {N : ℕ} (c : Fin (N + 1) → ℝ) : Prop :=
  ∀ k : Fin (N - 1), 0 ≤ c ⟨k.1 + 2, by omega⟩ - 2 * c ⟨k.1 + 1, by omega⟩ + c ⟨k.1, by omega⟩

/-- Equivalence unfolding `HasNonnegSecondDiff`. -/
@[simp, grind =]
theorem hasNonnegSecondDiff_iff {N : ℕ} {c : Fin (N + 1) → ℝ} :
    HasNonnegSecondDiff c ↔
      ∀ k : Fin (N - 1),
        0 ≤ c ⟨k.1 + 2, by omega⟩ - 2 * c ⟨k.1 + 1, by omega⟩ + c ⟨k.1, by omega⟩ := by rfl

/-- Sufficient Bernstein coefficient conditions for a bounded, positive, monotone decreasing,
convex first-layer edge function: $c_k \in (0, 1)$, `Antitone c`, and `HasNonnegSecondDiff c`. -/
def IsDecreasingConvexCoeff {N : ℕ} (c : Fin (N + 1) → ℝ) : Prop :=
  (∀ k, c k ∈ Set.Ioo (0 : ℝ) 1) ∧ Antitone c ∧ HasNonnegSecondDiff c

/-- Equivalence unfolding `IsDecreasingConvexCoeff`. -/
@[simp, grind =]
theorem isDecreasingConvexCoeff_iff {N : ℕ} {c : Fin (N + 1) → ℝ} :
    IsDecreasingConvexCoeff c ↔
      (∀ k, c k ∈ Set.Ioo (0 : ℝ) 1) ∧ Antitone c ∧ HasNonnegSecondDiff c := by rfl

/-- Sufficient Bernstein coefficient conditions for a bounded, positive, monotone increasing,
convex deeper-layer edge function: $c_k \in (0, 1)$, `Monotone c`, and `HasNonnegSecondDiff c`. -/
def IsIncreasingConvexCoeff {N : ℕ} (c : Fin (N + 1) → ℝ) : Prop :=
  (∀ k, c k ∈ Set.Ioo (0 : ℝ) 1) ∧ Monotone c ∧ HasNonnegSecondDiff c

/-- Equivalence unfolding `IsIncreasingConvexCoeff`. -/
@[simp, grind =]
theorem isIncreasingConvexCoeff_iff {N : ℕ} {c : Fin (N + 1) → ℝ} :
    IsIncreasingConvexCoeff c ↔
      (∀ k, c k ∈ Set.Ioo (0 : ℝ) 1) ∧ Monotone c ∧ HasNonnegSecondDiff c := by rfl

private lemma sum_bernsteinPolynomial_eval_eq_one (N : ℕ) (z : ℝ) :
    ∑ k : Fin (N + 1), (bernsteinPolynomial ℝ N k).eval z = 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ (bernsteinPolynomial ℝ N k).eval z)]
  have hsum : ∑ k ∈ Finset.range (N + 1), (bernsteinPolynomial ℝ N k).eval z =
      (∑ k ∈ Finset.range (N + 1), bernsteinPolynomial ℝ N k).eval z := by
    rw [← Polynomial.coe_evalRingHom, map_sum]
  rw [hsum, bernsteinPolynomial.sum, Polynomial.eval_one]

/-- If every control coefficient satisfies $c_k \in (0, 1)$, then $\phi(z) \in (0, 1)$ for all
$z \in [0, 1]$. -/
theorem bernsteinEdge_mem_Ioo {N : ℕ} {c : Fin (N + 1) → ℝ}
    (hc : ∀ k, c k ∈ Set.Ioo (0 : ℝ) 1) {z : ℝ} (hz : z ∈ Set.Icc 0 1) :
    bernsteinEdge N c z ∈ Set.Ioo (0 : ℝ) 1 := by
  have hBnn : ∀ k : Fin (N + 1), 0 ≤ (bernsteinPolynomial ℝ N k).eval z := fun k ↦
    Polynomial.bernsteinPolynomial_eval_nonneg hz.1 hz.2
  have hBsum : ∑ k : Fin (N + 1), (bernsteinPolynomial ℝ N k).eval z = 1 :=
    sum_bernsteinPolynomial_eval_eq_one N z
  have hex : ∃ k₀ : Fin (N + 1), 0 < (bernsteinPolynomial ℝ N k₀).eval z := by
    by_contra hall
    push Not at hall
    have hzero : ∑ k : Fin (N + 1), (bernsteinPolynomial ℝ N k).eval z = 0 :=
      Finset.sum_eq_zero fun k _ ↦ le_antisymm (hall k) (hBnn k)
    linarith
  obtain ⟨k₀, hk₀⟩ := hex
  rw [bernsteinEdge_apply]
  refine ⟨?_, ?_⟩
  · exact Finset.sum_pos' (fun k _ ↦ mul_nonneg (hc k).1.le (hBnn k))
      ⟨k₀, Finset.mem_univ k₀, mul_pos (hc k₀).1 hk₀⟩
  · have hdiff : 1 - ∑ k : Fin (N + 1), c k * (bernsteinPolynomial ℝ N k).eval z =
        ∑ k : Fin (N + 1), (1 - c k) * (bernsteinPolynomial ℝ N k).eval z := by
      simp_rw [sub_mul, one_mul, Finset.sum_sub_distrib, hBsum]
    have hpos : 0 < ∑ k : Fin (N + 1), (1 - c k) * (bernsteinPolynomial ℝ N k).eval z :=
      Finset.sum_pos' (fun k _ ↦ mul_nonneg (sub_pos.mpr (hc k).2).le (hBnn k))
        ⟨k₀, Finset.mem_univ k₀, mul_pos (sub_pos.mpr (hc k₀).2) hk₀⟩
    linarith

/-- Nonpositivity of $\phi'(z)$ on $[0, 1]$ whenever the Bernstein coefficients are antitone. -/
theorem deriv_bernsteinEdge_nonpos {N : ℕ} {c : Fin (N + 1) → ℝ}
    (hc : Antitone c) {z : ℝ} (hz : z ∈ Set.Icc 0 1) :
    deriv (bernsteinEdge N c) z ≤ 0 := by
  rw [deriv_bernsteinEdge]
  refine mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg N) (Finset.sum_nonpos fun k _ ↦ ?_)
  have hle : (⟨k.1, by omega⟩ : Fin (N + 1)) ≤ ⟨k.1 + 1, by omega⟩ :=
    Fin.mk_le_mk.mpr (Nat.le_succ k.1)
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hc hle))
    (Polynomial.bernsteinPolynomial_eval_nonneg hz.1 hz.2)

/-- Antitone Bernstein coefficients imply that `bernsteinEdge N c` is monotone decreasing on
$[0, 1]$. -/
theorem antitoneOn_bernsteinEdge {N : ℕ} {c : Fin (N + 1) → ℝ} (hc : Antitone c) :
    AntitoneOn (bernsteinEdge N c) (Set.Icc 0 1) :=
  antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
    (differentiable_bernsteinEdge N c).continuous.continuousOn
    (differentiable_bernsteinEdge N c).differentiableOn
    fun _ hz ↦ deriv_bernsteinEdge_nonpos hc (interior_subset hz)

/-- Nonnegativity of $\phi'(z)$ on $[0, 1]$ whenever the Bernstein coefficients are monotone. -/
theorem deriv_bernsteinEdge_nonneg {N : ℕ} {c : Fin (N + 1) → ℝ}
    (hc : Monotone c) {z : ℝ} (hz : z ∈ Set.Icc 0 1) :
    0 ≤ deriv (bernsteinEdge N c) z := by
  rw [deriv_bernsteinEdge]
  refine mul_nonneg (Nat.cast_nonneg N) (Finset.sum_nonneg fun k _ ↦ ?_)
  have hle : (⟨k.1, by omega⟩ : Fin (N + 1)) ≤ ⟨k.1 + 1, by omega⟩ :=
    Fin.mk_le_mk.mpr (Nat.le_succ k.1)
  exact mul_nonneg (sub_nonneg.mpr (hc hle))
    (Polynomial.bernsteinPolynomial_eval_nonneg hz.1 hz.2)

/-- Monotone Bernstein coefficients imply that `bernsteinEdge N c` is monotone increasing on
$[0, 1]$. -/
theorem monotoneOn_bernsteinEdge {N : ℕ} {c : Fin (N + 1) → ℝ} (hc : Monotone c) :
    MonotoneOn (bernsteinEdge N c) (Set.Icc 0 1) :=
  monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    (differentiable_bernsteinEdge N c).continuous.continuousOn
    (differentiable_bernsteinEdge N c).differentiableOn
    fun _ hz ↦ deriv_bernsteinEdge_nonneg hc (interior_subset hz)

/-- Nonnegativity of $\phi''(z)$ on $[0, 1]$ whenever the Bernstein coefficients have nonnegative
second forward differences. -/
theorem deriv2_bernsteinEdge_nonneg {N : ℕ} {c : Fin (N + 1) → ℝ}
    (hc : HasNonnegSecondDiff c) {z : ℝ} (hz : z ∈ Set.Icc 0 1) :
    0 ≤ deriv (deriv (bernsteinEdge N c)) z := by
  rw [deriv2_bernsteinEdge]
  have hN : 0 ≤ (N : ℝ) * ((N : ℝ) - 1) := by
    rcases N with _ | m
    · simp
    · refine mul_nonneg (Nat.cast_nonneg _) ?_
      have hm : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
      linarith
  refine mul_nonneg hN (Finset.sum_nonneg fun k _ ↦ ?_)
  exact mul_nonneg (hc k) (Polynomial.bernsteinPolynomial_eval_nonneg hz.1 hz.2)

/-- Nonnegative second forward differences imply convexity of `bernsteinEdge N c` on $[0, 1]$. -/
theorem convexOn_bernsteinEdge {N : ℕ} {c : Fin (N + 1) → ℝ}
    (hc : HasNonnegSecondDiff c) :
    ConvexOn ℝ (Set.Icc 0 1) (bernsteinEdge N c) := by
  have hd1 : deriv (bernsteinEdge N c) =
      fun z ↦ (bernsteinEdgePoly N c).derivative.eval z :=
    funext fun z ↦ (bernsteinEdgePoly N c).deriv
  have hdiff2 : Differentiable ℝ (deriv (bernsteinEdge N c)) := by
    rw [hd1]
    exact (bernsteinEdgePoly N c).derivative.differentiable
  refine convexOn_of_deriv2_nonneg (convex_Icc 0 1)
    (differentiable_bernsteinEdge N c).continuous.continuousOn
    (differentiable_bernsteinEdge N c).differentiableOn
    hdiff2.differentiableOn fun z hz ↦ ?_
  simpa [Function.iterate_succ_apply'] using deriv2_bernsteinEdge_nonneg hc (interior_subset hz)

/-! ### Differentiable Constrained Reparameterization -/

/-- Nonnegative second-difference increment
$s_k = \mathrm{ReLU}(\mathrm{softplus}(\rho_k) - \varepsilon)$ from unconstrained parameter
$\rho_k \in \mathbb{R}$ and threshold $\varepsilon \in \mathbb{R}$. -/
noncomputable def bernsteinIncrement (ε ρk : ℝ) : ℝ :=
  Real.relu (Real.softplus ρk - ε)

/-- Explicit formula for `bernsteinIncrement`. -/
theorem bernsteinIncrement_def (ε ρk : ℝ) :
    bernsteinIncrement ε ρk = Real.relu (Real.softplus ρk - ε) := by rfl

/-- Every increment $s_k = \mathrm{ReLU}(\mathrm{softplus}(\rho_k) - \varepsilon)$ is
nonnegative. -/
theorem bernsteinIncrement_nonneg (ε ρk : ℝ) : 0 ≤ bernsteinIncrement ε ρk := by
  exact Real.relu_nonneg _

/-- Decreasing unnormalized gap sequence $g_k$ of length $n$ anchored at
$g_{n-1} = -\mathrm{softplus}(\rho_{\mathrm{anchor}})$ with backward recursion
$g_k = g_{k+1} - s_k$. -/
noncomputable def bernsteinDecGap (n : ℕ) (ε : ℝ) (ρ : Fin (n - 1) → ℝ)
    (ρAnchor : ℝ) (k : Fin n) : ℝ :=
  -Real.softplus ρAnchor -
    ∑ j : Fin (n - 1), if k.1 ≤ j.1 then bernsteinIncrement ε (ρ j) else 0

/-- Explicit formula for `bernsteinDecGap`. -/
theorem bernsteinDecGap_def (n : ℕ) (ε : ℝ) (ρ : Fin (n - 1) → ℝ)
    (ρAnchor : ℝ) (k : Fin n) :
    bernsteinDecGap n ε ρ ρAnchor k =
      -Real.softplus ρAnchor -
        ∑ j : Fin (n - 1), if k.1 ≤ j.1 then bernsteinIncrement ε (ρ j) else 0 := by rfl

/-- Anchor identity $g_m = -\mathrm{softplus}(\rho_{\mathrm{anchor}})$ at the final index
`Fin.last m` for degree $n = m + 1$. -/
@[simp]
theorem bernsteinDecGap_last (m : ℕ) (ε : ℝ) (ρ : Fin m → ℝ) (ρAnchor : ℝ) :
    bernsteinDecGap (m + 1) ε ρ ρAnchor (Fin.last m) = -Real.softplus ρAnchor := by
  rw [bernsteinDecGap_def]
  exact sub_eq_self.mpr (Finset.sum_eq_zero fun j _ ↦
    ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_le_of_lt j.isLt))

/-- Backward recurrence $g_k = g_{k+1} - s_k$ for $k = 0, \dots, n - 2$. -/
theorem bernsteinDecGap_step (n : ℕ) (ε : ℝ) (ρ : Fin (n - 1) → ℝ)
    (ρAnchor : ℝ) (k : Fin (n - 1)) :
    bernsteinDecGap n ε ρ ρAnchor ⟨k.1, by omega⟩ =
      bernsteinDecGap n ε ρ ρAnchor ⟨k.1 + 1, by omega⟩ - bernsteinIncrement ε (ρ k) := by
  rw [bernsteinDecGap_def, bernsteinDecGap_def]
  have hdiff :
      (∑ j : Fin (n - 1), if k.1 ≤ j.1 then bernsteinIncrement ε (ρ j) else 0) -
        (∑ j : Fin (n - 1), if k.1 + 1 ≤ j.1 then bernsteinIncrement ε (ρ j) else 0) =
          bernsteinIncrement ε (ρ k) := by
    have hpt : ∀ j : Fin (n - 1),
        (if k.1 ≤ j.1 then bernsteinIncrement ε (ρ j) else 0) -
          (if k.1 + 1 ≤ j.1 then bernsteinIncrement ε (ρ j) else 0) =
            if j = k then bernsteinIncrement ε (ρ k) else 0 := fun j ↦ by
      rcases lt_trichotomy j.1 k.1 with hlt | heq | hgt
      · have hne : j ≠ k := fun h ↦ by subst h; omega
        simp [Nat.not_le.mpr hlt, Nat.not_le.mpr (by omega : j.1 < k.1 + 1), hne]
      · have hjk : j = k := Fin.ext heq
        subst hjk
        simp
      · have hne : j ≠ k := fun h ↦ by subst h; omega
        have h1 : k.1 ≤ j.1 := by omega
        have h2 : k.1 + 1 ≤ j.1 := by omega
        simp [h1, h2, hne]
    rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun j _ ↦ hpt j]
    simp
  linarith

/-- Strict negativity $g_k < 0$ of every unnormalized gap entry. -/
theorem bernsteinDecGap_neg (n : ℕ) (ε : ℝ) (ρ : Fin (n - 1) → ℝ)
    (ρAnchor : ℝ) (k : Fin n) :
    bernsteinDecGap n ε ρ ρAnchor k < 0 := by
  rw [bernsteinDecGap_def]
  have hsum : 0 ≤ ∑ j : Fin (n - 1),
      if k.1 ≤ j.1 then bernsteinIncrement ε (ρ j) else 0 :=
    Finset.sum_nonneg fun j _ ↦ by
      split_ifs
      · exact bernsteinIncrement_nonneg ε (ρ j)
      · exact le_rfl
  linarith [Real.softplus_pos ρAnchor]

/-- Upper coefficient level $c_{\mathrm{level}} = \mathrm{sigmoid}(\rho_{\mathrm{level}})$. -/
noncomputable def bernsteinLevel (ρLevel : ℝ) : ℝ :=
  Real.sigmoid ρLevel

/-- Explicit formula for `bernsteinLevel`. -/
theorem bernsteinLevel_def (ρLevel : ℝ) :
    bernsteinLevel ρLevel = Real.sigmoid ρLevel := by rfl

/-- Positivity $0 < c_{\mathrm{level}}$ of the upper coefficient level. -/
theorem bernsteinLevel_pos (ρLevel : ℝ) : 0 < bernsteinLevel ρLevel := by
  exact Real.sigmoid_pos ρLevel

/-- Upper bound $c_{\mathrm{level}} < 1$ of the upper coefficient level. -/
theorem bernsteinLevel_lt_one (ρLevel : ℝ) : bernsteinLevel ρLevel < 1 := by
  exact Real.sigmoid_lt_one ρLevel

/-- Lower coefficient floor
$c_{\min} = c_{\mathrm{level}} \cdot \mathrm{sigmoid}(\rho_{\mathrm{floor}})$. -/
noncomputable def bernsteinFloor (ρLevel ρFloor : ℝ) : ℝ :=
  bernsteinLevel ρLevel * Real.sigmoid ρFloor

/-- Explicit formula for `bernsteinFloor`. -/
theorem bernsteinFloor_def (ρLevel ρFloor : ℝ) :
    bernsteinFloor ρLevel ρFloor = bernsteinLevel ρLevel * Real.sigmoid ρFloor := by rfl

/-- Strict positivity $0 < c_{\min}$ of the lower coefficient floor. -/
theorem bernsteinFloor_pos (ρLevel ρFloor : ℝ) : 0 < bernsteinFloor ρLevel ρFloor := by
  exact mul_pos (bernsteinLevel_pos ρLevel) (Real.sigmoid_pos ρFloor)

/-- Strict separation $c_{\min} < c_{\mathrm{level}}$ between the floor and upper level. -/
theorem bernsteinFloor_lt_bernsteinLevel (ρLevel ρFloor : ℝ) :
    bernsteinFloor ρLevel ρFloor < bernsteinLevel ρLevel := by
  exact mul_lt_of_lt_one_right (bernsteinLevel_pos ρLevel) (Real.sigmoid_lt_one ρFloor)

/-- Total absolute gap sum $S = \sum_{k=0}^{n-1} |g_k|$. -/
noncomputable def bernsteinGapSum (n : ℕ) (ε : ℝ) (ρ : Fin (n - 1) → ℝ) (ρAnchor : ℝ) : ℝ :=
  ∑ k : Fin n, |bernsteinDecGap n ε ρ ρAnchor k|

/-- Explicit formula for `bernsteinGapSum`. -/
theorem bernsteinGapSum_def (n : ℕ) (ε : ℝ) (ρ : Fin (n - 1) → ℝ) (ρAnchor : ℝ) :
    bernsteinGapSum n ε ρ ρAnchor = ∑ k : Fin n, |bernsteinDecGap n ε ρ ρAnchor k| := by rfl

/-- Strict positivity $0 < S$ of `bernsteinGapSum` for any polynomial degree $n \ge 1$. -/
theorem bernsteinGapSum_pos {n : ℕ} (hn : 1 ≤ n) (ε : ℝ) (ρ : Fin (n - 1) → ℝ) (ρAnchor : ℝ) :
    0 < bernsteinGapSum n ε ρ ρAnchor := by
  rw [bernsteinGapSum_def]
  let k₀ : Fin n := ⟨0, by omega⟩
  exact Finset.sum_pos' (fun k _ ↦ abs_nonneg _)
    ⟨k₀, Finset.mem_univ k₀, abs_pos.mpr (bernsteinDecGap_neg n ε ρ ρAnchor k₀).ne⟩

/-- Scaled gap $\tilde{g}_k = g_k \frac{c_{\mathrm{level}} - c_{\min}}{S}$. -/
noncomputable def bernsteinScaledGap (n : ℕ) (ε : ℝ) (ρ : Fin (n - 1) → ℝ)
    (ρAnchor ρLevel ρFloor : ℝ) (k : Fin n) : ℝ :=
  bernsteinDecGap n ε ρ ρAnchor k *
    ((bernsteinLevel ρLevel - bernsteinFloor ρLevel ρFloor) /
      bernsteinGapSum n ε ρ ρAnchor)

/-- Explicit formula for `bernsteinScaledGap`. -/
theorem bernsteinScaledGap_def (n : ℕ) (ε : ℝ) (ρ : Fin (n - 1) → ℝ)
    (ρAnchor ρLevel ρFloor : ℝ) (k : Fin n) :
    bernsteinScaledGap n ε ρ ρAnchor ρLevel ρFloor k =
      bernsteinDecGap n ε ρ ρAnchor k *
        ((bernsteinLevel ρLevel - bernsteinFloor ρLevel ρFloor) /
          bernsteinGapSum n ε ρ ρAnchor) := by rfl

/-- Strict negativity $\tilde{g}_k < 0$ of every scaled gap for $n \ge 1$. -/
theorem bernsteinScaledGap_neg {n : ℕ} (hn : 1 ≤ n) (ε : ℝ) (ρ : Fin (n - 1) → ℝ)
    (ρAnchor ρLevel ρFloor : ℝ) (k : Fin n) :
    bernsteinScaledGap n ε ρ ρAnchor ρLevel ρFloor k < 0 := by
  rw [bernsteinScaledGap_def]
  have hd : 0 < bernsteinLevel ρLevel - bernsteinFloor ρLevel ρFloor :=
    sub_pos.mpr (bernsteinFloor_lt_bernsteinLevel ρLevel ρFloor)
  have hS : 0 < bernsteinGapSum n ε ρ ρAnchor := bernsteinGapSum_pos hn ε ρ ρAnchor
  exact mul_neg_of_neg_of_pos (bernsteinDecGap_neg n ε ρ ρAnchor k) (div_pos hd hS)

/-- Reparameterized decreasing convex Bernstein coefficient sequence $c_0, \dots, c_n$ defined by
$c_0 = c_{\mathrm{level}}$ and $c_{k+1} = c_k + \tilde{g}_k$. -/
noncomputable def reparamDecCoeff (n : ℕ) (ε : ℝ) (ρ : Fin (n - 1) → ℝ)
    (ρAnchor ρLevel ρFloor : ℝ) (k : Fin (n + 1)) : ℝ :=
  bernsteinLevel ρLevel +
    ∑ j : Fin n, if j.1 < k.1 then bernsteinScaledGap n ε ρ ρAnchor ρLevel ρFloor j else 0

/-- Explicit prefix-sum formula for `reparamDecCoeff`. -/
theorem reparamDecCoeff_def (n : ℕ) (ε : ℝ) (ρ : Fin (n - 1) → ℝ)
    (ρAnchor ρLevel ρFloor : ℝ) (k : Fin (n + 1)) :
    reparamDecCoeff n ε ρ ρAnchor ρLevel ρFloor k =
      bernsteinLevel ρLevel +
        ∑ j : Fin n,
          if j.1 < k.1 then bernsteinScaledGap n ε ρ ρAnchor ρLevel ρFloor j else 0 := by rfl

/-- Initial coefficient identity $c_0 = c_{\mathrm{level}}$. -/
@[simp]
theorem reparamDecCoeff_zero (n : ℕ) (ε : ℝ) (ρ : Fin (n - 1) → ℝ)
    (ρAnchor ρLevel ρFloor : ℝ) :
    reparamDecCoeff n ε ρ ρAnchor ρLevel ρFloor 0 = bernsteinLevel ρLevel := by
  simp [reparamDecCoeff_def]

/-- Forward recurrence $c_{k+1} = c_k + \tilde{g}_k$ for $k = 0, \dots, n - 1$. -/
theorem reparamDecCoeff_succ (n : ℕ) (ε : ℝ) (ρ : Fin (n - 1) → ℝ)
    (ρAnchor ρLevel ρFloor : ℝ) (k : Fin n) :
    reparamDecCoeff n ε ρ ρAnchor ρLevel ρFloor k.succ =
      reparamDecCoeff n ε ρ ρAnchor ρLevel ρFloor k.castSucc +
        bernsteinScaledGap n ε ρ ρAnchor ρLevel ρFloor k := by
  rw [reparamDecCoeff_def, reparamDecCoeff_def, add_assoc]
  congr 1
  have hdiff :
      (∑ j : Fin n,
          if j.1 < (k.succ).1 then bernsteinScaledGap n ε ρ ρAnchor ρLevel ρFloor j else 0) -
        (∑ j : Fin n,
          if j.1 < (k.castSucc).1 then bernsteinScaledGap n ε ρ ρAnchor ρLevel ρFloor j else 0) =
          bernsteinScaledGap n ε ρ ρAnchor ρLevel ρFloor k := by
    rw [← Finset.sum_sub_distrib]
    have hpt : ∀ j : Fin n,
        (if j.1 < k.1 + 1 then bernsteinScaledGap n ε ρ ρAnchor ρLevel ρFloor j else 0) -
          (if j.1 < k.1 then bernsteinScaledGap n ε ρ ρAnchor ρLevel ρFloor j else 0) =
            if j = k then bernsteinScaledGap n ε ρ ρAnchor ρLevel ρFloor k else 0 := fun j ↦ by
      rcases lt_trichotomy j.1 k.1 with hlt | heq | hgt
      · have hne : j ≠ k := fun h ↦ by subst h; omega
        have hlt' : j.1 < k.1 + 1 := by omega
        simp [hlt, hlt', hne]
      · have hjk : j = k := Fin.ext heq
        subst hjk
        simp
      · have hne : j ≠ k := fun h ↦ by subst h; omega
        have h1 : ¬ j.1 < k.1 + 1 := by omega
        have h2 : ¬ j.1 < k.1 := by omega
        simp [h1, h2, hne]
    simpa [Fin.val_succ, Fin.val_castSucc] using
      (Finset.sum_congr rfl fun j _ ↦ hpt j).trans (by simp)
  linarith

/-- Terminal coefficient identity $c_n = c_{\min}$ for degree $n \ge 1$. -/
theorem reparamDecCoeff_last {n : ℕ} (hn : 1 ≤ n) (ε : ℝ) (ρ : Fin (n - 1) → ℝ)
    (ρAnchor ρLevel ρFloor : ℝ) :
    reparamDecCoeff n ε ρ ρAnchor ρLevel ρFloor (Fin.last n) =
      bernsteinFloor ρLevel ρFloor := by
  rw [reparamDecCoeff_def]
  have hall : ∀ j : Fin n,
      (if j.1 < (Fin.last n).1 then bernsteinScaledGap n ε ρ ρAnchor ρLevel ρFloor j else 0) =
        bernsteinScaledGap n ε ρ ρAnchor ρLevel ρFloor j := fun j ↦
    ite_eq_left_iff.mpr fun h ↦ absurd j.isLt h
  simp_rw [hall, bernsteinScaledGap_def, ← Finset.sum_mul]
  have hsum_neg : ∑ j : Fin n, bernsteinDecGap n ε ρ ρAnchor j =
      -bernsteinGapSum n ε ρ ρAnchor := by
    rw [bernsteinGapSum_def, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [abs_of_neg (bernsteinDecGap_neg n ε ρ ρAnchor j), neg_neg]
  have hS : bernsteinGapSum n ε ρ ρAnchor ≠ 0 := (bernsteinGapSum_pos hn ε ρ ρAnchor).ne'
  rw [hsum_neg, neg_mul, mul_div_cancel₀ _ hS]
  ring

/-- Strict decrease $c_0 > c_1 > \dots > c_n$ of `reparamDecCoeff` for $n \ge 1$. -/
theorem strictAnti_reparamDecCoeff {n : ℕ} (hn : 1 ≤ n) (ε : ℝ) (ρ : Fin (n - 1) → ℝ)
    (ρAnchor ρLevel ρFloor : ℝ) :
    StrictAnti (reparamDecCoeff n ε ρ ρAnchor ρLevel ρFloor) := by
  intro i j hij
  rw [reparamDecCoeff_def, reparamDecCoeff_def]
  have hlt :
      (∑ m : Fin n,
          if m.1 < j.1 then bernsteinScaledGap n ε ρ ρAnchor ρLevel ρFloor m else 0) -
        (∑ m : Fin n,
          if m.1 < i.1 then bernsteinScaledGap n ε ρ ρAnchor ρLevel ρFloor m else 0) < 0 := by
    rw [← Finset.sum_sub_distrib]
    let m₀ : Fin n := ⟨i.1, by omega⟩
    refine Finset.sum_neg' (fun m _ ↦ ?_) ⟨m₀, Finset.mem_univ m₀, ?_⟩
    · by_cases hmi : m.1 < i.1
      · have hmj : m.1 < j.1 := Nat.lt_trans hmi hij
        simp [hmi, hmj]
      · by_cases hmj : m.1 < j.1
        · simp only [hmi, hmj, ↓reduceIte, sub_zero]
          exact (bernsteinScaledGap_neg hn ε ρ ρAnchor ρLevel ρFloor m).le
        · simp [hmi, hmj]
    · have hm₀i : ¬ m₀.1 < i.1 := Nat.lt_irrefl i.1
      have hm₀j : m₀.1 < j.1 := hij
      simp only [hm₀i, hm₀j, ↓reduceIte, sub_zero]
      exact bernsteinScaledGap_neg hn ε ρ ρAnchor ρLevel ρFloor m₀
  linarith

/-- For every $n \ge 1$ and arbitrary unconstrained parameters, `reparamDecCoeff` satisfies all
sufficient conditions (`IsDecreasingConvexCoeff`) for boundedness in $(0, 1)$, monotone decrease,
and convexity. -/
theorem isDecreasingConvexCoeff_reparamDecCoeff {n : ℕ} (hn : 1 ≤ n) (ε : ℝ)
    (ρ : Fin (n - 1) → ℝ) (ρAnchor ρLevel ρFloor : ℝ) :
    IsDecreasingConvexCoeff (reparamDecCoeff n ε ρ ρAnchor ρLevel ρFloor) := by
  set c := reparamDecCoeff n ε ρ ρAnchor ρLevel ρFloor
  have hanti : Antitone c := (strictAnti_reparamDecCoeff hn ε ρ ρAnchor ρLevel ρFloor).antitone
  refine ⟨fun k ↦ ⟨?_, ?_⟩, hanti, fun k ↦ ?_⟩
  · have hlast : c (Fin.last n) ≤ c k := hanti (Fin.le_last k)
    have hfl : c (Fin.last n) = bernsteinFloor ρLevel ρFloor :=
      reparamDecCoeff_last hn ε ρ ρAnchor ρLevel ρFloor
    linarith [bernsteinFloor_pos ρLevel ρFloor]
  · have hzero : c k ≤ c 0 := hanti (Fin.zero_le k)
    have hlv : c 0 = bernsteinLevel ρLevel :=
      reparamDecCoeff_zero n ε ρ ρAnchor ρLevel ρFloor
    linarith [bernsteinLevel_lt_one ρLevel]
  · let k0 : Fin n := ⟨k.1, by omega⟩
    let k1 : Fin n := ⟨k.1 + 1, by omega⟩
    have h01 : (⟨k.1 + 1, by omega⟩ : Fin (n + 1)) = k0.succ := rfl
    have h00 : (⟨k.1, by omega⟩ : Fin (n + 1)) = k0.castSucc := rfl
    have h12 : (⟨k.1 + 2, by omega⟩ : Fin (n + 1)) = k1.succ := rfl
    have h11 : (⟨k.1 + 1, by omega⟩ : Fin (n + 1)) = k1.castSucc := rfl
    have hs0 : c ⟨k.1 + 1, by omega⟩ =
        c ⟨k.1, by omega⟩ + bernsteinScaledGap n ε ρ ρAnchor ρLevel ρFloor k0 := by
      rw [h01, h00]
      exact reparamDecCoeff_succ n ε ρ ρAnchor ρLevel ρFloor k0
    have hs1 : c ⟨k.1 + 2, by omega⟩ =
        c ⟨k.1 + 1, by omega⟩ + bernsteinScaledGap n ε ρ ρAnchor ρLevel ρFloor k1 := by
      rw [h12, h11]
      exact reparamDecCoeff_succ n ε ρ ρAnchor ρLevel ρFloor k1
    have hdiff2 : c ⟨k.1 + 2, by omega⟩ - 2 * c ⟨k.1 + 1, by omega⟩ + c ⟨k.1, by omega⟩ =
        bernsteinScaledGap n ε ρ ρAnchor ρLevel ρFloor k1 -
          bernsteinScaledGap n ε ρ ρAnchor ρLevel ρFloor k0 := by
      linarith
    rw [hdiff2, bernsteinScaledGap_def, bernsteinScaledGap_def, ← sub_mul]
    have hgap : bernsteinDecGap n ε ρ ρAnchor k1 - bernsteinDecGap n ε ρ ρAnchor k0 =
        bernsteinIncrement ε (ρ k) := by
      have hstep := bernsteinDecGap_step n ε ρ ρAnchor k
      dsimp [k0, k1]
      linarith
    rw [hgap]
    have hd : 0 < bernsteinLevel ρLevel - bernsteinFloor ρLevel ρFloor :=
      sub_pos.mpr (bernsteinFloor_lt_bernsteinLevel ρLevel ρFloor)
    have hS : 0 < bernsteinGapSum n ε ρ ρAnchor := bernsteinGapSum_pos hn ε ρ ρAnchor
    exact mul_nonneg (bernsteinIncrement_nonneg ε (ρ k)) (div_pos hd hS).le

/-- Index-reversed Bernstein coefficient sequence $c_k^{\uparrow} = c_{n - k}$ for deeper MC-KAN
layers. -/
def reverseCoeff {n : ℕ} (c : Fin (n + 1) → ℝ) (k : Fin (n + 1)) : ℝ :=
  c k.rev

/-- Unapplied definition of `reverseCoeff`. -/
theorem reverseCoeff_def {n : ℕ} (c : Fin (n + 1) → ℝ) :
    reverseCoeff c = fun k ↦ c k.rev := by rfl

/-- Pointwise evaluation of `reverseCoeff`. -/
@[simp, grind =]
theorem reverseCoeff_apply {n : ℕ} (c : Fin (n + 1) → ℝ) (k : Fin (n + 1)) :
    reverseCoeff c k = c k.rev := by rfl

/-- Reversing a decreasing convex Bernstein coefficient sequence yields an increasing convex
Bernstein coefficient sequence. -/
theorem isIncreasingConvexCoeff_reverseCoeff {n : ℕ} {c : Fin (n + 1) → ℝ}
    (hc : IsDecreasingConvexCoeff c) :
    IsIncreasingConvexCoeff (reverseCoeff c) := by
  refine ⟨fun k ↦ hc.1 k.rev, fun i j hij ↦ hc.2.1 (Fin.rev_le_rev.mpr hij), fun k ↦ ?_⟩
  let j : Fin (n - 1) := ⟨n - 2 - k.1, by omega⟩
  have hr2 : (⟨k.1 + 2, by omega⟩ : Fin (n + 1)).rev = ⟨j.1, by omega⟩ := by
    ext; simp [Fin.val_rev, j]; omega
  have hr1 : (⟨k.1 + 1, by omega⟩ : Fin (n + 1)).rev = ⟨j.1 + 1, by omega⟩ := by
    ext; simp [Fin.val_rev, j]; omega
  have hr0 : (⟨k.1, by omega⟩ : Fin (n + 1)).rev = ⟨j.1 + 2, by omega⟩ := by
    ext; simp [Fin.val_rev, j]; omega
  simp only [reverseCoeff_apply, hr2, hr1, hr0]
  linarith [hc.2.2 j]

/-- Reparameterized increasing convex Bernstein coefficient sequence
$c^{\uparrow} = \mathrm{reverseCoeff}(c)$ for MC-KAN layers $l \ge 2$. -/
noncomputable def reparamIncCoeff (n : ℕ) (ε : ℝ) (ρ : Fin (n - 1) → ℝ)
    (ρAnchor ρLevel ρFloor : ℝ) : Fin (n + 1) → ℝ :=
  reverseCoeff (reparamDecCoeff n ε ρ ρAnchor ρLevel ρFloor)

/-- Unapplied definition of `reparamIncCoeff`. -/
theorem reparamIncCoeff_def (n : ℕ) (ε : ℝ) (ρ : Fin (n - 1) → ℝ)
    (ρAnchor ρLevel ρFloor : ℝ) :
    reparamIncCoeff n ε ρ ρAnchor ρLevel ρFloor =
      reverseCoeff (reparamDecCoeff n ε ρ ρAnchor ρLevel ρFloor) := by rfl

/-- Pointwise evaluation of `reparamIncCoeff`. -/
@[simp, grind =]
theorem reparamIncCoeff_apply (n : ℕ) (ε : ℝ) (ρ : Fin (n - 1) → ℝ)
    (ρAnchor ρLevel ρFloor : ℝ) (k : Fin (n + 1)) :
    reparamIncCoeff n ε ρ ρAnchor ρLevel ρFloor k =
      reparamDecCoeff n ε ρ ρAnchor ρLevel ρFloor k.rev := by rfl

/-- Strict increase $c_0^{\uparrow} < c_1^{\uparrow} < \dots < c_n^{\uparrow}$ of
`reparamIncCoeff` for $n \ge 1$. -/
theorem strictMono_reparamIncCoeff {n : ℕ} (hn : 1 ≤ n) (ε : ℝ) (ρ : Fin (n - 1) → ℝ)
    (ρAnchor ρLevel ρFloor : ℝ) :
    StrictMono (reparamIncCoeff n ε ρ ρAnchor ρLevel ρFloor) :=
  fun _ _ hij ↦
    strictAnti_reparamDecCoeff hn ε ρ ρAnchor ρLevel ρFloor (Fin.rev_lt_rev.mpr hij)

/-- For every $n \ge 1$ and arbitrary unconstrained parameters, `reparamIncCoeff` satisfies all
sufficient conditions (`IsIncreasingConvexCoeff`) for boundedness in $(0, 1)$, monotone increase,
and convexity. -/
theorem isIncreasingConvexCoeff_reparamIncCoeff {n : ℕ} (hn : 1 ≤ n) (ε : ℝ)
    (ρ : Fin (n - 1) → ℝ) (ρAnchor ρLevel ρFloor : ℝ) :
    IsIncreasingConvexCoeff (reparamIncCoeff n ε ρ ρAnchor ρLevel ρFloor) :=
  isIncreasingConvexCoeff_reverseCoeff
    (isDecreasingConvexCoeff_reparamDecCoeff hn ε ρ ρAnchor ρLevel ρFloor)

/-- Sigmoid reparameterization $\alpha_i = \sigma(\tilde{\alpha}_i)$ maps every unconstrained
parameter $\tilde{\alpha}_i \in \mathbb{R}$ into $(0, 1)$. -/
theorem sigmoid_mem_Ioo (αTilde : ℝ) : Real.sigmoid αTilde ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨Real.sigmoid_pos αTilde, Real.sigmoid_lt_one αTilde⟩

/-- Sigmoid reparameterization $\alpha_i = \sigma(\tilde{\alpha}_i)$ lies in the valid power
normalization exponent interval $(0, 1]$. -/
theorem sigmoid_mem_Ioc (αTilde : ℝ) : Real.sigmoid αTilde ∈ Set.Ioc (0 : ℝ) 1 :=
  ⟨Real.sigmoid_pos αTilde, (Real.sigmoid_lt_one αTilde).le⟩

end Papers.arxiv_2607_11110

end
