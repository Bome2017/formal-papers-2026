module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ushangi Goginava, "Cesaro Means along
   Polynomial Subsequences of Fourier Partial Sums at Lebesgue Points", arXiv:2608.14008v1,
   https://arxiv.org/abs/2608.14008v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Papers.arxiv_2608_14008.CesaroKernel

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Papers.arxiv_2608_14008.WeylEstimate

/-!
# Cesàro-Weighted Polynomial Exponential Sums and Kernel Majorant

This module formalizes the Cesàro-weighted polynomial exponential-sum estimate, the subsequential
Cesàro kernel bound along eventually polynomial sequences, the explicit radial majorant $M_N(t)$,
and the verification of all nonnegativity, monotonicity, local absolute continuity, pointwise
domination, and uniform integral boundedness properties on $(0, 1]$ under standard Lean axioms:

1. Partial reflected Weyl bounds for $\sum_{j=0}^M e^{i P(N - j) t}$ obtained by applying the
   uniform polynomial Weyl estimate to $Q(u) = t P(N - u)$ of degree $r \ge 2$ and leading
   coefficient $(-1)^r c_r t$.
2. Summation by parts against generalized Cesàro weights $A_j^{\alpha - 1}$ ($0 < \alpha \le 1$),
   fractional power-sum bounds $\sum_{M=0}^{N-2} (M + 1)^{\gamma - 2} \lesssim_\gamma N^{\gamma-1}$
   for $\gamma > 1$, and the normalized $(C, \alpha)$ polynomial exponential-sum bound.
3. Initial finite-prefix discrepancy bounds when $a_k = P(k)$ eventually, trigonometric imaginary
   part representation of $H_{N,\alpha}(t)$, and the pointwise bound on $|K_{N,\alpha}(t)|$ for
   $0 < t \le 1$.
4. The explicit majorant
   $$M_N(t) = C \bigl(t^{\theta - 1} + N^{-\theta} t^{-1} + N^{-r\theta} t^{-\theta - 1}\bigr)$$
   and verification that $M_N$ is nonnegative, antitone on $(0, 1]$, absolutely continuous on every
   compact subinterval $[u, v] \subset (0, 1]$, dominates $|K_{N,\alpha}(t)|$ on $[a_N^{-1}, 1]$,
   and has uniformly bounded boundary-plus-integral functional
   $a_N^{-1} M_N(a_N^{-1}) + \int_{a_N^{-1}}^1 M_N(t)\,dt$ over $N \ge 1$.

## Main declarations

* `Papers.«arxiv-2608.14008».exists_cesaro_polynomial_exp_sum_bound`: normalized $(C, \alpha)$
  exponential-sum estimate for real polynomials of degree $r \ge 2$.
* `Papers.«arxiv-2608.14008».exists_cesaroSubseqKernel_bound`: pointwise bound on
  $|K_{N,\alpha}(t)|$ over $0 < t \le 1$ along sequences eventually equal to $P(k)$.
* `Papers.«arxiv-2608.14008».polyCesaroMajorant`,
  `Papers.«arxiv-2608.14008».polyCesaroMajorant_def`,
  `Papers.«arxiv-2608.14008».polyCesaroMajorant_apply`: explicit majorant $M_N(t)$ and its
  evaluation API.
* `Papers.«arxiv-2608.14008».exists_polyCesaroMajorant_package`: full package verifying
  nonnegativity, antitonicity, interval absolute continuity, kernel domination, and uniform
  boundedness of $a_N^{-1} M_N(a_N^{-1}) + \int_{a_N^{-1}}^1 M_N(t)\,dt$ for $N \ge 1$.
* `Papers.«arxiv-2608.14008».exists_monomial_polyCesaroMajorant_package`: concrete instantiation
  for monomial subsequences $a_k = k^r$ ($r \ge 2$).

## Source correspondence

* Section 2 (Proof of Theorem 1, lines 364–505 of `Cesaro_polynomial_subsequences.tex`):
  `\label{theta-choice}`, `\label{partial-weyl}`, and `\label{weighted-power-sum}` leading to
  `\label{cesest}` (`exists_cesaro_polynomial_exp_sum_bound`); initial prefix discrepancy and
  `\label{kernel-bound}` (`exists_cesaroSubseqKernel_bound`); `\label{majorant}`
  (`polyCesaroMajorant`) and verification of the majorant hypotheses on $(0, 1]$
  (`exists_polyCesaroMajorant_package`).
-/

public section

noncomputable section

open Filter MeasureTheory Set Polynomial
open scoped Finset Topology

namespace Papers.arxiv_2608_14008

/-! ### 1. Reflected-Shifted Polynomials and Partial Weyl Sums -/

private lemma scaled_comp_sub_degree_and_lead (P : Polynomial ℝ) (a : ℝ) {t : ℝ} (ht : t ≠ 0) :
    (Polynomial.C t * P.comp (Polynomial.C a - Polynomial.X)).natDegree = P.natDegree ∧
      (Polynomial.C t * P.comp (Polynomial.C a - Polynomial.X)).leadingCoeff =
        ((-1 : ℝ) ^ P.natDegree * P.leadingCoeff) * t := by
  let R : Polynomial ℝ := Polynomial.C a - Polynomial.X
  have hR_eq : R = -(Polynomial.X - Polynomial.C a) := (neg_sub _ _).symm
  have hR_deg : R.natDegree = 1 := by
    rw [hR_eq, Polynomial.natDegree_neg, Polynomial.natDegree_X_sub_C]
  have hR_lead : R.leadingCoeff = -1 := by
    rw [hR_eq, Polynomial.leadingCoeff_neg, Polynomial.leadingCoeff_X_sub_C]
  have hcomp_deg : (P.comp R).natDegree = P.natDegree := by
    rw [Polynomial.natDegree_comp, hR_deg, mul_one]
  have hcomp_lead : (P.comp R).leadingCoeff = (-1 : ℝ) ^ P.natDegree * P.leadingCoeff := by
    rw [Polynomial.leadingCoeff_comp (by omega), hR_lead, mul_comm]
  exact ⟨by rw [Polynomial.natDegree_C_mul ht, hcomp_deg],
    by rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hcomp_lead, mul_comm]⟩

private lemma partial_reflected_weyl_bound {P : Polynomial ℝ} (hP_deg : 2 ≤ P.natDegree)
    (hP_lead : P.leadingCoeff ≠ 0) :
    ∃ η₀ > (0 : ℝ), ∀ {θ : ℝ}, 0 < θ → θ < η₀ →
      ∃ C_W > (0 : ℝ), ∀ (N M : ℕ) {t : ℝ}, 0 < t → t ≤ 1 →
        ‖∑ j ∈ Finset.range (M + 1),
            Complex.exp (Complex.I * ((P.eval ((N : ℝ) - (j : ℝ)) * t : ℝ) : ℂ))‖ ≤
          C_W * (((M : ℝ) + 1) * t ^ θ + ((M : ℝ) + 1) ^ (1 - θ) +
            t ^ (-θ) * ((M : ℝ) + 1) ^ (1 - (P.natDegree : ℝ) * θ)) := by
  obtain ⟨η₀, hη₀_pos, hWeyl⟩ := exists_polynomial_weyl_estimate hP_deg
  refine ⟨η₀, hη₀_pos, fun {θ} hθ_pos hθ_lt ↦ ?_⟩
  have hc_ne : (-1 : ℝ) ^ P.natDegree * P.leadingCoeff ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) hP_lead
  obtain ⟨C_W, hCW_pos, hCW⟩ := hWeyl hc_ne hθ_pos hθ_lt
  refine ⟨C_W, hCW_pos, fun N M {t} ht0 ht1 ↦ ?_⟩
  let Q : Polynomial ℝ := Polynomial.C t * P.comp (Polynomial.C (N : ℝ) - Polynomial.X)
  obtain ⟨hQ_deg, hQ_lead⟩ := scaled_comp_sub_degree_and_lead P (N : ℝ) ht0.ne'
  have hbound := hCW ht0 ht1 Q hQ_deg hQ_lead (by omega : 1 ≤ M + 1)
  have hsum_eq : ∑ j ∈ Finset.range (M + 1),
      Complex.exp (Complex.I * ((P.eval ((N : ℝ) - (j : ℝ)) * t : ℝ) : ℂ)) =
      ∑ j ∈ Finset.range (M + 1), Complex.exp (Complex.I * ((Q.eval (j : ℝ) : ℝ) : ℂ)) :=
    Finset.sum_congr rfl fun j _ ↦ by
      dsimp only [Q]
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_sub,
        Polynomial.eval_C, Polynomial.eval_X, mul_comm t]
  rw [hsum_eq]
  simpa only [Nat.cast_add, Nat.cast_one] using hbound

/-! ### 2. Abel Summation, Weighted Power Sums, and Cesàro Exponential Estimate -/

private lemma sum_Icc_sub_reindex {β : Type*} [AddCommMonoid β] (g : ℕ → ℕ → β) (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, g (N - k) k = ∑ j ∈ Finset.range N, g j (N - j) := by
  refine Finset.sum_nbij (fun k ↦ N - k) ?_ ?_ ?_ ?_
  · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
  · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_coe, Finset.mem_Icc] at hk₁ hk₂
    dsimp only at heq; omega
  · intro j hj; rw [Finset.mem_coe, Finset.mem_range] at hj
    exact ⟨N - j, Finset.mem_coe.mpr (Finset.mem_Icc.mpr (by omega)), by dsimp only; omega⟩
  · intro k hk; rw [Finset.mem_Icc] at hk; rw [show N - (N - k) = k by omega]

private lemma sum_range_smul_by_parts (w : ℕ → ℝ) (z : ℕ → ℂ) (K : ℕ) :
    ∑ j ∈ Finset.range (K + 1), w j • z j =
      (∑ M ∈ Finset.range K, (w M - w (M + 1)) • ∑ j ∈ Finset.range (M + 1), z j) +
        w K • ∑ j ∈ Finset.range (K + 1), z j := by
  induction K with
  | zero => simp
  | succ m ih =>
    let S : ℕ → ℂ := fun M ↦ ∑ j ∈ Finset.range (M + 1), z j
    change ∑ j ∈ Finset.range (m + 2), w j • z j =
      (∑ M ∈ Finset.range (m + 1), (w M - w (M + 1)) • S M) + w (m + 1) • S (m + 1)
    have hS_succ : S (m + 1) = S m + z (m + 1) := Finset.sum_range_succ z (m + 1)
    rw [Finset.sum_range_succ (fun j ↦ w j • z j) (m + 1), ih,
      Finset.sum_range_succ (fun M ↦ (w M - w (M + 1)) • S M) m]
    change (∑ M ∈ Finset.range m, (w M - w (M + 1)) • S M) + w m • S m + w (m + 1) • z (m + 1) =
      ((∑ M ∈ Finset.range m, (w M - w (M + 1)) • S M) + (w m - w (m + 1)) • S m) +
        w (m + 1) • S (m + 1)
    rw [hS_succ, sub_smul, smul_add]; abel

private lemma sum_range_rpow_sub_two_le {γ : ℝ} (hγ : 1 < γ) {N : ℕ} (hN : 1 ≤ N) :
    ∑ M ∈ Finset.range (N - 1), ((M : ℝ) + 1) ^ (γ - 2) ≤
      max 1 (γ - 1)⁻¹ * (N : ℝ) ^ (γ - 1) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rcases le_or_gt 2 γ with hγ2 | hγ2
  · have hterm : ∀ M ∈ Finset.range (N - 1), ((M : ℝ) + 1) ^ (γ - 2) ≤ (N : ℝ) ^ (γ - 2) :=
      fun M hM ↦ Real.rpow_le_rpow (by positivity)
        (by exact_mod_cast (by have := Finset.mem_range.mp hM; omega : M + 1 ≤ N)) (by linarith)
    calc
      ∑ M ∈ Finset.range (N - 1), ((M : ℝ) + 1) ^ (γ - 2)
          ≤ ((N - 1 : ℕ) : ℝ) * (N : ℝ) ^ (γ - 2) :=
            (Finset.sum_le_sum hterm).trans_eq
              (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
      _ ≤ (N : ℝ) * (N : ℝ) ^ (γ - 2) := mul_le_mul_of_nonneg_right
          (by exact_mod_cast Nat.sub_le N 1) (Real.rpow_nonneg hN_pos.le _)
      _ = 1 * (N : ℝ) ^ (γ - 1) := by
          rw [one_mul, show (N : ℝ) * (N : ℝ) ^ (γ - 2) =
            (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (γ - 2) by rw [Real.rpow_one],
            ← Real.rpow_add hN_pos, show 1 + (γ - 2) = γ - 1 by ring]
      _ ≤ max 1 (γ - 1)⁻¹ * (N : ℝ) ^ (γ - 1) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hN_pos.le _)
  · have hγ1_pos : 0 < γ - 1 := by linarith
    have hstep : ∀ M : ℕ, ((M : ℝ) + 1) ^ (γ - 2) ≤
        (γ - 1)⁻¹ * ((((M + 1 : ℕ) : ℝ) ^ (γ - 1)) - (M : ℝ) ^ (γ - 1)) := by
      intro M
      cases M with
      | zero =>
        simp only [Nat.cast_zero, zero_add, Nat.cast_one, Real.one_rpow,
          Real.zero_rpow hγ1_pos.ne', sub_zero, mul_one]
        exact (one_le_inv₀ hγ1_pos).mpr (by linarith)
      | succ m =>
        let a : ℝ := ((m + 1 : ℕ) : ℝ)
        let b : ℝ := ((m + 2 : ℕ) : ℝ)
        have ha_pos : 0 < a := by dsimp [a]; positivity
        have hab : a < b := by dsimp [a, b]; exact_mod_cast Nat.lt_succ_self (m + 1)
        have hcd : ContinuousOn (fun x : ℝ ↦ x ^ (γ - 1)) (Set.Icc a b) := fun x hx ↦
          (Real.continuousAt_rpow_const x (γ - 1)
            (Or.inl (lt_of_lt_of_le ha_pos hx.1).ne')).continuousWithinAt
        have hd : ∀ x ∈ Set.Ioo a b,
            HasDerivAt (fun t : ℝ ↦ t ^ (γ - 1)) ((γ - 1) * x ^ (γ - 2)) x := fun x hx ↦ by
          simpa [show γ - 1 - 1 = γ - 2 by ring] using
            Real.hasDerivAt_rpow_const (p := γ - 1) (Or.inl (lt_trans ha_pos hx.1).ne')
        obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (γ - 1))
          (fun x ↦ (γ - 1) * x ^ (γ - 2)) hab hcd hd
        rw [show b - a = 1 by dsimp [a, b]; push_cast; ring, div_one] at hslope
        have hξ_pos : 0 < ξ := lt_trans ha_pos hξ.1
        rw [show ((m + 1 : ℕ) : ℝ) + 1 = b by dsimp [b]; push_cast; ring]
        calc
          b ^ (γ - 2) ≤ ξ ^ (γ - 2) := Real.rpow_le_rpow_of_nonpos hξ_pos hξ.2.le (by linarith)
          _ = (γ - 1)⁻¹ * (b ^ (γ - 1) - a ^ (γ - 1)) := by
            rw [← hslope]; field_simp [hγ1_pos.ne']
    calc
      ∑ M ∈ Finset.range (N - 1), ((M : ℝ) + 1) ^ (γ - 2)
          ≤ ∑ M ∈ Finset.range (N - 1),
              (γ - 1)⁻¹ * ((((M + 1 : ℕ) : ℝ) ^ (γ - 1)) - (M : ℝ) ^ (γ - 1)) :=
            Finset.sum_le_sum fun M _ ↦ hstep M
      _ = (γ - 1)⁻¹ * ((N - 1 : ℕ) : ℝ) ^ (γ - 1) := by
            rw [← Finset.mul_sum, Finset.sum_range_sub (fun M : ℕ ↦ (M : ℝ) ^ (γ - 1)) (N - 1),
              Nat.cast_zero, Real.zero_rpow hγ1_pos.ne', sub_zero]
      _ ≤ (γ - 1)⁻¹ * (N : ℝ) ^ (γ - 1) := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le N 1) hγ1_pos.le)
            (inv_nonneg.mpr hγ1_pos.le)
      _ ≤ max 1 (γ - 1)⁻¹ * (N : ℝ) ^ (γ - 1) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hN_pos.le _)

private lemma cesaro_weighted_rpow_sum_le {α β : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1)
    (hαβ : 1 < α + β) :
    ∃ C_β > (0 : ℝ), ∀ {N : ℕ}, 1 ≤ N →
      (∑ M ∈ Finset.range (N - 1),
          (cesaroNum (α - 1) M - cesaroNum (α - 1) (M + 1)) * ((M : ℝ) + 1) ^ β) +
        cesaroNum (α - 1) (N - 1) * (N : ℝ) ^ β ≤
          C_β * (N : ℝ) ^ (α + β - 1) := by
  obtain ⟨_, _, c₂, hc₂_pos, hb⟩ := exists_pos_cesaroNum_bounds (β := α - 1) (by linarith)
  let C_β : ℝ := (1 - α) * c₂ * max 1 (α + β - 1)⁻¹ + c₂
  have hCβ_pos : 0 < C_β := by
    have h1 := mul_nonneg (mul_nonneg (by linarith : 0 ≤ 1 - α) hc₂_pos.le)
      (by positivity : 0 ≤ max 1 (α + β - 1)⁻¹)
    dsimp [C_β]; linarith
  refine ⟨C_β, hCβ_pos, fun {N} hN ↦ ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hterm : ∀ M ∈ Finset.range (N - 1),
      (cesaroNum (α - 1) M - cesaroNum (α - 1) (M + 1)) * ((M : ℝ) + 1) ^ β ≤
        (1 - α) * c₂ * ((M : ℝ) + 1) ^ (α + β - 2) := fun M _ ↦ by
    have hM1_pos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
    rw [cesaroNum_sub_one_sub_succ α M]
    calc
      (1 - α) / ((M : ℝ) + 1) * cesaroNum (α - 1) M * ((M : ℝ) + 1) ^ β
          ≤ (1 - α) * c₂ *
              (((M : ℝ) + 1)⁻¹ * ((M : ℝ) + 1) ^ (α - 1) * ((M : ℝ) + 1) ^ β) :=
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hb M).2 (div_nonneg (by linarith) hM1_pos.le))
              (Real.rpow_nonneg hM1_pos.le β)).trans_eq (by ring)
      _ = (1 - α) * c₂ * ((M : ℝ) + 1) ^ (α + β - 2) := by
            rw [← Real.rpow_neg_one ((M : ℝ) + 1), ← Real.rpow_add hM1_pos,
              ← Real.rpow_add hM1_pos, show -1 + (α - 1) + β = α + β - 2 by ring]
  have hsum_le : ∑ M ∈ Finset.range (N - 1),
      (cesaroNum (α - 1) M - cesaroNum (α - 1) (M + 1)) * ((M : ℝ) + 1) ^ β ≤
      (1 - α) * c₂ * max 1 (α + β - 1)⁻¹ * (N : ℝ) ^ (α + β - 1) := by
    calc
      _ ≤ (1 - α) * c₂ * ∑ M ∈ Finset.range (N - 1), ((M : ℝ) + 1) ^ (α + β - 2) :=
          (Finset.sum_le_sum hterm).trans_eq (Finset.mul_sum _ _ _).symm
      _ ≤ (1 - α) * c₂ * max 1 (α + β - 1)⁻¹ * (N : ℝ) ^ (α + β - 1) :=
          (mul_le_mul_of_nonneg_left (sum_range_rpow_sub_two_le hαβ hN)
            (mul_nonneg (by linarith) hc₂_pos.le)).trans_eq (by ring)
  have hNm1 : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
    rw [Nat.cast_sub hN, Nat.cast_one, sub_add_cancel]
  have hbdry : cesaroNum (α - 1) (N - 1) * (N : ℝ) ^ β ≤ c₂ * (N : ℝ) ^ (α + β - 1) :=
    (mul_le_mul_of_nonneg_right (hb (N - 1)).2 (Real.rpow_nonneg hN_pos.le β)).trans_eq
      (by rw [hNm1, mul_assoc, ← Real.rpow_add hN_pos, show α - 1 + β = α + β - 1 by ring])
  exact (add_le_add hsum_le hbdry).trans_eq (by dsimp [C_β]; ring)

/-- **Cesàro-weighted polynomial exponential-sum estimate**: for $0 < \alpha \le 1$ and every real
polynomial $P$ of degree $r \ge 2$ with nonzero leading coefficient, there exist
$0 < \theta < \alpha / r$ and $C > 0$ such that for all $N \ge 1$ and $0 < t \le 1$,
$$\left\|\frac{1}{A_{N-1}^\alpha} \sum_{k=1}^N A_{N-k}^{\alpha-1} e^{i P(k) t}\right\|
\le C \bigl(t^\theta + N^{-\theta} + N^{-r\theta} t^{-\theta}\bigr).$$ -/
theorem exists_cesaro_polynomial_exp_sum_bound {α : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1)
    {P : Polynomial ℝ} (hP_deg : 2 ≤ P.natDegree) (hP_lead : P.leadingCoeff ≠ 0) :
    ∃ θ > (0 : ℝ), θ < α / (P.natDegree : ℝ) ∧
      ∃ C > (0 : ℝ), ∀ {N : ℕ}, 1 ≤ N → ∀ {t : ℝ}, 0 < t → t ≤ 1 →
        ‖(cesaroNum α (N - 1))⁻¹ •
            ∑ k ∈ Finset.Icc 1 N,
              cesaroNum (α - 1) (N - k) •
                Complex.exp (Complex.I * ((P.eval (k : ℝ) * t : ℝ) : ℂ))‖ ≤
          C * (t ^ θ + (N : ℝ) ^ (-θ) +
            (N : ℝ) ^ (-(P.natDegree : ℝ) * θ) * t ^ (-θ)) := by
  let r : ℕ := P.natDegree
  have hr_ge2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hP_deg
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  obtain ⟨η₀, hη₀_pos, hPartWeyl⟩ := partial_reflected_weyl_bound hP_deg hP_lead
  let θ : ℝ := min η₀ (α / (r : ℝ)) / 2
  have hmin_pos : 0 < min η₀ (α / (r : ℝ)) := lt_min hη₀_pos (div_pos hα_pos hr_pos)
  have hθ_pos : 0 < θ := half_pos hmin_pos
  have hθ_lt_η₀ : θ < η₀ := (half_lt_self hmin_pos).trans_le (min_le_left _ _)
  have hθ_lt_αr : θ < α / (r : ℝ) := (half_lt_self hmin_pos).trans_le (min_le_right _ _)
  have hrθ_lt_α : (r : ℝ) * θ < α :=
    (mul_lt_mul_of_pos_left hθ_lt_αr hr_pos).trans_eq (mul_div_cancel₀ α hr_pos.ne')
  have hθ_lt_α : θ < α := by nlinarith
  obtain ⟨C_W, hCW_pos, hCW⟩ := hPartWeyl hθ_pos hθ_lt_η₀
  obtain ⟨C₁, hC₁_pos, hW₁⟩ := cesaro_weighted_rpow_sum_le (β := 1) hα_pos hα_le (by linarith)
  obtain ⟨C₂, _, hW₂⟩ := cesaro_weighted_rpow_sum_le (β := 1 - θ) hα_pos hα_le (by linarith)
  obtain ⟨C₃, _, hW₃⟩ :=
    cesaro_weighted_rpow_sum_le (β := 1 - (r : ℝ) * θ) hα_pos hα_le (by linarith)
  obtain ⟨c₁, hc₁_pos, _, _, hb_α⟩ := exists_pos_cesaroNum_bounds (β := α) (by linarith)
  let C_max : ℝ := max C₁ (max C₂ C₃)
  let C : ℝ := c₁⁻¹ * (C_W * C_max)
  have hC_pos : 0 < C := mul_pos (inv_pos.mpr hc₁_pos)
    (mul_pos hCW_pos (lt_of_lt_of_le hC₁_pos (le_max_left _ _)))
  refine ⟨θ, hθ_pos, hθ_lt_αr, C, hC_pos, fun {N} hN {t} ht0 ht1 ↦ ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let z : ℕ → ℂ := fun j ↦
    Complex.exp (Complex.I * ((P.eval ((N : ℝ) - (j : ℝ)) * t : ℝ) : ℂ))
  have hreindex : ∑ k ∈ Finset.Icc 1 N,
      cesaroNum (α - 1) (N - k) •
        Complex.exp (Complex.I * ((P.eval (k : ℝ) * t : ℝ) : ℂ)) =
      ∑ j ∈ Finset.range N, cesaroNum (α - 1) j • z j := by
    rw [sum_Icc_sub_reindex (fun j k ↦ cesaroNum (α - 1) j •
      Complex.exp (Complex.I * ((P.eval (k : ℝ) * t : ℝ) : ℂ))) N]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    dsimp only [z]
    rw [Nat.cast_sub (Nat.le_of_lt (Finset.mem_range.mp hj))]
  have hN_eq : N - 1 + 1 = N := Nat.sub_add_cancel hN
  have hNm1_cast : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast hN_eq
  let dw : ℕ → ℝ := fun M ↦ cesaroNum (α - 1) M - cesaroNum (α - 1) (M + 1)
  have habs_diff : ∀ M : ℕ, 0 ≤ dw M := fun M ↦
    sub_nonneg.mpr (cesaroNum_sub_one_antitone hα_pos hα_le (Nat.le_succ M))
  have hces_nn : 0 ≤ cesaroNum (α - 1) (N - 1) := cesaroNum_nonneg (by linarith) (N - 1)
  let B : ℕ → ℝ := fun M ↦ ((M : ℝ) + 1) * t ^ θ + ((M : ℝ) + 1) ^ (1 - θ) +
    t ^ (-θ) * ((M : ℝ) + 1) ^ (1 - (P.natDegree : ℝ) * θ)
  have habel_norm : ‖∑ j ∈ Finset.range N, cesaroNum (α - 1) j • z j‖ ≤
      C_W * ((∑ M ∈ Finset.range (N - 1), dw M * B M) + cesaroNum (α - 1) (N - 1) * B (N - 1)) := by
    conv_lhs => rw [← hN_eq]
    rw [sum_range_smul_by_parts (cesaroNum (α - 1)) z (N - 1)]
    refine ((norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) le_rfl)).trans ?_
    calc
      _ ≤ (∑ M ∈ Finset.range (N - 1), dw M * (C_W * B M)) +
            cesaroNum (α - 1) (N - 1) * (C_W * B (N - 1)) := by
          refine add_le_add (Finset.sum_le_sum fun M _ ↦ ?_) ?_
          · rw [norm_smul, Real.norm_of_nonneg (habs_diff M)]
            exact mul_le_mul_of_nonneg_left (hCW N M ht0 ht1) (habs_diff M)
          · rw [norm_smul, Real.norm_of_nonneg hces_nn]
            exact mul_le_mul_of_nonneg_left (hCW N (N - 1) ht0 ht1) hces_nn
      _ = _ := by
          conv_rhs => rw [mul_add, Finset.mul_sum]
          exact congrArg₂ _ (Finset.sum_congr rfl fun _ _ ↦ by ring) (by ring)
  have hB_split : (∑ M ∈ Finset.range (N - 1), dw M * B M) +
      cesaroNum (α - 1) (N - 1) * B (N - 1) ≤
      C_max * ((N : ℝ) ^ α * t ^ θ + (N : ℝ) ^ (α - θ) +
        (N : ℝ) ^ (α - (r : ℝ) * θ) * t ^ (-θ)) := by
    have h1 := hW₁ hN; rw [Real.rpow_one, show α + 1 - 1 = α by ring] at h1
    have h1' : (∑ M ∈ Finset.range (N - 1), dw M * ((M : ℝ) + 1)) +
        cesaroNum (α - 1) (N - 1) * (N : ℝ) ≤ C_max * (N : ℝ) ^ α :=
      ((add_le_add (Finset.sum_le_sum fun M _ ↦ by rw [Real.rpow_one]) le_rfl).trans h1).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hN_pos.le α))
    have h2 := hW₂ hN; rw [show α + (1 - θ) - 1 = α - θ by ring] at h2
    have h2' := h2.trans (mul_le_mul_of_nonneg_right
      ((le_max_left C₂ C₃).trans (le_max_right C₁ (max C₂ C₃))) (Real.rpow_nonneg hN_pos.le _))
    have h3 := hW₃ hN; rw [show α + (1 - (r : ℝ) * θ) - 1 = α - (r : ℝ) * θ by ring] at h3
    have h3' := h3.trans (mul_le_mul_of_nonneg_right
      ((le_max_right C₂ C₃).trans (le_max_right C₁ (max C₂ C₃))) (Real.rpow_nonneg hN_pos.le _))
    have hexpand : (∑ M ∈ Finset.range (N - 1), dw M * B M) +
        cesaroNum (α - 1) (N - 1) * B (N - 1) =
        ((∑ M ∈ Finset.range (N - 1), dw M * ((M : ℝ) + 1)) +
          cesaroNum (α - 1) (N - 1) * (N : ℝ)) * t ^ θ +
        ((∑ M ∈ Finset.range (N - 1), dw M * ((M : ℝ) + 1) ^ (1 - θ)) +
          cesaroNum (α - 1) (N - 1) * (N : ℝ) ^ (1 - θ)) +
        ((∑ M ∈ Finset.range (N - 1), dw M * ((M : ℝ) + 1) ^ (1 - (r : ℝ) * θ)) +
          cesaroNum (α - 1) (N - 1) * (N : ℝ) ^ (1 - (r : ℝ) * θ)) * t ^ (-θ) := by
      dsimp only [B, r]
      rw [hNm1_cast, add_mul, add_mul, Finset.sum_mul, Finset.sum_mul,
        show ∀ a₁ a₂ a₃ b₁ b₂ b₃ : ℝ,
          (a₁ + b₁) + (a₂ + b₂) + (a₃ + b₃) = (a₁ + a₂ + a₃) + (b₁ + b₂ + b₃) by intros; ring,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact congrArg₂ _ (Finset.sum_congr rfl fun _ _ ↦ by ring) (by ring)
    rw [hexpand]
    exact (add_le_add (add_le_add (mul_le_mul_of_nonneg_right h1' (Real.rpow_nonneg ht0.le θ)) h2')
      (mul_le_mul_of_nonneg_right h3' (Real.rpow_nonneg ht0.le (-θ)))).trans_eq (by ring)
  have hA_pos : 0 < cesaroNum α (N - 1) := cesaroNum_pos (by linarith) (N - 1)
  have hA_inv : (cesaroNum α (N - 1))⁻¹ ≤ c₁⁻¹ * (N : ℝ) ^ (-α) := by
    have hlow := (hb_α (N - 1)).1; rw [hNm1_cast] at hlow
    exact (inv_anti₀ (mul_pos hc₁_pos (Real.rpow_pos_of_pos hN_pos α)) hlow).trans_eq
      (by rw [mul_inv, ← Real.rpow_neg hN_pos.le])
  rw [hreindex, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hA_pos.le)]
  have hsum_unnorm :=
    (habel_norm.trans (mul_le_mul_of_nonneg_left hB_split hCW_pos.le)).trans_eq (by ring :
      C_W * (C_max * ((N : ℝ) ^ α * t ^ θ + (N : ℝ) ^ (α - θ) +
        (N : ℝ) ^ (α - (r : ℝ) * θ) * t ^ (-θ))) =
      (C_W * C_max) * ((N : ℝ) ^ α * t ^ θ + (N : ℝ) ^ (α - θ) +
        (N : ℝ) ^ (α - (r : ℝ) * θ) * t ^ (-θ)))
  calc
    (cesaroNum α (N - 1))⁻¹ * ‖∑ j ∈ Finset.range N, cesaroNum (α - 1) j • z j‖
        ≤ (c₁⁻¹ * (N : ℝ) ^ (-α)) * ((C_W * C_max) *
            ((N : ℝ) ^ α * t ^ θ + (N : ℝ) ^ (α - θ) +
              (N : ℝ) ^ (α - (r : ℝ) * θ) * t ^ (-θ))) :=
          mul_le_mul hA_inv hsum_unnorm (norm_nonneg _) (by positivity)
    _ = C * (((N : ℝ) ^ (-α) * (N : ℝ) ^ α) * t ^ θ +
          (N : ℝ) ^ (-α) * (N : ℝ) ^ (α - θ) +
          ((N : ℝ) ^ (-α) * (N : ℝ) ^ (α - (r : ℝ) * θ)) * t ^ (-θ)) := by dsimp [C]; ring
    _ = C * (t ^ θ + (N : ℝ) ^ (-θ) + (N : ℝ) ^ (-(r : ℝ) * θ) * t ^ (-θ)) := by
          rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos,
            neg_add_cancel, Real.rpow_zero, one_mul, show -α + (α - θ) = -θ by ring,
            show -α + (α - (r : ℝ) * θ) = -(r : ℝ) * θ by ring]

/-! ### 3. Initial Discrepancy Estimate and Subsequential Cesàro Kernel Bound -/

private lemma exists_cesaro_initial_discrepancy_bound {α θ : ℝ} (hα_pos : 0 < α)
    (hα_le : α ≤ 1) (hθ_nn : 0 ≤ θ) (hθ_le : θ ≤ 1) (K₀ : ℕ) :
    ∃ C_d > (0 : ℝ), ∀ {u v : ℕ → ℝ}, (∀ k, K₀ ≤ k → u k = v k) →
      ∀ {N : ℕ}, 1 ≤ N → ∀ (t : ℝ),
        ‖(cesaroNum α (N - 1))⁻¹ •
            ∑ k ∈ Finset.Icc 1 N,
              cesaroNum (α - 1) (N - k) •
                (Complex.exp (Complex.I * ((u k * t : ℝ) : ℂ)) -
                  Complex.exp (Complex.I * ((v k * t : ℝ) : ℂ)))‖ ≤
          C_d * (N : ℝ) ^ (-θ) := by
  obtain ⟨c₁, hc₁_pos, _, _, hb_α⟩ := exists_pos_cesaroNum_bounds (β := α) (by linarith)
  obtain ⟨_, _, c₂, hc₂_pos, hb_α1⟩ := exists_pos_cesaroNum_bounds (β := α - 1) (by linarith)
  let K₁ : ℕ := max 1 K₀
  let C_small : ℝ := 2 * (2 * (K₁ : ℝ)) ^ θ
  let C_large : ℝ := 2 * (K₁ : ℝ) * c₂ * (2 : ℝ) ^ (1 - α) / c₁
  let C_d : ℝ := max C_small C_large
  have hK₁_pos : (0 : ℝ) < (K₁ : ℝ) := by dsimp [K₁]; positivity
  have hCd_pos : 0 < C_d := lt_of_lt_of_le (by dsimp [C_small]; positivity) (le_max_left _ _)
  refine ⟨C_d, hCd_pos, fun {u v} huv {N} hN t ↦ ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hA_pos : 0 < cesaroNum α (N - 1) := cesaroNum_pos (by linarith) (N - 1)
  let d : ℕ → ℂ := fun k ↦
    Complex.exp (Complex.I * ((u k * t : ℝ) : ℂ)) - Complex.exp (Complex.I * ((v k * t : ℝ) : ℂ))
  have hdiff_le2 : ∀ k : ℕ, ‖d k‖ ≤ 2 := fun k ↦ (norm_sub_le _ _).trans_eq (by
    rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I,
      mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]; norm_num)
  change ‖(cesaroNum α (N - 1))⁻¹ • ∑ k ∈ Finset.Icc 1 N, cesaroNum (α - 1) (N - k) • d k‖ ≤ _
  by_cases hN_lt : N < 2 * K₁
  · have hsum_w : ∑ k ∈ Finset.Icc 1 N, cesaroNum (α - 1) (N - k) = cesaroNum α (N - 1) := by
      rw [sum_Icc_sub_reindex (fun j _ ↦ cesaroNum (α - 1) j) N,
        ← sum_cesaroNum_sub_one α (N - 1), Nat.sub_add_cancel hN]
    have htriv :
        ‖(cesaroNum α (N - 1))⁻¹ • ∑ k ∈ Finset.Icc 1 N, cesaroNum (α - 1) (N - k) • d k‖ ≤ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hA_pos.le)]
      refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
        (Finset.sum_le_sum (g := fun k ↦ cesaroNum (α - 1) (N - k) * 2) fun k _ ↦ ?_))
        (inv_nonneg.mpr hA_pos.le)).trans_eq ?_
      · have hw_nn := cesaroNum_nonneg (β := α - 1) (by linarith) (N - k)
        rw [norm_smul, Real.norm_of_nonneg hw_nn]
        exact mul_le_mul_of_nonneg_left (hdiff_le2 k) hw_nn
      · rw [← Finset.sum_mul, hsum_w]; field_simp [hA_pos.ne']
    have hone_le : 1 ≤ (2 * (K₁ : ℝ)) ^ θ * (N : ℝ) ^ (-θ) := by
      calc (1 : ℝ) = (N : ℝ) ^ θ * (N : ℝ) ^ (-θ) := by
            rw [← Real.rpow_add hN_pos, add_neg_cancel, Real.rpow_zero]
        _ ≤ (2 * (K₁ : ℝ)) ^ θ * (N : ℝ) ^ (-θ) :=
            mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow hN_pos.le (by exact_mod_cast hN_lt.le) hθ_nn)
              (Real.rpow_nonneg hN_pos.le _)
    exact (by nlinarith : _ ≤ C_small * (N : ℝ) ^ (-θ)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hN_pos.le _))
  · push Not at hN_lt
    have hsum_trunc : ∑ k ∈ Finset.Icc 1 N, cesaroNum (α - 1) (N - k) • d k =
        ∑ k ∈ Finset.Ico 1 K₁, cesaroNum (α - 1) (N - k) • d k := by
      symm
      refine Finset.sum_subset (fun k hk ↦ ?_) (fun k hk hnot ↦ ?_)
      · rw [Finset.mem_Ico] at hk; rw [Finset.mem_Icc]; omega
      · rw [Finset.mem_Icc] at hk; rw [Finset.mem_Ico] at hnot
        dsimp only [d]
        rw [huv k (le_trans (le_max_right 1 K₀) (by omega : K₁ ≤ k)), sub_self, smul_zero]
    have hterm_large : ∀ k ∈ Finset.Ico 1 K₁,
        cesaroNum (α - 1) (N - k) ≤ c₂ * (2 : ℝ) ^ (1 - α) * (N : ℝ) ^ (α - 1) := fun k hk ↦ by
      rw [Finset.mem_Ico] at hk
      have hhalf : (N : ℝ) / 2 ≤ ((N - k : ℕ) : ℝ) + 1 := by
        rw [Nat.cast_sub (by omega : k ≤ N)]
        have hk_lt : (k : ℝ) ≤ (K₁ : ℝ) := by exact_mod_cast hk.2.le
        have h2K_le : 2 * (K₁ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_lt
        linarith
      calc
        cesaroNum (α - 1) (N - k) ≤ c₂ * ((N : ℝ) / 2) ^ (α - 1) :=
          (hb_α1 (N - k)).2.trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos (half_pos hN_pos) hhalf (by linarith)) hc₂_pos.le)
        _ = c₂ * (2 : ℝ) ^ (1 - α) * (N : ℝ) ^ (α - 1) := by
            rw [Real.div_rpow hN_pos.le zero_le_two, div_eq_mul_inv,
              ← Real.rpow_neg zero_le_two, show -(α - 1) = 1 - α by ring]; ring
    have hA_inv : (cesaroNum α (N - 1))⁻¹ ≤ c₁⁻¹ * (N : ℝ) ^ (-α) := by
      have hlow := (hb_α (N - 1)).1
      rw [Nat.cast_sub hN, Nat.cast_one, sub_add_cancel] at hlow
      exact (inv_anti₀ (mul_pos hc₁_pos (Real.rpow_pos_of_pos hN_pos α)) hlow).trans_eq
        (by rw [mul_inv, ← Real.rpow_neg hN_pos.le])
    rw [hsum_trunc, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hA_pos.le)]
    have hsum_ico : ‖∑ k ∈ Finset.Ico 1 K₁, cesaroNum (α - 1) (N - k) • d k‖ ≤
        2 * (K₁ : ℝ) * c₂ * (2 : ℝ) ^ (1 - α) * (N : ℝ) ^ (α - 1) := by
      calc
        _ ≤ ∑ k ∈ Finset.Ico 1 K₁, cesaroNum (α - 1) (N - k) * 2 := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
            have hw_nn := cesaroNum_nonneg (β := α - 1) (by linarith) (N - k)
            rw [norm_smul, Real.norm_of_nonneg hw_nn]
            exact mul_le_mul_of_nonneg_left (hdiff_le2 k) hw_nn
        _ ≤ ∑ _k ∈ Finset.Ico 1 K₁, (c₂ * (2 : ℝ) ^ (1 - α) * (N : ℝ) ^ (α - 1)) * 2 :=
            Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right (hterm_large k hk) zero_le_two
        _ ≤ 2 * (K₁ : ℝ) * c₂ * (2 : ℝ) ^ (1 - α) * (N : ℝ) ^ (α - 1) := by
            rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico]
            exact (mul_le_mul_of_nonneg_right
              (by exact_mod_cast Nat.sub_le K₁ 1 : ((K₁ - 1 : ℕ) : ℝ) ≤ (K₁ : ℝ))
              (by positivity)).trans_eq (by ring)
    calc
      _ ≤ (c₁⁻¹ * (N : ℝ) ^ (-α)) *
            (2 * (K₁ : ℝ) * c₂ * (2 : ℝ) ^ (1 - α) * (N : ℝ) ^ (α - 1)) :=
          mul_le_mul hA_inv hsum_ico (norm_nonneg _) (by positivity)
      _ = C_large * (N : ℝ) ^ (-1 : ℝ) := by
          have hmul : C_large * ((N : ℝ) ^ (-α) * (N : ℝ) ^ (α - 1)) =
              C_large * (N : ℝ) ^ (-1 : ℝ) := by
            rw [← Real.rpow_add hN_pos, show -α + (α - 1) = -1 by ring]
          rw [← hmul]; dsimp [C_large]; ring
      _ ≤ C_large * (N : ℝ) ^ (-θ) := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)) (by dsimp [C_large]; positivity)
      _ ≤ C_d * (N : ℝ) ^ (-θ) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hN_pos.le _)

private lemma cesaroSubseqNumer_eq_im_exp_sum (α : ℝ) (a : ℕ → ℕ) (N : ℕ) (t : ℝ) :
    (cesaroNum α (N - 1))⁻¹ * cesaroSubseqNumer α a N t =
      (Complex.exp (Complex.I * ((t / 2 : ℝ) : ℂ)) *
        ((cesaroNum α (N - 1))⁻¹ •
          ∑ k ∈ Finset.Icc 1 N,
            cesaroNum (α - 1) (N - k) •
              Complex.exp (Complex.I * (((a k : ℝ) * t : ℝ) : ℂ)))).im := by
  have hprod : Complex.exp (Complex.I * ((t / 2 : ℝ) : ℂ)) *
      ((cesaroNum α (N - 1))⁻¹ •
        ∑ k ∈ Finset.Icc 1 N,
          cesaroNum (α - 1) (N - k) •
            Complex.exp (Complex.I * (((a k : ℝ) * t : ℝ) : ℂ))) =
      (((cesaroNum α (N - 1))⁻¹ : ℝ) : ℂ) *
        ∑ k ∈ Finset.Icc 1 N,
          (cesaroNum (α - 1) (N - k) : ℂ) *
            Complex.exp (Complex.I * ((((a k : ℝ) + 1 / 2) * t : ℝ) : ℂ)) := by
    rw [Complex.real_smul, ← mul_assoc,
      mul_comm (Complex.exp _) (((cesaroNum α (N - 1))⁻¹ : ℝ) : ℂ), mul_assoc, Finset.mul_sum]
    refine congrArg _ (Finset.sum_congr rfl fun k _ ↦ ?_)
    rw [Complex.real_smul, ← mul_assoc,
      mul_comm (Complex.exp _) (cesaroNum (α - 1) (N - k) : ℂ), mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [hprod, cesaroSubseqNumer_apply]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    Complex.im_sum]
  refine congrArg _ (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I]
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_one, mul_zero, add_zero, zero_add]

/-- **Subsequential Cesàro kernel bound**: for $0 < \alpha \le 1$, every polynomial
$P \in \mathbb{Q}[X]$ of degree $r \ge 2$ with positive leading coefficient, and every sequence
$a : \mathbb{N} \to \mathbb{N}$ satisfying $a_k = P(k)$ for all sufficiently large $k$, there exist
$0 < \theta < \alpha / r$ and $C > 0$ such that for all $N \ge 1$ and $0 < t \le 1$,
$$|K_{N,\alpha}(t)| \le C \bigl(t^{\theta - 1} + N^{-\theta} t^{-1}
  + N^{-r\theta} t^{-\theta - 1}\bigr).$$ -/
theorem exists_cesaroSubseqKernel_bound {α : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1)
    {P : Polynomial ℚ} (hP_deg : 2 ≤ P.natDegree) (hP_lead : 0 < P.leadingCoeff)
    {a : ℕ → ℕ} (ha_poly : ∀ᶠ k : ℕ in Filter.atTop, (a k : ℚ) = P.eval (k : ℚ)) :
    ∃ θ > (0 : ℝ), θ < α / (P.natDegree : ℝ) ∧
      ∃ C > (0 : ℝ), ∀ {N : ℕ}, 1 ≤ N → ∀ {t : ℝ}, 0 < t → t ≤ 1 →
        |cesaroSubseqKernel α a N t| ≤
          C * (t ^ (θ - 1) + (N : ℝ) ^ (-θ) * t ^ (-1 : ℝ) +
            (N : ℝ) ^ (-(P.natDegree : ℝ) * θ) * t ^ (-θ - 1)) := by
  let P_R : Polynomial ℝ := P.map (algebraMap ℚ ℝ)
  have hPR_deg : P_R.natDegree = P.natDegree :=
    Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℝ).injective P
  have hPR_lead : P_R.leadingCoeff = (P.leadingCoeff : ℝ) := by simp [P_R]
  have hPR_lead_ne : P_R.leadingCoeff ≠ 0 := hPR_lead ▸ (Rat.cast_pos.mpr hP_lead).ne'
  obtain ⟨θ, hθ_pos, hθ_lt_R, C_p, hCp_pos, hCp⟩ :=
    exists_cesaro_polynomial_exp_sum_bound hα_pos hα_le (hPR_deg.symm ▸ hP_deg) hPR_lead_ne
  rw [hPR_deg] at hθ_lt_R hCp
  have hr_ge2 : (2 : ℝ) ≤ (P.natDegree : ℝ) := by exact_mod_cast hP_deg
  have hθ_le1 : θ ≤ 1 := by
    linarith [div_le_one_of_le₀ (hα_le.trans (by linarith)) (by positivity : (0 : ℝ) ≤ P.natDegree)]
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp ha_poly
  obtain ⟨C_d, hCd_pos, hCd⟩ :=
    exists_cesaro_initial_discrepancy_bound hα_pos hα_le hθ_pos.le hθ_le1 K₀
  let C : ℝ := (Real.pi / 2) * (C_p + C_d)
  refine ⟨θ, hθ_pos, hθ_lt_R, C, by dsimp [C]; positivity, fun {N} hN {t} ht0 ht1 ↦ ?_⟩
  have huv : ∀ k, K₀ ≤ k → (a k : ℝ) = P_R.eval (k : ℝ) := fun k hk ↦ by
    have hr := congrArg (algebraMap ℚ ℝ) (hK₀ k hk)
    dsimp only [P_R]; rw [← Polynomial.eval_map_apply (algebraMap ℚ ℝ) (k : ℚ)] at hr
    simpa using hr
  let S_a : ℂ := (cesaroNum α (N - 1))⁻¹ •
    ∑ k ∈ Finset.Icc 1 N,
      cesaroNum (α - 1) (N - k) • Complex.exp (Complex.I * (((a k : ℝ) * t : ℝ) : ℂ))
  let S_P : ℂ := (cesaroNum α (N - 1))⁻¹ •
    ∑ k ∈ Finset.Icc 1 N,
      cesaroNum (α - 1) (N - k) • Complex.exp (Complex.I * ((P_R.eval (k : ℝ) * t : ℝ) : ℂ))
  have hS_sub : S_a - S_P = (cesaroNum α (N - 1))⁻¹ •
      ∑ k ∈ Finset.Icc 1 N,
        cesaroNum (α - 1) (N - k) •
          (Complex.exp (Complex.I * (((a k : ℝ) * t : ℝ) : ℂ)) -
            Complex.exp (Complex.I * ((P_R.eval (k : ℝ) * t : ℝ) : ℂ))) := by
    dsimp only [S_a, S_P]; rw [← smul_sub, ← Finset.sum_sub_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ (smul_sub _ _ _).symm)
  have hSa_norm : ‖S_a‖ ≤ (C_p + C_d) *
      (t ^ θ + (N : ℝ) ^ (-θ) + (N : ℝ) ^ (-(P.natDegree : ℝ) * θ) * t ^ (-θ)) := by
    have h1 : ‖S_a‖ ≤ ‖S_a - S_P‖ + ‖S_P‖ := by simpa using norm_add_le (S_a - S_P) S_P
    have h2 : ‖S_a - S_P‖ ≤ C_d * (N : ℝ) ^ (-θ) := hS_sub ▸ hCd huv hN t
    have h3 := hCp hN ht0 ht1
    nlinarith [Real.rpow_nonneg ht0.le θ,
      show 0 ≤ (N : ℝ) ^ (-(P.natDegree : ℝ) * θ) * t ^ (-θ) by positivity]
  have hnum_abs : |(cesaroNum α (N - 1))⁻¹ * cesaroSubseqNumer α a N t| ≤ ‖S_a‖ := by
    rw [cesaroSubseqNumer_eq_im_exp_sum α a N t]
    exact (Complex.abs_im_le_norm _).trans_eq (by
      rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul])
  have hsin_ge : (2 / Real.pi) * t ≤ 2 * Real.sin (t / 2) := by
    linarith [Real.mul_le_sin (by linarith : 0 ≤ t / 2)
      (by linarith [Real.two_le_pi] : t / 2 ≤ Real.pi / 2)]
  have h2pi_t_pos : 0 < (2 / Real.pi) * t := by positivity
  rw [cesaroSubseqKernel_apply, mul_div_assoc', abs_div,
    abs_of_pos (lt_of_lt_of_le h2pi_t_pos hsin_ge)]
  calc
    _ ≤ ‖S_a‖ / ((2 / Real.pi) * t) := div_le_div₀ (norm_nonneg _) hnum_abs h2pi_t_pos hsin_ge
    _ ≤ ((C_p + C_d) *
          (t ^ θ + (N : ℝ) ^ (-θ) + (N : ℝ) ^ (-(P.natDegree : ℝ) * θ) * t ^ (-θ))) /
          ((2 / Real.pi) * t) := div_le_div_of_nonneg_right hSa_norm h2pi_t_pos.le
    _ = C * ((t ^ θ * t⁻¹) + (N : ℝ) ^ (-θ) * t⁻¹ +
          (N : ℝ) ^ (-(P.natDegree : ℝ) * θ) * (t ^ (-θ) * t⁻¹)) := by
          dsimp [C]; field_simp [Real.pi_ne_zero, ht0.ne']
    _ = C * (t ^ (θ - 1) + (N : ℝ) ^ (-θ) * t ^ (-1 : ℝ) +
          (N : ℝ) ^ (-(P.natDegree : ℝ) * θ) * t ^ (-θ - 1)) := by
          rw [← Real.rpow_neg_one t, ← Real.rpow_add ht0, ← Real.rpow_add ht0,
            show θ + -1 = θ - 1 by ring, show -θ + -1 = -θ - 1 by ring]

/-! ### 4. Explicit Kernel Majorant and Verification of Majorant Package -/

/-- Explicit polynomial Cesàro kernel majorant
$M_N(t) = C \bigl(t^{\theta - 1} + N^{-\theta} t^{-1} + N^{-r\theta} t^{-\theta - 1}\bigr)$
for $(0, 1]$. -/
noncomputable def polyCesaroMajorant (C θ : ℝ) (r N : ℕ) (t : ℝ) : ℝ :=
  C * (t ^ (θ - 1) + (N : ℝ) ^ (-θ) * t ^ (-1 : ℝ) +
    (N : ℝ) ^ (-(r : ℝ) * θ) * t ^ (-θ - 1))

/-- Function-level definitional formula for `polyCesaroMajorant`. -/
theorem polyCesaroMajorant_def (C θ : ℝ) (r N : ℕ) :
    polyCesaroMajorant C θ r N = fun t : ℝ ↦
      C * (t ^ (θ - 1) + (N : ℝ) ^ (-θ) * t ^ (-1 : ℝ) +
        (N : ℝ) ^ (-(r : ℝ) * θ) * t ^ (-θ - 1)) := by
  ext t; rfl

/-- Pointwise evaluation formula for `polyCesaroMajorant`. -/
@[simp, grind =] theorem polyCesaroMajorant_apply (C θ : ℝ) (r N : ℕ) (t : ℝ) :
    polyCesaroMajorant C θ r N t =
      C * (t ^ (θ - 1) + (N : ℝ) ^ (-θ) * t ^ (-1 : ℝ) +
        (N : ℝ) ^ (-(r : ℝ) * θ) * t ^ (-θ - 1)) := by
  rfl

private lemma ac_rpow_on_pos_interval (p : ℝ) {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    AbsolutelyContinuousOnInterval (fun t : ℝ ↦ t ^ p) u v := by
  have hc : ContDiffOn ℝ 1 (fun t : ℝ ↦ t ^ p) (Set.uIcc u v) := fun x hx ↦ by
    rw [Set.uIcc_of_le huv] at hx
    exact (Real.contDiffAt_rpow_const_of_ne (lt_of_lt_of_le hu hx.1).ne').contDiffWithinAt
  exact hc.absolutelyContinuousOnInterval

private lemma polyCesaroMajorant_absolutelyContinuousOnInterval (C θ : ℝ) (r N : ℕ)
    {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    AbsolutelyContinuousOnInterval (polyCesaroMajorant C θ r N) u v := by
  have h1 := ac_rpow_on_pos_interval (θ - 1) hu huv
  have h2 := (ac_rpow_on_pos_interval (-1 : ℝ) hu huv).const_mul ((N : ℝ) ^ (-θ))
  have h3 := (ac_rpow_on_pos_interval (-θ - 1) hu huv).const_mul ((N : ℝ) ^ (-(r : ℝ) * θ))
  rw [polyCesaroMajorant_def]
  exact ((h1.fun_add h2).fun_add h3).const_mul C

private lemma exists_eventually_poly_two_sided_bounds {P : Polynomial ℚ}
    (hP_deg : 1 ≤ P.natDegree) (hP_lead : 0 < P.leadingCoeff) {a : ℕ → ℕ}
    (ha_pos : ∀ k, 1 ≤ k → 0 < a k)
    (ha_poly : ∀ᶠ k : ℕ in Filter.atTop, (a k : ℚ) = P.eval (k : ℚ)) :
    ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∀ {N : ℕ}, 1 ≤ N →
      c₁ * (N : ℝ) ^ P.natDegree ≤ (a N : ℝ) ∧
        (a N : ℝ) ≤ c₂ * (N : ℝ) ^ P.natDegree := by
  let r : ℕ := P.natDegree
  let P_R : Polynomial ℝ := P.map (algebraMap ℚ ℝ)
  have hPR_deg : P_R.natDegree = r :=
    Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℝ).injective P
  have hPR_lead : P_R.leadingCoeff = (P.leadingCoeff : ℝ) := by simp [P_R]
  let c_r : ℝ := (P.leadingCoeff : ℝ)
  have hcr_pos : 0 < c_r := Rat.cast_pos.mpr hP_lead
  let B : ℝ := ∑ i ∈ Finset.range r, |P_R.coeff i|
  have htail_diff : ∀ {x : ℝ}, 1 ≤ x → |P_R.eval x - c_r * x ^ r| ≤ B * x ^ (r - 1) := by
    intro x hx1
    have heval : P_R.eval x = (∑ i ∈ Finset.range r, P_R.coeff i * x ^ i) + c_r * x ^ r := by
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hPR_deg.le), Finset.sum_range_succ,
        ← hPR_deg, Polynomial.coeff_natDegree, hPR_lead]
    rw [heval, add_sub_cancel_right]
    calc
      |∑ i ∈ Finset.range r, P_R.coeff i * x ^ i|
          ≤ ∑ i ∈ Finset.range r, |P_R.coeff i| * x ^ i :=
            (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ by
              rw [abs_mul, abs_of_nonneg (pow_nonneg (by linarith : 0 ≤ x) i)])
      _ ≤ ∑ i ∈ Finset.range r, |P_R.coeff i| * x ^ (r - 1) :=
            Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ hx1 (by have := Finset.mem_range.mp hi; omega)) (abs_nonneg _)
      _ = B * x ^ (r - 1) := (Finset.sum_mul _ _ _).symm
  let X₀ : ℝ := max 1 (2 * B / c_r)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp ha_poly
  let N₁ : ℕ := max (max 1 N₀) (Nat.ceil X₀)
  have hN₁_ge1 : 1 ≤ N₁ := (le_max_left 1 N₀).trans (le_max_left _ _)
  have hN₁_pow_pos : (0 : ℝ) < (N₁ : ℝ) ^ r := pow_pos (Nat.cast_pos.mpr hN₁_ge1) r
  let c₁ : ℝ := min (c_r / 2) (1 / (N₁ : ℝ) ^ r)
  let c₂ : ℝ := max (3 * c_r / 2) (1 + ∑ k ∈ Finset.Ico 1 N₁, (a k : ℝ))
  have hc₁_pos : 0 < c₁ := lt_min (half_pos hcr_pos) (div_pos zero_lt_one hN₁_pow_pos)
  have hc₂_pos : 0 < c₂ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨c₁, hc₁_pos, c₂, hc₂_pos, fun {N} hN ↦ ?_⟩
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  by_cases hN_lt : N < N₁
  · have haN_ge1 : (1 : ℝ) ≤ (a N : ℝ) := by exact_mod_cast ha_pos N hN
    have hpow_le : (N : ℝ) ^ r ≤ (N₁ : ℝ) ^ r :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast hN_lt.le) r
    refine ⟨(mul_le_mul (min_le_right _ _) hpow_le (by positivity) (by positivity)).trans
      ((div_mul_cancel₀ 1 hN₁_pow_pos.ne').trans_le haN_ge1), ?_⟩
    have haN_le_sum : (a N : ℝ) ≤ ∑ k ∈ Finset.Ico 1 N₁, (a k : ℝ) :=
      Finset.single_le_sum (fun k _ ↦ Nat.cast_nonneg (a k)) (Finset.mem_Ico.mpr ⟨hN, hN_lt⟩)
    have haN_le_c2 : (a N : ℝ) ≤ c₂ :=
      (by linarith : (a N : ℝ) ≤ 1 + ∑ k ∈ Finset.Ico 1 N₁, (a k : ℝ)).trans (le_max_right _ _)
    exact (by linarith : (a N : ℝ) ≤ c₂ * 1).trans
      (mul_le_mul_of_nonneg_left (one_le_pow₀ hN_ge1) hc₂_pos.le)
  · push Not at hN_lt
    have hN_ge_N0 : N₀ ≤ N := ((le_max_right 1 N₀).trans (le_max_left _ _)).trans hN_lt
    have haN_eq : (a N : ℝ) = P_R.eval (N : ℝ) := by
      have hr_eq := congrArg (algebraMap ℚ ℝ) (hN₀ N hN_ge_N0)
      dsimp only [P_R]; rw [← Polynomial.eval_map_apply (algebraMap ℚ ℝ) (N : ℚ)] at hr_eq
      simpa using hr_eq
    have hdiv : 2 * B / c_r ≤ (N : ℝ) :=
      (le_max_right 1 _).trans ((Nat.le_ceil X₀).trans
        (by exact_mod_cast (le_max_right _ _).trans hN_lt))
    rw [div_le_iff₀ hcr_pos] at hdiv
    have hB_pow : B * (N : ℝ) ^ (r - 1) ≤ (c_r / 2) * (N : ℝ) ^ r := by
      calc
        B * (N : ℝ) ^ (r - 1) ≤ (c_r / 2) * ((N : ℝ) ^ (r - 1) * (N : ℝ)) :=
          (mul_le_mul_of_nonneg_right (by linarith : B ≤ c_r / 2 * (N : ℝ))
            (by positivity)).trans_eq (by ring)
        _ = (c_r / 2) * (N : ℝ) ^ r := by rw [← pow_succ, Nat.sub_add_cancel hP_deg]
    obtain ⟨hd1, hd2⟩ := abs_sub_le_iff.mp ((htail_diff hN_ge1).trans hB_pow)
    rw [haN_eq]
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans (by linarith),
      (by linarith : P_R.eval (N : ℝ) ≤ (3 * c_r / 2) * (N : ℝ) ^ r).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩

private lemma polyCesaroMajorant_boundary_and_integral_le {C θ c₂ : ℝ} {r N : ℕ}
    (hC_nn : 0 ≤ C) (hθ_pos : 0 < θ) (hr : 1 ≤ r) (hN : 1 ≤ N) (hc₂_pos : 0 < c₂)
    {y : ℝ} (hy_ge1 : 1 ≤ y) (hy_le : y ≤ c₂ * (N : ℝ) ^ r) :
    y⁻¹ * polyCesaroMajorant C θ r N y⁻¹ +
        (∫ t in y⁻¹..1, polyCesaroMajorant C θ r N t) ≤
      C * (2 + c₂ ^ θ + θ⁻¹ + ((r : ℝ) / θ) * c₂ ^ (θ / (r : ℝ)) + c₂ ^ θ / θ) := by
  let u : ℝ := y⁻¹
  have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one hy_ge1
  have hu_pos : 0 < u := inv_pos.mpr hy_pos
  have hu_le1 : u ≤ 1 := inv_le_one_of_one_le₀ hy_ge1
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le zero_lt_one hN_ge1
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hu_neg_theta : u ^ (-θ) = y ^ θ := by
    dsimp [u]; rw [Real.inv_rpow hy_pos.le, ← Real.rpow_neg hy_pos.le, neg_neg]
  have hy_theta_le : y ^ θ ≤ c₂ ^ θ * (N : ℝ) ^ ((r : ℝ) * θ) :=
    (Real.rpow_le_rpow hy_pos.le hy_le hθ_pos.le).trans_eq (by
      rw [Real.mul_rpow hc₂_pos.le (by positivity), ← Real.rpow_natCast,
        ← Real.rpow_mul hN_pos.le])
  have hNr_cancel : (N : ℝ) ^ (-(r : ℝ) * θ) * y ^ θ ≤ c₂ ^ θ := by
    calc
      (N : ℝ) ^ (-(r : ℝ) * θ) * y ^ θ
          ≤ c₂ ^ θ * ((N : ℝ) ^ (-(r : ℝ) * θ) * (N : ℝ) ^ ((r : ℝ) * θ)) :=
            (mul_le_mul_of_nonneg_left hy_theta_le (by positivity)).trans_eq (by ring)
      _ = c₂ ^ θ := by
          rw [← Real.rpow_add hN_pos, show -(r : ℝ) * θ + (r : ℝ) * θ = 0 by ring,
            Real.rpow_zero, mul_one]
  have hbdry : u * polyCesaroMajorant C θ r N u ≤ C * (2 + c₂ ^ θ) := by
    have h1 : u * u ^ (θ - 1) = u ^ θ := by
      conv_lhs => lhs; rw [← Real.rpow_one u]
      rw [← Real.rpow_add hu_pos, show 1 + (θ - 1) = θ by ring]
    have h2 : u * u ^ (-1 : ℝ) = 1 := by rw [Real.rpow_neg_one, mul_inv_cancel₀ hu_pos.ne']
    have h3 : u * u ^ (-θ - 1) = y ^ θ := by
      conv_lhs => lhs; rw [← Real.rpow_one u]
      rw [← Real.rpow_add hu_pos, show 1 + (-θ - 1) = -θ by ring, hu_neg_theta]
    have hexp : u * polyCesaroMajorant C θ r N u =
        C * (u ^ θ + (N : ℝ) ^ (-θ) + (N : ℝ) ^ (-(r : ℝ) * θ) * y ^ θ) := by
      rw [polyCesaroMajorant_apply]
      calc
        _ = C * (u * u ^ (θ - 1) + (N : ℝ) ^ (-θ) * (u * u ^ (-1 : ℝ)) +
              (N : ℝ) ^ (-(r : ℝ) * θ) * (u * u ^ (-θ - 1))) := by ring
        _ = C * (u ^ θ + (N : ℝ) ^ (-θ) + (N : ℝ) ^ (-(r : ℝ) * θ) * y ^ θ) := by
              rw [h1, h2, h3, mul_one]
    rw [hexp]
    exact mul_le_mul_of_nonneg_left (by
      linarith [Real.rpow_le_one hu_pos.le hu_le1 hθ_pos.le,
        Real.rpow_le_one_of_one_le_of_nonpos hN_ge1 (by linarith : -θ ≤ 0)]) hC_nn
  have h0_not : (0 : ℝ) ∉ Set.uIcc u 1 := Set.notMem_uIcc_of_lt hu_pos zero_lt_one
  have hint_rpow : ∀ p : ℝ, IntervalIntegrable (fun t : ℝ ↦ t ^ p) volume u 1 := fun p ↦
    ContinuousOn.intervalIntegrable fun x hx ↦
      (Real.continuousAt_rpow_const x p
        (Or.inl (ne_of_mem_of_not_mem hx h0_not))).continuousWithinAt
  have hint_split : (∫ t in u..1, polyCesaroMajorant C θ r N t) =
      C * ((∫ t in u..1, t ^ (θ - 1)) +
        (N : ℝ) ^ (-θ) * (∫ t in u..1, t ^ (-1 : ℝ)) +
        (N : ℝ) ^ (-(r : ℝ) * θ) * (∫ t in u..1, t ^ (-θ - 1))) := by
    have hi1 := hint_rpow (θ - 1)
    have hi2 := (hint_rpow (-1 : ℝ)).const_mul ((N : ℝ) ^ (-θ))
    have hi3 := (hint_rpow (-θ - 1)).const_mul ((N : ℝ) ^ (-(r : ℝ) * θ))
    simp only [polyCesaroMajorant_apply]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (hi1.add hi2) hi3,
      intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  have hI1 : (∫ t in u..1, t ^ (θ - 1)) ≤ θ⁻¹ := by
    rw [integral_rpow (Or.inl (by linarith)), show θ - 1 + 1 = θ by ring, Real.one_rpow,
      sub_div, one_div]
    linarith [div_nonneg (Real.rpow_nonneg hu_pos.le θ) hθ_pos.le]
  have hI2 : (N : ℝ) ^ (-θ) * (∫ t in u..1, t ^ (-1 : ℝ)) ≤
      ((r : ℝ) / θ) * c₂ ^ (θ / (r : ℝ)) := by
    have hlog_eq : (∫ t in u..1, t ^ (-1 : ℝ)) = Real.log y := by
      rw [intervalIntegral.integral_congr fun t _ ↦ Real.rpow_neg_one t,
        integral_inv_of_pos hu_pos zero_lt_one]
      dsimp [u]; rw [one_div, inv_inv]
    rw [hlog_eq]
    let s : ℝ := θ / (r : ℝ)
    have hs_pos : 0 < s := div_pos hθ_pos hr_pos
    have hlog_bound : Real.log y ≤ ((r : ℝ) / θ) * y ^ s := by
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hy_pos s)
      rw [Real.log_rpow hy_pos s] at h1
      calc
        Real.log y = s⁻¹ * (s * Real.log y) := by field_simp [hs_pos.ne']
        _ ≤ s⁻¹ * y ^ s := mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hs_pos.le)
        _ = ((r : ℝ) / θ) * y ^ s := by dsimp [s]; rw [inv_div]
    have hys_le : y ^ s ≤ c₂ ^ s * (N : ℝ) ^ θ :=
      (Real.rpow_le_rpow hy_pos.le hy_le hs_pos.le).trans_eq (by
        rw [Real.mul_rpow hc₂_pos.le (by positivity), ← Real.rpow_natCast,
          ← Real.rpow_mul hN_pos.le]; dsimp [s]; rw [mul_div_cancel₀ θ hr_pos.ne'])
    calc
      (N : ℝ) ^ (-θ) * Real.log y
          ≤ ((r : ℝ) / θ) * c₂ ^ s * ((N : ℝ) ^ (-θ) * (N : ℝ) ^ θ) :=
            (mul_le_mul_of_nonneg_left
              (hlog_bound.trans (mul_le_mul_of_nonneg_left hys_le (by positivity)))
              (by positivity)).trans_eq (by ring)
      _ = ((r : ℝ) / θ) * c₂ ^ (θ / (r : ℝ)) := by
            rw [← Real.rpow_add hN_pos, neg_add_cancel, Real.rpow_zero, mul_one]
  have hI3 : (N : ℝ) ^ (-(r : ℝ) * θ) * (∫ t in u..1, t ^ (-θ - 1)) ≤ c₂ ^ θ / θ := by
    have hint3 : (∫ t in u..1, t ^ (-θ - 1)) ≤ y ^ θ / θ := by
      rw [integral_rpow (Or.inr ⟨by linarith, h0_not⟩), show -θ - 1 + 1 = -θ by ring,
        Real.one_rpow, hu_neg_theta,
        show (1 - y ^ θ) / (-θ) = (y ^ θ - 1) / θ by field_simp [hθ_pos.ne']; ring]
      exact div_le_div_of_nonneg_right (by linarith) hθ_pos.le
    exact ((mul_le_mul_of_nonneg_left hint3 (by positivity)).trans_eq (by ring :
      (N : ℝ) ^ (-(r : ℝ) * θ) * (y ^ θ / θ) =
        ((N : ℝ) ^ (-(r : ℝ) * θ) * y ^ θ) / θ)).trans
      (div_le_div_of_nonneg_right hNr_cancel hθ_pos.le)
  have hint_total : (∫ t in u..1, polyCesaroMajorant C θ r N t) ≤
      C * (θ⁻¹ + ((r : ℝ) / θ) * c₂ ^ (θ / (r : ℝ)) + c₂ ^ θ / θ) := by
    rw [hint_split]; exact mul_le_mul_of_nonneg_left (by linarith) hC_nn
  dsimp only [u] at hbdry hint_total; linarith

/-- **Full polynomial Cesàro kernel majorant package**: for $0 < \alpha \le 1$, every polynomial
$P \in \mathbb{Q}[X]$ of degree $r \ge 2$ with positive leading coefficient, and every sequence
$a : \mathbb{N} \to \mathbb{N}$ of positive integers ($k \ge 1$) eventually equal to $P(k)$, there
exist $\theta > 0$ and $C > 0$ such that $M_N = \mathrm{polyCesaroMajorant}(C, \theta, r, N)$
is nonnegative and antitone on $(0, 1]$, absolutely continuous on every compact subinterval
$[u, v] \subset (0, 1]$, dominates $|K_{N,\alpha}(t)|$ on $[a_N^{-1}, 1]$, and has uniformly
bounded boundary-plus-integral functional over all $N \ge 1$. -/
theorem exists_polyCesaroMajorant_package {α : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1)
    {P : Polynomial ℚ} (hP_deg : 2 ≤ P.natDegree) (hP_lead : 0 < P.leadingCoeff)
    {a : ℕ → ℕ} (ha_pos : ∀ k, 1 ≤ k → 0 < a k)
    (ha_poly : ∀ᶠ k : ℕ in Filter.atTop, (a k : ℚ) = P.eval (k : ℚ)) :
    ∃ θ > (0 : ℝ), ∃ C > (0 : ℝ),
      let M := polyCesaroMajorant C θ P.natDegree
      (∀ N, 1 ≤ N → ∀ t ∈ Set.Ioc 0 1, 0 ≤ M N t) ∧
      (∀ N, 1 ≤ N → AntitoneOn (M N) (Set.Ioc 0 1)) ∧
      (∀ N, 1 ≤ N → ∀ u v, 0 < u → u ≤ v → v ≤ 1 →
        AbsolutelyContinuousOnInterval (M N) u v) ∧
      (∀ N, 1 ≤ N → ∀ t, (a N : ℝ)⁻¹ ≤ t → t ≤ 1 →
        |cesaroSubseqKernel α a N t| ≤ M N t) ∧
      BddAbove
        ((fun N : ℕ ↦ (a N : ℝ)⁻¹ * M N (a N : ℝ)⁻¹ + ∫ t in (a N : ℝ)⁻¹..1, M N t) ''
          Set.Ici 1) := by
  obtain ⟨θ, hθ_pos, hθ_lt, C, hC_pos, hKbound⟩ :=
    exists_cesaroSubseqKernel_bound hα_pos hα_le hP_deg hP_lead ha_poly
  have hr_ge1 : 1 ≤ P.natDegree := by omega
  have hr_ge2 : (2 : ℝ) ≤ (P.natDegree : ℝ) := by exact_mod_cast hP_deg
  have hθ_le1 : θ ≤ 1 := by
    linarith [div_le_one_of_le₀ (hα_le.trans (by linarith)) (by positivity : (0 : ℝ) ≤ P.natDegree)]
  obtain ⟨_, _, c₂, hc₂_pos, ha_bounds⟩ :=
    exists_eventually_poly_two_sided_bounds hr_ge1 hP_lead ha_pos ha_poly
  refine ⟨θ, hθ_pos, C, hC_pos, ?_, ?_, ?_, ?_, ?_⟩
  · intro N hN t ht
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have ht_pos : 0 < t := ht.1
    rw [polyCesaroMajorant_apply]; positivity
  · intro N hN t₁ ht₁ t₂ _ hle
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    rw [polyCesaroMajorant_apply, polyCesaroMajorant_apply]
    refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add
      (Real.rpow_le_rpow_of_nonpos ht₁.1 hle (by linarith)) ?_) ?_) hC_pos.le
    · exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos ht₁.1 hle (by norm_num)) (Real.rpow_nonneg hN_pos.le _)
    · exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos ht₁.1 hle (by linarith)) (Real.rpow_nonneg hN_pos.le _)
  · intro N _ u v hu huv _
    exact polyCesaroMajorant_absolutelyContinuousOnInterval C θ P.natDegree N hu huv
  · intro N hN t ht_lo ht_hi
    have ht_pos : 0 < t := lt_of_lt_of_le (inv_pos.mpr (Nat.cast_pos.mpr (ha_pos N hN))) ht_lo
    rw [polyCesaroMajorant_apply]; exact hKbound hN ht_pos ht_hi
  · refine ⟨C * (2 + c₂ ^ θ + θ⁻¹ +
        ((P.natDegree : ℝ) / θ) * c₂ ^ (θ / (P.natDegree : ℝ)) + c₂ ^ θ / θ), ?_⟩
    rintro _ ⟨N, hN, rfl⟩
    rw [Set.mem_Ici] at hN
    exact polyCesaroMajorant_boundary_and_integral_le hC_pos.le hθ_pos hr_ge1 hN hc₂_pos
      (by exact_mod_cast ha_pos N hN) (ha_bounds hN).2

/-- Concrete monomial specialization of `exists_polyCesaroMajorant_package` for power subsequences
$a_k = k^r$ ($r \ge 2$) and $0 < \alpha \le 1$. -/
theorem exists_monomial_polyCesaroMajorant_package {α : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1)
    {r : ℕ} (hr : 2 ≤ r) :
    ∃ θ > (0 : ℝ), ∃ C > (0 : ℝ),
      let M := polyCesaroMajorant C θ r
      (∀ N, 1 ≤ N → ∀ t ∈ Set.Ioc 0 1, 0 ≤ M N t) ∧
      (∀ N, 1 ≤ N → AntitoneOn (M N) (Set.Ioc 0 1)) ∧
      (∀ N, 1 ≤ N → ∀ u v, 0 < u → u ≤ v → v ≤ 1 →
        AbsolutelyContinuousOnInterval (M N) u v) ∧
      (∀ N, 1 ≤ N → ∀ t, (((N ^ r : ℕ) : ℝ))⁻¹ ≤ t → t ≤ 1 →
        |cesaroSubseqKernel α (fun k ↦ k ^ r) N t| ≤ M N t) ∧
      BddAbove
        ((fun N : ℕ ↦ (((N ^ r : ℕ) : ℝ))⁻¹ * M N (((N ^ r : ℕ) : ℝ))⁻¹ +
            ∫ t in (((N ^ r : ℕ) : ℝ))⁻¹..1, M N t) ''
          Set.Ici 1) := by
  let P : Polynomial ℚ := Polynomial.X ^ r
  have hP_deg : P.natDegree = r := Polynomial.natDegree_X_pow r
  have hP_lead : 0 < P.leadingCoeff := by
    rw [(Polynomial.monic_X_pow r).leadingCoeff]; exact zero_lt_one
  have ha_pos : ∀ k, 1 ≤ k → 0 < k ^ r := fun k hk ↦ pow_pos (by omega) r
  have ha_poly : ∀ᶠ k : ℕ in Filter.atTop, ((k ^ r : ℕ) : ℚ) = P.eval (k : ℚ) :=
    Filter.Eventually.of_forall fun k ↦ by
      dsimp [P]; rw [Polynomial.eval_pow, Polynomial.eval_X, Nat.cast_pow]
  simpa only [hP_deg] using
    exists_polyCesaroMajorant_package hα_pos hα_le (hP_deg.symm ▸ hr) hP_lead ha_pos ha_poly

end Papers.arxiv_2608_14008
