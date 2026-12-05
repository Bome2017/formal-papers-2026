module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin N. Huxley, Matthew C. Lettington,
   Karl Michael Schmidt, "On Divisor Function Polynomials and Dirichlet Series",
   arXiv:2610.13864 (v1), https://arxiv.org/abs/2610.13864. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Theta
public import Papers.arxiv_2610_13864.SumSystemCounting

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Papers.arxiv_2610_13864.DivisorPolynomials
import TauCeti.NumberTheory.LSeries.RiemannZeta

/-!
# Balanced Stirling Equivalence and Sum-System Convergence Abscissae

This module formalizes Equation `\eqref{enum22}` from Section 1, Theorem 5.1 (`\label{thm:equiv}`),
Remark 5.2 (`\eqref{eq:Hylock}`), and the abscissa construction and logarithmic bounds of Theorem
5.3 (`\label{thm:DN}`) from Section 5 (`\label{sec:DN}`) of Martin N. Huxley, Matthew C.
Lettington, and Karl Michael Schmidt, *On Divisor Function Polynomials and Dirichlet Series*
(`arXiv:2610.13864v1`), under standard Lean axioms.

## Main declarations

* `sum_stirlingSecond_balancedDivisor_eq_sum_nonTrivialDivisor`,
  `tsum_stirlingSecond_balancedDivisor_eq_tsum_nonTrivialDivisor`,
  `sumSystemCount_apply_eq_sum_balancedDivisor`: equivalence of the balanced and non-trivial
  divisor Stirling sums and Equation `\eqref{enum22}`.
* `strictAntiOn_riemannZeta_re_Ioi`, `existsUnique_riemannZeta_eq_div`, `sumSystemAbscissa`,
  `riemannZeta_re_lt_div_iff`: strict monotonicity of $\zeta(r)$ on $(1, \infty)$ and unique
  convergence abscissa $r_m > 1$ with $\zeta(r_m) = m / (m - 1)$ for $m \ge 2$.
* `log_sub_one_div_log_two_lt_sumSystemAbscissa`,
  `sumSystemAbscissa_lt_one_add_log_sub_one_div`, `isTheta_sumSystemAbscissa_log`: logarithmic
  bounds for $m \ge 3$ and asymptotic order $r_m = \Theta(\log m)$.

## Source correspondence

* `DIVGEN_AAS.tex` (`arXiv:2610.13864v1`):
  * Section 1, Equation `\eqref{enum22}`: `sumSystemCount_apply_eq_sum_balancedDivisor`.
  * Section 5 (`\label{sec:DN}`), Theorem 5.1 (`\label{thm:equiv}`) and Remark 5.2
    (`\eqref{eq:Hylock}`): `sum_stirlingSecond_balancedDivisor_eq_sum_nonTrivialDivisor`,
    `hasSum_stirlingSecond_balancedDivisor`, `hasSum_stirlingSecond_nonTrivialDivisor`,
    `tsum_stirlingSecond_balancedDivisor_eq_tsum_nonTrivialDivisor`.
  * Section 5, Theorem 5.3 (`\label{thm:DN}`): `riemannZeta_ofReal_im_eq_zero`,
    `riemannZeta_ofReal_eq_re`, `strictAntiOn_riemannZeta_re_Ioi`,
    `continuousOn_riemannZeta_re_Ioi`, `tendsto_riemannZeta_re_nhdsWithin_one_right`,
    `tendsto_riemannZeta_re_atTop`, `existsUnique_riemannZeta_eq_div`, `sumSystemAbscissa`,
    `one_lt_sumSystemAbscissa`, `riemannZeta_sumSystemAbscissa`,
    `riemannZeta_sumSystemAbscissa_re`, `eq_sumSystemAbscissa_of_riemannZeta_eq`,
    `riemannZeta_re_lt_div_iff`, `log_sub_one_div_log_two_lt_sumSystemAbscissa`,
    `sumSystemAbscissa_lt_one_add_log_sub_one_div`, `isTheta_sumSystemAbscissa_log`.
-/

public section

namespace Papers.arxiv_2610_13864

open ArithmeticFunction Finset Filter Nat
open scoped Topology Asymptotics zeta Moebius Omega

/-! ### Equivalence of balanced and non-trivial divisor Stirling expansions -/

section StirlingEquivalence

private def equivSubtypeOneLe : ℕ ≃ {j : ℕ // 1 ≤ j} where
  toFun k := ⟨k + 1, Nat.le_add_left 1 k⟩
  invFun j := j.1 - 1
  left_inv k := Nat.add_sub_cancel k 1
  right_inv j := Subtype.ext (Nat.sub_add_cancel j.2)

private lemma sum_Icc_one_eq_sum_range {α : Type*} [AddCommMonoid α] (N : ℕ) (f : ℕ → α) :
    ∑ L ∈ Finset.Icc 1 N, f L = ∑ k ∈ Finset.range N, f (k + 1) :=
  Finset.sum_nbij' (· - 1) (· + 1)
    (fun L hL ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hL; omega))
    (fun k hk ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩)
    (fun L hL ↦ by have := (Finset.mem_Icc.mp hL).1; omega)
    (fun _ _ ↦ rfl)
    (fun L hL ↦ congrArg f (Nat.sub_add_cancel (Finset.mem_Icc.mp hL).1).symm)

private lemma hasSum_subtype_one_le_of_vanish {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    (N : ℕ) (f : ℕ → α) (h0 : ∀ L, N < L → f L = 0) :
    HasSum (fun L : {L : ℕ // 1 ≤ L} ↦ f L.1) (∑ L ∈ Finset.Icc 1 N, f L) := by
  rw [← equivSubtypeOneLe.hasSum_iff, sum_Icc_one_eq_sum_range]
  refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
  rw [Finset.mem_range, not_lt] at hk
  exact h0 (k + 1) (Nat.lt_succ_of_le hk)

/-- For every integer $m \ge 1$ and every $n \in \mathbb{N}$, the finite Stirling sum against the
balanced divisor functions $c_L^{(-L)}(n)$ equals the shifted Stirling sum against the non-trivial
divisor functions $c_L(n)$. -/
theorem sum_stirlingSecond_balancedDivisor_eq_sum_nonTrivialDivisor {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    ∑ L ∈ Finset.Icc 1 (cardFactors n),
        (m.factorial * L.stirlingSecond m : ℤ) * balancedDivisor L n =
      ∑ L ∈ Finset.Icc 1 (cardFactors n),
        (m.factorial * (L - 1).stirlingSecond (m - 1) : ℤ) * (nonTrivialDivisor L n : ℤ) := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  simp only [Nat.add_sub_cancel]
  have hrhs :
      ∑ L ∈ Finset.Icc 1 (cardFactors n),
          ((m' + 1).factorial * (L - 1).stirlingSecond m' : ℤ) * (nonTrivialDivisor L n : ℤ) =
        ∑ k ∈ Finset.range (m' + 1),
          ((m' + 1 : ℤ) * (-1 : ℤ) ^ (m' - k) * (m'.choose k : ℤ)) *
            Polynomial.aeval (k : ℤ) (nonTrivialDivisorPoly n) := by
    have hexp : ∀ L ∈ Finset.Icc 1 (cardFactors n),
        ((m' + 1).factorial * (L - 1).stirlingSecond m' : ℤ) * (nonTrivialDivisor L n : ℤ) =
          ∑ k ∈ Finset.range (m' + 1),
            ((m' + 1 : ℤ) * (-1 : ℤ) ^ (m' - k) * (m'.choose k : ℤ)) *
              ((nonTrivialDivisor L n : ℤ) * (k : ℤ) ^ (L - 1)) := fun L _ ↦ by
      rw [Nat.factorial_succ, Nat.cast_mul, mul_assoc ((m' + 1 : ℕ) : ℤ),
        factorial_mul_stirlingSecond_eq_sum (L - 1) m', Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by push_cast; ring
    rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.mul_sum, aeval_nonTrivialDivisorPoly]
  have hshift : ∀ k : ℕ,
      Polynomial.aeval (k : ℤ) (nonTrivialDivisorPoly n) =
        Polynomial.aeval ((k : ℤ) + 1) (balancedDivisorPoly n) := fun k ↦ by
    rw [← comp_X_sub_one_nonTrivialDivisorPoly, Polynomial.aeval_comp]
    simp
  rw [hrhs]
  simp_rw [hshift, aeval_balancedDivisorPoly, Finset.mul_sum]
  rw [Finset.sum_comm]
  symm
  refine Finset.sum_congr rfl fun L hL ↦ ?_
  have hL1 : 1 ≤ L := (Finset.mem_Icc.mp hL).1
  have hL0 : L ≠ 0 := by omega
  rw [factorial_mul_stirlingSecond_eq_sum L (m' + 1), Finset.sum_range_succ' _ (m' + 1)]
  simp only [Nat.choose_zero_right, Nat.cast_zero, zero_pow hL0, mul_zero, add_zero,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have habs : ((m' + 1 : ℤ) * (m'.choose k : ℤ)) =
      (((m' + 1).choose (k + 1) : ℤ) * ((k : ℤ) + 1)) := by
    exact_mod_cast Nat.add_one_mul_choose_eq m' k
  have hpow : ((k : ℤ) + 1) * ((k : ℤ) + 1) ^ (L - 1) = ((k + 1 : ℕ) : ℤ) ^ L := by
    rw [Nat.cast_add, Nat.cast_one, ← _root_.pow_succ', Nat.sub_add_cancel hL1]
  rw [Nat.succ_sub_succ_eq_sub]
  calc
    ((m' + 1 : ℤ) * (-1 : ℤ) ^ (m' - k) * (m'.choose k : ℤ)) *
        (balancedDivisor L n * ((k : ℤ) + 1) ^ (L - 1))
      = (-1 : ℤ) ^ (m' - k) * ((m' + 1 : ℤ) * (m'.choose k : ℤ)) *
          ((k : ℤ) + 1) ^ (L - 1) * balancedDivisor L n := by ring
    _ = (-1 : ℤ) ^ (m' - k) * (((m' + 1).choose (k + 1) : ℤ) * ((k : ℤ) + 1)) *
          ((k : ℤ) + 1) ^ (L - 1) * balancedDivisor L n := by rw [habs]
    _ = (-1 : ℤ) ^ (m' - k) * ((m' + 1).choose (k + 1) : ℤ) *
          (((k : ℤ) + 1) * ((k : ℤ) + 1) ^ (L - 1)) * balancedDivisor L n := by ring
    _ = (-1 : ℤ) ^ (m' - k) * ((m' + 1).choose (k + 1) : ℤ) *
          ((k + 1 : ℕ) : ℤ) ^ L * balancedDivisor L n := by rw [hpow]

/-- **Balanced-divisor sum-system counting formula**: for every integer $m \ge 1$ and every
$n \in \mathbb{N}$, the number $\mathcal{N}_m(n)$ of non-trivial $m$-part sum systems for $n$
satisfies $\mathcal{N}_m(n) = \sum_{L=1}^{\Omega(n)} m!\,S(L, m)\,c_L^{(-L)}(n)$. -/
theorem sumSystemCount_apply_eq_sum_balancedDivisor {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    (sumSystemCount m n : ℤ) =
      ∑ L ∈ Finset.Icc 1 (cardFactors n),
        (m.factorial * L.stirlingSecond m : ℤ) * balancedDivisor L n := by
  rw [sum_stirlingSecond_balancedDivisor_eq_sum_nonTrivialDivisor hm n,
    sumSystemCount_apply_eq_sum_nonTrivialDivisor hm n, Nat.cast_sum]
  exact Finset.sum_congr rfl fun L _ ↦ by push_cast; ring

/-- For every integer $m \ge 1$ and every $n \in \mathbb{N}$, the infinite series
$\sum_{L=1}^\infty m!\,S(L, m)\,c_L^{(-L)}(n)$ converges in $\mathbb{Z}$ to $\mathcal{N}_m(n)$. -/
theorem hasSum_stirlingSecond_balancedDivisor {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    HasSum (fun L : {L : ℕ // 1 ≤ L} ↦
      (m.factorial * L.1.stirlingSecond m : ℤ) * balancedDivisor L.1 n)
      (sumSystemCount m n : ℤ) := by
  rw [sumSystemCount_apply_eq_sum_balancedDivisor hm n]
  refine hasSum_subtype_one_le_of_vanish (cardFactors n) _ fun L hL ↦ ?_
  rcases eq_or_ne n 0 with rfl | _
  · simp
  · simp [balancedDivisor_eq_zero_of_cardFactors_lt hL]

/-- For every integer $m \ge 1$ and every $n \in \mathbb{N}$, the infinite series
$\sum_{L=1}^\infty m!\,S(L - 1, m - 1)\,c_L(n)$ converges in $\mathbb{Z}$ to $\mathcal{N}_m(n)$. -/
theorem hasSum_stirlingSecond_nonTrivialDivisor {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    HasSum (fun L : {L : ℕ // 1 ≤ L} ↦
      (m.factorial * (L.1 - 1).stirlingSecond (m - 1) : ℤ) * (nonTrivialDivisor L.1 n : ℤ))
      (sumSystemCount m n : ℤ) := by
  have hsum : (sumSystemCount m n : ℤ) =
      ∑ L ∈ Finset.Icc 1 (cardFactors n),
        (m.factorial * (L - 1).stirlingSecond (m - 1) : ℤ) * (nonTrivialDivisor L n : ℤ) := by
    rw [sumSystemCount_apply_eq_sum_nonTrivialDivisor hm n, Nat.cast_sum]
    exact Finset.sum_congr rfl fun L _ ↦ by push_cast; ring
  rw [hsum]
  refine hasSum_subtype_one_le_of_vanish (cardFactors n) _ fun L hL ↦ ?_
  rcases eq_or_ne n 0 with rfl | _
  · simp
  · simp [nonTrivialDivisor_eq_zero_of_cardFactors_lt hL]

/-- Pointwise infinite-series equivalence
$\sum_{L=1}^\infty m!\,S(L, m)\,c_L^{(-L)}(n) = \sum_{L=1}^\infty m!\,S(L - 1, m - 1)\,c_L(n)$
for all $m \ge 1$ and $n \in \mathbb{N}$. -/
theorem tsum_stirlingSecond_balancedDivisor_eq_tsum_nonTrivialDivisor {m : ℕ} (hm : 1 ≤ m)
    (n : ℕ) :
    (∑' L : {L : ℕ // 1 ≤ L}, (m.factorial * L.1.stirlingSecond m : ℤ) * balancedDivisor L.1 n) =
      ∑' L : {L : ℕ // 1 ≤ L},
        (m.factorial * (L.1 - 1).stirlingSecond (m - 1) : ℤ) * (nonTrivialDivisor L.1 n : ℤ) :=
  (hasSum_stirlingSecond_balancedDivisor hm n).tsum_eq.trans
    (hasSum_stirlingSecond_nonTrivialDivisor hm n).tsum_eq.symm

end StirlingEquivalence

/-! ### Real Riemann zeta monotonicity, convergence abscissa $r_m$, and asymptotic bounds -/

section AbscissaAndBounds

/-- For real $r > 1$, the complex value $\zeta(r)$ equals its real part coerced to $\mathbb{C}$. -/
theorem riemannZeta_ofReal_eq_re {r : ℝ} (hr : 1 < r) :
    riemannZeta (r : ℂ) = ((riemannZeta (r : ℂ)).re : ℂ) := by
  have hsum := TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re hr
  have hζ : riemannZeta (r : ℂ) = ((∑' n : ℕ, ((n : ℝ) + 1) ^ (-r) : ℝ) : ℂ) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by simpa using hr), Complex.ofReal_tsum]
    congr 1 with n
    rw [Complex.ofReal_cpow (by positivity), one_div, ← Complex.cpow_neg]
    norm_cast
  rw [← hsum.tsum_eq, hζ]

/-- For real $r > 1$, the imaginary part of $\zeta(r)$ vanishes. -/
theorem riemannZeta_ofReal_im_eq_zero {r : ℝ} (hr : 1 < r) :
    (riemannZeta (r : ℂ)).im = 0 := by
  rw [riemannZeta_ofReal_eq_re hr, Complex.ofReal_im]

/-- On $(1, \infty)$, the real Riemann zeta function $r \mapsto \mathrm{Re}\,\zeta(r)$ is strictly
decreasing. -/
theorem strictAntiOn_riemannZeta_re_Ioi :
    StrictAntiOn (fun r : ℝ ↦ (riemannZeta (r : ℂ)).re) (Set.Ioi (1 : ℝ)) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  simp only [Set.mem_Ioi] at hr₁ hr₂
  have hs₁ := TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re hr₁
  have hs₂ := TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re hr₂
  have hdiff := hs₁.sub hs₂
  have hnonneg : ∀ n : ℕ, 0 ≤ ((n : ℝ) + 1) ^ (-r₁) - ((n : ℝ) + 1) ^ (-r₂) := fun n ↦
    sub_nonneg.mpr (Real.rpow_le_rpow_of_exponent_le (by linarith) (neg_le_neg hlt.le))
  have hterm1 : 0 < (((1 : ℕ) : ℝ) + 1) ^ (-r₁) - (((1 : ℕ) : ℝ) + 1) ^ (-r₂) :=
    sub_pos.mpr (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (neg_lt_neg hlt))
  have hpos : 0 < (riemannZeta (r₁ : ℂ)).re - (riemannZeta (r₂ : ℂ)).re :=
    lt_of_lt_of_le hterm1 (hdiff.tsum_eq ▸ hdiff.summable.le_tsum 1 fun k _ ↦ hnonneg k)
  linarith

/-- On $(1, \infty)$, the real Riemann zeta function $r \mapsto \mathrm{Re}\,\zeta(r)$ is
continuous. -/
theorem continuousOn_riemannZeta_re_Ioi :
    ContinuousOn (fun r : ℝ ↦ (riemannZeta (r : ℂ)).re) (Set.Ioi (1 : ℝ)) := by
  intro r hr
  simp only [Set.mem_Ioi] at hr
  have hne : (r : ℂ) ≠ 1 := by exact_mod_cast hr.ne'
  exact (Complex.continuous_re.continuousAt.comp
    ((differentiableAt_riemannZeta hne).continuousAt.comp
      Complex.continuous_ofReal.continuousAt)).continuousWithinAt

/-- Right-hand pole divergence $\lim_{r \to 1^+} \mathrm{Re}\,\zeta(r) = +\infty$. -/
theorem tendsto_riemannZeta_re_nhdsWithin_one_right :
    Tendsto (fun r : ℝ ↦ (riemannZeta (r : ℂ)).re) (𝓝[>] (1 : ℝ)) atTop := by
  have hmap : Tendsto (fun r : ℝ ↦ (r : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_nhdsWithin_of_forall fun r hr ↦ ?_⟩
    · have hcont : Tendsto (fun r : ℝ ↦ (r : ℂ)) (𝓝 (1 : ℝ)) (𝓝 ((1 : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.continuousAt.tendsto
      simpa using hcont.mono_left nhdsWithin_le_nhds
    · simp only [Set.mem_compl_singleton_iff]
      exact_mod_cast (Set.mem_Ioi.mp hr).ne'
  have hres : Tendsto (fun r : ℝ ↦ (r - 1) * (riemannZeta (r : ℂ)).re) (𝓝[>] (1 : ℝ)) (𝓝 1) := by
    have h1 := (Complex.continuous_re.continuousAt.tendsto.comp
      (riemannZeta_residue_one.comp hmap))
    refine h1.congr' (eventually_nhdsWithin_of_forall fun r hr ↦ ?_)
    change (((r : ℂ) - 1) * riemannZeta (r : ℂ)).re = _
    rw [riemannZeta_ofReal_eq_re (Set.mem_Ioi.mp hr)]
    norm_cast
  have hinv : Tendsto (fun r : ℝ ↦ (r - 1)⁻¹) (𝓝[>] (1 : ℝ)) atTop := by
    have hsub : Tendsto (fun r : ℝ ↦ r - 1) (𝓝[>] (1 : ℝ)) (𝓝[>] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_nhdsWithin_of_forall fun r hr ↦ ?_⟩
      · have hcont : Tendsto (fun r : ℝ ↦ r - (1 : ℝ)) (𝓝 (1 : ℝ)) (𝓝 ((1 : ℝ) - 1)) :=
          (continuous_id.sub continuous_const).tendsto (1 : ℝ)
        simpa using hcont.mono_left nhdsWithin_le_nhds
      · exact Set.mem_Ioi.mpr (sub_pos.mpr (Set.mem_Ioi.mp hr))
    exact tendsto_inv_nhdsGT_zero.comp hsub
  exact (Tendsto.pos_mul_atTop zero_lt_one hres hinv).congr'
    (eventually_nhdsWithin_of_forall fun r hr ↦ by
      have hne : r - 1 ≠ 0 := sub_ne_zero.mpr (Set.mem_Ioi.mp hr).ne'
      field_simp [hne])

/-- Horizontal asymptote $\lim_{r \to +\infty} \mathrm{Re}\,\zeta(r) = 1$. -/
theorem tendsto_riemannZeta_re_atTop :
    Tendsto (fun r : ℝ ↦ (riemannZeta (r : ℂ)).re) atTop (𝓝 1) := by
  have hs2 := (hasSum_nat_add_iff' 1).mpr (TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re
    (s := 2) one_lt_two)
  simp only [Finset.sum_range_one, CharP.cast_eq_zero, zero_add, Real.one_rpow] at hs2
  set C : ℝ := (riemannZeta (2 : ℂ)).re - 1
  have hlo : ∀ᶠ r : ℝ in atTop, 0 ≤ (riemannZeta (r : ℂ)).re - 1 := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with r hr
    have hsr := TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re hr
    have h0 := hsr.summable.le_tsum 0 fun k _ ↦ by positivity
    have h1 : 1 ≤ (riemannZeta (r : ℂ)).re := by simpa [hsr.tsum_eq] using h0
    linarith
  have hhi : ∀ᶠ r : ℝ in atTop, (riemannZeta (r : ℂ)).re - 1 ≤ C * (2 : ℝ) ^ (2 - r) := by
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with r hr
    have hsr := (hasSum_nat_add_iff' 1).mpr (TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re
      (lt_of_lt_of_le one_lt_two hr))
    simp only [Finset.sum_range_one, CharP.cast_eq_zero, zero_add, Real.one_rpow] at hsr
    have hmaj : HasSum (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) + 1) ^ (-2 : ℝ) * (2 : ℝ) ^ (2 - r))
        (C * (2 : ℝ) ^ (2 - r)) := hs2.mul_right _
    rw [← hsr.tsum_eq, ← hmaj.tsum_eq]
    refine hsr.summable.tsum_le_tsum (fun n ↦ ?_) hmaj.summable
    have hn_cast : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hb : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
    have hexp : 0 < ((n + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
    have hsplit : (((n + 1 : ℕ) : ℝ) + 1) ^ (-r) =
        (((n + 1 : ℕ) : ℝ) + 1) ^ (-2 : ℝ) * (((n + 1 : ℕ) : ℝ) + 1) ^ (2 - r) := by
      rw [← Real.rpow_add hexp]; congr 1; ring
    rw [hsplit]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hexp.le _)
    exact Real.rpow_le_rpow_of_nonpos zero_lt_two hb (by linarith)
  have htend_zero : Tendsto (fun r : ℝ ↦ C * (2 : ℝ) ^ (2 - r)) atTop (𝓝 0) := by
    have hlin : Tendsto (fun r : ℝ ↦ Real.log 2 * (2 - r)) atTop atBot := by
      have h1 : Tendsto (fun r : ℝ ↦ (2 : ℝ) + -r) atTop atBot :=
        tendsto_atBot_add_const_left atTop 2 tendsto_neg_atTop_atBot
      have h2 := Tendsto.const_mul_atBot (Real.log_pos one_lt_two) h1
      exact h2.congr fun r ↦ by ring
    have hpow : Tendsto (fun r : ℝ ↦ (2 : ℝ) ^ (2 - r)) atTop (𝓝 0) :=
      (Real.tendsto_exp_atBot.comp hlin).congr fun r ↦
        (Real.rpow_def_of_pos zero_lt_two (2 - r)).symm
    simpa using hpow.const_mul C
  have hsub := squeeze_zero' hlo hhi htend_zero
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hsub

/-- For every integer $m \ge 2$, there exists a unique real number $r > 1$ satisfying
$\zeta(r) = m / (m - 1)$. -/
theorem existsUnique_riemannZeta_eq_div {m : ℕ} (hm : 2 ≤ m) :
    ∃! r : ℝ, 1 < r ∧ riemannZeta (r : ℂ) = (m : ℂ) / ((m : ℂ) - 1) := by
  set y : ℝ := (m : ℝ) / ((m : ℝ) - 1)
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm
    linarith
  have hy1 : 1 < y := by
    rw [show y = 1 + 1 / ((m : ℝ) - 1) by simp [y]; field_simp; ring]
    linarith [one_div_pos.mpr hm1_pos]
  have htop : ∀ᶠ r : ℝ in 𝓝[>] (1 : ℝ), y < (riemannZeta (r : ℂ)).re :=
    tendsto_riemannZeta_re_nhdsWithin_one_right.eventually_gt_atTop y
  obtain ⟨a, ha_gt, hay⟩ : ∃ a : ℝ, 1 < a ∧ y < (riemannZeta (a : ℂ)).re := by
    rcases (htop.and self_mem_nhdsWithin).exists with ⟨a, hay, ha1⟩
    exact ⟨a, Set.mem_Ioi.mp ha1, hay⟩
  have hbot : ∀ᶠ r : ℝ in atTop, (riemannZeta (r : ℂ)).re < y :=
    tendsto_riemannZeta_re_atTop.eventually (gt_mem_nhds hy1)
  obtain ⟨b, hab, hby⟩ : ∃ b : ℝ, a ≤ b ∧ (riemannZeta (b : ℂ)).re < y := by
    rcases (hbot.and (eventually_ge_atTop a)).exists with ⟨b, hby, hab⟩
    exact ⟨b, hab, hby⟩
  have hcont : ContinuousOn (fun r : ℝ ↦ (riemannZeta (r : ℂ)).re) (Set.Icc a b) :=
    continuousOn_riemannZeta_re_Ioi.mono fun x hx ↦ Set.mem_Ioi.mpr (lt_of_lt_of_le ha_gt hx.1)
  have hmem : y ∈ Set.Icc ((riemannZeta (b : ℂ)).re) ((riemannZeta (a : ℂ)).re) :=
    ⟨hby.le, hay.le⟩
  obtain ⟨r, hr_ab, hry⟩ := intermediate_value_Icc' hab hcont hmem
  have hr1 : 1 < r := lt_of_lt_of_le ha_gt hr_ab.1
  have hrζ : riemannZeta (r : ℂ) = (m : ℂ) / ((m : ℂ) - 1) := by
    change (riemannZeta (r : ℂ)).re = y at hry
    rw [riemannZeta_ofReal_eq_re hr1, hry]
    simp [y]
  refine ⟨r, ⟨hr1, hrζ⟩, fun r' ⟨hr'1, hr'ζ⟩ ↦ ?_⟩
  have hre' : (riemannZeta (r' : ℂ)).re = (riemannZeta (r : ℂ)).re := by
    have h1 := congrArg Complex.re hr'ζ
    have h2 := congrArg Complex.re hrζ
    exact h1.trans h2.symm
  exact strictAntiOn_riemannZeta_re_Ioi.injOn hr'1 hr1 hre'

/-- The real abscissa $r_m$ solving $\zeta(r_m) = m / (m - 1)$ on $(1, \infty)$ for $m \ge 2$,
defaulting to $1$ for $m < 2$. -/
noncomputable def sumSystemAbscissa (m : ℕ) : ℝ :=
  if hm : 2 ≤ m then (existsUnique_riemannZeta_eq_div hm).choose else 1

/-- Definitional unfolding of `sumSystemAbscissa`. -/
theorem sumSystemAbscissa_def (m : ℕ) :
    sumSystemAbscissa m =
      if hm : 2 ≤ m then (existsUnique_riemannZeta_eq_div hm).choose else 1 := by rfl

@[simp]
theorem sumSystemAbscissa_of_lt_two {m : ℕ} (hm : m < 2) : sumSystemAbscissa m = 1 :=
  dite_eq_right_iff.mpr fun h ↦ absurd hm (not_lt.mpr h)

/-- For every integer $m \ge 2$, the abscissa $r_m$ satisfies $1 < r_m$. -/
theorem one_lt_sumSystemAbscissa {m : ℕ} (hm : 2 ≤ m) : 1 < sumSystemAbscissa m := by
  rw [sumSystemAbscissa_def, dite_eq_left hm]
  exact (existsUnique_riemannZeta_eq_div hm).choose_spec.1.1

/-- For every integer $m \ge 2$, $\zeta(r_m) = m / (m - 1)$ in $\mathbb{C}$. -/
theorem riemannZeta_sumSystemAbscissa {m : ℕ} (hm : 2 ≤ m) :
    riemannZeta (sumSystemAbscissa m : ℂ) = (m : ℂ) / ((m : ℂ) - 1) := by
  rw [sumSystemAbscissa_def, dite_eq_left hm]
  exact (existsUnique_riemannZeta_eq_div hm).choose_spec.1.2

/-- For every integer $m \ge 2$, $\mathrm{Re}\,\zeta(r_m) = m / (m - 1)$ in $\mathbb{R}$. -/
theorem riemannZeta_sumSystemAbscissa_re {m : ℕ} (hm : 2 ≤ m) :
    (riemannZeta (sumSystemAbscissa m : ℂ)).re = (m : ℝ) / ((m : ℝ) - 1) := by
  have h := congrArg Complex.re (riemannZeta_sumSystemAbscissa hm)
  rwa [show ((m : ℂ) / ((m : ℂ) - 1)).re = (m : ℝ) / ((m : ℝ) - 1) by norm_cast] at h

/-- Uniqueness of `sumSystemAbscissa`: any real $r > 1$ with
$\zeta(r) = m / (m - 1)$ ($m \ge 2$) equals $r_m$. -/
theorem eq_sumSystemAbscissa_of_riemannZeta_eq {m : ℕ} (hm : 2 ≤ m) {r : ℝ} (hr : 1 < r)
    (hζ : riemannZeta (r : ℂ) = (m : ℂ) / ((m : ℂ) - 1)) :
    r = sumSystemAbscissa m := by
  rw [sumSystemAbscissa_def, dite_eq_left hm]
  exact (existsUnique_riemannZeta_eq_div hm).choose_spec.2 r ⟨hr, hζ⟩

/-- Order characterization of `sumSystemAbscissa`: for $m \ge 2$ and $r > 1$,
$\mathrm{Re}\,\zeta(r) < m / (m - 1)$ holds if and only if $r_m < r$. -/
theorem riemannZeta_re_lt_div_iff {m : ℕ} (hm : 2 ≤ m) {r : ℝ} (hr : 1 < r) :
    (riemannZeta (r : ℂ)).re < (m : ℝ) / ((m : ℝ) - 1) ↔ sumSystemAbscissa m < r := by
  rw [← riemannZeta_sumSystemAbscissa_re hm]
  exact strictAntiOn_riemannZeta_re_Ioi.lt_iff_gt hr (one_lt_sumSystemAbscissa hm)

private lemma rpow_neg_le_integral_unit_centered {r : ℝ} (hr : 1 < r) {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) ^ (-r) ≤
      (((n : ℝ) - 1 / 2) ^ (1 - r) - ((n : ℝ) + 1 / 2) ^ (1 - r)) / (r - 1) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlo_pos : (0 : ℝ) < (n : ℝ) - 1 / 2 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    linarith
  set g : ℝ → ℝ := fun t ↦ t ^ (-r) - ((n : ℝ) ^ (-r) - r * (n : ℝ) ^ (-r - 1) * (t - n))
  have hderiv : ∀ t : ℝ, 0 < t →
      HasDerivAt g (-r * t ^ (-r - 1) + r * (n : ℝ) ^ (-r - 1)) t := fun t ht ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ x ^ (-r)) (-r * t ^ (-r - 1)) t := by
      simpa using Real.hasDerivAt_rpow_const (x := t) (p := -r) (Or.inl ht.ne')
    have h2 : HasDerivAt (fun x : ℝ ↦ (n : ℝ) ^ (-r) - r * (n : ℝ) ^ (-r - 1) * (x - n))
        (-(r * (n : ℝ) ^ (-r - 1))) t := by
      have hlin := ((hasDerivAt_id t).sub_const (n : ℝ)).const_mul (r * (n : ℝ) ^ (-r - 1))
      simpa using (hasDerivAt_const t ((n : ℝ) ^ (-r))).fun_sub hlin
    convert h1.fun_sub h2 using 1
    ring
  have hgn : g (n : ℝ) = 0 := by simp [g]
  have hg_nonneg : ∀ t ∈ Set.Icc ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2), 0 ≤ g t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hlo_pos ht.1
    rcases le_total t (n : ℝ) with htn | hnt
    · have hant : AntitoneOn g (Set.Icc t (n : ℝ)) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t (n : ℝ))
          (fun x hx ↦ (hderiv x (lt_of_lt_of_le ht_pos hx.1)).continuousAt.continuousWithinAt)
          (fun x hx ↦ (hderiv x (lt_of_lt_of_le ht_pos (interior_subset hx).1)).hasDerivWithinAt)
          fun x hx ↦ ?_
        have hx' := interior_subset hx
        have hpow : (n : ℝ) ^ (-r - 1) ≤ x ^ (-r - 1) :=
          Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le ht_pos hx'.1) hx'.2 (by linarith)
        nlinarith
      have := hant ⟨le_rfl, htn⟩ ⟨htn, le_rfl⟩ htn
      linarith [hgn]
    · have hmono : MonotoneOn g (Set.Icc (n : ℝ) t) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (n : ℝ) t)
          (fun x hx ↦ (hderiv x (lt_of_lt_of_le hn_pos hx.1)).continuousAt.continuousWithinAt)
          (fun x hx ↦ (hderiv x (lt_of_lt_of_le hn_pos (interior_subset hx).1)).hasDerivWithinAt)
          fun x hx ↦ ?_
        have hx' := interior_subset hx
        have hpow : x ^ (-r - 1) ≤ (n : ℝ) ^ (-r - 1) :=
          Real.rpow_le_rpow_of_nonpos hn_pos hx'.1 (by linarith)
        nlinarith
      have := hmono ⟨le_rfl, hnt⟩ ⟨hnt, le_rfl⟩ hnt
      linarith [hgn]
  have hint_lin : IntervalIntegrable
      (fun t : ℝ ↦ (n : ℝ) ^ (-r) - r * (n : ℝ) ^ (-r - 1) * (t - n)) MeasureTheory.volume
      ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2) :=
    Continuous.intervalIntegrable (by continuity) _ _
  have hint_rpow : IntervalIntegrable (fun t : ℝ ↦ t ^ (-r)) MeasureTheory.volume
      ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2) := by
    refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
    rw [Set.uIcc_of_le (by linarith)] at ht
    exact (Real.continuousAt_rpow_const t (-r)
      (Or.inl (lt_of_lt_of_le hlo_pos ht.1).ne')).continuousWithinAt
  have hle_int := intervalIntegral.integral_mono_on (by linarith) hint_lin hint_rpow
    fun t ht ↦ by linarith [hg_nonneg t ht]
  have heval_lin : (∫ t in ((n : ℝ) - 1 / 2)..((n : ℝ) + 1 / 2),
      ((n : ℝ) ^ (-r) - r * (n : ℝ) ^ (-r - 1) * (t - n))) = (n : ℝ) ^ (-r) := by
    have hd : ∀ t ∈ Set.uIcc ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2),
        HasDerivAt (fun x : ℝ ↦ (n : ℝ) ^ (-r) * x -
          r * (n : ℝ) ^ (-r - 1) * ((x - n) ^ 2 / 2))
          ((n : ℝ) ^ (-r) - r * (n : ℝ) ^ (-r - 1) * (t - n)) t := fun t _ ↦ by
      have hsq : HasDerivAt (fun x : ℝ ↦ (x - (n : ℝ)) ^ 2 / 2) (t - n) t := by
        simpa using (((hasDerivAt_id t).sub_const (n : ℝ)).pow 2).div_const 2
      have h1 : HasDerivAt (fun x : ℝ ↦ (n : ℝ) ^ (-r) * x) ((n : ℝ) ^ (-r)) t := by
        simpa using (hasDerivAt_id t).const_mul ((n : ℝ) ^ (-r))
      exact h1.fun_sub (hsq.const_mul (r * (n : ℝ) ^ (-r - 1)))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_lin]
    ring
  have heval_rpow : (∫ t in ((n : ℝ) - 1 / 2)..((n : ℝ) + 1 / 2), t ^ (-r)) =
      (((n : ℝ) - 1 / 2) ^ (1 - r) - ((n : ℝ) + 1 / 2) ^ (1 - r)) / (r - 1) := by
    have hr1 : 1 - r ≠ 0 := by linarith
    have hd : ∀ t ∈ Set.uIcc ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2),
        HasDerivAt (fun x : ℝ ↦ x ^ (1 - r) / (1 - r)) (t ^ (-r)) t := fun t ht ↦ by
      rw [Set.uIcc_of_le (by linarith)] at ht
      have ht0 : t ≠ 0 := (lt_of_lt_of_le hlo_pos ht.1).ne'
      convert (Real.hasDerivAt_rpow_const (x := t) (p := 1 - r) (Or.inl ht0)).div_const (1 - r)
        using 1
      rw [show 1 - r - 1 = -r by ring, mul_div_cancel_left₀ _ hr1]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_rpow]
    have hr' : r - 1 ≠ 0 := by linarith
    field_simp [hr1, hr']
    ring
  rwa [heval_lin, heval_rpow] at hle_int

private lemma riemannZeta_re_le_one_add_three_halves_rpow {r : ℝ} (hr : 1 < r) :
    (riemannZeta (r : ℂ)).re ≤ 1 + (3 / 2 : ℝ) ^ (1 - r) / (r - 1) := by
  have hsr := (hasSum_nat_add_iff' 1).mpr (TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re hr)
  simp only [Finset.sum_range_one, CharP.cast_eq_zero, zero_add, Real.one_rpow] at hsr
  have hpart : ∀ N : ℕ,
      ∑ k ∈ Finset.range N, (((k + 1 : ℕ) : ℝ) + 1) ^ (-r) ≤
        (3 / 2 : ℝ) ^ (1 - r) / (r - 1) := fun N ↦ by
    have hstep : ∑ k ∈ Finset.range N, (((k + 1 : ℕ) : ℝ) + 1) ^ (-r) ≤
        ∑ k ∈ Finset.range N,
          ((((k : ℝ) + 3 / 2) ^ (1 - r) - (((k + 1 : ℕ) : ℝ) + 3 / 2) ^ (1 - r)) / (r - 1)) := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have h := rpow_neg_le_integral_unit_centered hr (n := k + 2) (by omega)
      have hc1 : ((k + 2 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      have hc2 : ((k + 2 : ℕ) : ℝ) - 1 / 2 = (k : ℝ) + 3 / 2 := by push_cast; ring
      have hc3 : ((k + 2 : ℕ) : ℝ) + 1 / 2 = ((k + 1 : ℕ) : ℝ) + 3 / 2 := by push_cast; ring
      rwa [hc2, hc3, hc1] at h
    have htel : ∑ k ∈ Finset.range N,
          ((((k : ℝ) + 3 / 2) ^ (1 - r) - (((k + 1 : ℕ) : ℝ) + 3 / 2) ^ (1 - r)) / (r - 1)) =
        (3 / 2 : ℝ) ^ (1 - r) / (r - 1) - ((N : ℝ) + 3 / 2) ^ (1 - r) / (r - 1) := by
      simpa [sub_div] using
        Finset.sum_range_sub' (fun k : ℕ ↦ ((k : ℝ) + 3 / 2) ^ (1 - r) / (r - 1)) N
    have hpos_end : 0 ≤ ((N : ℝ) + 3 / 2) ^ (1 - r) / (r - 1) :=
      div_nonneg (Real.rpow_nonneg (by positivity) _) (by linarith)
    linarith
  have htsum : (∑' k : ℕ, (((k + 1 : ℕ) : ℝ) + 1) ^ (-r)) ≤ (3 / 2 : ℝ) ^ (1 - r) / (r - 1) :=
    hsr.summable.tsum_le_of_sum_range_le hpart
  linarith [hsr.tsum_eq]

/-- Lower bound $\log(m - 1) / \log 2 < r_m$ for all integers $m \ge 3$. -/
theorem log_sub_one_div_log_two_lt_sumSystemAbscissa {m : ℕ} (hm : 3 ≤ m) :
    Real.log ((m : ℝ) - 1) / Real.log 2 < sumSystemAbscissa m := by
  set r := sumSystemAbscissa m
  have hm2 : 2 ≤ m := by omega
  have hr : 1 < r := one_lt_sumSystemAbscissa hm2
  have hsr := TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re hr
  have hsum3 : ∑ k ∈ Finset.range 3, ((k : ℝ) + 1) ^ (-r) ≤ (riemannZeta (r : ℂ)).re := by
    rw [← hsr.tsum_eq]
    exact hsr.summable.sum_le_tsum (Finset.range 3) fun k _ ↦ by positivity
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, CharP.cast_eq_zero, zero_add,
    Real.one_rpow, Nat.cast_one, Nat.cast_ofNat] at hsum3
  norm_num at hsum3
  have h3pos : (0 : ℝ) < (3 : ℝ) ^ (-r) := by positivity
  have hζeq : (riemannZeta (r : ℂ)).re = (m : ℝ) / ((m : ℝ) - 1) :=
    riemannZeta_sumSystemAbscissa_re hm2
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm
    linarith
  have hdiv : (m : ℝ) / ((m : ℝ) - 1) = 1 + 1 / ((m : ℝ) - 1) := by field_simp; ring
  have h2lt : (2 : ℝ) ^ (-r) < 1 / ((m : ℝ) - 1) := by linarith
  norm_num at h2lt
  have h2r_pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
  have hm_lt_2r : (m : ℝ) - 1 < (2 : ℝ) ^ r := by
    rw [Real.rpow_neg zero_le_two] at h2lt
    exact (inv_lt_inv₀ h2r_pos hm1_pos).mp (by simpa [one_div] using h2lt)
  have hlog : Real.log ((m : ℝ) - 1) < r * Real.log 2 := by
    have := Real.log_lt_log hm1_pos hm_lt_2r
    rwa [Real.log_rpow zero_lt_two] at this
  exact (div_lt_iff₀ (Real.log_pos one_lt_two)).mpr hlog

/-- Upper bound $r_m < 1 + \log(m - 1) / \log(3 / 2)$ for all integers $m \ge 3$. -/
theorem sumSystemAbscissa_lt_one_add_log_sub_one_div {m : ℕ} (hm : 3 ≤ m) :
    sumSystemAbscissa m < 1 + Real.log ((m : ℝ) - 1) / Real.log (3 / 2) := by
  have hm2 : 2 ≤ m := by omega
  have hm_cast : (3 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm
  have hm1_ge : (2 : ℝ) ≤ (m : ℝ) - 1 := by linarith
  have hlog32_pos : 0 < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num)
  have hlog_gt : Real.log (3 / 2 : ℝ) < Real.log ((m : ℝ) - 1) :=
    Real.log_lt_log (by norm_num) (by linarith)
  set r₀ : ℝ := 1 + Real.log ((m : ℝ) - 1) / Real.log (3 / 2)
  have hr₀_gt_two : 2 < r₀ := by
    have : 1 < Real.log ((m : ℝ) - 1) / Real.log (3 / 2) :=
      (one_lt_div hlog32_pos).mpr hlog_gt
    linarith
  rw [← riemannZeta_re_lt_div_iff hm2 (by linarith)]
  have hle := riemannZeta_re_le_one_add_three_halves_rpow (r := r₀) (by linarith)
  have hrpow : (3 / 2 : ℝ) ^ (1 - r₀) = ((m : ℝ) - 1)⁻¹ := by
    have hexp : 1 - r₀ = -Real.log ((m : ℝ) - 1) / Real.log (3 / 2) := by
      simp [r₀]; ring
    rw [hexp, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3 / 2),
      show Real.log (3 / 2 : ℝ) * (-Real.log ((m : ℝ) - 1) / Real.log (3 / 2)) =
        -Real.log ((m : ℝ) - 1) by field_simp [hlog32_pos.ne'],
      Real.exp_neg, Real.exp_log (by linarith)]
  rw [hrpow] at hle
  have hstrict : ((m : ℝ) - 1)⁻¹ / (r₀ - 1) < 1 / ((m : ℝ) - 1) := by
    rw [div_lt_iff₀ (by linarith), one_div]
    exact lt_mul_of_one_lt_right (inv_pos.mpr (by linarith)) (by linarith)
  have hdiv : (m : ℝ) / ((m : ℝ) - 1) = 1 + 1 / ((m : ℝ) - 1) := by
    have : (m : ℝ) - 1 ≠ 0 := by linarith
    field_simp [this]; ring
  linarith

/-- The sum-system convergence abscissa satisfies $r_m = \Theta(\log m)$ as $m \to \infty$. -/
theorem isTheta_sumSystemAbscissa_log :
    (fun m : ℕ ↦ sumSystemAbscissa m) =Θ[atTop] (fun m : ℕ ↦ Real.log (m : ℝ)) := by
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos one_lt_two
  have hlog3 : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num)
  have hlog32 : 0 < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num)
  refine ⟨Asymptotics.isBigO_iff.mpr ⟨1 / Real.log 3 + 1 / Real.log (3 / 2), ?_⟩,
    Asymptotics.isBigO_iff.mpr ⟨2 * Real.log 2, ?_⟩⟩
  · filter_upwards [eventually_ge_atTop 3] with m hm
    have hm_cast : (3 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm
    have hr_pos : 0 < sumSystemAbscissa m :=
      lt_trans zero_lt_one (one_lt_sumSystemAbscissa (by omega))
    have hlm_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by linarith)
    have hlog_ge : Real.log (3 : ℝ) ≤ Real.log (m : ℝ) := Real.log_le_log (by norm_num) hm_cast
    have h1_le : 1 ≤ (1 / Real.log 3) * Real.log (m : ℝ) := by
      have := (div_le_div_iff_of_pos_right hlog3).mpr hlog_ge
      rwa [div_self hlog3.ne', ← one_div_mul_eq_div] at this
    have hlog_le : Real.log ((m : ℝ) - 1) ≤ Real.log (m : ℝ) :=
      Real.log_le_log (by linarith) (by linarith)
    have h2_le : Real.log ((m : ℝ) - 1) / Real.log (3 / 2) ≤
        (1 / Real.log (3 / 2)) * Real.log (m : ℝ) := by
      rw [one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right hlog_le hlog32.le
    have hub := (sumSystemAbscissa_lt_one_add_log_sub_one_div hm).le
    rw [Real.norm_of_nonneg hr_pos.le, Real.norm_of_nonneg hlm_pos.le, add_mul]
    linarith
  · filter_upwards [eventually_ge_atTop 3] with m hm
    have hm_cast : (3 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm
    have hr_pos : 0 < sumSystemAbscissa m :=
      lt_trans zero_lt_one (one_lt_sumSystemAbscissa (by omega))
    have hlm_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by linarith)
    have hsq : (m : ℝ) ≤ ((m : ℝ) - 1) ^ 2 := by nlinarith
    have h2log : Real.log (m : ℝ) ≤ 2 * Real.log ((m : ℝ) - 1) := by
      have h := Real.log_le_log (by linarith) hsq
      rwa [Real.log_pow, Nat.cast_ofNat] at h
    have hlb := (log_sub_one_div_log_two_lt_sumSystemAbscissa hm).le
    have hdiv_ge := (div_le_iff₀ hlog2).mp hlb
    rw [Real.norm_of_nonneg hlm_pos.le, Real.norm_of_nonneg hr_pos.le]
    linarith

end AbscissaAndBounds


end Papers.arxiv_2610_13864
