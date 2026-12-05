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

public import Papers.arxiv_2610_13864.SumSystemAbscissa

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.NumberTheory.LSeries.SumCoeff
import TauCeti.NumberTheory.LSeries.RiemannZeta

/-!
# Complex Dirichlet Series of Sum-System Counts and Partial Summation

This module formalizes the complex Dirichlet series of $\mathcal{N}_m$ in Theorem 5.3
(`\label{thm:DN}`, `\eqref{eq:DN}`) and the partial-summation integral identity for $\zeta(s)$ in
Remark 5.4 from Section 5 (`\label{sec:DN}`) of Martin N. Huxley, Matthew C. Lettington, and Karl
Michael Schmidt, *On Divisor Function Polynomials and Dirichlet Series* (`arXiv:2610.13864v1`),
under standard Lean axioms.

## Main declarations

* `LSeriesSummable_sumSystemCount_of_riemannZeta_re_lt`,
  `hasSum_LSeries_sumSystemCount_of_riemannZeta_re_lt`,
  `LSeries_sumSystemCount_of_riemannZeta_re_lt`: Dirichlet series of $\mathcal{N}_m$ under
  $\mathrm{Re}\,\zeta(\mathrm{Re}(s)) < m / (m - 1)$.
* `LSeriesSummable_sumSystemCount`, `hasSum_LSeries_sumSystemCount`, `LSeries_sumSystemCount`:
  Dirichlet series $L(\mathcal{N}_m, s) = \sum_{L=1}^\infty m!\,S(L - 1, m - 1)\,(\zeta(s) - 1)^L$
  on the half-plane $\mathrm{Re}(s) > r_m$ for $m \ge 2$.
* `riemannZeta_eq_div_add_mul_integral`, `riemannZeta_re_eq_div_add_mul_integral`:
  $\zeta(s) = s / (s - 1) + s \int_1^\infty (\lfloor t \rfloor - t)\,t^{-s - 1}\,\mathrm{d}t$ for
  $\mathrm{Re}(s) > 1$.

## Source correspondence

* `DIVGEN_AAS.tex` (`arXiv:2610.13864v1`), Section 5
  (`\label{sec:DN}`):
  * Theorem 5.3 (`\label{thm:DN}`, `\eqref{eq:DN}`):
    `LSeriesSummable_sumSystemCount_of_riemannZeta_re_lt`,
    `hasSum_LSeries_sumSystemCount_of_riemannZeta_re_lt`,
    `LSeries_sumSystemCount_of_riemannZeta_re_lt`, `LSeriesSummable_sumSystemCount`,
    `hasSum_LSeries_sumSystemCount`, `LSeries_sumSystemCount`.
  * Remark 5.4: `riemannZeta_eq_div_add_mul_integral`, `riemannZeta_re_eq_div_add_mul_integral`.
-/

public section

namespace Papers.arxiv_2610_13864

open ArithmeticFunction Finset Filter Nat
open scoped Topology Asymptotics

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

/-! ### Complex Dirichlet series of $\mathcal{N}_m$ and zeta partial-summation integral -/

section DirichletSeriesAndIntegral

open scoped LSeries.notation

private lemma norm_term_nonTrivialDivisor_eq_re (j : ℕ) (s : ℂ) (n : ℕ) :
    ‖LSeries.term ↗(nonTrivialDivisor j) s n‖ =
      (LSeries.term ↗(nonTrivialDivisor j) (s.re : ℂ) n).re := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · rw [LSeries.term_of_ne_zero hn0, LSeries.term_of_ne_zero hn0, norm_div,
      Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn0), Complex.norm_natCast,
      show ((n : ℂ) ^ (s.re : ℂ)) = (((n : ℝ) ^ s.re : ℝ) : ℂ) by
        rw [Complex.ofReal_cpow (Nat.cast_nonneg n)]; simp,
      ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re]

private lemma riemannZeta_re_gt_one {r : ℝ} (hr : 1 < r) : 1 < (riemannZeta (r : ℂ)).re := by
  have hsr := TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re hr
  have hsum2 : ∑ k ∈ Finset.range 2, ((k : ℝ) + 1) ^ (-r) ≤ (riemannZeta (r : ℂ)).re := by
    rw [← hsr.tsum_eq]
    exact hsr.summable.sum_le_tsum (Finset.range 2) fun k _ ↦ by positivity
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, CharP.cast_eq_zero, zero_add,
    Real.one_rpow, Nat.cast_one] at hsum2
  have hpos : (0 : ℝ) < ((1 : ℝ) + 1) ^ (-r) := by positivity
  linarith

private lemma hasSum_and_summable_sumSystemCount {m : ℕ} (hm : 2 ≤ m) {s : ℂ} (hs : 1 < s.re)
    (hζ : (riemannZeta (s.re : ℂ)).re < (m : ℝ) / ((m : ℝ) - 1)) :
    LSeriesSummable ↗(sumSystemCount m) s ∧
      HasSum (fun j : {j : ℕ // 1 ≤ j} ↦
        (m.factorial * (j.1 - 1).stirlingSecond (m - 1) : ℂ) * (riemannZeta s - 1) ^ j.1)
        (LSeries ↗(sumSystemCount m) s) := by
  let F : ℕ → ℕ → ℂ := fun k n ↦
    (m.factorial * k.stirlingSecond (m - 1) : ℂ) *
      LSeries.term ↗(nonTrivialDivisor (k + 1)) s n
  set z_re : ℝ := (riemannZeta (s.re : ℂ)).re - 1
  have hz_pos : 0 < z_re := sub_pos.mpr (riemannZeta_re_gt_one hs)
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm
    linarith
  have hprod_lt : ((m : ℝ) - 1) * z_re < 1 := by
    have hdiv : (m : ℝ) / ((m : ℝ) - 1) - 1 = 1 / ((m : ℝ) - 1) := by field_simp; ring
    have hz_lt : z_re < 1 / ((m : ℝ) - 1) := by dsimp [z_re]; linarith
    calc
      ((m : ℝ) - 1) * z_re < ((m : ℝ) - 1) * (1 / ((m : ℝ) - 1)) :=
        mul_lt_mul_of_pos_left hz_lt hm1_pos
      _ = 1 := mul_one_div_cancel hm1_pos.ne'
  have hs' : 1 < (s.re : ℂ).re := by simpa using hs
  have hrow_norm : ∀ k : ℕ,
      HasSum (fun n ↦ ‖F k n‖)
        ((m.factorial * k.stirlingSecond (m - 1) : ℝ) * z_re ^ (k + 1)) := fun k ↦ by
    have hc := LSeriesHasSum_nonTrivialDivisor (k + 1) hs'
    have hc_eq : (riemannZeta (s.re : ℂ) - 1) ^ (k + 1) = ((z_re ^ (k + 1) : ℝ) : ℂ) := by
      rw [riemannZeta_ofReal_eq_re hs]
      norm_cast
    rw [hc_eq] at hc
    have hre : HasSum (fun n ↦ (LSeries.term ↗(nonTrivialDivisor (k + 1)) (s.re : ℂ) n).re)
        (z_re ^ (k + 1)) := by
      have h := Complex.reCLM.hasSum hc
      rwa [show Complex.reCLM ((z_re ^ (k + 1) : ℝ) : ℂ) = z_re ^ (k + 1) from
        Complex.ofReal_re _] at h
    refine (hre.mul_left (m.factorial * k.stirlingSecond (m - 1) : ℝ)).congr_fun fun n ↦ ?_
    simp only [F, norm_mul, Complex.norm_natCast, norm_term_nonTrivialDivisor_eq_re]
  have hstirl_le : ∀ k : ℕ,
      (m.factorial * k.stirlingSecond (m - 1) : ℝ) ≤ (m : ℝ) * ((m : ℝ) - 1) ^ k := fun k ↦ by
    obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ m)
    simp only [Nat.add_sub_cancel]
    have hnat : (m' + 1).factorial * k.stirlingSecond m' ≤ (m' + 1) * m' ^ k := by
      rw [Nat.factorial_succ, mul_assoc]
      exact Nat.mul_le_mul_left (m' + 1) (factorial_mul_stirlingSecond_le_pow k m')
    have hcast : ((m' + 1).factorial * k.stirlingSecond m' : ℝ) ≤
        ((m' + 1 : ℕ) : ℝ) * (m' : ℝ) ^ k := by exact_mod_cast hnat
    simpa [Nat.cast_add, Nat.cast_one] using hcast
  have hnorm_sum : Summable (fun p : ℕ × ℕ ↦ ‖F p.1 p.2‖) := by
    rw [summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)]
    refine ⟨fun k ↦ (hrow_norm k).summable, ?_⟩
    have hgeom : Summable (fun k : ℕ ↦ ((m : ℝ) * z_re) * (((m : ℝ) - 1) * z_re) ^ k) :=
      (summable_geometric_of_lt_one (by positivity) hprod_lt).mul_left ((m : ℝ) * z_re)
    refine Summable.of_nonneg_of_le (fun k ↦ tsum_nonneg fun n ↦ norm_nonneg _) (fun k ↦ ?_) hgeom
    rw [(hrow_norm k).tsum_eq, _root_.pow_succ', mul_pow]
    calc
      (m.factorial * k.stirlingSecond (m - 1) : ℝ) * (z_re * z_re ^ k)
        ≤ ((m : ℝ) * ((m : ℝ) - 1) ^ k) * (z_re * z_re ^ k) :=
          mul_le_mul_of_nonneg_right (hstirl_le k) (by positivity)
      _ = (m : ℝ) * z_re * (((m : ℝ) - 1) ^ k * z_re ^ k) := by ring
  have hF : Summable (Function.uncurry F) := .of_norm hnorm_sum
  have hcol : ∀ n : ℕ, HasSum (fun k ↦ F k n) (LSeries.term ↗(sumSystemCount m) s n) := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [F, hasSum_zero]
    · simp only [F, LSeries.term_of_ne_zero hn0, ← mul_div_assoc]
      have hfin : HasSum
          (fun k : ℕ ↦ (m.factorial * k.stirlingSecond (m - 1) : ℂ) *
            (nonTrivialDivisor (k + 1) n : ℂ))
          (sumSystemCount m n : ℂ) := by
        rw [sumSystemCount_apply_eq_sum_nonTrivialDivisor (by omega : 1 ≤ m) n,
          sum_Icc_one_eq_sum_range, Nat.cast_sum]
        simp only [Nat.add_sub_cancel]
        refine (hasSum_sum_of_ne_finset_zero
          (s := Finset.range (cardFactors n)) fun k hk ↦ ?_).congr_fun
          fun k ↦ by push_cast; ring
        rw [Finset.mem_range, not_lt] at hk
        simp [nonTrivialDivisor_eq_zero_of_cardFactors_lt (Nat.lt_succ_of_le hk)]
      exact hfin.div_const ((n : ℂ) ^ s)
  have hrow : ∀ k : ℕ,
      HasSum (fun n ↦ F k n)
        ((m.factorial * k.stirlingSecond (m - 1) : ℂ) * (riemannZeta s - 1) ^ (k + 1)) :=
    fun k ↦ (LSeriesHasSum_nonTrivialDivisor (k + 1) hs).mul_left _
  have hsummable_n : LSeriesSummable ↗(sumSystemCount m) s :=
    hF.prod_symm.prod.congr fun n ↦ (hcol n).tsum_eq
  have hsummable_k : Summable (fun k : ℕ ↦
      (m.factorial * k.stirlingSecond (m - 1) : ℂ) * (riemannZeta s - 1) ^ (k + 1)) :=
    hF.prod.congr fun k ↦ (hrow k).tsum_eq
  have htsum_eq : LSeries ↗(sumSystemCount m) s =
      ∑' k : ℕ, (m.factorial * k.stirlingSecond (m - 1) : ℂ) * (riemannZeta s - 1) ^ (k + 1) := by
    change (∑' n, LSeries.term ↗(sumSystemCount m) s n) = _
    exact (tsum_congr fun n ↦ (hcol n).tsum_eq.symm).trans <|
      hF.tsum_comm.trans <| tsum_congr fun k ↦ (hrow k).tsum_eq
  have hhas_nat : HasSum (fun k : ℕ ↦
      (m.factorial * k.stirlingSecond (m - 1) : ℂ) * (riemannZeta s - 1) ^ (k + 1))
      (LSeries ↗(sumSystemCount m) s) :=
    htsum_eq ▸ hsummable_k.hasSum
  refine ⟨hsummable_n, ?_⟩
  refine equivSubtypeOneLe.hasSum_iff.mp (hhas_nat.congr_fun fun k ↦ ?_)
  simp [equivSubtypeOneLe]

/-- For $m \ge 2$ and $\mathrm{Re}(s) > 1$ with $\mathrm{Re}\,\zeta(\mathrm{Re}(s)) < m / (m - 1)$,
the Dirichlet series of `sumSystemCount m` is summable at $s$. -/
theorem LSeriesSummable_sumSystemCount_of_riemannZeta_re_lt {m : ℕ} (hm : 2 ≤ m) {s : ℂ}
    (hs : 1 < s.re) (hζ : (riemannZeta (s.re : ℂ)).re < (m : ℝ) / ((m : ℝ) - 1)) :
    LSeriesSummable ↗(sumSystemCount m) s :=
  (hasSum_and_summable_sumSystemCount hm hs hζ).1

/-- For $m \ge 2$ and $\mathrm{Re}(s) > 1$ with $\mathrm{Re}\,\zeta(\mathrm{Re}(s)) < m / (m - 1)$,
the series $\sum_{L=1}^\infty m!\,S(L - 1, m - 1)\,(\zeta(s) - 1)^L$ converges to
$L(\mathcal{N}_m, s)$. -/
theorem hasSum_LSeries_sumSystemCount_of_riemannZeta_re_lt {m : ℕ} (hm : 2 ≤ m) {s : ℂ}
    (hs : 1 < s.re) (hζ : (riemannZeta (s.re : ℂ)).re < (m : ℝ) / ((m : ℝ) - 1)) :
    HasSum (fun j : {j : ℕ // 1 ≤ j} ↦
      (m.factorial * (j.1 - 1).stirlingSecond (m - 1) : ℂ) * (riemannZeta s - 1) ^ j.1)
      (LSeries ↗(sumSystemCount m) s) :=
  (hasSum_and_summable_sumSystemCount hm hs hζ).2

/-- For $m \ge 2$ and $\mathrm{Re}(s) > 1$ with $\mathrm{Re}\,\zeta(\mathrm{Re}(s)) < m / (m - 1)$,
$L(\mathcal{N}_m, s) = \sum_{L=1}^\infty m!\,S(L - 1, m - 1)\,(\zeta(s) - 1)^L$. -/
theorem LSeries_sumSystemCount_of_riemannZeta_re_lt {m : ℕ} (hm : 2 ≤ m) {s : ℂ}
    (hs : 1 < s.re) (hζ : (riemannZeta (s.re : ℂ)).re < (m : ℝ) / ((m : ℝ) - 1)) :
    LSeries ↗(sumSystemCount m) s =
      ∑' j : {j : ℕ // 1 ≤ j},
        (m.factorial * (j.1 - 1).stirlingSecond (m - 1) : ℂ) * (riemannZeta s - 1) ^ j.1 :=
  (hasSum_LSeries_sumSystemCount_of_riemannZeta_re_lt hm hs hζ).tsum_eq.symm

/-- For $m \ge 2$ and $\mathrm{Re}(s) > r_m$, the Dirichlet series of `sumSystemCount m` is
summable at $s$. -/
theorem LSeriesSummable_sumSystemCount {m : ℕ} (hm : 2 ≤ m) {s : ℂ}
    (hs : sumSystemAbscissa m < s.re) :
    LSeriesSummable ↗(sumSystemCount m) s := by
  have hs1 : 1 < s.re := lt_trans (one_lt_sumSystemAbscissa hm) hs
  exact LSeriesSummable_sumSystemCount_of_riemannZeta_re_lt hm hs1
    ((riemannZeta_re_lt_div_iff hm hs1).mpr hs)

/-- For $m \ge 2$ and $\mathrm{Re}(s) > r_m$, the series
$\sum_{L=1}^\infty m!\,S(L - 1, m - 1)\,(\zeta(s) - 1)^L$ converges to $L(\mathcal{N}_m, s)$. -/
theorem hasSum_LSeries_sumSystemCount {m : ℕ} (hm : 2 ≤ m) {s : ℂ}
    (hs : sumSystemAbscissa m < s.re) :
    HasSum (fun j : {j : ℕ // 1 ≤ j} ↦
      (m.factorial * (j.1 - 1).stirlingSecond (m - 1) : ℂ) * (riemannZeta s - 1) ^ j.1)
      (LSeries ↗(sumSystemCount m) s) := by
  have hs1 : 1 < s.re := lt_trans (one_lt_sumSystemAbscissa hm) hs
  exact hasSum_LSeries_sumSystemCount_of_riemannZeta_re_lt hm hs1
    ((riemannZeta_re_lt_div_iff hm hs1).mpr hs)

/-- **Dirichlet series of the sum-system counting function**: for $m \ge 2$ and
$\mathrm{Re}(s) > r_m$,
$L(\mathcal{N}_m, s) = \sum_{L=1}^\infty m!\,S(L - 1, m - 1)\,(\zeta(s) - 1)^L$. -/
theorem LSeries_sumSystemCount {m : ℕ} (hm : 2 ≤ m) {s : ℂ}
    (hs : sumSystemAbscissa m < s.re) :
    LSeries ↗(sumSystemCount m) s =
      ∑' j : {j : ℕ // 1 ≤ j},
        (m.factorial * (j.1 - 1).stirlingSecond (m - 1) : ℂ) * (riemannZeta s - 1) ^ j.1 :=
  (hasSum_LSeries_sumSystemCount hm hs).tsum_eq.symm

/-- Partial-summation integral representation
$\zeta(s) = \frac{s}{s - 1} + s \int_1^\infty (\lfloor t \rfloor - t)\,t^{-s - 1}\,\mathrm{d}t$
for complex $s$ with $\mathrm{Re}(s) > 1$. -/
theorem riemannZeta_eq_div_add_mul_integral {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s =
      s / (s - 1) + s * ∫ t in Set.Ioi (1 : ℝ), ((⌊t⌋₊ : ℂ) - t) * (t : ℂ) ^ (-s - 1) := by
  have hO : (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, (1 : ℕ → ℂ) k) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (1 : ℝ) := by
    refine Asymptotics.isBigO_iff.mpr ⟨1, Eventually.of_forall fun n ↦ ?_⟩
    simp [Nat.card_Icc, Real.rpow_one]
  have hL := LSeries_eq_mul_integral 1 zero_le_one hs (LSeriesSummable_one_iff.mpr hs) hO
  rw [LSeries_one_eq_riemannZeta hs] at hL
  have hfloor : ∀ t ∈ Set.Ioi (1 : ℝ),
      (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, (1 : ℕ → ℂ) k) * (t : ℂ) ^ (-(s + 1)) =
        (⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-s - 1) := fun t _ ↦ by
    simp [Nat.card_Icc, show -(s + 1) = -s - 1 by ring]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hfloor] at hL
  have ht_eq : ∀ t ∈ Set.Ioi (1 : ℝ), (t : ℂ) * (t : ℂ) ^ (-s - 1) = (t : ℂ) ^ (-s) :=
    fun t ht ↦ by
      have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (lt_trans zero_lt_one ht).ne'
      conv_lhs => arg 1; rw [← Complex.cpow_one (t : ℂ)]
      rw [← Complex.cpow_add _ _ ht0, show (1 : ℂ) + (-s - 1) = -s by ring]
  have hint_t : MeasureTheory.IntegrableOn (fun t : ℝ ↦ (t : ℂ) * (t : ℂ) ^ (-s - 1))
      (Set.Ioi (1 : ℝ)) :=
    (integrableOn_Ioi_cpow_of_lt (by simp; linarith) zero_lt_one).congr_fun
      (fun t ht ↦ (ht_eq t ht).symm) measurableSet_Ioi
  have hint_fl : MeasureTheory.IntegrableOn (fun t : ℝ ↦ (⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-s - 1))
      (Set.Ioi (1 : ℝ)) := by
    have hfl_meas : Measurable (fun t : ℝ ↦ (⌊t⌋₊ : ℂ)) :=
      (measurable_from_nat (α := ℂ)).comp (Monotone.measurable fun _ _ h ↦ Nat.floor_mono h)
    have hmeas : Measurable (fun t : ℝ ↦ (⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-s - 1)) :=
      hfl_meas.mul (by fun_prop)
    refine hint_t.norm.mono' hmeas.aestronglyMeasurable ?_
    refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_
    have ht_pos : 0 < t := lt_trans zero_lt_one ht
    rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
    exact mul_le_mul_of_nonneg_right (Nat.floor_le ht_pos.le) (norm_nonneg _)
  have heval_t : (∫ t in Set.Ioi (1 : ℝ), (t : ℂ) * (t : ℂ) ^ (-s - 1)) = 1 / (s - 1) := by
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi ht_eq,
      integral_Ioi_cpow_of_lt (by simp; linarith) zero_lt_one, Complex.ofReal_one,
      Complex.one_cpow]
    have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ by simp [h] at hs
    have hns1 : -s + 1 ≠ 0 := fun h ↦ hs1 (by linear_combination -h)
    field_simp [hs1, hns1]; ring
  have hsub_eq : (∫ t in Set.Ioi (1 : ℝ), ((⌊t⌋₊ : ℂ) - t) * (t : ℂ) ^ (-s - 1)) =
      (∫ t in Set.Ioi (1 : ℝ), (⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-s - 1)) - 1 / (s - 1) := by
    simp_rw [sub_mul]
    rw [MeasureTheory.integral_sub hint_fl hint_t, heval_t]
  rw [hsub_eq, mul_sub, ← hL]
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ by simp [h] at hs
  field_simp [hs1]; ring

/-- Real partial-summation integral representation
$\mathrm{Re}\,\zeta(s) =
\frac{s}{s - 1} + s \int_1^\infty (\lfloor t \rfloor - t)\,t^{-s - 1}\,\mathrm{d}t$
for real $s > 1$. -/
theorem riemannZeta_re_eq_div_add_mul_integral {s : ℝ} (hs : 1 < s) :
    (riemannZeta (s : ℂ)).re =
      s / (s - 1) + s * ∫ t in Set.Ioi (1 : ℝ), ((⌊t⌋ : ℝ) - t) * t ^ (-s - 1) := by
  have hc := congrArg Complex.re (riemannZeta_eq_div_add_mul_integral (s := (s : ℂ))
    (by simpa using hs))
  have hcongr : ∀ t ∈ Set.Ioi (1 : ℝ),
      ((⌊t⌋₊ : ℂ) - (t : ℂ)) * (t : ℂ) ^ (-(s : ℂ) - 1) =
        ((((⌊t⌋ : ℝ) - t) * t ^ (-s - 1) : ℝ) : ℂ) := fun t ht ↦ by
    have ht0 : 0 ≤ t := (lt_trans zero_lt_one ht).le
    have hfl : (⌊t⌋₊ : ℤ) = ⌊t⌋ :=
      (Int.floor_eq_iff.mpr ⟨by exact_mod_cast Nat.floor_le ht0,
        by exact_mod_cast Nat.lt_floor_add_one t⟩).symm
    have hflR : (⌊t⌋₊ : ℝ) = (⌊t⌋ : ℝ) := by exact_mod_cast hfl
    rw [Complex.ofReal_mul, Complex.ofReal_cpow ht0]
    push_cast [← hflR]
    rfl
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hcongr,
    integral_complex_ofReal] at hc
  have hdiv : ((s : ℂ) / ((s : ℂ) - 1)).re = s / (s - 1) := by norm_cast
  have hmul : ((s : ℂ) * ((∫ t in Set.Ioi (1 : ℝ), ((⌊t⌋ : ℝ) - t) * t ^ (-s - 1) : ℝ) : ℂ)).re =
      s * ∫ t in Set.Ioi (1 : ℝ), ((⌊t⌋ : ℝ) - t) * t ^ (-s - 1) := by norm_cast
  simpa [hdiv, hmul] using hc

end DirichletSeriesAndIntegral


end Papers.arxiv_2610_13864
