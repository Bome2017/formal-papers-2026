module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheuk Fung (Joshua) Lau, "On the number of
   prime factors of consecutive integers", arXiv:2604.15042 (v3),
   https://arxiv.org/abs/2604.15042, DOI: https://doi.org/10.1112/jlms.70761. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2604_15042.CRTExpansion
public import Papers.arxiv_2604_15042.CoordIntegralAsymptotics
public import Papers.arxiv_2604_15042.LocalEulerProduct

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import Papers.arxiv_2604_15042.DirichletAlgebra
import Papers.arxiv_2604_15042.DirichletSeries

/-!
# Sieve Main-Term Integral Representations and Asymptotic Estimates

This module connects the combinatorial CRT sum `Papers.arxiv_2604_15042.sieveMainTerm` to the
multivariate Fourier integral of `Papers.arxiv_2604_15042.admissibleSummand`, factors it through
the normalized Euler product on `Papers.arxiv_2604_15042.coordKernel` and
`Papers.arxiv_2604_15042.coordIntegral`, and establishes the uniform main-term asymptotic and
large-prime upper bound (with `A`-uniform constants where applicable).

## Main declarations

- `Papers.arxiv_2604_15042.sieveMainProd`, `Papers.arxiv_2604_15042.sieveMainProd_def`,
  `Papers.arxiv_2604_15042.sieveMainProd_pos`,
  `Papers.arxiv_2604_15042.eventually_sieveMainProd_ge`: main normalizing product
  $\prod_{k=1}^K \frac{W}{\varphi(W) \log R_k(x, A)} c_0$.
- `Papers.arxiv_2604_15042.sieveMainTerm_eq_integral_normEuler`: multivariate integral
  representation of `sieveMainTerm` in terms of `coordKernel` and `normEulerLocalFactor`.
- `Papers.arxiv_2604_15042.eventually_sieveMainTerm_one_approx`: asymptotic equivalence
  $|M_{k_\ast}(1) - \mathrm{sieveMainProd}(x, A)| \le (\log x)^{-1/2}\,\mathrm{sieveMainProd}(x,
  A)$.
- `Papers.arxiv_2604_15042.eventually_sieveMainTerm_general_le`: uniform upper bound
  $|M_{k_\ast}(d_\ast)| \le 2 \cdot (8^{\omega(d_\ast)} / d_\ast)\,\mathrm{sieveMainProd}(x, A)$
  for squarefree $d_\ast$ supported on primes $p > w$.

## Source correspondence

- `main__1_.tex` (v3), Subsection 6.2
  (Lemma `\label{lem:sieve-integral}`):
  `Papers.arxiv_2604_15042.sieveMainProd`,
  `Papers.arxiv_2604_15042.sieveMainTerm_eq_integral_normEuler`,
  `Papers.arxiv_2604_15042.eventually_sieveMainTerm_one_approx`.
- `main__1_.tex` (v3), Subsection 6.3
  (Lemma `\label{lem:sieve-large-primes}`):
  `Papers.arxiv_2604_15042.eventually_sieveMainTerm_general_le`.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory Real
open scoped BigOperators Topology

namespace Papers.arxiv_2604_15042

open Gevrey

/-! ### 1. Normalizing Sieve Product and Setup Helpers -/

section Setup

/-- Normalizing main-term product `∏ k ∈ [1, K(x)], (W / (φ(W) * log R_k(x, A))) * c₀`. -/
noncomputable def sieveMainProd (x A : ℝ) : ℝ :=
  ∏ k ∈ Finset.Icc 1 (KParam x),
    ((modulusW x : ℝ) / ((Nat.totient (modulusW x) : ℝ) * Real.log (RParam x A k))) *
      gevreySieveConst

/-- Defining equation for `sieveMainProd`. -/
lemma sieveMainProd_def (x A : ℝ) :
    sieveMainProd x A =
      ∏ k ∈ Finset.Icc 1 (KParam x),
        ((modulusW x : ℝ) / ((Nat.totient (modulusW x) : ℝ) * Real.log (RParam x A k))) *
          gevreySieveConst := by rfl

private noncomputable def coordMainFactor (x A : ℝ) (k : ℕ) : ℝ :=
  ((modulusW x : ℝ) / ((Nat.totient (modulusW x) : ℝ) * Real.log (RParam x A k))) *
    gevreySieveConst

private lemma sieveMainProd_eq_prod_fin (x A : ℝ) :
    sieveMainProd x A = ∏ i : Fin (KParam x), coordMainFactor x A (i.1 + 1) := by
  rw [sieveMainProd_def]
  symm
  refine Finset.prod_bij (fun i _ ↦ i.1 + 1) (fun i _ ↦ Finset.mem_Icc.mpr ⟨by omega, i.2⟩)
    (fun _ _ _ _ hij ↦ Fin.ext (by omega))
    (fun k hk ↦ by
      rcases Finset.mem_Icc.mp hk with ⟨h1, h2⟩
      exact ⟨⟨k - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩)
    (fun _ _ ↦ rfl)

/-- Positivity of `sieveMainProd x A` whenever `0 < log R_k(x, A)` for all `k ∈ [1, K(x)]`. -/
theorem sieveMainProd_pos {x A : ℝ}
    (hlog : ∀ k ∈ Finset.Icc 1 (KParam x), 0 < Real.log (RParam x A k)) :
    0 < sieveMainProd x A := by
  rw [sieveMainProd_def]
  refine Finset.prod_pos fun k hk ↦ ?_
  have hW : (0 : ℝ) < (modulusW x : ℝ) := by exact_mod_cast modulusW_pos x
  have hφ : (0 : ℝ) < (Nat.totient (modulusW x) : ℝ) := by
    exact_mod_cast (Nat.totient_pos.mpr (modulusW_pos x))
  have hc : 0 < gevreySieveConst := lt_of_lt_of_le zero_lt_one one_le_gevreySieveConst
  have hl := hlog k hk
  positivity

/-- Eventually `x ^ (-(1 / 100 : ℝ)) ≤ sieveMainProd x A`. -/
theorem eventually_sieveMainProd_ge {A : ℝ} (hA : 0 ≤ A) :
    ∀ᶠ x : ℝ in Filter.atTop, x ^ (-(1 / 100 : ℝ)) ≤ sieveMainProd x A := by
  have hlittle :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 1000)).bound
      (by norm_num : (0 : ℝ) < 1 / 100)
  have hKlog : ∀ᶠ x : ℝ in atTop,
      (KParam x : ℝ) * Real.log (Real.log x) ≤ (1 / 100 : ℝ) * Real.log x := by
    have hrpow : ∀ᶠ x : ℝ in atTop,
        (Real.log x) ^ (1 / 1000 : ℝ) * Real.log (Real.log x) ≤
          (1 / 100 : ℝ) * Real.log x := by
      filter_upwards [Real.tendsto_log_atTop.eventually hlittle,
        Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with x hx hL1
      have hL0 : 0 < Real.log x := zero_lt_one.trans_le hL1
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hL1),
        abs_of_nonneg (Real.rpow_nonneg hL0.le _)] at hx
      have hmul := mul_le_mul_of_nonneg_left hx (Real.rpow_nonneg hL0.le (1 / 1000 : ℝ))
      have hadd : (Real.log x) ^ (1 / 1000 : ℝ) * (Real.log x) ^ (1 / 1000 : ℝ) ≤
          Real.log x := by
        rw [← Real.rpow_add hL0]
        simpa using
          Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num : (1 / 1000 + 1 / 1000 : ℝ) ≤ 1)
      nlinarith [mul_le_mul_of_nonneg_left hadd (by norm_num : (0 : ℝ) ≤ 1 / 100)]
    filter_upwards [hrpow, eventually_ge_atTop (Real.exp 1)] with x hx hxe
    have hx1 : 1 < x := (Real.one_lt_exp_iff.mpr zero_lt_one).trans_le hxe
    have hL1 : 1 ≤ Real.log x := (Real.le_log_iff_exp_le (zero_lt_one.trans hx1)).mpr hxe
    exact (mul_le_mul_of_nonneg_right (KParam_cast_le hx1.le) (Real.log_nonneg hL1)).trans hx
  filter_upwards [eventually_prod_log_RParam_le hA, eventually_log_RParam_ge hA, hKlog,
    eventually_ge_atTop (Real.exp 1)] with x hprod hRge hKl hx_exp
  have hx1 : 1 < x := (Real.one_lt_exp_iff.mpr zero_lt_one).trans_le hx_exp
  have hx0 : 0 < x := zero_lt_one.trans hx1
  have hL1 : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr hx_exp
  have hL0 : 0 < Real.log x := zero_lt_one.trans_le hL1
  have h1W : (1 : ℝ) ≤ (modulusW x : ℝ) / (Nat.totient (modulusW x) : ℝ) := by
    rw [one_le_div (by exact_mod_cast Nat.totient_pos.mpr (modulusW_pos x))]
    exact_mod_cast Nat.totient_le (modulusW x)
  have hnum_ge : (1 : ℝ) ≤ ∏ k ∈ Finset.Icc 1 (KParam x),
      ((modulusW x : ℝ) / (Nat.totient (modulusW x) : ℝ)) * gevreySieveConst :=
    Finset.prod_induction _ (1 ≤ ·) (fun _ _ ha hb ↦ one_le_mul_of_one_le_of_one_le ha hb)
      le_rfl (fun _ _ ↦ one_le_mul_of_one_le_of_one_le h1W one_le_gevreySieveConst)
  have hden_pos : 0 < ∏ k ∈ Finset.Icc 1 (KParam x), Real.log (RParam x A k) :=
    Finset.prod_pos fun k hk ↦
      lt_of_lt_of_le (mul_pos (by positivity) (Real.rpow_pos_of_pos hL0 _)) (hRge k hk)
  have hden_le :
      ∏ k ∈ Finset.Icc 1 (KParam x), Real.log (RParam x A k) ≤ x ^ (1 / 100 : ℝ) := by
    refine hprod.trans ?_
    rw [Real.rpow_def_of_pos hx0, mul_comm (Real.log x)]
    exact Real.exp_le_exp.mpr hKl
  have hprod_eq : sieveMainProd x A =
      (∏ k ∈ Finset.Icc 1 (KParam x),
        ((modulusW x : ℝ) / (Nat.totient (modulusW x) : ℝ)) * gevreySieveConst) /
        ∏ k ∈ Finset.Icc 1 (KParam x), Real.log (RParam x A k) := by
    rw [sieveMainProd_def, ← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun k _ ↦ by ring
  rw [hprod_eq, Real.rpow_neg hx0.le, inv_eq_one_div]
  exact (one_div_le_one_div_of_le hden_pos hden_le).trans
    (div_le_div_of_nonneg_right hnum_ge hden_pos.le)

private lemma eventually_eight_KParam_le_wParam :
    ∀ᶠ x : ℝ in atTop, 8 * (KParam x : ℝ) ≤ wParam x := by
  have h8 : ∀ᶠ x : ℝ in atTop,
      (8 : ℝ) * (Real.log x) ^ (1 / 1000 : ℝ) ≤ (3 / 20 : ℝ) * Real.log x := by
    have ht : Tendsto (fun x : ℝ ↦ 8 * (Real.log x) ^ (-(999 / 1000 : ℝ))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero] using
        ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 999 / 1000)).comp
          Real.tendsto_log_atTop).const_mul 8
    filter_upwards [ht.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 3 / 20)),
      Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with x hx hL1
    have hL0 : 0 < Real.log x := zero_lt_one.trans_le hL1
    have heq : (8 : ℝ) * (Real.log x) ^ (1 / 1000 : ℝ) =
        (8 * (Real.log x) ^ (-(999 / 1000 : ℝ))) * Real.log x := by
      rw [mul_assoc, ← Real.rpow_add_one hL0.ne']; congr 2; norm_num
    rw [heq]; exact mul_le_mul_of_nonneg_right hx.le hL0.le
  filter_upwards [h8, eventually_ge_atTop (1 : ℝ)] with x hx hx1
  rw [wParam_def]
  exact (mul_le_mul_of_nonneg_left (KParam_cast_le hx1) (by norm_num)).trans hx

private lemma eventually_log_x_bounds {A : ℝ} (hA : 0 ≤ A) :
    ∀ᶠ x : ℝ in atTop,
      1 ≤ KParam x ∧ (KParam x : ℝ) < wParam x ∧ 2 ≤ wParam x ∧
      8 * (KParam x : ℝ) ≤ wParam x ∧
      (∀ k : ℕ, 1 ≤ k → (2 : ℝ) ≤ RParam x A k) ∧
      (∀ k ∈ Finset.Icc 1 (KParam x),
        (1 / (100 * (A + 1)) : ℝ) * (Real.log x) ^ (95 / 100 : ℝ) ≤ Real.log (RParam x A k)) ∧
      (∀ k ∈ Finset.Icc 1 (KParam x), 0 < Real.log (RParam x A k)) := by
  filter_upwards [eventually_one_le_KParam, eventually_KParam_lt_wParam, eventually_two_le_wParam,
    eventually_eight_KParam_le_wParam, eventually_wParam_le_RParam hA, eventually_log_RParam_ge hA,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with
    x hK1 hKw hw2 h8Kw hwR hRge hL1
  have hL0 : 0 < Real.log x := zero_lt_one.trans_le hL1
  exact ⟨hK1, hKw, hw2, h8Kw, fun k hk ↦ hw2.trans (hwR k hk), hRge, fun k hk ↦
    lt_of_lt_of_le (mul_pos (by positivity) (Real.rpow_pos_of_pos hL0 _)) (hRge k hk)⟩

end Setup

/-! ### 2. Exact Integral Representation of `sieveMainTerm` -/

section IntegralRepresentation

private noncomputable def fourierWeightProd (x : ℝ) (tt : Fin (KParam x) → ℝ × ℝ) : ℂ :=
  ∏ i : Fin (KParam x),
    (gevreyAutoconvFourier (tt i).1 : ℂ) * (gevreyAutoconvFourier (tt i).2 : ℂ)

private lemma integral_fourier_mul_shift_eq {x A : ℝ} {k m : ℕ} (hm : 1 ≤ m) :
    ∫ t : ℝ, (m : ℂ) ^ (-complexShift x A k t) * (gevreyAutoconvFourier t : ℂ) =
      (gevreyAutoconvBumpTilted (Real.log (m : ℝ) / Real.log (RParam x A k)) : ℂ) := by
  rw [gevreyAutoconvBumpTilted_eq_integral_fourier]
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  dsimp only; rw [nat_cpow_neg_shift_eq_cexp hm t]; ring_nf

private lemma gevreyAutoconvBumpTilted_eq_zero_of_gt_floor {R : ℝ} {m : ℕ}
    (hR2 : 2 ≤ R) (hm : ⌊R⌋₊ < m) :
    gevreyAutoconvBumpTilted (Real.log (m : ℝ) / Real.log R) = 0 := by
  have hR_gt1 : 1 < R := by linarith
  have hlogR_pos : 0 < Real.log R := Real.log_pos hR_gt1
  have hm_gt_R : R < (m : ℝ) := (Nat.floor_lt (by linarith)).mp hm
  have hratio_gt1 : 1 < |Real.log (m : ℝ) / Real.log R| := by
    rw [lt_abs]; left
    rw [one_lt_div hlogR_pos]
    exact Real.log_lt_log (by linarith) hm_gt_R
  exact gevreyAutoconvBumpTilted_eq_zero_of_one_lt_abs hratio_gt1

private lemma integral_admissibleSummand_mul_fourier (x A : ℝ)
    (hR2 : ∀ k : ℕ, 1 ≤ k → (2 : ℝ) ≤ RParam x A k)
    (kStar dStar : ℕ) (dd' : (Fin (KParam x) → ℕ) × (Fin (KParam x) → ℕ)) :
    ∫ tt : Fin (KParam x) → ℝ × ℝ,
        admissibleSummand (KParam x) (primorialW x) kStar dStar
          (fun i ↦ complexShift x A (i.1 + 1) (tt i).1)
          (fun i ↦ complexShift x A (i.1 + 1) (tt i).2) dd' * fourierWeightProd x tt =
      if dd'.1 ∈ boundedTuples x A ∧ dd'.2 ∈ boundedTuples x A ∧
          IsAdmissibleTuple (KParam x) (primorialW x) kStar dStar dd'.1 dd'.2 then
        ((∏ i : Fin (KParam x),
            (ArithmeticFunction.moebius (dd'.1 i) : ℝ) *
              (ArithmeticFunction.moebius (dd'.2 i) : ℝ) *
              gevreyAutoconvBumpTilted
                (Real.log (dd'.1 i) / Real.log (RParam x A (i.1 + 1))) *
              gevreyAutoconvBumpTilted
                (Real.log (dd'.2 i) / Real.log (RParam x A (i.1 + 1)))) /
          (tupleLcm dStar dd'.1 dd'.2 : ℝ) : ℂ)
      else 0 := by
  by_cases hadm : IsAdmissibleTuple (KParam x) (primorialW x) kStar dStar dd'.1 dd'.2
  · have hpos : ∀ i : Fin (KParam x), 1 ≤ dd'.1 i ∧ 1 ≤ dd'.2 i := fun i ↦ by
      have h := ((isAdmissibleTuple_def _ _ _ _ _ _).mp hadm).1 i
      exact ⟨h.1, h.2.1⟩
    let ϕ1 : Fin (KParam x) → ℝ → ℂ := fun i t ↦
      (dd'.1 i : ℂ) ^ (-complexShift x A (i.1 + 1) t) * (gevreyAutoconvFourier t : ℂ)
    let ϕ2 : Fin (KParam x) → ℝ → ℂ := fun i t' ↦
      (dd'.2 i : ℂ) ^ (-complexShift x A (i.1 + 1) t') * (gevreyAutoconvFourier t' : ℂ)
    let ψ : Fin (KParam x) → ℝ × ℝ → ℂ := fun i q ↦
      (ArithmeticFunction.moebius (dd'.1 i) : ℂ) *
        (ArithmeticFunction.moebius (dd'.2 i) : ℂ) * ϕ1 i q.1 * ϕ2 i q.2
    have hrew : (fun tt : Fin (KParam x) → ℝ × ℝ ↦
        admissibleSummand (KParam x) (primorialW x) kStar dStar
          (fun i ↦ complexShift x A (i.1 + 1) (tt i).1)
          (fun i ↦ complexShift x A (i.1 + 1) (tt i).2) dd' * fourierWeightProd x tt) =
        fun tt ↦ (tupleLcm dStar dd'.1 dd'.2 : ℂ)⁻¹ * ∏ i : Fin (KParam x), ψ i (tt i) := by
      funext tt
      rw [admissibleSummand_def, ite_eq_left hadm, fourierWeightProd, div_eq_inv_mul,
        mul_assoc, ← Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      dsimp only [ψ, ϕ1, ϕ2]; ring
    rw [hrew, integral_const_mul]
    have hprod_int : (∫ tt : Fin (KParam x) → ℝ × ℝ, ∏ i : Fin (KParam x), ψ i (tt i)) =
        ∏ i : Fin (KParam x),
          ((ArithmeticFunction.moebius (dd'.1 i) : ℂ) *
            (ArithmeticFunction.moebius (dd'.2 i) : ℂ) *
            (gevreyAutoconvBumpTilted
              (Real.log (dd'.1 i) / Real.log (RParam x A (i.1 + 1))) : ℂ) *
            (gevreyAutoconvBumpTilted
              (Real.log (dd'.2 i) / Real.log (RParam x A (i.1 + 1))) : ℂ)) := by
      rw [integral_fintype_prod_volume_eq_prod]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hconst : (fun q : ℝ × ℝ ↦ ψ i q) =
          fun q ↦ ((ArithmeticFunction.moebius (dd'.1 i) : ℂ) *
            (ArithmeticFunction.moebius (dd'.2 i) : ℂ)) * (ϕ1 i q.1 * ϕ2 i q.2) := by
        funext q; dsimp only [ψ]; ring
      rw [hconst, integral_const_mul, Measure.volume_eq_prod, integral_prod_mul,
        integral_fourier_mul_shift_eq (hpos i).1, integral_fourier_mul_shift_eq (hpos i).2]
      ring
    rw [hprod_int]
    by_cases hmem : dd'.1 ∈ boundedTuples x A ∧ dd'.2 ∈ boundedTuples x A
    · rw [ite_eq_left ⟨hmem.1, hmem.2, hadm⟩]
      push_cast
      rw [div_eq_inv_mul, mul_comm]
    · rw [ite_eq_right fun h ↦ hmem ⟨h.1, h.2.1⟩]
      have hex : ∃ i : Fin (KParam x),
          ⌊RParam x A (i.1 + 1)⌋₊ < dd'.1 i ∨ ⌊RParam x A (i.1 + 1)⌋₊ < dd'.2 i := by
        by_contra hall; push Not at hall
        exact hmem ⟨mem_boundedTuples_iff.mpr fun i ↦ ⟨(hpos i).1, (hall i).1⟩,
          mem_boundedTuples_iff.mpr fun i ↦ ⟨(hpos i).2, (hall i).2⟩⟩
      rcases hex with ⟨i, hi⟩
      have hzero_i : (ArithmeticFunction.moebius (dd'.1 i) : ℂ) *
          (ArithmeticFunction.moebius (dd'.2 i) : ℂ) *
          (gevreyAutoconvBumpTilted
            (Real.log (dd'.1 i) / Real.log (RParam x A (i.1 + 1))) : ℂ) *
          (gevreyAutoconvBumpTilted
            (Real.log (dd'.2 i) / Real.log (RParam x A (i.1 + 1))) : ℂ) = 0 := by
        rcases hi with h1 | h2
        · rw [gevreyAutoconvBumpTilted_eq_zero_of_gt_floor (hR2 _ (by omega)) h1]; simp
        · rw [gevreyAutoconvBumpTilted_eq_zero_of_gt_floor (hR2 _ (by omega)) h2]; simp
      rw [Finset.prod_eq_zero (Finset.mem_univ i) hzero_i, mul_zero]
  · simp only [admissibleSummand_of_not_admissible _ _ hadm, zero_mul, integral_zero, hadm,
      and_false, ↓reduceIte]

private lemma tsum_integral_admissibleSummand_mul_fourier (x A : ℝ)
    (hR2 : ∀ k : ℕ, 1 ≤ k → (2 : ℝ) ≤ RParam x A k)
    (kStar dStar : ℕ) :
    (∑' dd', ∫ tt : Fin (KParam x) → ℝ × ℝ,
        admissibleSummand (KParam x) (primorialW x) kStar dStar
          (fun i ↦ complexShift x A (i.1 + 1) (tt i).1)
          (fun i ↦ complexShift x A (i.1 + 1) (tt i).2) dd' * fourierWeightProd x tt) =
      (sieveMainTerm gevreyAutoconvBumpTilted x A kStar dStar : ℂ) := by
  simp_rw [integral_admissibleSummand_mul_fourier x A hR2 kStar dStar]
  rw [tsum_eq_sum (s := boundedTuples x A ×ˢ boundedTuples x A) fun dd' hnot ↦ ?_]
  · rw [Finset.sum_product, sieveMainTerm_def, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun d' hd' ↦ ?_
    by_cases hadm : IsAdmissibleTuple (KParam x) (primorialW x) kStar dStar d d'
    · rw [ite_eq_left ⟨hd, hd', hadm⟩, ite_eq_left hadm]
      push_cast; rfl
    · rw [ite_eq_right fun h ↦ hadm h.2.2, ite_eq_right hadm, Complex.ofReal_zero]
  · rw [Finset.mem_product, not_and_or] at hnot
    exact ite_eq_right fun h ↦ hnot.elim (fun h1 ↦ h1 h.1) (fun h2 ↦ h2 h.2.1)

private lemma coord_norm_euler_integrand_eq (x A : ℝ)
    (hK1 : 1 ≤ KParam x) (hKw : (KParam x : ℝ) < wParam x) (hw2 : 2 ≤ wParam x)
    (h8Kw : 8 * (KParam x : ℝ) ≤ wParam x)
    (hlog : ∀ k ∈ Finset.Icc 1 (KParam x), 0 < Real.log (RParam x A k))
    (kStar dStar : ℕ) (hd1 : 1 ≤ dStar) (hdsq : Squarefree dStar)
    (hdP : Nat.Coprime dStar (primorialW x)) (tt : Fin (KParam x) → ℝ × ℝ) :
    (∑' dd', admissibleSummand (KParam x) (primorialW x) kStar dStar
        (fun i ↦ complexShift x A (i.1 + 1) (tt i).1)
        (fun i ↦ complexShift x A (i.1 + 1) (tt i).2) dd') * fourierWeightProd x tt =
      (∏ i : Fin (KParam x), coordKernel x A (i.1 + 1) (tt i).1 (tt i).2) *
        ∏' p : {p : ℕ // p.Prime ∧ wParam x < (p : ℝ)},
          normEulerLocalFactor (KParam x) kStar dStar p.1
            (fun i ↦ complexShift x A (i.1 + 1) (tt i).1)
            (fun i ↦ complexShift x A (i.1 + 1) (tt i).2) := by
  have hPw : ∀ p : ℕ, p.Prime → (p ∣ primorialW x ↔ (p : ℝ) ≤ wParam x) :=
    fun p hp ↦ prime_dvd_primorialW_iff (by linarith) hp
  have hlogi (i : Fin (KParam x)) : 0 < Real.log (RParam x A (i.1 + 1)) :=
    hlog (i.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, i.2⟩)
  have hwa (i : Fin (KParam x)) : 0 < (complexShift x A (i.1 + 1) (tt i).1).re ∧
      0 < (complexShift x A (i.1 + 1) (tt i).2).re := by
    rw [complexShift_re, complexShift_re]
    exact ⟨one_div_pos.mpr (hlogi i), one_div_pos.mpr (hlogi i)⟩
  have hd_gt : ∀ p ∈ dStar.primeFactors, wParam x < (p : ℝ) := fun p hp ↦ by
    by_contra hle; push Not at hle
    have hpr := (Nat.mem_primeFactors.mp hp).1
    exact hpr.not_dvd_one (Nat.dvd_gcd (Nat.mem_primeFactors.mp hp).2.1
      ((hPw p hpr).mpr hle) |>.trans (by rw [hdP]))
  have hmult := multipliable_normEulerLocalFactor (kStar := kStar) hK1 h8Kw hd1 hd_gt hwa
  rw [tsum_admissibleSummand_eq_tprod_eulerLocalFactor (w_cut := wParam x)
      (by exact_mod_cast hKw) hPw hd1 hdsq hdP hwa,
    tprod_eulerLocalFactor_eq_zeta_mul_normEulerLocalFactor (by linarith) hwa hmult]
  have htiny_eq : ∏ p ∈ (Finset.Icc 1 ⌊wParam x⌋₊).filter Nat.Prime,
      zetaLocalMultiplier p (fun i ↦ complexShift x A (i.1 + 1) (tt i).1)
        (fun i ↦ complexShift x A (i.1 + 1) (tt i).2) =
      ((modulusW x : ℂ) / (Nat.totient (modulusW x) : ℂ)) ^ KParam x *
        ∏ i : Fin (KParam x), tinyPrimeFactor x A (i.1 + 1) (tt i).1 (tt i).2 := by
    have hrat : ((modulusW x : ℂ) / (Nat.totient (modulusW x) : ℂ)) =
        ∏ p ∈ (Finset.Icc 1 ⌊wParam x⌋₊).filter Nat.Prime, (1 - (p : ℂ)⁻¹)⁻¹ := by
      have hr := congrArg Complex.ofReal (nat_totient_modulusW_ratio x)
      rw [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast,
        Complex.ofReal_prod] at hr
      refine hr.trans (Finset.prod_congr rfl fun p _ ↦ ?_)
      simp only [Complex.ofReal_inv, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_natCast]
    rw [hrat, ← Finset.prod_pow]
    simp_rw [tinyPrimeFactor_def]
    rw [Finset.prod_comm, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hpr := (Finset.mem_filter.mp hp).2
    have h1mp_ne : (1 : ℂ) - (p : ℂ)⁻¹ ≠ 0 := fun h0 ↦ by
      have heq : (p : ℂ) = 1 := inv_eq_one.mp (sub_eq_zero.mp h0).symm
      have hre := congrArg Complex.re heq
      norm_cast at hre; exact hpr.ne_one hre
    have hpow_prod : ((1 - (p : ℂ)⁻¹)⁻¹) ^ KParam x =
        ∏ _i : Fin (KParam x), (1 - (p : ℂ)⁻¹)⁻¹ := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hpow_prod, zetaLocalMultiplier_def, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← mul_div_assoc, ← mul_assoc, inv_mul_cancel₀ h1mp_ne, one_mul]
  have hzeta_eq : ∏ i : Fin (KParam x), localZetaRatio x A (i.1 + 1) (tt i).1 (tt i).2 =
      ∏ i : Fin (KParam x),
        riemannZeta (1 + complexShift x A (i.1 + 1) (tt i).1 + complexShift x A (i.1 +
          1) (tt i).2) /
          (riemannZeta (1 + complexShift x A (i.1 + 1) (tt i).1) *
            riemannZeta (1 + complexShift x A (i.1 + 1) (tt i).2)) :=
    Finset.prod_congr rfl fun i _ ↦ localZetaRatio_def x A (i.1 + 1) (tt i).1 (tt i).2
  have hcoord_eq : ∏ i : Fin (KParam x), coordKernel x A (i.1 + 1) (tt i).1 (tt i).2 =
      ((modulusW x : ℂ) / (Nat.totient (modulusW x) : ℂ)) ^ KParam x *
        (∏ i : Fin (KParam x), tinyPrimeFactor x A (i.1 + 1) (tt i).1 (tt i).2) *
        (∏ i : Fin (KParam x),
          riemannZeta
              (1 + complexShift x A (i.1 + 1) (tt i).1 + complexShift x A (i.1 + 1) (tt i).2) /
            (riemannZeta (1 + complexShift x A (i.1 + 1) (tt i).1) *
              riemannZeta (1 + complexShift x A (i.1 + 1) (tt i).2))) *
        fourierWeightProd x tt := by
    simp_rw [coordKernel_def]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← hzeta_eq, fourierWeightProd, Finset.prod_mul_distrib]
    ring
  rw [htiny_eq, hcoord_eq]
  simp_rw [div_eq_mul_inv, mul_inv]; ring

private noncomputable def fourierWeightReal (x : ℝ) (tt : Fin (KParam x) → ℝ × ℝ) : ℝ :=
  ∏ i : Fin (KParam x), gevreyAutoconvFourier (tt i).1 * gevreyAutoconvFourier (tt i).2

private lemma fourierWeightReal_nonneg (x : ℝ) (tt : Fin (KParam x) → ℝ × ℝ) :
    0 ≤ fourierWeightReal x tt :=
  Finset.prod_nonneg fun _ _ ↦
    mul_nonneg (gevreyAutoconvFourier_nonneg _) (gevreyAutoconvFourier_nonneg _)

private lemma integrable_fourierWeightReal (x : ℝ) : Integrable (fourierWeightReal x) := by
  have h1 : Integrable (fun q : ℝ × ℝ ↦
      gevreyAutoconvFourier q.1 * gevreyAutoconvFourier q.2) := by
    rw [Measure.volume_eq_prod]
    exact integrable_gevreyAutoconvFourier.mul_prod integrable_gevreyAutoconvFourier
  exact Integrable.fintype_prod fun _ ↦ h1

private lemma norm_admissibleSummand_mul_fourier_le {x A sMin : ℝ} (hsMin : 0 < sMin)
    (hlog : ∀ i : Fin (KParam x), sMin ≤ 1 / Real.log (RParam x A (i.1 + 1)))
    (kStar dStar : ℕ) (dd' : (Fin (KParam x) → ℕ) × (Fin (KParam x) → ℕ))
    (tt : Fin (KParam x) → ℝ × ℝ) :
    ‖admissibleSummand (KParam x) (primorialW x) kStar dStar
        (fun i ↦ complexShift x A (i.1 + 1) (tt i).1)
        (fun i ↦ complexShift x A (i.1 + 1) (tt i).2) dd' * fourierWeightProd x tt‖ ≤
      ‖admissibleSummand (KParam x) (primorialW x) kStar dStar
        (fun _ ↦ (sMin : ℂ)) (fun _ ↦ (sMin : ℂ)) dd'‖ * fourierWeightReal x tt := by
  have _ := hsMin
  rw [norm_mul, fourierWeightProd, norm_prod]
  have hΦ_eq : ∏ i : Fin (KParam x),
      ‖(gevreyAutoconvFourier (tt i).1 : ℂ) * (gevreyAutoconvFourier (tt i).2 : ℂ)‖ =
      fourierWeightReal x tt := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (gevreyAutoconvFourier_nonneg _),
      abs_of_nonneg (gevreyAutoconvFourier_nonneg _)]
  rw [hΦ_eq]
  refine mul_le_mul_of_nonneg_right ?_ (fourierWeightReal_nonneg x tt)
  by_cases hadm : IsAdmissibleTuple (KParam x) (primorialW x) kStar dStar dd'.1 dd'.2
  · have hpos (i : Fin (KParam x)) : 1 ≤ dd'.1 i ∧ 1 ≤ dd'.2 i :=
      have h := ((isAdmissibleTuple_def _ _ _ _ _ _).mp hadm).1 i; ⟨h.1, h.2.1⟩
    rw [admissibleSummand_def, admissibleSummand_def, ite_eq_left hadm, ite_eq_left hadm,
      norm_div, norm_div, norm_prod, norm_prod]
    refine div_le_div_of_nonneg_right (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
      fun i _ ↦ ?_) (norm_nonneg _)
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul]
    have hc1 : ‖(dd'.1 i : ℂ) ^ (-complexShift x A (i.1 + 1) (tt i).1)‖ ≤
        ‖(dd'.1 i : ℂ) ^ (-(sMin : ℂ))‖ := by
      have h1p : 0 < dd'.1 i := (hpos i).1
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast h1p),
        Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast h1p), Complex.neg_re,
        Complex.neg_re, complexShift_re, Complex.ofReal_re]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (hpos i).1) (neg_le_neg (hlog i))
    have hc2 : ‖(dd'.2 i : ℂ) ^ (-complexShift x A (i.1 + 1) (tt i).2)‖ ≤
        ‖(dd'.2 i : ℂ) ^ (-(sMin : ℂ))‖ := by
      have h2p : 0 < dd'.2 i := (hpos i).2
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast h2p),
        Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast h2p), Complex.neg_re,
        Complex.neg_re, complexShift_re, Complex.ofReal_re]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (hpos i).2) (neg_le_neg (hlog i))
    have hmu_nn : 0 ≤ ‖(ArithmeticFunction.moebius (dd'.1 i) : ℂ) *
        (ArithmeticFunction.moebius (dd'.2 i) : ℂ)‖ := norm_nonneg _
    rw [norm_mul] at hmu_nn
    gcongr
  · simp [admissibleSummand_of_not_admissible _ _ hadm]

private lemma integrable_admissibleSummand_mul_fourier {x A sMin : ℝ} (hsMin : 0 < sMin)
    (hlog : ∀ i : Fin (KParam x), sMin ≤ 1 / Real.log (RParam x A (i.1 + 1)))
    (kStar dStar : ℕ) (dd' : (Fin (KParam x) → ℕ) × (Fin (KParam x) → ℕ)) :
    Integrable (fun tt : Fin (KParam x) → ℝ × ℝ ↦
      admissibleSummand (KParam x) (primorialW x) kStar dStar
        (fun i ↦ complexShift x A (i.1 + 1) (tt i).1)
        (fun i ↦ complexShift x A (i.1 + 1) (tt i).2) dd' * fourierWeightProd x tt) := by
  have hcont : Continuous (fun tt : Fin (KParam x) → ℝ × ℝ ↦
      admissibleSummand (KParam x) (primorialW x) kStar dStar
        (fun i ↦ complexShift x A (i.1 + 1) (tt i).1)
        (fun i ↦ complexShift x A (i.1 + 1) (tt i).2) dd' * fourierWeightProd x tt) := by
    have hΦ_c : Continuous (fourierWeightProd x) := continuous_finsetProd _ fun i _ ↦ by
      have happ : Continuous fun tt : Fin (KParam x) → ℝ × ℝ ↦ tt i := continuous_apply i
      exact (Complex.continuous_ofReal.comp
        ((continuous_gevreyAutoconvFourier.comp continuous_fst).comp happ)).mul
        (Complex.continuous_ofReal.comp
          ((continuous_gevreyAutoconvFourier.comp continuous_snd).comp happ))
    by_cases hadm : IsAdmissibleTuple (KParam x) (primorialW x) kStar dStar dd'.1 dd'.2
    · have hpos (i : Fin (KParam x)) : 1 ≤ dd'.1 i ∧ 1 ≤ dd'.2 i :=
        have h := ((isAdmissibleTuple_def _ _ _ _ _ _).mp hadm).1 i; ⟨h.1, h.2.1⟩
      simp only [admissibleSummand_def, ite_eq_left hadm]
      refine (((continuous_finsetProd _ fun i _ ↦ ?_).div_const _).mul hΦ_c)
      have happ : Continuous fun tt : Fin (KParam x) → ℝ × ℝ ↦ tt i := continuous_apply i
      have hc1 : Continuous (fun tt : Fin (KParam x) → ℝ × ℝ ↦
          (dd'.1 i : ℂ) ^ (-complexShift x A (i.1 + 1) (tt i).1)) :=
        ((continuous_nat_cpow_neg_shift x A (i.1 + 1) (hpos i).1).comp continuous_fst).comp happ
      have hc2 : Continuous (fun tt : Fin (KParam x) → ℝ × ℝ ↦
          (dd'.2 i : ℂ) ^ (-complexShift x A (i.1 + 1) (tt i).2)) :=
        ((continuous_nat_cpow_neg_shift x A (i.1 + 1) (hpos i).2).comp continuous_snd).comp happ
      exact ((continuous_const.mul hc1).mul hc2)
    · simp_rw [admissibleSummand_of_not_admissible _ _ hadm, zero_mul]
      exact continuous_zero
  exact ((integrable_fourierWeightReal x).const_mul
      ‖admissibleSummand (KParam x) (primorialW x) kStar dStar
        (fun _ ↦ (sMin : ℂ)) (fun _ ↦ (sMin : ℂ)) dd'‖).mono'
    hcont.aestronglyMeasurable
    (Eventually.of_forall fun tt ↦
      norm_admissibleSummand_mul_fourier_le hsMin hlog kStar dStar dd' tt)

/-- Exact multivariate Fourier integral representation of `sieveMainTerm` in terms of
`coordKernel` and `normEulerLocalFactor`. -/
theorem sieveMainTerm_eq_integral_normEuler (x A : ℝ)
    (hK1 : 1 ≤ KParam x) (hKw : (KParam x : ℝ) < wParam x) (hw2 : 2 ≤ wParam x)
    (h8Kw : 8 * (KParam x : ℝ) ≤ wParam x)
    (hR2 : ∀ k : ℕ, 1 ≤ k → (2 : ℝ) ≤ RParam x A k)
    (hlog : ∀ k ∈ Finset.Icc 1 (KParam x), 0 < Real.log (RParam x A k))
    (kStar dStar : ℕ) (hd1 : 1 ≤ dStar) (hdsq : Squarefree dStar)
    (hdP : Nat.Coprime dStar (primorialW x)) :
    (sieveMainTerm gevreyAutoconvBumpTilted x A kStar dStar : ℂ) =
      ∫ tt : Fin (KParam x) → ℝ × ℝ,
        (∏ i : Fin (KParam x), coordKernel x A (i.1 + 1) (tt i).1 (tt i).2) *
          ∏' p : {p : ℕ // p.Prime ∧ wParam x < (p : ℝ)},
            normEulerLocalFactor (KParam x) kStar dStar p.1
              (fun i ↦ complexShift x A (i.1 + 1) (tt i).1)
              (fun i ↦ complexShift x A (i.1 + 1) (tt i).2) := by
  have hPw : ∀ p : ℕ, p.Prime → (p ∣ primorialW x ↔ (p : ℝ) ≤ wParam x) :=
    fun p hp ↦ prime_dvd_primorialW_iff (by linarith) hp
  have hlogi (i : Fin (KParam x)) : 0 < Real.log (RParam x A (i.1 + 1)) :=
    hlog (i.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, i.2⟩)
  have hne : (Finset.univ : Finset (Fin (KParam x))).Nonempty :=
    ⟨⟨0, hK1⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, -, hi₀⟩ := (Finset.univ : Finset (Fin (KParam x))).exists_min_image
    (fun i ↦ 1 / Real.log (RParam x A (i.1 + 1))) hne
  obtain ⟨sMin, hsMin_pos, hsMin_le⟩ : ∃ sMin : ℝ, 0 < sMin ∧
      ∀ i : Fin (KParam x), sMin ≤ 1 / Real.log (RParam x A (i.1 + 1)) :=
    ⟨1 / Real.log (RParam x A (i₀.1 + 1)), one_div_pos.mpr (hlogi i₀),
      fun i ↦ hi₀ i (Finset.mem_univ i)⟩
  have hsum_a₀ : Summable (fun dd' ↦
      ‖admissibleSummand (KParam x) (primorialW x) kStar dStar
        (fun _ ↦ (sMin : ℂ)) (fun _ ↦ (sMin : ℂ)) dd'‖) :=
    summable_norm_admissibleSummand hPw hd1 hdsq hdP hsMin_pos
      (fun _ ↦ by rw [Complex.ofReal_re]) (fun _ ↦ by rw [Complex.ofReal_re])
  have hΦ_int := integrable_fourierWeightReal x
  have hF_int := fun dd' ↦
    integrable_admissibleSummand_mul_fourier hsMin_pos hsMin_le kStar dStar dd'
  have hF_sum : Summable fun dd' ↦ ∫ tt : Fin (KParam x) → ℝ × ℝ,
      ‖admissibleSummand (KParam x) (primorialW x) kStar dStar
        (fun i ↦ complexShift x A (i.1 + 1) (tt i).1)
        (fun i ↦ complexShift x A (i.1 + 1) (tt i).2) dd' * fourierWeightProd x tt‖ :=
    (hsum_a₀.mul_right (∫ tt, fourierWeightReal x tt)).of_nonneg_of_le
      (fun dd' ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      fun dd' ↦ (integral_mono (hF_int dd').norm (hΦ_int.const_mul _)
        (norm_admissibleSummand_mul_fourier_le hsMin_pos hsMin_le kStar dStar dd')).trans_eq
        (integral_const_mul _ _)
  have hcomm := integral_tsum_of_summable_integral_norm hF_int hF_sum
  have hlhs_eq := (tsum_integral_admissibleSummand_mul_fourier x A hR2 kStar dStar).symm
  have hrhs_eq :
      (∫ tt : Fin (KParam x) → ℝ × ℝ, ∑' dd',
        admissibleSummand (KParam x) (primorialW x) kStar dStar
          (fun i ↦ complexShift x A (i.1 + 1) (tt i).1)
          (fun i ↦ complexShift x A (i.1 + 1) (tt i).2) dd' * fourierWeightProd x tt) =
        ∫ tt : Fin (KParam x) → ℝ × ℝ,
          (∏ i : Fin (KParam x), coordKernel x A (i.1 + 1) (tt i).1 (tt i).2) *
            ∏' p : {p : ℕ // p.Prime ∧ wParam x < (p : ℝ)},
              normEulerLocalFactor (KParam x) kStar dStar p.1
                (fun i ↦ complexShift x A (i.1 + 1) (tt i).1)
                (fun i ↦ complexShift x A (i.1 + 1) (tt i).2) := by
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun tt ↦ ?_)
    dsimp only
    rw [tsum_mul_right]
    exact coord_norm_euler_integrand_eq x A hK1 hKw hw2 h8Kw hlog kStar dStar hd1 hdsq hdP tt
  rw [hlhs_eq, hcomm, hrhs_eq]

private lemma sieveMainTerm_eq_tsum_dirichlet (x A : ℝ)
    (hK1 : 1 ≤ KParam x) (hKw : (KParam x : ℝ) < wParam x) (hw2 : 2 ≤ wParam x)
    (h8Kw : 8 * (KParam x : ℝ) ≤ wParam x)
    (hR2 : ∀ k : ℕ, 1 ≤ k → (2 : ℝ) ≤ RParam x A k)
    (hlog : ∀ k ∈ Finset.Icc 1 (KParam x), 0 < Real.log (RParam x A k))
    (kStar dStar : ℕ) (hd1 : 1 ≤ dStar) (hdsq : Squarefree dStar)
    (hdP : Nat.Coprime dStar (primorialW x))
    {C : (Fin (KParam x) → ℕ) × (Fin (KParam x) → ℕ) → ℂ}
    (hC_pos : ∀ mm', C mm' ≠ 0 → ∀ i, 1 ≤ mm'.1 i ∧ 1 ≤ mm'.2 i)
    (hC_sum : Summable fun mm' ↦ ‖C mm'‖)
    (hC_eval : ∀ w w' : Fin (KParam x) → ℂ, (∀ i, 0 < (w i).re ∧ 0 < (w' i).re) →
      ∏' p : {p : ℕ // p.Prime ∧ wParam x < (p : ℝ)},
          normEulerLocalFactor (KParam x) kStar dStar p.1 w w' =
        ∑' mm', C mm' * ∏ i : Fin (KParam x), (mm'.1 i : ℂ) ^ (-w i) * (mm'.2 i : ℂ) ^ (-w' i)) :
    (sieveMainTerm gevreyAutoconvBumpTilted x A kStar dStar : ℂ) =
      ∑' mm', C mm' * ∏ i : Fin (KParam x), coordIntegral x A (i.1 + 1) (mm'.1 i) (mm'.2 i) := by
  have hlogi (i : Fin (KParam x)) : 0 < Real.log (RParam x A (i.1 + 1)) :=
    hlog (i.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, i.2⟩)
  let K_abs : (Fin (KParam x) → ℝ × ℝ) → ℝ := fun tt ↦
    ∏ i : Fin (KParam x), ‖coordKernel x A (i.1 + 1) (tt i).1 (tt i).2‖
  have hK_int : Integrable K_abs :=
    Integrable.fintype_prod fun i ↦ (integrable_coordKernel_of_log_pos (hlogi i)).norm
  let G : (Fin (KParam x) → ℕ) × (Fin (KParam x) → ℕ) → (Fin (KParam x) → ℝ × ℝ) → ℂ :=
    fun mm' tt ↦ C mm' *
      ∏ i : Fin (KParam x),
        (mm'.1 i : ℂ) ^ (-complexShift x A (i.1 + 1) (tt i).1) *
        (mm'.2 i : ℂ) ^ (-complexShift x A (i.1 + 1) (tt i).2) *
        coordKernel x A (i.1 + 1) (tt i).1 (tt i).2
  have hG_norm (mm' : (Fin (KParam x) → ℕ) × (Fin (KParam x) → ℕ))
      (tt : Fin (KParam x) → ℝ × ℝ) : ‖G mm' tt‖ ≤ ‖C mm'‖ * K_abs tt := by
    by_cases h0 : C mm' = 0
    · simp [G, h0]
    · have hm := hC_pos mm' h0
      dsimp only [G, K_abs]
      rw [norm_mul, norm_prod]
      refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
        fun i _ ↦ ?_) (norm_nonneg _)
      rw [norm_mul, norm_mul]
      have h1 := norm_nat_cpow_neg_shift_le_one (hlogi i) (hm i).1 (tt i).1
      have h2 := norm_nat_cpow_neg_shift_le_one (hlogi i) (hm i).2 (tt i).2
      calc ‖(mm'.1 i : ℂ) ^ (-complexShift x A (i.1 + 1) (tt i).1)‖ *
            ‖(mm'.2 i : ℂ) ^ (-complexShift x A (i.1 + 1) (tt i).2)‖ *
            ‖coordKernel x A (i.1 + 1) (tt i).1 (tt i).2‖
          ≤ 1 * 1 * ‖coordKernel x A (i.1 + 1) (tt i).1 (tt i).2‖ := by gcongr
        _ = ‖coordKernel x A (i.1 + 1) (tt i).1 (tt i).2‖ := by ring
  have hG_int (mm' : (Fin (KParam x) → ℕ) × (Fin (KParam x) → ℕ)) : Integrable (G mm') := by
    by_cases h0 : C mm' = 0
    · simp [G, h0]
    · have hm := hC_pos mm' h0
      have hcont : Continuous (G mm') := by
        refine continuous_const.mul (continuous_finsetProd _ fun i _ ↦ ?_)
        have happ : Continuous fun tt : Fin (KParam x) → ℝ × ℝ ↦ tt i := continuous_apply i
        have hc1 := ((continuous_nat_cpow_neg_shift x A (i.1 + 1) (hm i).1).comp
          continuous_fst).comp happ
        have hc2 := ((continuous_nat_cpow_neg_shift x A (i.1 + 1) (hm i).2).comp
          continuous_snd).comp happ
        have hck := (continuous_coordKernel (hlogi i)).comp happ
        exact (hc1.mul hc2).mul hck
      exact (hK_int.const_mul ‖C mm'‖).mono' hcont.aestronglyMeasurable
        (Eventually.of_forall fun tt ↦ hG_norm mm' tt)
  have hG_sum : Summable fun mm' ↦ ∫ tt : Fin (KParam x) → ℝ × ℝ, ‖G mm' tt‖ :=
    (hC_sum.mul_right (∫ tt, K_abs tt)).of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      fun mm' ↦ (integral_mono (hG_int mm').norm (hK_int.const_mul _) (hG_norm mm')).trans_eq
        (integral_const_mul _ _)
  have hcomm := integral_tsum_of_summable_integral_norm hG_int hG_sum
  rw [sieveMainTerm_eq_integral_normEuler x A hK1 hKw hw2 h8Kw hR2 hlog kStar dStar hd1 hdsq hdP]
  have hint_eq :
      (∫ tt : Fin (KParam x) → ℝ × ℝ,
        (∏ i : Fin (KParam x), coordKernel x A (i.1 + 1) (tt i).1 (tt i).2) *
          ∏' p : {p : ℕ // p.Prime ∧ wParam x < (p : ℝ)},
            normEulerLocalFactor (KParam x) kStar dStar p.1
              (fun i ↦ complexShift x A (i.1 + 1) (tt i).1)
              (fun i ↦ complexShift x A (i.1 + 1) (tt i).2)) =
        ∫ tt : Fin (KParam x) → ℝ × ℝ, ∑' mm', G mm' tt := by
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun tt ↦ ?_)
    dsimp only
    have hwa (i : Fin (KParam x)) : 0 < (complexShift x A (i.1 + 1) (tt i).1).re ∧
        0 < (complexShift x A (i.1 + 1) (tt i).2).re := by
      rw [complexShift_re, complexShift_re]
      exact ⟨one_div_pos.mpr (hlogi i), one_div_pos.mpr (hlogi i)⟩
    rw [hC_eval _ _ hwa, ← tsum_mul_left]
    refine tsum_congr fun mm' ↦ ?_
    dsimp only [G]
    rw [mul_left_comm, ← Finset.prod_mul_distrib]
    congr 1; refine Finset.prod_congr rfl fun i _ ↦ by ring
  rw [hint_eq, ← hcomm]
  refine tsum_congr fun mm' ↦ ?_
  by_cases h0 : C mm' = 0
  · simp [G, h0]
  · have hm := hC_pos mm' h0
    dsimp only [G]
    let ψ : Fin (KParam x) → ℝ × ℝ → ℂ := fun i q ↦
      (mm'.1 i : ℂ) ^ (-complexShift x A (i.1 + 1) q.1) *
      (mm'.2 i : ℂ) ^ (-complexShift x A (i.1 + 1) q.2) *
      coordKernel x A (i.1 + 1) q.1 q.2
    rw [integral_const_mul,
      show (∫ a : Fin (KParam x) → ℝ × ℝ, ∏ i : Fin (KParam x),
          (mm'.1 i : ℂ) ^ (-complexShift x A (i.1 + 1) (a i).1) *
          (mm'.2 i : ℂ) ^ (-complexShift x A (i.1 + 1) (a i).2) *
          coordKernel x A (i.1 + 1) (a i).1 (a i).2) =
        ∫ a : Fin (KParam x) → ℝ × ℝ, ∏ i : Fin (KParam x), ψ i (a i) from rfl,
      integral_fintype_prod_volume_eq_prod]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [coordIntegral_def, Measure.volume_eq_prod, integral_prod]
    refine (integrable_mediumPrime_mul_coordKernel_of_log_pos (hlogi i) (hm i).1 (hm i).2 ∅
      (by simp)).congr (Eventually.of_forall fun q ↦ ?_)
    dsimp only [ψ]; simp

end IntegralRepresentation

/-! ### 3. Main-Term Asymptotic and Large-Prime Upper Bound -/

section MainAndLargeBounds

private lemma norm_prod_sub_prod_le {ι : Type*} (s : Finset ι) (z w : ι → ℂ)
    {a b : ι → ℝ} (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i)
    (hz : ∀ i ∈ s, ‖z i‖ ≤ a i) (hw : ∀ i ∈ s, ‖w i‖ ≤ b i)
    {M : ι → ℝ} (hM : ∀ i ∈ s, a i ≤ M i ∧ b i ≤ M i)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hdiff : ∀ i ∈ s, ‖z i - w i‖ ≤ ε * M i) :
    ‖(∏ i ∈ s, z i) - (∏ i ∈ s, w i)‖ ≤ (s.card : ℝ) * ε * ∏ i ∈ s, M i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j t hjt ih =>
    have hM_nn : ∀ i ∈ insert j t, 0 ≤ M i := fun i hi ↦ (ha i hi).trans (hM i hi).1
    have ht_ih := ih (fun i hi ↦ ha i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hb i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hz i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hw i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hM i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hdiff i (Finset.mem_insert_of_mem hi))
    rw [Finset.prod_insert hjt, Finset.prod_insert hjt, Finset.prod_insert hjt,
      Finset.card_insert_of_notMem hjt]
    have hsplit : z j * (∏ i ∈ t, z i) - w j * (∏ i ∈ t, w i) =
        (z j - w j) * (∏ i ∈ t, z i) + w j * ((∏ i ∈ t, z i) - (∏ i ∈ t, w i)) := by ring
    rw [hsplit]
    have hprod_z : ‖∏ i ∈ t, z i‖ ≤ ∏ i ∈ t, M i := by
      rw [norm_prod]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i hi ↦
        (hz i (Finset.mem_insert_of_mem hi)).trans (hM i (Finset.mem_insert_of_mem hi)).1
    have hzw := hdiff j (Finset.mem_insert_self j t)
    have hwj := (hw j (Finset.mem_insert_self j t)).trans (hM j (Finset.mem_insert_self j t)).2
    have h1 := mul_le_mul hzw hprod_z (norm_nonneg _)
      (mul_nonneg hε0 (hM_nn j (Finset.mem_insert_self j t)))
    have h2 := mul_le_mul hwj ht_ih (norm_nonneg _) (hM_nn j (Finset.mem_insert_self j t))
    have htri := norm_add_le ((z j - w j) * ∏ i ∈ t, z i)
      (w j * ((∏ i ∈ t, z i) - ∏ i ∈ t, w i))
    rw [norm_mul, norm_mul] at htri
    push_cast
    linarith [h1, h2]

private lemma eventually_pow_one_add_le_two {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∀ᶠ x : ℝ in atTop,
      (1 + C₀ * (Real.log x) ^ (-(7 : ℝ) / 10)) ^ KParam x ≤ 2 ∧
      (KParam x : ℝ) * (C₀ * (Real.log x) ^ (-(7 : ℝ) / 10)) ≤
        (1 / 4 : ℝ) * (Real.log x) ^ (-(1 / 2 : ℝ)) ∧
      Real.exp (150 * (KParam x : ℝ) ^ 2 / wParam x) - 1 ≤
        (1 / 4 : ℝ) * (Real.log x) ^ (-(1 / 2 : ℝ)) := by
  have h1 : ∀ᶠ x : ℝ in atTop,
      (Real.log x) ^ (1 / 1000 : ℝ) * (C₀ * (Real.log x) ^ (-(7 : ℝ) / 10)) ≤
        (1 / 4 : ℝ) * (Real.log x) ^ (-(1 / 2 : ℝ)) := by
    have ht : Tendsto (fun x : ℝ ↦ C₀ * (Real.log x) ^ (-(199 / 1000 : ℝ))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero] using
        ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 199 / 1000)).comp
          Real.tendsto_log_atTop).const_mul C₀
    filter_upwards [ht.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
      Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with x hx hL1
    have hL0 : 0 < Real.log x := zero_lt_one.trans_le hL1
    have heq : (Real.log x) ^ (1 / 1000 : ℝ) * (C₀ * (Real.log x) ^ (-(7 : ℝ) / 10)) =
        (C₀ * (Real.log x) ^ (-(199 / 1000 : ℝ))) * (Real.log x) ^ (-(1 / 2 : ℝ)) := by
      rw [mul_left_comm, mul_assoc, ← Real.rpow_add hL0, ← Real.rpow_add hL0]; congr 2; norm_num
    rw [heq]
    exact mul_le_mul_of_nonneg_right hx.le (Real.rpow_nonneg hL0.le _)
  have h2 : ∀ᶠ x : ℝ in atTop,
      150 * ((Real.log x) ^ (1 / 1000 : ℝ)) ^ 2 / ((3 / 20 : ℝ) * Real.log x) ≤
        min (1 / 2 : ℝ) ((1 / 8 : ℝ) * (Real.log x) ^ (-(1 / 2 : ℝ))) := by
    have ht : Tendsto (fun x : ℝ ↦ 1000 * (Real.log x) ^ (-(498 / 1000 : ℝ))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero] using
        ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 498 / 1000)).comp
          Real.tendsto_log_atTop).const_mul 1000
    filter_upwards [ht.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8)),
      Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with x hx hL1
    have hL0 : 0 < Real.log x := zero_lt_one.trans_le hL1
    have heq : 150 * ((Real.log x) ^ (1 / 1000 : ℝ)) ^ 2 / ((3 / 20 : ℝ) * Real.log x) =
        (1000 * (Real.log x) ^ (-(498 / 1000 : ℝ))) * (Real.log x) ^ (-(1 / 2 : ℝ)) := by
      have hexp : (Real.log x) ^ (-(498 / 1000 : ℝ)) * (Real.log x) ^ (-(1 / 2 : ℝ)) =
          (Real.log x) ^ ((1 / 1000 : ℝ) * (2 : ℕ)) * (Real.log x)⁻¹ := by
        rw [← Real.rpow_add hL0, ← Real.rpow_neg_one (Real.log x), ← Real.rpow_add hL0]
        congr 1; push_cast; norm_num
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le, div_eq_mul_inv, mul_inv]
      calc 150 * (Real.log x) ^ ((1 / 1000 : ℝ) * (2 : ℕ)) * ((3 / 20 : ℝ)⁻¹ * (Real.log x)⁻¹)
          = (150 * (3 / 20 : ℝ)⁻¹) *
              ((Real.log x) ^ ((1 / 1000 : ℝ) * (2 : ℕ)) * (Real.log x)⁻¹) := by ring
        _ = 1000 * ((Real.log x) ^ (-(498 / 1000 : ℝ)) * (Real.log x) ^ (-(1 / 2 : ℝ))) := by
              rw [← hexp]; norm_num
        _ = (1000 * (Real.log x) ^ (-(498 / 1000 : ℝ))) * (Real.log x) ^ (-(1 / 2 : ℝ)) := by
              ring
    have hle1 : (Real.log x) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hL1 (by norm_num)
    refine le_min ?_ ?_
    · rw [heq]; nlinarith [Real.rpow_nonneg hL0.le (-(1 / 2 : ℝ))]
    · rw [heq]; exact mul_le_mul_of_nonneg_right hx.le (Real.rpow_nonneg hL0.le _)
  filter_upwards [h1, h2, Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ)),
    eventually_ge_atTop (1 : ℝ)] with x h1x h2x hL1 hx1
  have hL0 : 0 < Real.log x := zero_lt_one.trans_le hL1
  have hKδ : (KParam x : ℝ) * (C₀ * (Real.log x) ^ (-(7 : ℝ) / 10)) ≤
      (1 / 4 : ℝ) * (Real.log x) ^ (-(1 / 2 : ℝ)) :=
    (mul_le_mul_of_nonneg_right (KParam_cast_le hx1) (by positivity)).trans h1x
  have hKδ_le : (KParam x : ℝ) * (C₀ * (Real.log x) ^ (-(7 : ℝ) / 10)) ≤ 1 / 4 :=
    hKδ.trans (by
      linarith [Real.rpow_le_one_of_one_le_of_nonpos hL1 (by norm_num : -(1 / 2 : ℝ) ≤ 0)])
  have hpow2 : (1 + C₀ * (Real.log x) ^ (-(7 : ℝ) / 10)) ^ KParam x ≤ 2 := by
    calc (1 + C₀ * (Real.log x) ^ (-(7 : ℝ) / 10)) ^ KParam x
        ≤ (Real.exp (C₀ * (Real.log x) ^ (-(7 : ℝ) / 10))) ^ KParam x :=
          pow_le_pow_left₀ (by positivity)
            (by linarith [Real.add_one_le_exp (C₀ * (Real.log x) ^ (-(7 : ℝ) / 10))]) _
      _ = Real.exp ((KParam x : ℝ) * (C₀ * (Real.log x) ^ (-(7 : ℝ) / 10))) := by
          rw [← Real.exp_nat_mul]
      _ ≤ Real.exp (1 / 2 : ℝ) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ 2 := by
          have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
            rw [← Real.exp_nat_mul]; norm_num
          nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2 : ℝ)]
  let u : ℝ := 150 * (KParam x : ℝ) ^ 2 / wParam x
  have hu_le : u ≤ min (1 / 2 : ℝ) ((1 / 8 : ℝ) * (Real.log x) ^ (-(1 / 2 : ℝ))) := by
    dsimp only [u]; rw [wParam_def]
    exact le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (KParam_cast_le hx1) 2) (by norm_num))
      (mul_nonneg (by norm_num) hL0.le)) h2x
  have hu0 : 0 ≤ u := by dsimp only [u]; rw [wParam_def]; positivity
  have hu_half : u ≤ 1 / 2 := hu_le.trans (min_le_left _ _)
  have hexp_u : Real.exp u - 1 ≤ 2 * u := by
    have h1u : 0 < 1 - u := by linarith
    have hle : Real.exp u ≤ (1 - u)⁻¹ := by
      rw [← inv_inv (Real.exp u), ← Real.exp_neg]
      exact inv_anti₀ h1u (by linarith [Real.add_one_le_exp (-u)])
    have h2u : (1 - u)⁻¹ - 1 ≤ 2 * u := by
      rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ h1u]; nlinarith
    linarith
  exact ⟨hpow2, hKδ, hexp_u.trans (by linarith [hu_le.trans (min_le_right _ _)])⟩

/-- Main-term asymptotic approximation for `sieveMainTerm gevreyAutoconvBumpTilted x A kStar 1`,
matching `sieveMainProd x A` up to relative error `(log x) ^ (-(1 / 2 : ℝ))`. -/
theorem eventually_sieveMainTerm_one_approx {A : ℝ} (hA : 0 ≤ A) :
    ∀ᶠ x : ℝ in Filter.atTop, ∀ kStar : ℕ,
      |sieveMainTerm gevreyAutoconvBumpTilted x A kStar 1 - sieveMainProd x A| ≤
        (Real.log x) ^ (-(1 / 2 : ℝ)) * sieveMainProd x A := by
  obtain ⟨C₀, hC₀, hci_bd⟩ := eventually_norm_coordIntegral_le
  obtain ⟨C₁, hC₁, hci1_sub⟩ := eventually_norm_coordIntegral_one_sub_le
  let Cmax : ℝ := max C₀ C₁
  have hCmax : 0 < Cmax := lt_of_lt_of_le hC₀ (le_max_left _ _)
  filter_upwards [eventually_log_x_bounds hA, hci_bd hA, hci1_sub hA,
    eventually_pow_one_add_le_two hCmax.le,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with
    x ⟨hK1, hKw, hw2, h8Kw, hR2, _, hlog⟩ hbd_x hsub_x ⟨hpow2, hKδ, hexp_sub⟩ hL1 kStar
  obtain ⟨C, hC_pos, hC_one, hC_sum, hC_tail, hC_eval⟩ :=
    exists_dirichletSeries_normEuler_one (K := KParam x) (kStar := kStar) hK1 h8Kw
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub,
    sieveMainTerm_eq_tsum_dirichlet x A hK1 hKw hw2 h8Kw hR2 hlog kStar 1 le_rfl squarefree_one
      (Nat.coprime_one_left _) hC_pos hC_sum (fun w w' hw ↦ hC_eval w w' hw)]
  let z1 : (Fin (KParam x) → ℕ) × (Fin (KParam x) → ℕ) := (fun _ ↦ 1, fun _ ↦ 1)
  have hsumm : Summable fun mm' ↦
      ‖C mm' * ∏ i : Fin (KParam x), coordIntegral x A (i.1 + 1) (mm'.1 i) (mm'.2 i)‖ := by
    let B₀ : ℝ := (1 + C₀ * (Real.log x) ^ (-(7 : ℝ) / 10)) ^ KParam x * sieveMainProd x A
    refine hC_sum.mul_right B₀ |>.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun mm' ↦ ?_
    by_cases h0 : C mm' = 0
    · simp [h0]
    · have hm := hC_pos mm' h0
      rw [norm_mul, norm_prod]
      have hprod_le : ∏ i : Fin (KParam x),
          ‖coordIntegral x A (i.1 + 1) (mm'.1 i) (mm'.2 i)‖ ≤ B₀ := by
        calc ∏ i : Fin (KParam x), ‖coordIntegral x A (i.1 + 1) (mm'.1 i) (mm'.2 i)‖
            ≤ ∏ i : Fin (KParam x),
                coordMainFactor x A (i.1 + 1) * (1 + C₀ * (Real.log x) ^ (-(7 : ℝ) / 10)) :=
              Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦
                hbd_x (i.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, i.2⟩) _ _ (hm i).1 (hm i).2
          _ = B₀ := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
                ← sieveMainProd_eq_prod_fin]; dsimp only [B₀]; ring
      exact mul_le_mul_of_nonneg_left hprod_le (norm_nonneg _)
  rw [hsumm.of_norm.tsum_eq_add_tsum_ite z1, hC_one, one_mul]
  have hprod_nn : 0 ≤ sieveMainProd x A := (sieveMainProd_pos hlog).le
  have hmain_err : ‖(∏ i : Fin (KParam x), coordIntegral x A (i.1 + 1) 1 1) -
      (sieveMainProd x A : ℂ)‖ ≤
      (1 / 2 : ℝ) * (Real.log x) ^ (-(1 / 2 : ℝ)) * sieveMainProd x A := by
    conv_lhs => rw [sieveMainProd_eq_prod_fin, Complex.ofReal_prod]
    let M : Fin (KParam x) → ℝ := fun i ↦
      coordMainFactor x A (i.1 + 1) * (1 + Cmax * (Real.log x) ^ (-(7 : ℝ) / 10))
    have hM_pos (i : Fin (KParam x)) : 0 ≤ coordMainFactor x A (i.1 + 1) := by
      have hW : (0 : ℝ) < modulusW x := by exact_mod_cast modulusW_pos x
      have hφ : (0 : ℝ) < Nat.totient (modulusW x) := by
        exact_mod_cast Nat.totient_pos.mpr (modulusW_pos x)
      have hl := hlog (i.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, i.2⟩)
      have hc : 0 < gevreySieveConst := lt_of_lt_of_le zero_lt_one one_le_gevreySieveConst
      dsimp only [coordMainFactor]; positivity
    have hprod_M : ∏ i : Fin (KParam x), M i ≤ 2 * sieveMainProd x A := by
      calc ∏ i : Fin (KParam x), M i
          = (1 + Cmax * (Real.log x) ^ (-(7 : ℝ) / 10)) ^ KParam x *
              ∏ i : Fin (KParam x), coordMainFactor x A (i.1 + 1) := by
            simp only [M, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
              Fintype.card_fin]; ring
        _ ≤ 2 * sieveMainProd x A := by
            rw [← sieveMainProd_eq_prod_fin]
            exact mul_le_mul_of_nonneg_right hpow2 hprod_nn
    have hdiff_le := norm_prod_sub_prod_le (Finset.univ : Finset (Fin (KParam x)))
      (fun i ↦ coordIntegral x A (i.1 + 1) 1 1) (fun i ↦ (coordMainFactor x A (i.1 + 1) : ℂ))
      (a := fun i ↦ coordMainFactor x A (i.1 + 1) * (1 + C₀ * (Real.log x) ^ (-(7 : ℝ) / 10)))
      (b := fun i ↦ coordMainFactor x A (i.1 + 1))
      (fun i _ ↦ mul_nonneg (hM_pos i) (by positivity))
      (fun i _ ↦ hM_pos i)
      (fun i _ ↦ hbd_x (i.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, i.2⟩) 1 1 le_rfl le_rfl)
      (fun i _ ↦ by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hM_pos i)])
      (M := M)
      (fun i _ ↦ ⟨mul_le_mul_of_nonneg_left (by gcongr; exact le_max_left _ _) (hM_pos i),
        le_mul_of_one_le_right (hM_pos i)
          (by linarith [show 0 ≤ Cmax * (Real.log x) ^ (-(7 : ℝ) / 10) by positivity])⟩)
      (ε := Cmax * (Real.log x) ^ (-(7 : ℝ) / 10)) (by positivity)
      (fun i _ ↦ by
        have hsub_i := hsub_x (i.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, i.2⟩)
        dsimp only [M, coordMainFactor]
        push_cast at hsub_i ⊢
        have hle_c : C₁ * (Real.log x) ^ (-(7 : ℝ) / 10) ≤
            Cmax * (Real.log x) ^ (-(7 : ℝ) / 10) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
        have hpos_cmf : 0 ≤ (modulusW x : ℝ) /
            ((Nat.totient (modulusW x) : ℝ) * Real.log (RParam x A (i.1 + 1))) *
            gevreySieveConst := hM_pos i
        have h1add : (1 : ℝ) ≤ 1 + Cmax * (Real.log x) ^ (-(7 : ℝ) / 10) := by
          linarith [show (0 : ℝ) ≤ Cmax * (Real.log x) ^ (-(7 : ℝ) / 10) by positivity]
        have hle_m : (modulusW x : ℝ) /
            ((Nat.totient (modulusW x) : ℝ) * Real.log (RParam x A (i.1 + 1))) *
            gevreySieveConst * (C₁ * (Real.log x) ^ (-(7 : ℝ) / 10)) ≤
            (Cmax * (Real.log x) ^ (-(7 : ℝ) / 10)) *
              ((modulusW x : ℝ) /
                ((Nat.totient (modulusW x) : ℝ) * Real.log (RParam x A (i.1 + 1))) *
                gevreySieveConst * (1 + Cmax * (Real.log x) ^ (-(7 : ℝ) / 10))) := by
          calc (modulusW x : ℝ) /
                ((Nat.totient (modulusW x) : ℝ) * Real.log (RParam x A (i.1 + 1))) *
                gevreySieveConst * (C₁ * (Real.log x) ^ (-(7 : ℝ) / 10))
              ≤ (modulusW x : ℝ) /
                  ((Nat.totient (modulusW x) : ℝ) * Real.log (RParam x A (i.1 + 1))) *
                  gevreySieveConst * (Cmax * (Real.log x) ^ (-(7 : ℝ) / 10)) :=
                mul_le_mul_of_nonneg_left hle_c hpos_cmf
            _ ≤ ((modulusW x : ℝ) /
                  ((Nat.totient (modulusW x) : ℝ) * Real.log (RParam x A (i.1 + 1))) *
                  gevreySieveConst * (Cmax * (Real.log x) ^ (-(7 : ℝ) / 10))) *
                  (1 + Cmax * (Real.log x) ^ (-(7 : ℝ) / 10)) :=
                le_mul_of_one_le_right (mul_nonneg hpos_cmf (by positivity)) h1add
            _ = _ := by ring
        exact hsub_i.trans hle_m)
    rw [Finset.card_univ, Fintype.card_fin] at hdiff_le
    calc _ ≤
          (KParam x : ℝ) * (Cmax * (Real.log x) ^ (-(7 : ℝ) / 10)) * (2 * sieveMainProd x A) :=
          hdiff_le.trans (mul_le_mul_of_nonneg_left hprod_M (by positivity))
      _ ≤ ((1 / 4 : ℝ) * (Real.log x) ^ (-(1 / 2 : ℝ))) * (2 * sieveMainProd x A) :=
          mul_le_mul_of_nonneg_right hKδ (mul_nonneg zero_le_two hprod_nn)
      _ = (1 / 2 : ℝ) * (Real.log x) ^ (-(1 / 2 : ℝ)) * sieveMainProd x A := by ring
  have htail_err : ‖∑' mm', if mm' = z1 then (0 : ℂ) else
      C mm' * ∏ i : Fin (KParam x), coordIntegral x A (i.1 + 1) (mm'.1 i) (mm'.2 i)‖ ≤
      (1 / 2 : ℝ) * (Real.log x) ^ (-(1 / 2 : ℝ)) * sieveMainProd x A := by
    have hsumm_it : Summable fun mm' ↦ ‖if mm' = z1 then (0 : ℂ) else
        C mm' * ∏ i : Fin (KParam x), coordIntegral x A (i.1 + 1) (mm'.1 i) (mm'.2 i)‖ :=
      hsumm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun mm' ↦ by
        split_ifs
        · rw [norm_zero]; exact norm_nonneg _
        · exact le_rfl
    have htail_sum : Summable fun mm' ↦ if mm' = z1 then (0 : ℝ) else ‖C mm'‖ :=
      hC_sum.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) fun mm' ↦ by
        split_ifs <;> [exact norm_nonneg _; exact le_rfl]
    have hB_le : (1 + C₀ * (Real.log x) ^ (-(7 : ℝ) / 10)) ^ KParam x ≤ 2 :=
      (pow_le_pow_left₀ (by positivity) (by gcongr; exact le_max_left _ _) _).trans hpow2
    have hpt (mm' : (Fin (KParam x) → ℕ) × (Fin (KParam x) → ℕ)) :
        ‖if mm' = z1 then (0 : ℂ) else
            C mm' * ∏ i : Fin (KParam x), coordIntegral x A (i.1 + 1) (mm'.1 i) (mm'.2 i)‖ ≤
          (if mm' = z1 then (0 : ℝ) else ‖C mm'‖) * (2 * sieveMainProd x A) := by
      split_ifs with h
      · simp
      · by_cases h0 : C mm' = 0
        · simp [h0]
        · have hm := hC_pos mm' h0
          rw [norm_mul, norm_prod]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          calc ∏ i : Fin (KParam x), ‖coordIntegral x A (i.1 + 1) (mm'.1 i) (mm'.2 i)‖
              ≤ ∏ i : Fin (KParam x),
                  coordMainFactor x A (i.1 + 1) * (1 + C₀ * (Real.log x) ^ (-(7 : ℝ) / 10)) :=
                Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦
                  hbd_x (i.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, i.2⟩) _ _ (hm i).1 (hm i).2
            _ = (1 + C₀ * (Real.log x) ^ (-(7 : ℝ) / 10)) ^ KParam x * sieveMainProd x A := by
                rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
                  ← sieveMainProd_eq_prod_fin]; ring
            _ ≤ 2 * sieveMainProd x A :=
                mul_le_mul_of_nonneg_right hB_le hprod_nn
    calc _ ≤ ∑' mm', ‖if mm' = z1 then (0 : ℂ) else
            C mm' * ∏ i : Fin (KParam x), coordIntegral x A (i.1 + 1) (mm'.1 i) (mm'.2 i)‖ :=
          norm_tsum_le_tsum_norm hsumm_it
      _ ≤ ∑' mm', (if mm' = z1 then (0 : ℝ) else ‖C mm'‖) * (2 * sieveMainProd x A) :=
          hsumm_it.tsum_le_tsum hpt (htail_sum.mul_right _)
      _ = (∑' mm', if mm' = z1 then (0 : ℝ) else ‖C mm'‖) * (2 * sieveMainProd x A) :=
          tsum_mul_right
      _ ≤ (Real.exp (150 * (KParam x : ℝ) ^ 2 / wParam x) - 1) * (2 * sieveMainProd x A) :=
          mul_le_mul_of_nonneg_right hC_tail (mul_nonneg zero_le_two hprod_nn)
      _ ≤ ((1 / 4 : ℝ) * (Real.log x) ^ (-(1 / 2 : ℝ))) * (2 * sieveMainProd x A) :=
          mul_le_mul_of_nonneg_right hexp_sub (mul_nonneg zero_le_two hprod_nn)
      _ = (1 / 2 : ℝ) * (Real.log x) ^ (-(1 / 2 : ℝ)) * sieveMainProd x A := by ring
  rw [show (∏ i : Fin (KParam x), coordIntegral x A (i.1 + 1) 1 1) +
      (∑' mm', if mm' = z1 then (0 : ℂ) else
        C mm' * ∏ i : Fin (KParam x), coordIntegral x A (i.1 + 1) (mm'.1 i) (mm'.2 i)) -
      (sieveMainProd x A : ℂ) =
    ((∏ i : Fin (KParam x), coordIntegral x A (i.1 + 1) 1 1) - (sieveMainProd x A : ℂ)) +
      (∑' mm', if mm' = z1 then (0 : ℂ) else
        C mm' * ∏ i : Fin (KParam x), coordIntegral x A (i.1 + 1) (mm'.1 i) (mm'.2 i)) by ring]
  exact (norm_add_le _ _).trans (by linarith)

/-- Uniform upper bound for `sieveMainTerm gevreyAutoconvBumpTilted x A kStar dStar` over arbitrary
squarefree `dStar ≥ 1` supported on primes `p > wParam x`. -/
theorem eventually_sieveMainTerm_general_le {A : ℝ} (hA : 0 ≤ A) :
    ∀ᶠ x : ℝ in Filter.atTop, ∀ kStar dStar : ℕ, 1 ≤ dStar → Squarefree dStar →
      (∀ p ∈ dStar.primeFactors, wParam x < (p : ℝ)) →
      |sieveMainTerm gevreyAutoconvBumpTilted x A kStar dStar| ≤
        2 * ((8 : ℝ) ^ dStar.primeFactors.card / (dStar : ℝ)) * sieveMainProd x A := by
  obtain ⟨C₀, hC₀, hci_bd⟩ := eventually_norm_coordIntegral_le
  have hexp_K2w : ∀ᶠ x : ℝ in atTop,
      Real.exp (150 * (KParam x : ℝ) ^ 2 / wParam x) *
        (1 + C₀ * (Real.log x) ^ (-(7 : ℝ) / 10)) ^ KParam x ≤ 2 := by
    have hK2w : ∀ᶠ x : ℝ in atTop, 150 * (KParam x : ℝ) ^ 2 / wParam x ≤ 1 / 4 := by
      have ht : Tendsto (fun x : ℝ ↦ 1000 * (Real.log x) ^ (-(499 / 500 : ℝ))) atTop (𝓝 0) := by
        simpa only [Function.comp_def, mul_zero] using
          ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 499 / 500)).comp
            Real.tendsto_log_atTop).const_mul 1000
      filter_upwards [ht.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
        Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ)),
        eventually_ge_atTop (1 : ℝ)] with x hx hL1 hx1
      have hL0 : 0 < Real.log x := zero_lt_one.trans_le hL1
      have hle : 150 * (KParam x : ℝ) ^ 2 / wParam x ≤
          150 * ((Real.log x) ^ (1 / 1000 : ℝ)) ^ 2 / ((3 / 20 : ℝ) * Real.log x) := by
        rw [wParam_def]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Nat.cast_nonneg _) (KParam_cast_le hx1) 2) (by norm_num))
          (by positivity)
      have heq : 150 * ((Real.log x) ^ (1 / 1000 : ℝ)) ^ 2 / ((3 / 20 : ℝ) * Real.log x) =
          1000 * (Real.log x) ^ (-(499 / 500 : ℝ)) := by
        have hpow : (Real.log x) ^ ((1 / 1000 : ℝ) * (2 : ℕ)) * (Real.log x)⁻¹ =
            (Real.log x) ^ (-(499 / 500 : ℝ)) := by
          rw [← Real.rpow_neg_one (Real.log x), ← Real.rpow_add hL0]
          congr 1; push_cast; norm_num
        rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le, div_eq_mul_inv, mul_inv]
        calc 150 * (Real.log x) ^ ((1 / 1000 : ℝ) * (2 : ℕ)) * ((3 / 20 : ℝ)⁻¹ * (Real.log x)⁻¹)
            = (150 * (3 / 20 : ℝ)⁻¹) *
                ((Real.log x) ^ ((1 / 1000 : ℝ) * (2 : ℕ)) * (Real.log x)⁻¹) := by ring
          _ = 1000 * (Real.log x) ^ (-(499 / 500 : ℝ)) := by rw [hpow]; norm_num
      linarith
    have hKδ : ∀ᶠ x : ℝ in atTop,
        (KParam x : ℝ) * (C₀ * (Real.log x) ^ (-(7 : ℝ) / 10)) ≤ 1 / 4 := by
      have ht : Tendsto (fun x : ℝ ↦ C₀ * (Real.log x) ^ (-(699 / 1000 : ℝ))) atTop (𝓝 0) := by
        simpa only [Function.comp_def, mul_zero] using
          ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 699 / 1000)).comp
            Real.tendsto_log_atTop).const_mul C₀
      filter_upwards [ht.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
        Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ)),
        eventually_ge_atTop (1 : ℝ)] with x hx hL1 hx1
      have hL0 : 0 < Real.log x := zero_lt_one.trans_le hL1
      have hle : (KParam x : ℝ) * (C₀ * (Real.log x) ^ (-(7 : ℝ) / 10)) ≤
          (Real.log x) ^ (1 / 1000 : ℝ) * (C₀ * (Real.log x) ^ (-(7 : ℝ) / 10)) :=
        mul_le_mul_of_nonneg_right (KParam_cast_le hx1) (by positivity)
      have heq : (Real.log x) ^ (1 / 1000 : ℝ) * (C₀ * (Real.log x) ^ (-(7 : ℝ) / 10)) =
          C₀ * (Real.log x) ^ (-(699 / 1000 : ℝ)) := by
        rw [mul_left_comm, ← Real.rpow_add hL0]; congr 2; norm_num
      linarith
    filter_upwards [hK2w, hKδ, Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with
      x h1 h2 hL1
    have hL0 : 0 < Real.log x := zero_lt_one.trans_le hL1
    calc Real.exp (150 * (KParam x : ℝ) ^ 2 / wParam x) *
          (1 + C₀ * (Real.log x) ^ (-(7 : ℝ) / 10)) ^ KParam x
        ≤ Real.exp (1 / 4 : ℝ) * Real.exp (1 / 4 : ℝ) := by
          refine mul_le_mul (Real.exp_le_exp.mpr h1) ?_ (by positivity) (Real.exp_pos _).le
          calc (1 + C₀ * (Real.log x) ^ (-(7 : ℝ) / 10)) ^ KParam x
              ≤ (Real.exp (C₀ * (Real.log x) ^ (-(7 : ℝ) / 10))) ^ KParam x :=
                pow_le_pow_left₀ (by positivity)
                  (by linarith [Real.add_one_le_exp (C₀ * (Real.log x) ^ (-(7 : ℝ) / 10))]) _
            _ = Real.exp ((KParam x : ℝ) * (C₀ * (Real.log x) ^ (-(7 : ℝ) / 10))) := by
                rw [← Real.exp_nat_mul]
            _ ≤ Real.exp (1 / 4 : ℝ) := Real.exp_le_exp.mpr h2
      _ = Real.exp (1 / 2 : ℝ) := by rw [← Real.exp_add]; norm_num
      _ ≤ 2 := by
          have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
            rw [← Real.exp_nat_mul]; norm_num
          nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2 : ℝ)]
  filter_upwards [eventually_log_x_bounds hA, hci_bd hA, hexp_K2w,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with
    x ⟨hK1, hKw, hw2, h8Kw, hR2, _, hlog⟩ hbd_x h2 hL1 kStar dStar hd1 hdsq hd_gt
  have hL0 : 0 < Real.log x := zero_lt_one.trans_le hL1
  have hPw : ∀ p : ℕ, p.Prime → (p ∣ primorialW x ↔ (p : ℝ) ≤ wParam x) :=
    fun p hp ↦ prime_dvd_primorialW_iff (by linarith) hp
  have hdP : Nat.Coprime dStar (primorialW x) :=
    Nat.coprime_of_dvd fun p hp hpd hpW ↦ by
      have hp_gt := hd_gt p (Nat.mem_primeFactors.mpr ⟨hp, hpd, by omega⟩)
      linarith [(hPw p hp).mp hpW]
  obtain ⟨C, hC_pos, hC_sum, hC_le, hC_eval⟩ :=
    exists_dirichletSeries_normEuler_general (K := KParam x) (kStar := kStar)
      hK1 h8Kw hd1 hdsq hd_gt
  have htsum_eq := sieveMainTerm_eq_tsum_dirichlet x A hK1 hKw hw2 h8Kw hR2 hlog kStar dStar hd1
    hdsq hdP hC_pos hC_sum (fun w w' hw ↦ hC_eval w w' hw)
  have hprod_nn : 0 ≤ sieveMainProd x A := (sieveMainProd_pos hlog).le
  let B₀ : ℝ := (1 + C₀ * (Real.log x) ^ (-(7 : ℝ) / 10)) ^ KParam x * sieveMainProd x A
  have hB₀_nn : 0 ≤ B₀ := mul_nonneg (by positivity) hprod_nn
  have hsumm : Summable fun mm' ↦
      ‖C mm' * ∏ i : Fin (KParam x), coordIntegral x A (i.1 + 1) (mm'.1 i) (mm'.2 i)‖ := by
    refine hC_sum.mul_right B₀ |>.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun mm' ↦ ?_
    by_cases h0 : C mm' = 0
    · simp [h0]
    · have hm := hC_pos mm' h0
      rw [norm_mul, norm_prod]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      calc ∏ i : Fin (KParam x), ‖coordIntegral x A (i.1 + 1) (mm'.1 i) (mm'.2 i)‖
          ≤ ∏ i : Fin (KParam x),
              coordMainFactor x A (i.1 + 1) * (1 + C₀ * (Real.log x) ^ (-(7 : ℝ) / 10)) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦
              hbd_x (i.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, i.2⟩) _ _ (hm i).1 (hm i).2
        _ = B₀ := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
              ← sieveMainProd_eq_prod_fin]; dsimp only [B₀]; ring
  rw [← Real.norm_eq_abs, ← Complex.norm_real, htsum_eq]
  calc ‖∑' mm', C mm' * ∏ i : Fin (KParam x), coordIntegral x A (i.1 + 1) (mm'.1 i) (mm'.2 i)‖
      ≤ ∑' mm', ‖C mm' * ∏ i : Fin (KParam x), coordIntegral x A (i.1 + 1) (mm'.1 i) (mm'.2 i)‖ :=
        norm_tsum_le_tsum_norm hsumm
    _ ≤ ∑' mm', ‖C mm'‖ * B₀ := hsumm.tsum_le_tsum (fun mm' ↦ by
          by_cases h0 : C mm' = 0
          · simp [h0]
          · have hm := hC_pos mm' h0
            rw [norm_mul, norm_prod]
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            calc ∏ i : Fin (KParam x), ‖coordIntegral x A (i.1 + 1) (mm'.1 i) (mm'.2 i)‖
                ≤ ∏ i : Fin (KParam x),
                    coordMainFactor x A (i.1 + 1) * (1 + C₀ * (Real.log x) ^ (-(7 : ℝ) / 10)) :=
                  Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦
                    hbd_x (i.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, i.2⟩) _ _ (hm i).1 (hm i).2
              _ = B₀ := by
                  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
                    Fintype.card_fin, ← sieveMainProd_eq_prod_fin]; dsimp only [B₀]; ring)
        (hC_sum.mul_right B₀)
    _ = (∑' mm', ‖C mm'‖) * B₀ := tsum_mul_right
    _ ≤ (Real.exp (150 * (KParam x : ℝ) ^ 2 / wParam x) *
          ((8 : ℝ) ^ dStar.primeFactors.card / (dStar : ℝ))) * B₀ :=
        mul_le_mul_of_nonneg_right hC_le hB₀_nn
    _ = (Real.exp (150 * (KParam x : ℝ) ^ 2 / wParam x) *
          (1 + C₀ * (Real.log x) ^ (-(7 : ℝ) / 10)) ^ KParam x) *
          ((8 : ℝ) ^ dStar.primeFactors.card / (dStar : ℝ)) * sieveMainProd x A := by
        dsimp only [B₀]; ring
    _ ≤ 2 * ((8 : ℝ) ^ dStar.primeFactors.card / (dStar : ℝ)) * sieveMainProd x A := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (by positivity)) hprod_nn

end MainAndLargeBounds

end Papers.arxiv_2604_15042
