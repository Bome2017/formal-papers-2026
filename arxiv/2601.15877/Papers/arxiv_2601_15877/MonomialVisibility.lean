module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chahat Ahuja, "Visibility of Lattice Points
   across Polynomials", arXiv:2601.15877, https://arxiv.org/abs/2601.15877. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ArithmeticFunction.TotientSum
public import PaperLib.NumberTheory.EulerProduct.MoebiusFactor
public import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
public import Papers.arxiv_2601_15877.Defs

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Monomial Visibility Counterexamples and Chaubey--Pandey--Regavim Constants

Formalizes the monomial visibility density results and the Chaubey--Pandey--Regavim
Euler-product constants from `main.tex` (`arXiv:2601.15877v1`),
Section 3:
- Classical visibility for `P(x) = x` with asymptotic density `6 / π^2`, and upper density
  bounds `1 - 1 / 2^(n + 1) < 1` for every monomial `P(x) = x^n` (`n ≥ 1`), providing
  counterexamples to the unguarded statement of Corollary 3.10 (`main.tex:592–596`).
- Asymptotic density existence for `P(x) = x^2` (`quadraticVisibleSet 1 0`) via Möbius
  inversion over squarefree common divisors `(d ∣ a ∧ d^2 ∣ b)`.
- Convergence and upper bound `≤ 1` for the Chaubey--Pandey--Regavim Euler-product constants
  `𝒞_{p,q}` and `𝒞_{p,q}^*` (`main.tex:347–370`, Theorems 3.3 and 3.4), together with the
  degenerate evaluation `𝒞_{1,0}^* = 6 / π^2`.

## Main declarations

- `Papers.arxiv_2601_15877.isPolyVisible_X_iff`,
  `Papers.arxiv_2601_15877.polyCount_visibleSet_X_eq`,
  `Papers.arxiv_2601_15877.hasPolyDensity_visibleSet_X`,
  `Papers.arxiv_2601_15877.polyDensity_visibleSet_X`,
  `Papers.arxiv_2601_15877.polyDensity_visibleSet_X_ne_one`:
  visibility characterization and `6 / π^2` density for `P(x) = x`.
- `Papers.arxiv_2601_15877.not_isPolyVisible_X_pow_two_mul`,
  `Papers.arxiv_2601_15877.hasPolyDensity_visibleSet_X_pow_lt_one`:
  monomial counterexamples `P(x) = x^n` (`n ≥ 1`).
- `Papers.arxiv_2601_15877.cprPrimeConst`,
  `Papers.arxiv_2601_15877.cprCoprimeConst`,
  `Papers.arxiv_2601_15877.cprPrimeConst_le_one`,
  `Papers.arxiv_2601_15877.cprCoprimeConst_le_one`,
  `Papers.arxiv_2601_15877.cprCoprimeConst_one_zero`:
  Chaubey--Pandey--Regavim constants `𝒞_{p,q}` and `𝒞_{p,q}^*` (`main.tex:347–370`).

## Source correspondence

- `main.tex:592–596`: `hasPolyDensity_visibleSet_X`, `polyDensity_visibleSet_X`,
  `hasPolyDensity_visibleSet_X_pow_lt_one` (monomial counterexamples to Corollary 3.10).
- `main.tex:347–358`: `cprPrimeConst`, `cprPrimeConst_le_one` (Theorem 3.3 constant).
- `main.tex:360–370`: `cprCoprimeConst`, `cprCoprimeConst_le_one`, `cprCoprimeConst_one_zero`
  (Theorem 3.4 constant).
-/

@[expose] public section

namespace Papers.arxiv_2601_15877

open Filter Polynomial
open scoped Topology ArithmeticFunction.Moebius

private lemma real_log_le_two_sqrt {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 2 * Real.sqrt x := by
  have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)
  have h2 : Real.log x = 2 * Real.log (Real.sqrt x) := by
    rw [← Real.sq_sqrt hx.le, Real.log_pow]; norm_num
  linarith

private lemma tendsto_const_div_sqrt_atTop (c : ℝ) :
    Tendsto (fun N : ℕ ↦ c / Real.sqrt (N : ℝ)) atTop (𝓝 0) := by
  have hs : Tendsto (fun N : ℕ ↦ Real.sqrt (N : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).congr (fun x ↦ by
      rw [Real.sqrt_eq_rpow]) |>.comp tendsto_natCast_atTop_atTop
  simpa [div_eq_mul_inv] using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hs)

private lemma card_Icc_filter_dvd {N d : ℕ} (hd : 0 < d) :
    ((Finset.Icc 1 N).filter fun b ↦ d ∣ b).card = N / d := by
  have himg : (Finset.Icc 1 N).filter (fun b ↦ d ∣ b) =
      (Finset.Icc 1 (N / d)).image (· * d) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    refine ⟨fun ⟨⟨hx1, hxN⟩, ⟨q, hxq⟩⟩ ↦ ⟨q, ⟨by
      rcases eq_or_ne q 0 with rfl | hq0
      · simp [hxq] at hx1
      · omega, (Nat.le_div_iff_mul_le hd).mpr (by linarith [mul_comm d q])⟩,
      (mul_comm q d).trans hxq.symm⟩, ?_⟩
    rintro ⟨q, ⟨hq1, hqM⟩, rfl⟩
    exact ⟨⟨Nat.mul_pos hq1 hd, (Nat.le_div_iff_mul_le hd).mp hqM⟩, dvd_mul_left d q⟩
  rw [himg, Finset.card_image_of_injective _ (mul_left_injective₀ hd.ne'),
    Nat.card_Icc, Nat.add_sub_cancel]

section MonomialCounterexamples

/-- For `P(x) = x`, visibility of `(a, b)` in the positive quadrant is classical coprimality
`Nat.Coprime a b`. -/
theorem isPolyVisible_X_iff (a b : ℕ) :
    IsPolyVisible (Polynomial.X : ℕ[X]) a b ↔ 0 < a ∧ 0 < b ∧ Nat.Coprime a b := by
  rw [isPolyVisible_iff_not_dvd Polynomial.X_ne_zero]
  refine and_congr_right fun ha ↦ and_congr_right fun hb ↦ ⟨fun h ↦ ?_, fun hcop t ht hta hdvd ↦ ?_⟩
  · by_contra hncop
    have hg1 : 1 < Nat.gcd a b := by
      have hg_pos : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha
      have hne1 : Nat.gcd a b ≠ 1 := hncop
      omega
    have hgdvd_a : Nat.gcd a b ∣ a := Nat.gcd_dvd_left a b
    have hgdvd_b : Nat.gcd a b ∣ b := Nat.gcd_dvd_right a b
    set t := a / Nat.gcd a b
    have ht_pos : 0 < t := Nat.div_pos (Nat.le_of_dvd ha hgdvd_a) (by omega)
    have ht_lt : t < a := Nat.div_lt_self ha hg1
    refine h t ht_pos ht_lt ?_
    simp only [eval_X]
    refine ⟨b / Nat.gcd a b, ?_⟩
    calc
      b * t = (b / Nat.gcd a b * Nat.gcd a b) * (a / Nat.gcd a b) := by
            rw [Nat.div_mul_cancel hgdvd_b]
      _ = a * (b / Nat.gcd a b) := by
            rw [mul_assoc, mul_comm (Nat.gcd a b), Nat.div_mul_cancel hgdvd_a, mul_comm]
  · simp only [eval_X] at hdvd
    exact Nat.not_dvd_of_pos_of_lt ht hta (hcop.dvd_of_dvd_mul_left hdvd)

/-- For `N ≥ 1`, the number of `X`-visible points in `[1, N]^2` is `2 * ∑_{n=1}^N φ(n) - 1`. -/
theorem polyCount_visibleSet_X_eq {N : ℕ} (hN : 1 ≤ N) :
    polyCount (visibleSet (Polynomial.X : ℕ[X])) N = 2 * Nat.totientPartialSum N - 1 := by
  classical
  have hbox : polyCount (visibleSet (Polynomial.X : ℕ[X])) N =
      ((gridBox N).filter fun p : ℕ × ℕ ↦ Nat.Coprime p.1 p.2).card := by
    rw [polyCount_def]; congr 1; ext p
    simp only [Finset.mem_filter, mem_gridBox_iff, mem_visibleSet_iff, isPolyVisible_X_iff]
    exact ⟨fun ⟨hp, hv⟩ ↦ ⟨hp, hv.2.2⟩, fun ⟨hp, hc⟩ ↦ ⟨hp, by omega, by omega, hc⟩⟩
  rw [hbox]
  set S := (gridBox N).filter fun p : ℕ × ℕ ↦ Nat.Coprime p.1 p.2
  set S_lt := S.filter fun p : ℕ × ℕ ↦ p.2 < p.1
  set S_gt := S.filter fun p : ℕ × ℕ ↦ p.1 < p.2
  set S_eq := S.filter fun p : ℕ × ℕ ↦ p.1 = p.2
  have hpart : S.card = S_lt.card + S_gt.card + S_eq.card := by
    have h1 :=
      (Finset.card_filter_add_card_filter_not (s := S) (p := fun p : ℕ × ℕ ↦ p.2 ≤ p.1)).symm
    have h2 := (Finset.card_filter_add_card_filter_not
      (s := S.filter fun p : ℕ × ℕ ↦ p.2 ≤ p.1) (p := fun p : ℕ × ℕ ↦ p.2 < p.1)).symm
    have hflt_gt : S.filter (fun p : ℕ × ℕ ↦ ¬ p.2 ≤ p.1) = S_gt := by
      ext p; simp only [S_gt, Finset.mem_filter, not_le]
    have hflt_lt : (S.filter fun p : ℕ × ℕ ↦ p.2 ≤ p.1).filter (fun p ↦ p.2 < p.1) = S_lt := by
      ext p; simp only [S_lt, Finset.mem_filter]
      exact ⟨fun ⟨⟨hp, _⟩, hlt⟩ ↦ ⟨hp, hlt⟩, fun ⟨hp, hlt⟩ ↦ ⟨⟨hp, hlt.le⟩, hlt⟩⟩
    have hflt_eq : (S.filter fun p : ℕ × ℕ ↦ p.2 ≤ p.1).filter (fun p ↦ ¬ p.2 < p.1) = S_eq := by
      ext p; simp only [S_eq, Finset.mem_filter, not_lt]
      exact ⟨fun ⟨⟨hp, h1⟩, h2⟩ ↦ ⟨hp, le_antisymm h2 h1⟩,
        fun ⟨hp, he⟩ ↦ ⟨⟨hp, he.ge⟩, he.le⟩⟩
    rw [hflt_gt] at h1; rw [hflt_lt, hflt_eq] at h2; omega
  have hS_eq : S_eq = {(1, 1)} := by
    ext ⟨a, b⟩
    simp only [S_eq, S, Finset.mem_filter, mem_gridBox_iff, Finset.mem_singleton, Prod.mk.injEq]
    refine ⟨fun ⟨⟨⟨ha1, _⟩, hcop⟩, hab⟩ ↦ ?_, fun ⟨ha, hb⟩ ↦ ?_⟩
    · subst hab; rw [Nat.coprime_self] at hcop; exact ⟨hcop, hcop⟩
    · subst ha; subst hb; exact ⟨⟨⟨le_rfl, hN, le_rfl, hN⟩, Nat.coprime_one_left 1⟩, rfl⟩
  have hS_gt : S_gt.card = S_lt.card := by
    refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) (fun p hp ↦ ?_)
      (fun _ _ _ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)) (fun q hq ↦ ?_)
    · simp only [S_gt, S_lt, S, Finset.mem_filter, mem_gridBox_iff] at hp ⊢
      exact ⟨⟨⟨hp.1.1.2.2.1, hp.1.1.2.2.2, hp.1.1.1, hp.1.1.2.1⟩, hp.1.2.symm⟩, hp.2⟩
    · simp only [S_gt, S_lt, S, Finset.mem_filter, mem_gridBox_iff] at hq ⊢
      exact ⟨(q.2, q.1), ⟨⟨⟨hq.1.1.2.2.1, hq.1.1.2.2.2, hq.1.1.1, hq.1.1.2.1⟩,
        hq.1.2.symm⟩, hq.2⟩, rfl⟩
  have hS_lt : S_lt.card = Nat.totientPartialSum N - 1 := by
    have hfib : S_lt.card =
        ∑ a ∈ Finset.Icc 1 N, ((Finset.Icc 1 N).filter fun b ↦ b < a ∧ Nat.Coprime a b).card := by
      have hsub : S_lt = (gridBox N).filter fun p : ℕ × ℕ ↦ p.2 < p.1 ∧ Nat.Coprime p.1 p.2 := by
        ext p; simp only [S_lt, S, Finset.mem_filter]; tauto
      rw [hsub, gridBox_def, Finset.card_filter, Finset.sum_product]
      exact Finset.sum_congr rfl fun a _ ↦ (Finset.card_filter _ _).symm
    rw [hfib, Nat.totientPartialSum_def]
    have hsplit_Icc : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
      ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit_Icc, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Nat.totient_one]
    have h1_zero :
        ((insert 1 (Finset.Icc 2 N)).filter fun b ↦ b < 1 ∧ Nat.Coprime 1 b).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro b hb; simp only [Finset.mem_insert, Finset.mem_Icc] at hb; omega
    rw [h1_zero, zero_add, Nat.add_sub_cancel_left]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rcases Finset.mem_Icc.mp ha with ⟨ha2, haN⟩
    rw [Nat.totient_eq_card_coprime]; congr 1; ext b
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_Icc, Finset.mem_range]
    exact ⟨fun ⟨_, hlt, hc⟩ ↦ ⟨hlt, hc⟩, fun ⟨hlt, hc⟩ ↦ ⟨by
      rcases eq_or_ne b 0 with rfl | hb0
      · rw [Nat.coprime_zero_right] at hc; omega
      · omega, hlt, hc⟩⟩
  have htot1 : 1 ≤ Nat.totientPartialSum N := Nat.totientPartialSum_pos_iff.mpr hN
  rw [hpart, hS_eq, Finset.card_singleton, hS_gt, hS_lt]; omega

/-- The classical visible lattice point set (`P(x) = x`) has asymptotic density `6 / π^2`. -/
theorem hasPolyDensity_visibleSet_X :
    HasPolyDensity (visibleSet (Polynomial.X : ℕ[X])) (6 / Real.pi ^ 2) := by
  rw [hasPolyDensity_def]
  obtain ⟨C, hC, htot⟩ := Nat.exists_abs_totientPartialSum_sub_le
  have hbound : ∀ᶠ N : ℕ in atTop,
      ‖(polyCount (visibleSet (Polynomial.X : ℕ[X])) N : ℝ) / (N : ℝ) ^ 2 - 6 / Real.pi ^ 2‖ ≤
        (4 * C + 1) / Real.sqrt (N : ℝ) := by
    filter_upwards [eventually_ge_atTop 2] with N hN
    have hN1 : 1 ≤ N := by omega
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    have hcnt : (polyCount (visibleSet (Polynomial.X : ℕ[X])) N : ℝ) =
        2 * (Nat.totientPartialSum N : ℝ) - 1 := by
      have h1 : 1 ≤ 2 * Nat.totientPartialSum N := by
        have := Nat.totientPartialSum_pos_iff.mpr hN1; omega
      rw [polyCount_visibleSet_X_eq hN1, Nat.cast_sub h1]; push_cast; ring
    rw [hcnt, Real.norm_eq_abs]
    have hdecomp : (2 * (Nat.totientPartialSum N : ℝ) - 1) / (N : ℝ) ^ 2 - 6 / Real.pi ^ 2 =
        2 * ((Nat.totientPartialSum N : ℝ) - 3 / Real.pi ^ 2 * (N : ℝ) ^ 2) / (N : ℝ) ^ 2 -
          1 / (N : ℝ) ^ 2 := by field_simp [hNpos.ne']; ring
    rw [hdecomp]
    have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
    have hsqrt_ge1 : 1 ≤ Real.sqrt (N : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hN1)
    have hsqrt_sq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hNpos.le
    have hterm1 : 2 * (C * (N : ℝ) * (2 * Real.sqrt (N : ℝ))) / (N : ℝ) ^ 2 =
        4 * C / Real.sqrt (N : ℝ) := by
      rw [div_eq_div_iff (sq_pos_of_pos hNpos).ne' hsqrt_pos.ne']
      calc 2 * (C * (N : ℝ) * (2 * Real.sqrt (N : ℝ))) * Real.sqrt (N : ℝ)
          = 4 * C * (N : ℝ) * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) := by ring
        _ = 4 * C * (N : ℝ) ^ 2 := by rw [hsqrt_sq]; ring
    have hterm2 : (1 : ℝ) / (N : ℝ) ^ 2 ≤ 1 / Real.sqrt (N : ℝ) := by
      gcongr
      calc Real.sqrt (N : ℝ) ≤ Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) :=
            le_mul_of_one_le_right hsqrt_pos.le hsqrt_ge1
        _ = (N : ℝ) := hsqrt_sq
        _ ≤ (N : ℝ) ^ 2 := le_self_pow₀ (by exact_mod_cast hN1) (by omega)
    calc |2 * ((Nat.totientPartialSum N : ℝ) - 3 / Real.pi ^ 2 * (N : ℝ) ^ 2) / (N : ℝ) ^ 2 -
          1 / (N : ℝ) ^ 2|
        ≤ 2 * |(Nat.totientPartialSum N : ℝ) - 3 / Real.pi ^ 2 * (N : ℝ) ^ 2| / (N : ℝ) ^ 2 +
            1 / (N : ℝ) ^ 2 := by
          refine (abs_sub _ _).trans_eq ?_
          rw [abs_div, abs_mul, abs_of_pos two_pos, abs_of_pos (sq_pos_of_pos hNpos),
            abs_of_pos (div_pos one_pos (sq_pos_of_pos hNpos))]
      _ ≤ 2 * (C * (N : ℝ) * (2 * Real.sqrt (N : ℝ))) / (N : ℝ) ^ 2 + 1 / (N : ℝ) ^ 2 := by
          have := (htot N hN).trans (mul_le_mul_of_nonneg_left (real_log_le_two_sqrt hNpos)
            (by positivity))
          gcongr
      _ ≤ (4 * C + 1) / Real.sqrt (N : ℝ) := by rw [hterm1, add_div]; linarith
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      hbound (tendsto_const_div_sqrt_atTop (4 * C + 1)))

/-- The asymptotic density of `visibleSet Polynomial.X` equals `6 / π^2`. -/
theorem polyDensity_visibleSet_X :
    polyDensity (visibleSet (Polynomial.X : ℕ[X])) = 6 / Real.pi ^ 2 :=
  hasPolyDensity_visibleSet_X.polyDensity_eq

/-- Erratum 4 witness for `n = 1`: `polyDensity (visibleSet Polynomial.X) ≠ 1`. -/
theorem polyDensity_visibleSet_X_ne_one :
    polyDensity (visibleSet (Polynomial.X : ℕ[X])) ≠ 1 := by
  rw [polyDensity_visibleSet_X]
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi2 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith
  exact ne_of_lt ((div_lt_one (by positivity)).mpr (by linarith))

/-- For every `n` and `k ≥ 1`, `(2 * k, 2 ^ n * m)` is not `X^n`-visible (witness `t = k`). -/
theorem not_isPolyVisible_X_pow_two_mul {n k m : ℕ} (hk : 1 ≤ k) :
    ¬ IsPolyVisible ((Polynomial.X : ℕ[X]) ^ n) (2 * k) (2 ^ n * m) := by
  rw [isPolyVisible_iff_not_dvd (pow_ne_zero n Polynomial.X_ne_zero)]
  rintro ⟨_, _, hno⟩
  refine hno k hk (by omega) ?_
  simp only [eval_pow, eval_X]; exact ⟨m, by rw [mul_pow]; ring⟩

/-- Erratum 4 counterexample for every monomial `P(x) = x^n` (`n ≥ 1`): any asymptotic box density
`d` of `visibleSet (X^n)` satisfies `d ≤ 1 - 1 / 2^(n + 1) < 1`. -/
theorem hasPolyDensity_visibleSet_X_pow_lt_one {n : ℕ} (_hn : 1 ≤ n) {d : ℝ}
    (hd : HasPolyDensity (visibleSet ((Polynomial.X : ℕ[X]) ^ n)) d) :
    d ≤ 1 - 1 / (2 : ℝ) ^ (n + 1) ∧ d < 1 := by
  classical
  have hcnt_le : ∀ N : ℕ, 1 ≤ N →
      (polyCount (visibleSet ((Polynomial.X : ℕ[X]) ^ n)) N : ℝ) / (N : ℝ) ^ 2 ≤
        1 - (((N / 2 : ℕ) : ℝ) / (N : ℝ)) * (((N / 2 ^ n : ℕ) : ℝ) / (N : ℝ)) := by
    intro N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    let bad : Finset (ℕ × ℕ) := (Finset.Icc 1 (N / 2) ×ˢ Finset.Icc 1 (N / 2 ^ n)).image
      fun p : ℕ × ℕ ↦ (2 * p.1, 2 ^ n * p.2)
    have hbad_sub : bad ⊆ (gridBox N).filter
        fun p : ℕ × ℕ ↦ p ∉ visibleSet ((Polynomial.X : ℕ[X]) ^ n) := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨⟨k, m⟩, hkm, rfl⟩
      rcases Finset.mem_product.mp hkm with ⟨hk, hm⟩
      rcases Finset.mem_Icc.mp hk with ⟨hk1, hkN⟩
      rcases Finset.mem_Icc.mp hm with ⟨hm1, hmN⟩
      simp only [Finset.mem_filter, mem_gridBox_iff, mem_visibleSet_iff]
      exact ⟨⟨by omega, by omega, Nat.mul_pos (by positivity) hm1,
        (Nat.mul_le_mul_left _ hmN).trans (Nat.mul_div_le N (2 ^ n))⟩,
        not_isPolyVisible_X_pow_two_mul hk1⟩
    have hinj : Set.InjOn (fun p : ℕ × ℕ ↦ (2 * p.1, 2 ^ n * p.2))
        (Finset.Icc 1 (N / 2) ×ˢ Finset.Icc 1 (N / 2 ^ n) : Finset (ℕ × ℕ)) := by
      rw [Finset.coe_product]
      intro ⟨k₁, m₁⟩ _ ⟨k₂, m₂⟩ _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (by omega) (Nat.eq_of_mul_eq_mul_left (by positivity) h.2)
    have hbad_card : bad.card = (N / 2) * (N / 2 ^ n) := by
      rw [Finset.card_image_of_injOn hinj, Finset.card_product,
        Nat.card_Icc, Nat.add_sub_cancel, Nat.card_Icc, Nat.add_sub_cancel]
    have hsum_card : polyCount (visibleSet ((Polynomial.X : ℕ[X]) ^ n)) N +
        ((gridBox N).filter fun p : ℕ × ℕ ↦ p ∉ visibleSet ((Polynomial.X : ℕ[X]) ^ n)).card =
        N ^ 2 := by
      rw [polyCount_def, Finset.card_filter_add_card_filter_not,
        gridBox_def, Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel, sq]
    have hle_real : (polyCount (visibleSet ((Polynomial.X : ℕ[X]) ^ n)) N : ℝ) +
        ((N / 2 : ℕ) : ℝ) * ((N / 2 ^ n : ℕ) : ℝ) ≤ (N : ℝ) ^ 2 := by
      exact_mod_cast (by linarith [Finset.card_le_card hbad_sub] :
        polyCount (visibleSet ((Polynomial.X : ℕ[X]) ^ n)) N + (N / 2) * (N / 2 ^ n) ≤ N ^ 2)
    rw [div_le_iff₀ (sq_pos_of_pos hNpos)]
    have hrhs : (1 - (((N / 2 : ℕ) : ℝ) / (N : ℝ)) * (((N / 2 ^ n : ℕ) : ℝ) / (N : ℝ))) *
        (N : ℝ) ^ 2 = (N : ℝ) ^ 2 - ((N / 2 : ℕ) : ℝ) * ((N / 2 ^ n : ℕ) : ℝ) := by
      field_simp [hNpos.ne']
    linarith
  have hdiv_tendsto : ∀ c : ℕ, 0 < c →
      Tendsto (fun N : ℕ ↦ ((N / c : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 (1 / (c : ℝ))) := by
    intro c hc
    have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc
    have hb : ∀ᶠ N : ℕ in atTop,
        ‖((N / c : ℕ) : ℝ) / (N : ℝ) - 1 / (c : ℝ)‖ ≤ ((N : ℝ))⁻¹ := by
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
      have hmod : (N : ℝ) = (c : ℝ) * ((N / c : ℕ) : ℝ) + ((N % c : ℕ) : ℝ) := by
        exact_mod_cast (Nat.div_add_mod N c).symm
      have hrem_nn : (0 : ℝ) ≤ ((N % c : ℕ) : ℝ) := Nat.cast_nonneg _
      have hrem_le : ((N % c : ℕ) : ℝ) ≤ (c : ℝ) := by exact_mod_cast (Nat.mod_lt N hc).le
      rw [Real.norm_eq_abs, abs_le, ← one_div]
      refine ⟨?_, ?_⟩
      · rw [← neg_div, le_sub_iff_add_le, div_add_div _ _ hNpos.ne' hc_pos.ne',
          div_le_div_iff₀ (mul_pos hNpos hc_pos) hNpos]; nlinarith
      · rw [sub_le_iff_le_add, div_add_div 1 1 hNpos.ne' hc_pos.ne',
          div_le_div_iff₀ hNpos (mul_pos hNpos hc_pos)]; nlinarith
    exact tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hb
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop))
  have hrhs_tendsto : Tendsto (fun N : ℕ ↦
      1 - (((N / 2 : ℕ) : ℝ) / (N : ℝ)) * (((N / 2 ^ n : ℕ) : ℝ) / (N : ℝ)))
      atTop (𝓝 (1 - 1 / (2 : ℝ) ^ (n + 1))) := by
    have hprod := (hdiv_tendsto 2 (by omega)).mul (hdiv_tendsto (2 ^ n) (by positivity))
    have hval : (1 / ((2 : ℕ) : ℝ)) * (1 / ((2 ^ n : ℕ) : ℝ)) = 1 / (2 : ℝ) ^ (n + 1) := by
      push_cast; rw [pow_succ']; ring
    rw [hval] at hprod; exact tendsto_const_nhds.sub hprod
  have hd_le : d ≤ 1 - 1 / (2 : ℝ) ^ (n + 1) :=
    le_of_tendsto_of_tendsto hd hrhs_tendsto
      (by filter_upwards [eventually_ge_atTop 1] with N hN; exact hcnt_le N hN)
  have hpos2 : (0 : ℝ) < 1 / (2 : ℝ) ^ (n + 1) := by positivity
  exact ⟨hd_le, by linarith⟩

end MonomialCounterexamples

section ChaubeyPandeyRegavim

/-- The first Chaubey--Pandey--Regavim lower-bound constant `𝒞_{p,q}` for prime `(p, q)`
(`main.tex:353–356`). -/
noncomputable def cprPrimeConst (p q : ℕ) : ℝ :=
  (1 - 1 / (p : ℝ) ^ 2) * (1 - 1 / (q : ℝ) ^ 2) *
    ∏' r : {r : Nat.Primes // 5 ≤ (r : ℕ)}, (1 - 2 / (r : ℝ) ^ 2)

theorem cprPrimeConst_def (p q : ℕ) :
    cprPrimeConst p q =
      (1 - 1 / (p : ℝ) ^ 2) * (1 - 1 / (q : ℝ) ^ 2) *
        ∏' r : {r : Nat.Primes // 5 ≤ (r : ℕ)}, (1 - 2 / (r : ℝ) ^ 2) := rfl

/-- The second Chaubey--Pandey--Regavim lower-bound constant `𝒞_{p,q}^*` for coprime `(p, q)`
(`main.tex:365–368`). -/
noncomputable def cprCoprimeConst (p q : ℕ) : ℝ :=
  (∏' r : {r : Nat.Primes // (r : ℕ) ∣ p * q}, (1 - 1 / (r : ℝ) ^ 2)) *
    (∏' r : {r : Nat.Primes // ¬ ((r : ℕ) ∣ p * q)}, (1 - 2 / (r : ℝ) ^ 2))

theorem cprCoprimeConst_def (p q : ℕ) :
    cprCoprimeConst p q =
      (∏' r : {r : Nat.Primes // (r : ℕ) ∣ p * q}, (1 - 1 / (r : ℝ) ^ 2)) *
        (∏' r : {r : Nat.Primes // ¬ ((r : ℕ) ∣ p * q)}, (1 - 2 / (r : ℝ) ^ 2)) := rfl

private lemma summable_inv_primes_sq :
    Summable fun r : Nat.Primes ↦ 1 / (r : ℝ) ^ 2 :=
  (by simpa [one_div] using hasSum_zeta_two.summable :
    Summable fun n : ℕ ↦ 1 / (n : ℝ) ^ 2).comp_injective Subtype.val_injective

private lemma multipliable_one_sub_c_div_primes_sq {α : Type*} (f : α → Nat.Primes)
    (hf : Function.Injective f) (c : ℝ) :
    Multipliable fun i : α ↦ 1 - c / ((f i : ℕ) : ℝ) ^ 2 := by
  have hsum : Summable fun i : α ↦ -c / ((f i : ℕ) : ℝ) ^ 2 := by
    simpa [neg_div, div_eq_mul_inv] using (summable_inv_primes_sq.comp_injective hf).mul_left (-c)
  simpa only [sub_eq_add_neg, neg_div] using Real.multipliable_one_add_of_summable hsum

/-- Unconditional convergence of the tail Euler product in `𝒞_{p,q}`. -/
theorem multipliable_cprPrimeTail :
    Multipliable fun r : {r : Nat.Primes // 5 ≤ (r : ℕ)} ↦ 1 - 2 / (r.1 : ℝ) ^ 2 :=
  multipliable_one_sub_c_div_primes_sq Subtype.val Subtype.val_injective 2

/-- Unconditional convergence of the `r ∣ p * q` Euler product in `𝒞_{p,q}^*`. -/
theorem multipliable_cprCoprime_dvd (p q : ℕ) :
    Multipliable fun r : {r : Nat.Primes // (r : ℕ) ∣ p * q} ↦ 1 - 1 / (r.1 : ℝ) ^ 2 :=
  multipliable_one_sub_c_div_primes_sq Subtype.val Subtype.val_injective 1

/-- Unconditional convergence of the `r ∤ p * q` Euler product in `𝒞_{p,q}^*`. -/
theorem multipliable_cprCoprime_not_dvd (p q : ℕ) :
    Multipliable fun r : {r : Nat.Primes // ¬ ((r : ℕ) ∣ p * q)} ↦ 1 - 2 / (r.1 : ℝ) ^ 2 :=
  multipliable_one_sub_c_div_primes_sq Subtype.val Subtype.val_injective 2

private lemma prime_one_sub_c_div_sq_bounds {r : Nat.Primes} {c : ℝ} (hc0 : 0 ≤ c) (hc4 : c ≤ 4) :
    0 ≤ 1 - c / (r : ℝ) ^ 2 ∧ 1 - c / (r : ℝ) ^ 2 ≤ 1 := by
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast r.2.two_le
  have hr_sq : (4 : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith
  have hdiv_nn : 0 ≤ c / (r : ℝ) ^ 2 := div_nonneg hc0 (by positivity)
  have hdiv_le : c / (r : ℝ) ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  exact ⟨by linarith, by linarith⟩

private lemma real_mul_le_one {a b : ℝ} (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    a * b ≤ 1 :=
  (mul_le_mul_of_nonneg_right ha1 hb0).trans (by simpa using hb1)

private lemma multipliable_tprod_bounds {ι : Type*} {f : ι → ℝ} (hm : Multipliable f)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) : 0 ≤ ∏' i, f i ∧ (∏' i, f i) ≤ 1 := by
  classical
  refine ⟨ge_of_tendsto' hm.hasProd fun s ↦ Finset.prod_nonneg fun i _ ↦ (hf i).1,
    le_of_tendsto' hm.hasProd fun s ↦ ?_⟩
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact real_mul_le_one (hf i).2 (Finset.prod_nonneg fun j _ ↦ (hf j).1) ih

/-- For all primes `p, q`, `cprPrimeConst p q ≤ 1`. -/
theorem cprPrimeConst_le_one {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    cprPrimeConst p q ≤ 1 := by
  rw [cprPrimeConst_def]
  have hp_b := prime_one_sub_c_div_sq_bounds (r := ⟨p, hp⟩) zero_le_one (by norm_num)
  have hq_b := prime_one_sub_c_div_sq_bounds (r := ⟨q, hq⟩) zero_le_one (by norm_num)
  have ht_b := multipliable_tprod_bounds multipliable_cprPrimeTail fun r ↦
    prime_one_sub_c_div_sq_bounds (r := r.1) (by norm_num) (by norm_num)
  exact real_mul_le_one (real_mul_le_one hp_b.2 hq_b.1 hq_b.2) ht_b.1 ht_b.2

/-- For all `p, q : ℕ`, `cprCoprimeConst p q ≤ 1`. -/
theorem cprCoprimeConst_le_one (p q : ℕ) :
    cprCoprimeConst p q ≤ 1 := by
  rw [cprCoprimeConst_def]
  have h1_b := multipliable_tprod_bounds (multipliable_cprCoprime_dvd p q) fun r ↦
    prime_one_sub_c_div_sq_bounds (r := r.1) zero_le_one (by norm_num)
  have h2_b := multipliable_tprod_bounds (multipliable_cprCoprime_not_dvd p q) fun r ↦
    prime_one_sub_c_div_sq_bounds (r := r.1) (by norm_num) (by norm_num)
  exact real_mul_le_one h1_b.2 h2_b.1 h2_b.2

private lemma tprod_primes_one_sub_inv_sq :
    (∏' r : Nat.Primes, (1 - 1 / (r : ℝ) ^ 2)) = 6 / Real.pi ^ 2 := by
  let G : ℕ → ℂ := fun q ↦ 1 / (q : ℂ) ^ 2
  have hsum : Summable fun q : ℕ ↦ ‖G q * (μ q : ℂ)‖ := by
    refine ArithmeticFunction.summable_norm_moebius_div_sq.congr fun q ↦ ?_
    simp only [G, one_div, norm_mul, norm_inv, norm_pow, Complex.norm_natCast,
      Complex.norm_intCast, Real.norm_eq_abs, abs_div, abs_pow,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) q)]
    ring_nf
  have hep := EulerProduct.tsum_mul_moebius_eq_tprod (by simp [G])
    (fun {m n} _ _ _ ↦ by simp only [G, Nat.cast_mul, mul_pow, one_div, mul_inv]) hsum
  have hlhs : (∑' q : ℕ, G q * (μ q : ℂ)) =
      ((∑' q : ℕ, (μ q : ℝ) / (q : ℝ) ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]; exact tsum_congr fun q ↦ by simp [G, div_eq_mul_inv, mul_comm]
  have hm_real : Multipliable fun r : Nat.Primes ↦ 1 - 1 / (r : ℝ) ^ 2 :=
    multipliable_one_sub_c_div_primes_sq id Function.injective_id 1
  have hrhs : (∏' r : Nat.Primes, (1 - G r)) =
      ((∏' r : Nat.Primes, (1 - 1 / (r : ℝ) ^ 2) : ℝ) : ℂ) := by
    have hprod_c : HasProd (fun r : Nat.Primes ↦ (((1 - 1 / (r : ℝ) ^ 2 : ℝ) : ℂ)))
        ((∏' r : Nat.Primes, (1 - 1 / (r : ℝ) ^ 2) : ℝ) : ℂ) := by
      simpa only [HasProd, Function.comp_def, Complex.ofReal_prod] using
        (Complex.continuous_ofReal.tendsto _).comp hm_real.hasProd
    have hfun : (fun r : Nat.Primes ↦ (1 - G r)) =
        (fun r : Nat.Primes ↦ (((1 - 1 / (r : ℝ) ^ 2 : ℝ) : ℂ))) := by ext r; simp [G]
    rw [hfun]; exact hprod_c.tprod_eq
  rw [hlhs, hrhs] at hep
  have hre := congrArg Complex.re hep
  simp only [Complex.ofReal_re, ArithmeticFunction.tsum_moebius_div_sq] at hre
  exact hre.symm

/-- At `(p, q) = (1, 0)`, the Chaubey--Pandey--Regavim constant `𝒞_{1,0}^*` equals `6 / π^2`. -/
theorem cprCoprimeConst_one_zero :
    cprCoprimeConst 1 0 = 6 / Real.pi ^ 2 := by
  rw [cprCoprimeConst_def]
  have hempty : IsEmpty {r : Nat.Primes // ¬ ((r : ℕ) ∣ 1 * 0)} := ⟨fun r ↦ r.2 (dvd_zero _)⟩
  let heqv : {r : Nat.Primes // (r : ℕ) ∣ 1 * 0} ≃ Nat.Primes :=
    Equiv.subtypeUnivEquiv fun _ ↦ dvd_zero _
  have hprod1 : (∏' r : {r : Nat.Primes // (r : ℕ) ∣ 1 * 0}, (1 - 1 / (r.1 : ℝ) ^ 2)) =
      ∏' r : Nat.Primes, (1 - 1 / (r : ℝ) ^ 2) :=
    heqv.tprod_eq fun r : Nat.Primes ↦ 1 - 1 / (r : ℝ) ^ 2
  have hprod2 : (∏' r : {r : Nat.Primes // ¬ ((r : ℕ) ∣ 1 * 0)}, (1 - 2 / (r.1 : ℝ) ^ 2)) = 1 :=
    tprod_empty
  rw [hprod1, hprod2, mul_one, tprod_primes_one_sub_inv_sq]

/-- Visibility along `P(x) = x^2` holds iff no prime `p` divides `a` while `p^2` divides `b`. -/
theorem isPolyVisible_X_sq_iff (a b : ℕ) :
    IsPolyVisible ((Polynomial.X : ℕ[X]) ^ 2) a b ↔
      0 < a ∧ 0 < b ∧ ∀ p : ℕ, p.Prime → ¬ (p ∣ a ∧ p ^ 2 ∣ b) := by
  rw [isPolyVisible_iff_not_dvd (pow_ne_zero 2 Polynomial.X_ne_zero)]
  refine and_congr_right fun ha ↦ and_congr_right fun hb ↦ ⟨fun h p hp ⟨hpa, hpb⟩ ↦ ?_,
    fun h t ht hta hdvd ↦ ?_⟩
  · set t := a / p
    refine h t (Nat.div_pos (Nat.le_of_dvd ha hpa) hp.pos) (Nat.div_lt_self ha hp.one_lt) ?_
    simp only [eval_pow, eval_X]
    rcases hpa with ⟨u, rfl⟩; rcases hpb with ⟨v, rfl⟩
    have hut : p * u / p = u := Nat.mul_div_cancel_left u hp.pos
    dsimp [t]; rw [hut]; exact ⟨v, by ring⟩
  · simp only [eval_pow, eval_X] at hdvd
    set g := Nat.gcd a t
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left t ha
    have hg_le : g ≤ t := Nat.le_of_dvd ht (Nat.gcd_dvd_right a t)
    have ha_eq : g * (a / g) = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a t)
    have ht_eq : g * (t / g) = t := Nat.mul_div_cancel' (Nat.gcd_dvd_right a t)
    have hq_gt : 1 < a / g := by
      by_contra hle; have h0 : a / g ≤ 1 := by omega
      have hmul : g * (a / g) ≤ g * 1 := Nat.mul_le_mul_left g h0
      omega
    set p := (a / g).minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpdvd_q : p ∣ a / g := Nat.minFac_dvd (a / g)
    have hpa : p ∣ a := hpdvd_q.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left a t))
    have hp_ndvd_tq : ¬ (p ∣ t / g) := fun hpt ↦
      hp.not_dvd_one ((Nat.coprime_div_gcd_div_gcd hg_pos) ▸ Nat.dvd_gcd hpdvd_q hpt)
    have hfa : a.factorization p = g.factorization p + (a / g).factorization p := by
      rw [← ha_eq, Nat.factorization_mul hg_pos.ne' (by omega), Finsupp.add_apply, ha_eq]
    have hft : t.factorization p = g.factorization p := by
      have h0 : (t / g).factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hp_ndvd_tq
      rw [← ht_eq, Nat.factorization_mul hg_pos.ne'
        (Nat.div_pos (Nat.le_of_dvd ht (Nat.gcd_dvd_right a t)) hg_pos).ne',
        Finsupp.add_apply, h0, add_zero]
    have hfq_pos : 1 ≤ (a / g).factorization p :=
      (hp.dvd_iff_one_le_factorization (by omega)).mp hpdvd_q
    have hfac_dvd : (a ^ 2).factorization p ≤ (b * t ^ 2).factorization p :=
      (Nat.factorization_le_iff_dvd (by positivity) (by positivity)).mpr hdvd p
    simp only [Nat.factorization_pow, Nat.factorization_mul hb.ne' (by positivity : t ^ 2 ≠ 0),
      Finsupp.smul_apply, Finsupp.add_apply, smul_eq_mul] at hfac_dvd
    exact h p hp ⟨hpa, (hp.pow_dvd_iff_le_factorization hb.ne').mpr (by omega)⟩

/-- Existence of asymptotic density for `quadraticVisibleSet 1 0 = visibleSet (X^2)` via Möbius
inversion over squarefree common divisors `(d ∣ a ∧ d^2 ∣ b)`. -/
theorem hasPolyDensity_quadraticVisibleSet_one_zero :
    ∃ d : ℝ, HasPolyDensity (quadraticVisibleSet 1 0) d := by
  have hq10 : quadraticPoly 1 0 = (Polynomial.X : ℕ[X]) ^ 2 := by rw [quadraticPoly_def]; simp [sq]
  rw [quadraticVisibleSet_def, hq10]
  have hsum_mu3 : Summable fun d : ℕ ↦ (μ d : ℝ) / (d : ℝ) ^ 3 := by
    refine Summable.of_norm_bounded (g := fun d : ℕ ↦ (1 : ℝ) / (d : ℝ) ^ 2)
      (by simpa [one_div] using hasSum_zeta_two.summable) fun d ↦ ?_
    rcases eq_or_ne d 0 with rfl | hd
    · simp
    · have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd
      have hmu : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
      rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d)]
      exact (div_le_div_of_nonneg_right hmu (by positivity)).trans (by gcongr; nlinarith)
  refine ⟨∑' d : ℕ, (μ d : ℝ) / (d : ℝ) ^ 3, ?_⟩
  rw [hasPolyDensity_def]
  have hcnt : ∀ N : ℕ, 1 ≤ N →
      (polyCount (visibleSet ((Polynomial.X : ℕ[X]) ^ 2)) N : ℝ) =
        ∑ d ∈ Finset.Icc 1 N, (μ d : ℝ) * ((N / d : ℕ) : ℝ) * ((N / d ^ 2 : ℕ) : ℝ) := by
    intro N _hN
    classical
    have hbox : (polyCount (visibleSet ((Polynomial.X : ℕ[X]) ^ 2)) N : ℤ) =
        ∑ z ∈ gridBox N,
          if IsPolyVisible ((Polynomial.X : ℕ[X]) ^ 2) z.1 z.2 then (1 : ℤ) else 0 := by
      rw [polyCount_def, Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun z _ ↦ by simp only [mem_visibleSet_iff]; split_ifs <;> simp
    have hpt : ∀ z ∈ gridBox N,
        (if IsPolyVisible ((Polynomial.X : ℕ[X]) ^ 2) z.1 z.2 then (1 : ℤ) else 0) =
          ∑ d ∈ Finset.Icc 1 N, if d ∣ z.1 ∧ d ^ 2 ∣ z.2 then (μ d : ℤ) else 0 := by
      intro ⟨a, b⟩ hz
      rcases mem_gridBox_iff.mp hz with ⟨ha1, haN, hb1, _hbN⟩
      dsimp only at ha1 haN hb1
      let S_p : Finset ℕ := a.primeFactors.filter fun p ↦ p ^ 2 ∣ b
      let k : ℕ := ∏ p ∈ S_p, p
      have hk_pos : 0 < k := Finset.prod_pos fun p hp ↦
        (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos
      have hdvd_iff : ∀ d ∈ Finset.Icc 1 N, Squarefree d → (d ∣ a ∧ d ^ 2 ∣ b ↔ d ∣ k) := by
        intro d hd hdsq
        have hd0 : d ≠ 0 := by have := (Finset.mem_Icc.mp hd).1; omega
        refine ⟨fun ⟨hda, hdb⟩ ↦ ?_, fun hdk ↦ ?_⟩
        · conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hdsq]
          refine Finset.prod_dvd_prod_of_subset _ S_p id fun p hp ↦ ?_
          have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
          exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
            ⟨Nat.prime_of_mem_primeFactors hp, hpd.trans hda, (by omega : a ≠ 0)⟩,
            (pow_dvd_pow_of_dvd hpd 2).trans hdb⟩
        · have hsub : d.primeFactors ⊆ S_p := by
            intro p hp
            have hp_prime := Nat.prime_of_mem_primeFactors hp
            obtain ⟨q, hq, hpq⟩ := hp_prime.prime.exists_mem_finset_dvd
              ((Nat.dvd_of_mem_primeFactors hp).trans hdk)
            rwa [(Nat.prime_dvd_prime_iff_eq hp_prime
              (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1)).mp hpq]
          refine ⟨?_, ?_⟩
          · rw [← Nat.prod_primeFactors_of_squarefree hdsq]
            exact (Finset.prod_dvd_prod_of_subset _ _ id hsub).trans
              ((Finset.prod_dvd_prod_of_subset S_p a.primeFactors id
                (Finset.filter_subset _ _)).trans (Nat.prod_primeFactors_dvd a))
          · rw [← Nat.prod_primeFactors_of_squarefree hdsq, ← Finset.prod_pow]
            suffices hprod_dvd : ∀ s : Finset ℕ,
                (∀ p ∈ s, p.Prime ∧ p ^ 2 ∣ b) → (∏ p ∈ s, p ^ 2) ∣ b from
              hprod_dvd d.primeFactors fun p hp ↦ ⟨Nat.prime_of_mem_primeFactors hp,
                (Finset.mem_filter.mp (hsub hp)).2⟩
            intro s
            induction s using Finset.induction_on with
            | empty => intro _; simp
            | insert p s hp_not_mem ih =>
              intro hs
              rw [Finset.prod_insert hp_not_mem]
              refine Nat.Coprime.mul_dvd_of_dvd_of_dvd ?_
                (hs p (Finset.mem_insert_self p s)).2
                (ih fun q hq ↦ hs q (Finset.mem_insert_of_mem hq))
              exact Nat.Coprime.prod_right fun q hq ↦
                (((Nat.coprime_primes (hs p (Finset.mem_insert_self p s)).1
                  (hs q (Finset.mem_insert_of_mem hq)).1).mpr
                  (fun h_eq ↦ hp_not_mem (h_eq ▸ hq))).pow 2 2)
      have hk_le_N : k ≤ N := (Nat.le_of_dvd ha1 ((Finset.prod_dvd_prod_of_subset S_p
        a.primeFactors id (Finset.filter_subset _ _)).trans
        (Nat.prod_primeFactors_dvd a))).trans haN
      have hsum_k : (∑ d ∈ Finset.Icc 1 N, if d ∣ a ∧ d ^ 2 ∣ b then (μ d : ℤ) else 0) =
          ∑ d ∈ k.divisors, (μ d : ℤ) := by
        have h1 : (∑ d ∈ Finset.Icc 1 N, if d ∣ a ∧ d ^ 2 ∣ b then (μ d : ℤ) else 0) =
            ∑ d ∈ Finset.Icc 1 N, if d ∣ k then (μ d : ℤ) else 0 := by
          refine Finset.sum_congr rfl fun d hd ↦ ?_
          by_cases hdsq : Squarefree d
          · by_cases hdk : d ∣ k
            · simp [hdk, (hdvd_iff d hd hdsq).mpr hdk]
            · have h2 : ¬ (d ∣ a ∧ d ^ 2 ∣ b) := fun h ↦ hdk ((hdvd_iff d hd hdsq).mp h)
              simp [hdk, h2]
          · simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hdsq]
        rw [h1, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext d; simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
        exact ⟨fun ⟨_, hdk⟩ ↦ ⟨hdk, hk_pos.ne'⟩, fun ⟨hdk, _⟩ ↦
          ⟨⟨Nat.pos_of_dvd_of_pos hdk hk_pos, (Nat.le_of_dvd hk_pos hdk).trans hk_le_N⟩, hdk⟩⟩
      have hmu_div : (∑ d ∈ k.divisors, (μ d : ℤ)) = if k = 1 then 1 else 0 := by
        have h := congrArg (fun f : ArithmeticFunction ℤ ↦ f k)
          ArithmeticFunction.moebius_mul_coe_zeta
        rwa [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
      have hvis_iff : IsPolyVisible ((Polynomial.X : ℕ[X]) ^ 2) a b ↔ k = 1 := by
        rw [isPolyVisible_X_sq_iff]
        refine ⟨fun ⟨_, _, hno⟩ ↦ ?_, fun hk1 ↦ ⟨ha1, hb1, fun p hp ⟨hpa, hpb⟩ ↦ ?_⟩⟩
        · by_contra hk_ne1
          obtain ⟨p, hp, hpk⟩ := Nat.exists_prime_and_dvd hk_ne1
          obtain ⟨q, hq, _⟩ := hp.prime.exists_mem_finset_dvd hpk
          have hqm := Finset.mem_filter.mp hq
          exact hno q (Nat.prime_of_mem_primeFactors hqm.1)
            ⟨Nat.dvd_of_mem_primeFactors hqm.1, hqm.2⟩
        · have hpk : p ∣ k := Finset.dvd_prod_of_mem id
            (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpa, (by omega : a ≠ 0)⟩, hpb⟩)
          rw [hk1] at hpk; exact hp.not_dvd_one hpk
      rw [hsum_k, hmu_div]
      by_cases hvis : IsPolyVisible ((Polynomial.X : ℕ[X]) ^ 2) a b <;> by_cases hk1 : k = 1 <;>
        simp_all
    have hsum_z : (polyCount (visibleSet ((Polynomial.X : ℕ[X]) ^ 2)) N : ℤ) =
        ∑ d ∈ Finset.Icc 1 N, (μ d : ℤ) * ((N / d : ℕ) : ℤ) * ((N / d ^ 2 : ℕ) : ℤ) := by
      rw [hbox, Finset.sum_congr rfl hpt, Finset.sum_comm]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, gridBox_def]
      have hflt : ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter
          fun z : ℕ × ℕ ↦ d ∣ z.1 ∧ d ^ 2 ∣ z.2) =
          (Finset.Icc 1 N).filter (d ∣ ·) ×ˢ (Finset.Icc 1 N).filter (d ^ 2 ∣ ·) := by
        ext ⟨a, b⟩; simp only [Finset.mem_filter, Finset.mem_product]; tauto
      rw [hflt, Finset.card_product, card_Icc_filter_dvd (by omega),
        card_Icc_filter_dvd (by positivity)]
      push_cast; ring
    have hr := congrArg (Int.cast : ℤ → ℝ) hsum_z
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast] at hr; exact hr
  have hbound : ∀ᶠ N : ℕ in atTop,
      ‖(polyCount (visibleSet ((Polynomial.X : ℕ[X]) ^ 2)) N : ℝ) / (N : ℝ) ^ 2 -
        ∑' d : ℕ, (μ d : ℝ) / (d : ℝ) ^ 3‖ ≤ (2 * Real.log (N : ℝ) + 3) / (N : ℝ) := by
    filter_upwards [eventually_ge_atTop 2] with N hN
    have hN1 : 1 ≤ N := by omega
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    rw [hcnt N hN1, Real.norm_eq_abs]
    have htail : |∑ d ∈ Finset.Icc 1 N, (μ d : ℝ) / (d : ℝ) ^ 3 -
        ∑' d : ℕ, (μ d : ℝ) / (d : ℝ) ^ 3| ≤ ((N : ℝ))⁻¹ := by
      have hsplit := hsum_mu3.sum_add_tsum_nat_add (N + 1)
      have hset : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      have hrange : (∑ d ∈ Finset.range (N + 1), (μ d : ℝ) / (d : ℝ) ^ 3) =
          ∑ d ∈ Finset.Icc 1 N, (μ d : ℝ) / (d : ℝ) ^ 3 := by
        rw [hset, Finset.sum_insert (by simp)]; simp
      rw [hrange] at hsplit
      have hdiff : ∑ d ∈ Finset.Icc 1 N, (μ d : ℝ) / (d : ℝ) ^ 3 -
          ∑' d : ℕ, (μ d : ℝ) / (d : ℝ) ^ 3 =
        -∑' k : ℕ, (μ (k + (N + 1)) : ℝ) / ((k + (N + 1) : ℕ) : ℝ) ^ 3 := by linarith
      rw [hdiff, abs_neg]
      have hnorm_sum : Summable fun k : ℕ ↦
          ‖(μ (k + (N + 1)) : ℝ) / ((k + (N + 1) : ℕ) : ℝ) ^ 3‖ :=
        (summable_nat_add_iff (N + 1)).mpr hsum_mu3.norm
      refine (norm_tsum_le_tsum_norm hnorm_sum).trans ?_
      have htel : HasSum (fun k : ℕ ↦ ((N + k : ℕ) : ℝ)⁻¹ - ((N + k + 1 : ℕ) : ℝ)⁻¹)
          ((N : ℝ)⁻¹) := by
        refine (hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ sub_nonneg.mpr
          (inv_anti₀ (by positivity) (by exact_mod_cast Nat.le_succ _))) _).mpr ?_
        have hpart : ∀ m : ℕ,
            (∑ k ∈ Finset.range m, (((N + k : ℕ) : ℝ)⁻¹ - ((N + k + 1 : ℕ) : ℝ)⁻¹)) =
              (N : ℝ)⁻¹ - ((N + m : ℕ) : ℝ)⁻¹ := by
          intro m; induction m with
          | zero => simp
          | succ m ih => rw [Finset.sum_range_succ, ih]; simp [Nat.cast_add]; ring
        simp_rw [hpart]
        simpa using (tendsto_const_nhds (x := (N : ℝ)⁻¹)).sub (tendsto_inv_atTop_zero.comp (by
          simpa only [Nat.cast_add] using
            tendsto_atTop_add_const_left atTop (N : ℝ) tendsto_natCast_atTop_atTop))
      rw [← htel.tsum_eq]
      refine Summable.tsum_le_tsum (fun k ↦ ?_) hnorm_sum htel.summable
      rw [Real.norm_eq_abs, abs_div, abs_pow,
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (k + (N + 1)))]
      have hmu : |(μ (k + (N + 1)) : ℝ)| ≤ 1 := by
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := k + (N + 1))
      have hpos1 : (0 : ℝ) < ((N + k : ℕ) : ℝ) := by positivity
      have hpos2 : (0 : ℝ) < ((N + k + 1 : ℕ) : ℝ) := by positivity
      have h1 : ((N + k : ℕ) : ℝ) ≤ ((k + (N + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega)
      have h2 : ((N + k + 1 : ℕ) : ℝ) ≤ ((k + (N + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega)
      have hden : ((N + k : ℕ) : ℝ) * ((N + k + 1 : ℕ) : ℝ) ≤
          ((k + (N + 1) : ℕ) : ℝ) ^ 3 := by
        have hge1 : (1 : ℝ) ≤ ((k + (N + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega)
        have hsq : ((N + k : ℕ) : ℝ) * ((N + k + 1 : ℕ) : ℝ) ≤
            ((k + (N + 1) : ℕ) : ℝ) ^ 2 := by nlinarith
        nlinarith
      calc |(μ (k + (N + 1)) : ℝ)| / ((k + (N + 1) : ℕ) : ℝ) ^ 3
          ≤ 1 / ((k + (N + 1) : ℕ) : ℝ) ^ 3 := div_le_div_of_nonneg_right hmu (by positivity)
        _ ≤ 1 / (((N + k : ℕ) : ℝ) * ((N + k + 1 : ℕ) : ℝ)) :=
            div_le_div_of_nonneg_left zero_le_one (mul_pos hpos1 hpos2) hden
        _ = ((N + k : ℕ) : ℝ)⁻¹ - ((N + k + 1 : ℕ) : ℝ)⁻¹ := by
            field_simp [hpos1.ne', hpos2.ne']; push_cast; ring
    let S_err : ℝ := ∑ d ∈ Finset.Icc 1 N, (μ d : ℝ) *
      (((N / d : ℕ) : ℝ) * ((N / d ^ 2 : ℕ) : ℝ) - (N : ℝ) ^ 2 / (d : ℝ) ^ 3)
    have htrunc : |S_err| ≤ 2 * (N : ℝ) * (Real.log (N : ℝ) + 1) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ d ∈ Finset.Icc 1 N, |(μ d : ℝ) *
            (((N / d : ℕ) : ℝ) * ((N / d ^ 2 : ℕ) : ℝ) - (N : ℝ) ^ 2 / (d : ℝ) ^ 3)|
          ≤ ∑ d ∈ Finset.Icc 1 N, 2 * (N : ℝ) * (d : ℝ)⁻¹ := by
            refine Finset.sum_le_sum fun d hd ↦ ?_
            rcases Finset.mem_Icc.mp hd with ⟨hd1, hdN⟩
            have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
            have hd2_pos : (0 : ℝ) < (d : ℝ) ^ 2 := by positivity
            have hmu : |(μ d : ℝ)| ≤ 1 := by
              exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
            set x : ℝ := (N : ℝ) / (d : ℝ); set y : ℝ := (N : ℝ) / (d : ℝ) ^ 2
            set m₁ : ℝ := ((N / d : ℕ) : ℝ); set m₂ : ℝ := ((N / d ^ 2 : ℕ) : ℝ)
            have hm₁_nn : 0 ≤ m₁ := Nat.cast_nonneg _; have hm₂_nn : 0 ≤ m₂ := Nat.cast_nonneg _
            have hm₁_le : m₁ ≤ x := by
              rw [le_div_iff₀ hd_pos]; dsimp [m₁]; exact_mod_cast Nat.div_mul_le_self N d
            have hm₂_le : m₂ ≤ y := by
              rw [le_div_iff₀ hd2_pos]; dsimp [m₂]; exact_mod_cast Nat.div_mul_le_self N (d ^ 2)
            have hx_lt : x < m₁ + 1 := by
              rw [div_lt_iff₀ hd_pos]; dsimp [m₁]
              have := Nat.lt_div_mul_add (a := N) (b := d) hd1
              exact_mod_cast (by linarith [Nat.add_one_mul (N / d) d] : N < (N / d + 1) * d)
            have hy_lt : y < m₂ + 1 := by
              rw [div_lt_iff₀ hd2_pos]; dsimp [m₂]
              have := Nat.lt_div_mul_add (a := N) (b := d ^ 2) (by positivity : 0 < d ^ 2)
              exact_mod_cast (by linarith [Nat.add_one_mul (N / d ^ 2) (d ^ 2)] :
                N < (N / d ^ 2 + 1) * d ^ 2)
            have hxy_eq : x * y = (N : ℝ) ^ 2 / (d : ℝ) ^ 3 := by
              dsimp [x, y]; field_simp [hd_pos.ne']
            have hy_le_x : y ≤ x := by
              dsimp [x, y]; rw [div_le_div_iff₀ hd2_pos hd_pos]
              exact mul_le_mul_of_nonneg_left
                (by exact_mod_cast Nat.le_self_pow (by omega) d) hNpos.le
            have herr : |m₁ * m₂ - (N : ℝ) ^ 2 / (d : ℝ) ^ 3| ≤ 2 * (N : ℝ) * (d : ℝ)⁻¹ := by
              rw [← hxy_eq, abs_le]
              have hx_inv : x = (N : ℝ) * (d : ℝ)⁻¹ := div_eq_mul_inv _ _
              have hpos_r : (0 : ℝ) ≤ 2 * (N : ℝ) * (d : ℝ)⁻¹ := by positivity
              exact ⟨by nlinarith, by nlinarith⟩
            rw [abs_mul]
            exact (mul_le_mul hmu herr (abs_nonneg _) zero_le_one).trans (by ring_nf; exact le_rfl)
        _ = 2 * (N : ℝ) * ∑ d ∈ Finset.Icc 1 N, (d : ℝ)⁻¹ := by rw [← Finset.mul_sum]
        _ ≤ 2 * (N : ℝ) * (Real.log (N : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left (Nat.sum_Icc_inv_le_log_add_one hN1) (by positivity)
    let S_main : ℝ := ∑ d ∈ Finset.Icc 1 N, (μ d : ℝ) / (d : ℝ) ^ 3
    let T_inf : ℝ := ∑' d : ℕ, (μ d : ℝ) / (d : ℝ) ^ 3
    have hsplit_sum :
        (∑ d ∈ Finset.Icc 1 N, (μ d : ℝ) * ((N / d : ℕ) : ℝ) * ((N / d ^ 2 : ℕ) : ℝ)) /
          (N : ℝ) ^ 2 - T_inf = (S_main - T_inf) + S_err / (N : ℝ) ^ 2 := by
      have hNsq_ne : (N : ℝ) ^ 2 ≠ 0 := (sq_pos_of_pos hNpos).ne'
      have hcombine : S_main + S_err / (N : ℝ) ^ 2 =
          (∑ d ∈ Finset.Icc 1 N, (μ d : ℝ) * ((N / d : ℕ) : ℝ) * ((N / d ^ 2 : ℕ) : ℝ)) /
            (N : ℝ) ^ 2 := by
        dsimp [S_main, S_err]; rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun d _ ↦ ?_; field_simp [hNsq_ne]; ring
      linarith
    rw [hsplit_sum]
    calc |(S_main - T_inf) + S_err / (N : ℝ) ^ 2|
        ≤ |S_main - T_inf| + |S_err / (N : ℝ) ^ 2| := abs_add_le _ _
      _ ≤ ((N : ℝ))⁻¹ + (2 * (N : ℝ) * (Real.log (N : ℝ) + 1)) / (N : ℝ) ^ 2 := by
          rw [abs_div, abs_of_pos (sq_pos_of_pos hNpos)]; gcongr
      _ = (2 * Real.log (N : ℝ) + 3) / (N : ℝ) := by field_simp [hNpos.ne']; ring
  have hlim : Tendsto (fun N : ℕ ↦ (2 * Real.log (N : ℝ) + 3) / (N : ℝ)) atTop (𝓝 0) := by
    have hle : ∀ᶠ N : ℕ in atTop,
        ‖(2 * Real.log (N : ℝ) + 3) / (N : ℝ)‖ ≤ 7 / Real.sqrt (N : ℝ) := by
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
      have hsp : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
      have hsp_ge1 : 1 ≤ Real.sqrt (N : ℝ) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hN)
      have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hNpos.le
      have hlog := real_log_le_two_sqrt hNpos
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by linarith [Real.log_natCast_nonneg N])
        hNpos.le), div_le_div_iff₀ hNpos hsp]; nlinarith
    exact tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        (by simpa using hle) (tendsto_const_div_sqrt_atTop 7))
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hbound hlim)

/-- Inclusion `visibleSet X ⊆ quadraticVisibleSet 1 0`. -/
theorem visibleSet_X_subset_quadraticVisibleSet_one_zero :
    visibleSet (Polynomial.X : ℕ[X]) ⊆ quadraticVisibleSet 1 0 := by
  intro ⟨a, b⟩ hab
  rw [mem_visibleSet_iff, isPolyVisible_X_iff] at hab
  rcases hab with ⟨ha, hb, hcop⟩
  have hq10 : quadraticPoly 1 0 = (Polynomial.X : ℕ[X]) ^ 2 := by rw [quadraticPoly_def]; simp [sq]
  rw [mem_quadraticVisibleSet_iff, hq10, isPolyVisible_X_sq_iff]
  refine ⟨ha, hb, fun p hp ⟨hpa, hpb⟩ ↦ ?_⟩
  exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hpa ((dvd_pow_self p two_ne_zero).trans hpb))

end ChaubeyPandeyRegavim

end Papers.arxiv_2601_15877
