module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meisam Mohammady, "A Nonlinear Deficiency
   Identity for the Riemann Zeta Function with Optimal Approximation Rates", arXiv:2604.16530
   (v3), https://arxiv.org/abs/2604.16530. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_16530.Defs
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Tail Asymptotics, Taylor Expansion, and Main Convergence Law

This module establishes improper integral comparison bounds for the Dirichlet tail `t_n^{(p)}`, the
asymptotic expansion `t_n^{(p)} = ((p - 1) n^{p - 1})^{-1} + O(n^{-p})`, the first- and
second-order Taylor expansions of `(ζ(p) - t_n)^a`, the main convergence rate theorem
`B_n^{(p,q)} - ζ(q) = O(n^{-min(2p - 2, q - 1)})`, the universal `p = 2` convergence law for
`3 ≤ q`, and explicit specializations for `ζ(3)`, `ζ(5)`, and `ζ(7)`.

## Main declarations

- `Papers.«arxiv-2604.16530».zetaTail_integral_bounds`: improper integral comparison
  `∫ x in (n + 1, ∞), x^{-p} ≤ t_n^{(p)} ≤ ∫ x in (n, ∞), x^{-p}` with `IntegrableOn` witnesses.
- `Papers.«arxiv-2604.16530».zetaTail_bounds`: evaluated integral comparison bounds
  `((p - 1) (n + 1)^{p - 1})^{-1} ≤ t_n^{(p)} ≤ ((p - 1) n^{p - 1})^{-1}`.
- `Papers.«arxiv-2604.16530».zetaTail_asymptotic`: tail asymptotic
  `t_n^{(p)} - ((p - 1) n^{p - 1})^{-1} = O(n^{-p})`.
- `Papers.«arxiv-2604.16530».zetaTail_isBigO`: leading tail bound `t_n^{(p)} = O(n^{-(p - 1)})`.
- `Papers.«arxiv-2604.16530».rpow_sub_taylor`: second-order Taylor remainder `O(t_n^3)` for
  `(c - t_n)^a`.
- `Papers.«arxiv-2604.16530».zeta_rpow_sub_taylor`: second-order Taylor expansion of
  `(ζ(p) - t_n)^a`.
- `Papers.«arxiv-2604.16530».zetaReal_rpow_sub_partialSum_rpow_first_order`: first-order bias
  `ζ(p)^{q/p} - (S_n^{(p)})^{q/p} - (q / p) ζ(p)^{q/p - 1} t_n^{(p)} = O((t_n^{(p)})^2)`.
- `Papers.«arxiv-2604.16530».correctedDeficiencyEstimator_sub_zeta_expansion`: asymptotic
  decomposition of `B_n^{(p,q)} - ζ(q)` isolating the quadratic base tail and target tail.
- `Papers.«arxiv-2604.16530».correctedDeficiencyEstimator_isBigO`: main convergence law
  `B_n^{(p,q)} - ζ(q) = O(n^{-min(2p - 2, q - 1)})`.
- `Papers.«arxiv-2604.16530».universal_base_two_isBigO`: universal `p = 2` rate `O(n^{-2})`
  for `3 ≤ q`.

## Source correspondence (`main.tex`, `arXiv:2604.16530v3`)

- Section 2.3 (`background.tex`), Section 3.2 (`\label{lem:tail}`), and Appendix A.1
  (`\label{lem:tail}`): `zetaTail_integral_bounds`, `zetaTail_bounds`,
  `zetaTail_sub_leading_bounds`, `zetaTail_asymptotic`, `zetaTail_isBigO`, `zetaTail_sq_isBigO`.
- Section 3.2 (lines 395–401) and Appendix A.2 (`\label{lem:taylor}`): `rpow_sub_taylor`,
  `zeta_rpow_sub_taylor`, `zetaReal_rpow_sub_partialSum_rpow_first_order`.
- Section 3.2 (`\label{thm:rate}`), Section 4 (`experiments.tex`), and Appendix B
  (`\label{thm:general}`): `correctedDeficiencyEstimator_sub_zeta_expansion`,
  `correctedDeficiencyEstimator_isBigO`, `universal_base_two_isBigO`, `zeta_three_rate`,
  `zeta_five_optimal_rate`, `zeta_five_universal_rate`, `zeta_seven_optimal_rate`,
  `zeta_seven_universal_rate`.
-/

public section

namespace Papers.arxiv_2604_16530

open Asymptotics Filter MeasureTheory Topology

/-! ### Integral Comparison and Tail Asymptotics -/

private lemma step_rpow_neg_bounds {p : ℝ} (hp : 1 < p) {k : ℕ} (hk : 1 ≤ k) :
    ((k + 1 : ℝ)) ^ (-p) ≤ ((k + 1 : ℝ) ^ (1 - p) - (k : ℝ) ^ (1 - p)) / (1 - p) ∧
      ((k + 1 : ℝ) ^ (1 - p) - (k : ℝ) ^ (1 - p)) / (1 - p) ≤ (k : ℝ) ^ (-p) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1p : 1 - p ≠ 0 := by linarith
  have hab : (k : ℝ) ≤ (k + 1 : ℝ) := by linarith
  have hderiv : ∀ x ∈ Set.uIcc (k : ℝ) (k + 1 : ℝ),
      HasDerivAt (fun t : ℝ ↦ t ^ (1 - p) / (1 - p)) (x ^ (-p)) x := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have hx_pos : 0 < x := hk_pos.trans_le hx.1
    convert (Real.hasDerivAt_rpow_const (Or.inl hx_pos.ne')).div_const (1 - p) using 1
    have hexp : 1 - p - 1 = -p := by ring
    rw [hexp, mul_div_cancel_left₀ _ h1p]
  have hint :
      IntervalIntegrable (fun x : ℝ ↦ x ^ (-p)) MeasureTheory.volume (k : ℝ) (k + 1 : ℝ) := by
    refine ContinuousOn.intervalIntegrable fun x hx ↦ ?_
    rw [Set.uIcc_of_le hab] at hx
    have hx_pos : 0 < x := hk_pos.trans_le hx.1
    exact (Real.continuousAt_rpow_const x (-p) (Or.inl hx_pos.ne')).continuousWithinAt
  have hftc : ∫ x in (k : ℝ)..(k + 1 : ℝ), x ^ (-p) =
      ((k + 1 : ℝ) ^ (1 - p) - (k : ℝ) ^ (1 - p)) / (1 - p) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, sub_div]
  have hlow : ((k + 1 : ℝ)) ^ (-p) ≤ ∫ x in (k : ℝ)..(k + 1 : ℝ), x ^ (-p) := by
    have hconst : ∫ _ in (k : ℝ)..(k + 1 : ℝ), ((k + 1 : ℝ)) ^ (-p) = ((k + 1 : ℝ)) ^ (-p) := by
      simp
    rw [← hconst]
    refine intervalIntegral.integral_mono_on hab intervalIntegrable_const hint fun x hx ↦ ?_
    exact Real.rpow_le_rpow_of_nonpos (hk_pos.trans_le hx.1) hx.2 (by linarith)
  have hhigh : ∫ x in (k : ℝ)..(k + 1 : ℝ), x ^ (-p) ≤ (k : ℝ) ^ (-p) := by
    have hconst : ∫ _ in (k : ℝ)..(k + 1 : ℝ), (k : ℝ) ^ (-p) = (k : ℝ) ^ (-p) := by
      simp
    rw [← hconst]
    refine intervalIntegral.integral_mono_on hab hint intervalIntegrable_const fun x hx ↦ ?_
    exact Real.rpow_le_rpow_of_nonpos hk_pos hx.1 (by linarith)
  rw [← hftc]
  exact ⟨hlow, hhigh⟩

private lemma finset_sum_step_rpow_neg (p : ℝ) (n N : ℕ) :
    ∑ m ∈ Finset.range N,
        (((m + n + 1 + 1 : ℝ) ^ (1 - p) - (m + n + 1 : ℝ) ^ (1 - p)) / (1 - p)) =
      ((N + n + 1 : ℝ) ^ (1 - p) - (n + 1 : ℝ) ^ (1 - p)) / (1 - p) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, ← add_div]
    congr 1
    have hcast : (((N + 1 : ℕ) : ℝ) + n + 1) = (N : ℝ) + n + 1 + 1 := by push_cast; ring
    rw [hcast]
    ring

private lemma rpow_one_sub_div_eq {x p : ℝ} (hx : 0 < x) (hp : 1 < p) :
    x ^ (1 - p) / (1 - p) = -(1 / ((p - 1) * x ^ (p - 1))) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have h1 : 1 - p = -(p - 1) := by ring
  rw [h1, Real.rpow_neg hx.le, one_div]
  field_simp [hp1.ne', (Real.rpow_pos_of_pos hx (p - 1)).ne']

/-- Integral comparison bounds
`((p - 1) (n + 1)^{p - 1})^{-1} ≤ t_n^{(p)} ≤ ((p - 1) n^{p - 1})^{-1}` for `1 < p` and
`1 ≤ n`. -/
theorem zetaTail_bounds {p : ℝ} (hp : 1 < p) {n : ℕ} (hn : 1 ≤ n) :
    1 / ((p - 1) * ((n + 1 : ℝ)) ^ (p - 1)) ≤ zetaTail p n ∧
      zetaTail p n ≤ 1 / ((p - 1) * (n : ℝ) ^ (p - 1)) := by
  have hsum : Summable (fun m : ℕ ↦ ((m + n + 1 : ℝ)) ^ (-p)) :=
    ((summable_nat_add_one_rpow_neg hp).comp_injective
      (fun (a b : ℕ) (h : a + n = b + n) ↦ by omega)).congr fun m ↦ by
        simp only [Function.comp_apply, Nat.cast_add]
  have hsum_shift : Summable (fun m : ℕ ↦ ((m + n + 2 : ℝ)) ^ (-p)) :=
    ((summable_nat_add_one_rpow_neg hp).comp_injective
      (fun (a b : ℕ) (h : a + n + 1 = b + n + 1) ↦ by omega)).congr fun m ↦ by
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
  have hlim_zero : Tendsto (fun N : ℕ ↦ ((N + n + 1 : ℝ)) ^ (1 - p)) atTop (𝓝 0) := by
    have hnat : Tendsto (fun N : ℕ ↦ (N + n + 1 : ℝ)) atTop atTop :=
      tendsto_atTop_add_const_right atTop _
        (tendsto_atTop_add_const_right atTop _ tendsto_natCast_atTop_atTop)
    exact ((tendsto_rpow_neg_atTop (by linarith : 0 < -(1 - p))).comp hnat).congr
      fun N ↦ by simp
  have hlim_int : Tendsto (fun N : ℕ ↦
      ((N + n + 1 : ℝ) ^ (1 - p) - (n + 1 : ℝ) ^ (1 - p)) / (1 - p)) atTop
      (𝓝 ((0 - (n + 1 : ℝ) ^ (1 - p)) / (1 - p))) :=
    (hlim_zero.sub tendsto_const_nhds).div_const (1 - p)
  have hlow_seq : ∀ N : ℕ,
      ((N + n + 1 : ℝ) ^ (1 - p) - (n + 1 : ℝ) ^ (1 - p)) / (1 - p) ≤
        ∑ m ∈ Finset.range N, ((m + n + 1 : ℝ)) ^ (-p) := by
    intro N
    rw [← finset_sum_step_rpow_neg p n N]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    have hstep := (step_rpow_neg_bounds hp (by omega : 1 ≤ m + n + 1)).2
    push_cast at hstep
    exact hstep
  have hhigh_seq : ∀ N : ℕ,
      ∑ m ∈ Finset.range N, ((m + n + 2 : ℝ)) ^ (-p) ≤
        ((N + n + 1 : ℝ) ^ (1 - p) - (n + 1 : ℝ) ^ (1 - p)) / (1 - p) := by
    intro N
    rw [← finset_sum_step_rpow_neg p n N]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    have hstep := (step_rpow_neg_bounds hp (by omega : 1 ≤ m + n + 1)).1
    push_cast at hstep
    convert hstep using 2
    ring
  have htsum_ge : (0 - (n + 1 : ℝ) ^ (1 - p)) / (1 - p) ≤ zetaTail p n := by
    rw [zetaTail_eq_tsum hp]
    exact le_of_tendsto_of_tendsto hlim_int hsum.hasSum.tendsto_sum_nat
      (Eventually.of_forall hlow_seq)
  have htsum_le : ∑' m : ℕ, ((m + n + 2 : ℝ)) ^ (-p) ≤
      (0 - (n + 1 : ℝ) ^ (1 - p)) / (1 - p) :=
    le_of_tendsto_of_tendsto hsum_shift.hasSum.tendsto_sum_nat hlim_int
      (Eventually.of_forall hhigh_seq)
  have htail_split : zetaTail p n = ((n + 1 : ℝ)) ^ (-p) + ∑' m : ℕ, ((m + n + 2 : ℝ)) ^ (-p) := by
    rw [zetaTail_eq_tsum hp, hsum.tsum_eq_zero_add]
    congr 1
    · congr 1; ring
    · refine tsum_congr fun m ↦ ?_
      congr 1; push_cast; ring
  have hstep_n := (step_rpow_neg_bounds hp hn).1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hlow_alg : (0 - (n + 1 : ℝ) ^ (1 - p)) / (1 - p) =
      1 / ((p - 1) * ((n + 1 : ℝ)) ^ (p - 1)) := by
    rw [zero_sub, neg_div, rpow_one_sub_div_eq hn1_pos hp, neg_neg]
  have hhigh_alg : ((n + 1 : ℝ) ^ (1 - p) - (n : ℝ) ^ (1 - p)) / (1 - p) +
      (0 - (n + 1 : ℝ) ^ (1 - p)) / (1 - p) = 1 / ((p - 1) * (n : ℝ) ^ (p - 1)) := by
    rw [sub_div, zero_sub, neg_div, rpow_one_sub_div_eq hn1_pos hp, rpow_one_sub_div_eq hn_pos hp]
    ring
  refine ⟨hlow_alg ▸ htsum_ge, ?_⟩
  rw [htail_split, ← hhigh_alg]
  exact add_le_add hstep_n htsum_le

/-- Improper integral comparison `∫_{n+1}^∞ x^{-p} dx ≤ t_n^{(p)} ≤ ∫_n^∞ x^{-p} dx` with
integrability witnesses for `1 < p` and `1 ≤ n`. -/
theorem zetaTail_integral_bounds {p : ℝ} (hp : 1 < p) {n : ℕ} (hn : 1 ≤ n) :
    IntegrableOn (fun x : ℝ ↦ x ^ (-p)) (Set.Ioi (n : ℝ)) ∧
      IntegrableOn (fun x : ℝ ↦ x ^ (-p)) (Set.Ioi ((n + 1 : ℝ))) ∧
      (∫ x : ℝ in Set.Ioi ((n + 1 : ℝ)), x ^ (-p)) ≤ zetaTail p n ∧
      zetaTail p n ≤ ∫ x : ℝ in Set.Ioi (n : ℝ), x ^ (-p) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hlt : -p < -1 := by linarith
  have hb := zetaTail_bounds hp hn
  have hint_n : IntegrableOn (fun x : ℝ ↦ x ^ (-p)) (Set.Ioi (n : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt hlt hn_pos
  have hint_n1 : IntegrableOn (fun x : ℝ ↦ x ^ (-p)) (Set.Ioi ((n + 1 : ℝ))) :=
    integrableOn_Ioi_rpow_of_lt hlt hn1_pos
  have hval_n1 : ∫ x : ℝ in Set.Ioi ((n + 1 : ℝ)), x ^ (-p) =
      1 / ((p - 1) * ((n + 1 : ℝ)) ^ (p - 1)) := by
    rw [integral_Ioi_rpow_of_lt hlt hn1_pos]
    have hexp : -p + 1 = 1 - p := by ring
    rw [hexp, neg_div, rpow_one_sub_div_eq hn1_pos hp, neg_neg]
  have hval_n : ∫ x : ℝ in Set.Ioi (n : ℝ), x ^ (-p) =
      1 / ((p - 1) * (n : ℝ) ^ (p - 1)) := by
    rw [integral_Ioi_rpow_of_lt hlt hn_pos]
    have hexp : -p + 1 = 1 - p := by ring
    rw [hexp, neg_div, rpow_one_sub_div_eq hn_pos hp, neg_neg]
  exact ⟨hint_n, hint_n1, hval_n1 ▸ hb.1, hval_n ▸ hb.2⟩

/-- Explicit two-sided error bounds `-n^{-p} ≤ t_n^{(p)} - ((p - 1) n^{p - 1})^{-1} ≤ 0` for
`1 < p` and `1 ≤ n`. -/
theorem zetaTail_sub_leading_bounds {p : ℝ} (hp : 1 < p) {n : ℕ} (hn : 1 ≤ n) :
    -((n : ℝ) ^ (-p)) ≤ zetaTail p n - 1 / ((p - 1) * (n : ℝ) ^ (p - 1)) ∧
      zetaTail p n - 1 / ((p - 1) * (n : ℝ) ^ (p - 1)) ≤ 0 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hbounds := zetaTail_bounds hp hn
  refine ⟨?_, sub_nonpos.mpr hbounds.2⟩
  have hstep := (step_rpow_neg_bounds hp hn).2
  have hdiff : ((n + 1 : ℝ) ^ (1 - p) - (n : ℝ) ^ (1 - p)) / (1 - p) =
      1 / ((p - 1) * (n : ℝ) ^ (p - 1)) - 1 / ((p - 1) * ((n + 1 : ℝ)) ^ (p - 1)) := by
    rw [sub_div, rpow_one_sub_div_eq hn1_pos hp, rpow_one_sub_div_eq hn_pos hp]
    ring
  linarith [hbounds.1, hstep, hdiff]

/-- **Tail Asymptotics**: for every `1 < p`,
`t_n^{(p)} - ((p - 1) n^{p - 1})^{-1} = O(n^{-p})` as `n → ∞`. -/
theorem zetaTail_asymptotic {p : ℝ} (hp : 1 < p) :
    (fun n : ℕ ↦ zetaTail p n - 1 / ((p - 1) * (n : ℝ) ^ (p - 1))) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-p)) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb := zetaTail_sub_leading_bounds hp hn
  have hrpow_pos : 0 < (n : ℝ) ^ (-p) := Real.rpow_pos_of_pos hn_pos (-p)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_of_pos hrpow_pos]
  exact abs_le.mpr ⟨hb.1, hb.2.trans hrpow_pos.le⟩

/-- Leading decay `t_n^{(p)} = O(n^{-(p - 1)})` for `1 < p`. -/
theorem zetaTail_isBigO {p : ℝ} (hp : 1 < p) :
    (fun n : ℕ ↦ zetaTail p n) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-(p - 1))) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  refine IsBigO.of_bound (1 / (p - 1)) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hup := (zetaTail_bounds hp hn).2
  have hpos := zetaTail_pos hp n
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hpos, abs_of_pos (by positivity)]
  calc zetaTail p n
      ≤ 1 / ((p - 1) * (n : ℝ) ^ (p - 1)) := hup
    _ = 1 / (p - 1) * (n : ℝ) ^ (-(p - 1)) := by
        rw [Real.rpow_neg hn_pos.le, one_div, one_div, mul_inv]

/-- Quadratic tail decay `(t_n^{(p)})^2 = O(n^{-(2p - 2)})` for `1 < p`. -/
theorem zetaTail_sq_isBigO {p : ℝ} (hp : 1 < p) :
    (fun n : ℕ ↦ (zetaTail p n) ^ 2) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-(2 * p - 2))) := by
  refine ((zetaTail_isBigO hp).pow 2).congr' EventuallyEq.rfl ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [← Real.rpow_natCast ((n : ℝ) ^ (-(p - 1))) 2, ← Real.rpow_mul hn_pos.le]
  congr 1
  push_cast
  ring

/-! ### Second-Order Taylor Expansion of Power Maps -/

private lemma rpow_sub_taylor_bound {c a : ℝ} (hc : 0 < c) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ h : ℝ, |h| ≤ c / 2 →
      |(c - h) ^ a - (c ^ a - a * c ^ (a - 1) * h +
          (a * (a - 1) / 2) * c ^ (a - 2) * h ^ 2)| ≤ M * |h ^ 3| := by
  let B : ℝ := max ((c / 2) ^ (a - 3)) ((3 * c / 2) ^ (a - 3))
  let M : ℝ := |a * (a - 1) * (a - 2)| * B
  have hB_nonneg : 0 ≤ B := le_max_of_le_left (by positivity)
  refine ⟨M, mul_nonneg (abs_nonneg _) hB_nonneg, fun h hh ↦ ?_⟩
  let s : Set ℝ := Set.Icc (-|h|) |h|
  have hs_conv : Convex ℝ s := convex_Icc (-|h|) |h|
  have h0_mem : (0 : ℝ) ∈ s := ⟨neg_nonpos.mpr (abs_nonneg h), abs_nonneg h⟩
  have hh_mem : h ∈ s := ⟨neg_abs_le h, le_abs_self h⟩
  have hcu_pos : ∀ u ∈ s, 0 < c - u := fun u hu ↦ by
    have habs : |u| ≤ |h| := abs_le.mpr ⟨hu.1, hu.2⟩
    have hu_bounds := abs_le.mp habs
    linarith [hu_bounds.1, hu_bounds.2]
  let g₀ : ℝ → ℝ := fun u ↦ (c - u) ^ a -
    (c ^ a - a * c ^ (a - 1) * u + (a * (a - 1) / 2) * c ^ (a - 2) * u ^ 2)
  let g₁ : ℝ → ℝ := fun u ↦
    -a * (c - u) ^ (a - 1) - (-a * c ^ (a - 1) + a * (a - 1) * c ^ (a - 2) * u)
  let g₂ : ℝ → ℝ := fun u ↦
    a * (a - 1) * (c - u) ^ (a - 2) - a * (a - 1) * c ^ (a - 2)
  let g₃ : ℝ → ℝ := fun u ↦
    -a * (a - 1) * (a - 2) * (c - u) ^ (a - 3)
  have hg₀_deriv : ∀ u ∈ s, HasDerivAt g₀ (g₁ u) u := by
    intro u hu
    have hsub : HasDerivAt (fun t : ℝ ↦ c - t) (-1) u := (hasDerivAt_id u).const_sub c
    have hp : HasDerivAt (fun t : ℝ ↦ (c - t) ^ a) (a * (c - u) ^ (a - 1) * (-1)) u :=
      (Real.hasDerivAt_rpow_const (Or.inl (hcu_pos u hu).ne')).comp u hsub
    have hpoly : HasDerivAt
        (fun t : ℝ ↦ c ^ a - a * c ^ (a - 1) * t + (a * (a - 1) / 2) * c ^ (a - 2) * t ^ 2)
        (-a * c ^ (a - 1) + (a * (a - 1) / 2) * c ^ (a - 2) * (2 * u)) u := by
      have h1 : HasDerivAt (fun t : ℝ ↦ c ^ a - a * c ^ (a - 1) * t) (-a * c ^ (a - 1)) u := by
        simpa using ((hasDerivAt_id u).const_mul (a * c ^ (a - 1))).const_sub (c ^ a)
      have h2 : HasDerivAt (fun t : ℝ ↦ (a * (a - 1) / 2) * c ^ (a - 2) * t ^ 2)
          ((a * (a - 1) / 2) * c ^ (a - 2) * (2 * u)) u := by
        simpa using (hasDerivAt_pow 2 u).const_mul ((a * (a - 1) / 2) * c ^ (a - 2))
      exact h1.add h2
    convert hp.sub hpoly using 1
    dsimp only [g₁]
    ring
  have hg₁_deriv : ∀ u ∈ s, HasDerivAt g₁ (g₂ u) u := by
    intro u hu
    have hsub : HasDerivAt (fun t : ℝ ↦ c - t) (-1) u := (hasDerivAt_id u).const_sub c
    have hp : HasDerivAt (fun t : ℝ ↦ -a * (c - t) ^ (a - 1))
        (-a * ((a - 1) * (c - u) ^ (a - 1 - 1) * (-1))) u :=
      ((Real.hasDerivAt_rpow_const (Or.inl (hcu_pos u hu).ne')).comp u hsub).const_mul (-a)
    have hpoly : HasDerivAt
        (fun t : ℝ ↦ -a * c ^ (a - 1) + a * (a - 1) * c ^ (a - 2) * t)
        (a * (a - 1) * c ^ (a - 2)) u := by
      simpa using ((hasDerivAt_id u).const_mul (a * (a - 1) * c ^ (a - 2))).const_add
        (-a * c ^ (a - 1))
    convert hp.sub hpoly using 1
    dsimp only [g₂]
    have hexp : a - 1 - 1 = a - 2 := by ring
    rw [hexp]
    ring
  have hg₂_deriv : ∀ u ∈ s, HasDerivAt g₂ (g₃ u) u := by
    intro u hu
    have hsub : HasDerivAt (fun t : ℝ ↦ c - t) (-1) u := (hasDerivAt_id u).const_sub c
    have hp : HasDerivAt (fun t : ℝ ↦ a * (a - 1) * (c - t) ^ (a - 2))
        (a * (a - 1) * ((a - 2) * (c - u) ^ (a - 2 - 1) * (-1))) u :=
      ((Real.hasDerivAt_rpow_const (Or.inl (hcu_pos u hu).ne')).comp u hsub).const_mul
        (a * (a - 1))
    convert hp.sub_const (a * (a - 1) * c ^ (a - 2)) using 1
    dsimp only [g₃]
    have hexp : a - 2 - 1 = a - 3 := by ring
    rw [hexp]
    ring
  have hg₃_bound : ∀ u ∈ s, ‖g₃ u‖ ≤ M := by
    intro u hu
    have habs_u : |u| ≤ |h| := abs_le.mpr ⟨hu.1, hu.2⟩
    have hlow : c / 2 ≤ c - u := by linarith [(abs_le.mp habs_u).2]
    have hhigh : c - u ≤ 3 * c / 2 := by linarith [(abs_le.mp habs_u).1]
    have hrpow : (c - u) ^ (a - 3) ≤ B := by
      rcases le_or_gt (a - 3) 0 with ha3 | ha3
      · exact (Real.rpow_le_rpow_of_nonpos (by positivity) hlow ha3).trans (le_max_left _ _)
      · exact (Real.rpow_le_rpow (hcu_pos u hu).le hhigh ha3.le).trans (le_max_right _ _)
    rw [Real.norm_eq_abs]
    dsimp only [g₃, M]
    have hmul : -a * (a - 1) * (a - 2) * (c - u) ^ (a - 3) =
        -(a * (a - 1) * (a - 2)) * (c - u) ^ (a - 3) := by ring
    rw [hmul, abs_mul, abs_neg, abs_of_pos (Real.rpow_pos_of_pos (hcu_pos u hu) _)]
    exact mul_le_mul_of_nonneg_left hrpow (abs_nonneg _)
  have hg₂_bound : ∀ u ∈ s, ‖g₂ u‖ ≤ M * |h| := by
    intro u hu
    have hmvt := hs_conv.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x hx ↦ (hg₂_deriv x hx).hasDerivWithinAt) hg₃_bound h0_mem hu
    have hg₂0 : g₂ 0 = 0 := by simp [g₂]
    rw [hg₂0, sub_zero, sub_zero, Real.norm_eq_abs] at hmvt
    have habs_u : |u| ≤ |h| := abs_le.mpr ⟨hu.1, hu.2⟩
    exact hmvt.trans (mul_le_mul_of_nonneg_left habs_u (mul_nonneg (abs_nonneg _) hB_nonneg))
  have hg₁_bound : ∀ u ∈ s, ‖g₁ u‖ ≤ M * |h| ^ 2 := by
    intro u hu
    have hmvt := hs_conv.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x hx ↦ (hg₁_deriv x hx).hasDerivWithinAt) hg₂_bound h0_mem hu
    have hg₁0 : g₁ 0 = 0 := by simp [g₁]
    rw [hg₁0, sub_zero, sub_zero, Real.norm_eq_abs] at hmvt
    have habs_u : |u| ≤ |h| := abs_le.mpr ⟨hu.1, hu.2⟩
    calc ‖g₁ u‖ ≤ M * |h| * |u| := hmvt
      _ ≤ M * |h| * |h| :=
          mul_le_mul_of_nonneg_left habs_u
            (mul_nonneg (mul_nonneg (abs_nonneg _) hB_nonneg) (abs_nonneg _))
      _ = M * |h| ^ 2 := by ring
  have hmvt0 := hs_conv.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx ↦ (hg₀_deriv x hx).hasDerivWithinAt) hg₁_bound h0_mem hh_mem
  have hg₀0 : g₀ 0 = 0 := by simp [g₀]
  rw [hg₀0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt0
  calc |g₀ h| ≤ M * |h| ^ 2 * |h| := hmvt0
    _ = M * |h ^ 3| := by rw [abs_pow]; ring

/-- Second-order Taylor expansion `(c - t_n)^a = c^a - a c^{a-1} t_n + (a(a-1)/2) c^{a-2} t_n^2 +
O(t_n^3)` for `0 < c`, arbitrary `a : ℝ`, and `t_n → 0`. -/
theorem rpow_sub_taylor {c a : ℝ} (hc : 0 < c) {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 0)) :
    (fun n : ℕ ↦ (c - t n) ^ a -
        (c ^ a - a * c ^ (a - 1) * t n + (a * (a - 1) / 2) * c ^ (a - 2) * (t n) ^ 2)) =O[atTop]
      (fun n : ℕ ↦ (t n) ^ 3) := by
  obtain ⟨M, _, hM⟩ := rpow_sub_taylor_bound (a := a) hc
  refine IsBigO.of_bound M ?_
  have hev : ∀ᶠ n : ℕ in atTop, |t n| ≤ c / 2 := by
    have hball : Metric.ball (0 : ℝ) (c / 2) ∈ 𝓝 (0 : ℝ) :=
      Metric.ball_mem_nhds 0 (half_pos hc)
    filter_upwards [ht hball] with n hn
    change t n ∈ Metric.ball (0 : ℝ) (c / 2) at hn
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hn
    exact hn.le
  filter_upwards [hev] with n hn
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  exact hM (t n) hn

/-- **Taylor Expansion of Nonlinear Transform**: for `1 < p`, arbitrary `a : ℝ`, and `t_n → 0`,
`(ζ(p) - t_n)^a = ζ(p)^a - a ζ(p)^{a-1} t_n + (a(a-1)/2) ζ(p)^{a-2} t_n^2 + O(t_n^3)`. -/
theorem zeta_rpow_sub_taylor {p : ℝ} (hp : 1 < p) (a : ℝ) {t : ℕ → ℝ}
    (ht : Tendsto t atTop (𝓝 0)) :
    (fun n : ℕ ↦ (zetaReal p - t n) ^ a -
        ((zetaReal p) ^ a - a * (zetaReal p) ^ (a - 1) * t n +
          (a * (a - 1) / 2) * (zetaReal p) ^ (a - 2) * (t n) ^ 2)) =O[atTop]
      (fun n : ℕ ↦ (t n) ^ 3) :=
  rpow_sub_taylor (zetaReal_pos hp) ht

/-- First-order Taylor expansion of the base nonlinear correction: for `1 < p` and `q : ℝ`,
`ζ(p)^{q/p} - (S_n^{(p)})^{q/p} - (q / p) ζ(p)^{q/p - 1} t_n^{(p)} = O((t_n^{(p)})^2)`. -/
theorem zetaReal_rpow_sub_partialSum_rpow_first_order {p : ℝ} (hp : 1 < p) (q : ℝ) :
    (fun n : ℕ ↦ (zetaReal p) ^ (q / p) - (zetaPartialSum p n) ^ (q / p) -
        (q / p) * (zetaReal p) ^ (q / p - 1) * zetaTail p n) =O[atTop]
      (fun n : ℕ ↦ (zetaTail p n) ^ 2) := by
  have ht0 := tendsto_zetaTail hp
  have htay := (zeta_rpow_sub_taylor hp (q / p) ht0).neg_left
  have hcube_sq : (fun n : ℕ ↦ (zetaTail p n) ^ 3) =O[atTop]
      (fun n : ℕ ↦ (zetaTail p n) ^ 2) := by
    refine IsBigO.of_bound 1 ?_
    have hev : ∀ᶠ n : ℕ in atTop, |zetaTail p n| ≤ 1 := by
      filter_upwards [ht0 (Metric.ball_mem_nhds 0 zero_lt_one)] with n hn
      change zetaTail p n ∈ Metric.ball (0 : ℝ) 1 at hn
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hn
      exact hn.le
    filter_upwards [hev] with n hn
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_pow, abs_pow]
    calc |zetaTail p n| ^ 3 = |zetaTail p n| ^ 2 * |zetaTail p n| := by ring
      _ ≤ |zetaTail p n| ^ 2 * 1 := mul_le_mul_of_nonneg_left hn (by positivity)
      _ = |zetaTail p n| ^ 2 := mul_one _
  have hquad : (fun n : ℕ ↦ -((q / p) * (q / p - 1) / 2) *
      (zetaReal p) ^ (q / p - 2) * (zetaTail p n) ^ 2) =O[atTop]
      (fun n : ℕ ↦ (zetaTail p n) ^ 2) :=
    (isBigO_refl (fun n : ℕ ↦ (zetaTail p n) ^ 2) atTop).const_mul_left _
  refine ((htay.trans hcube_sq).add hquad).congr' ?_ EventuallyEq.rfl
  filter_upwards with n
  have hS : zetaPartialSum p n = zetaReal p - zetaTail p n := by
    rw [zetaTail_def]
    ring
  rw [hS]
  ring

/-! ### Main Convergence Law -/

/-- Exact asymptotic decomposition of `B_n^{(p,q)} - ζ(q)` for `1 < p` and `q : ℝ`, isolating the
quadratic base tail `-(q(q - p)/(2 p^2)) ζ(p)^{q/p - 2} (t_n^{(p)})^2` and target truncation tail
`-t_n^{(q)}` up to `O((t_n^{(p)})^3)`. -/
theorem correctedDeficiencyEstimator_sub_zeta_expansion {p : ℝ} (hp : 1 < p) (q : ℝ) :
    (fun n : ℕ ↦ correctedDeficiencyEstimator p q n - zetaReal q -
        (-(q * (q - p) / (2 * p ^ 2)) * (zetaReal p) ^ (q / p - 2) * (zetaTail p n) ^ 2 -
          zetaTail q n)) =O[atTop]
      (fun n : ℕ ↦ (zetaTail p n) ^ 3) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have htay := (zeta_rpow_sub_taylor hp (q / p) (tendsto_zetaTail hp)).neg_left
  refine htay.congr' ?_ EventuallyEq.rfl
  filter_upwards with n
  have hS : zetaPartialSum p n = zetaReal p - zetaTail p n := by
    rw [zetaTail_def]
    ring
  have hcoeff : (q / p) * (q / p - 1) / 2 = q * (q - p) / (2 * p ^ 2) := by
    field_simp [hp0.ne']
  rw [correctedDeficiencyEstimator_eq, finiteDeficiency_def, zetaTail_def q n, hS, hcoeff]
  ring

/-- **Main Convergence Law**: for every `1 < p < q`,
`B_n^{(p,q)} - ζ(q) = O(n^{-min(2p - 2, q - 1)})`. -/
theorem correctedDeficiencyEstimator_isBigO {p q : ℝ} (hp : 1 < p) (hq : p < q) :
    (fun n : ℕ ↦ correctedDeficiencyEstimator p q n - zetaReal q) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-min (2 * p - 2) (q - 1))) := by
  have hq1 : 1 < q := hp.trans hq
  set r : ℝ := min (2 * p - 2) (q - 1)
  have hr_le_p : r ≤ 2 * p - 2 := min_le_left _ _
  have hr_le_q : r ≤ q - 1 := min_le_right _ _
  have h_quad_n : (fun n : ℕ ↦ (zetaTail p n) ^ 2) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-r)) := by
    refine (zetaTail_sq_isBigO hp).trans (IsBigO.of_bound 1 ?_)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity), abs_of_pos (by positivity),
      one_mul]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have h_cube_n : (fun n : ℕ ↦ (zetaTail p n) ^ 3) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-r)) := by
    have hcube : (fun n : ℕ ↦ (zetaTail p n) ^ 3) =O[atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ (-(3 * p - 3))) := by
      refine ((zetaTail_isBigO hp).pow 3).congr' EventuallyEq.rfl ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [← Real.rpow_natCast ((n : ℝ) ^ (-(p - 1))) 3, ← Real.rpow_mul hn_pos.le]
      congr 1
      push_cast
      ring
    refine hcube.trans (IsBigO.of_bound 1 ?_)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity), abs_of_pos (by positivity),
      one_mul]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have h_target_n : (fun n : ℕ ↦ zetaTail q n) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-r)) := by
    refine (zetaTail_isBigO hq1).trans (IsBigO.of_bound 1 ?_)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity), abs_of_pos (by positivity),
      one_mul]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hrem := (correctedDeficiencyEstimator_sub_zeta_expansion hp q).trans h_cube_n
  have hlead : (fun n : ℕ ↦
      -(q * (q - p) / (2 * p ^ 2)) * (zetaReal p) ^ (q / p - 2) * (zetaTail p n) ^ 2 -
        zetaTail q n) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-r)) :=
    (h_quad_n.const_mul_left _).sub h_target_n
  simpa using hrem.add hlead

/-- Universal base `p = 2` convergence rate `B_n^{(2,q)} - ζ(q) = O(n^{-2})` for all `3 ≤ q`. -/
theorem universal_base_two_isBigO {q : ℝ} (hq : 3 ≤ q) :
    (fun n : ℕ ↦ correctedDeficiencyEstimator 2 q n - zetaReal q) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-2 : ℝ)) := by
  have h :=
    correctedDeficiencyEstimator_isBigO (by norm_num : (1 : ℝ) < 2) (by linarith : (2 : ℝ) < q)
  have hmin : -min (2 * (2 : ℝ) - 2) (q - 1) = -2 := by
    rw [min_eq_left (by linarith : 2 * (2 : ℝ) - 2 ≤ q - 1)]
    norm_num
  simpa only [hmin] using h

/-- Specialization (`q = 3`, `p = 2`): `B_n^{(2,3)} - ζ(3) = O(n^{-2})`. -/
theorem zeta_three_rate :
    (fun n : ℕ ↦ correctedDeficiencyEstimator 2 3 n - zetaReal 3) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-2 : ℝ)) :=
  universal_base_two_isBigO le_rfl

/-- Optimal specialization (`q = 5`, `p = 4`): `B_n^{(4,5)} - ζ(5) = O(n^{-4})`. -/
theorem zeta_five_optimal_rate :
    (fun n : ℕ ↦ correctedDeficiencyEstimator 4 5 n - zetaReal 5) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-4 : ℝ)) := by
  have h :=
    correctedDeficiencyEstimator_isBigO (by norm_num : (1 : ℝ) < 4) (by norm_num : (4 : ℝ) < 5)
  have hmin : -min (2 * (4 : ℝ) - 2) ((5 : ℝ) - 1) = -4 := by norm_num
  simpa only [hmin] using h

/-- Universal-base specialization (`q = 5`, `p = 2`): `B_n^{(2,5)} - ζ(5) = O(n^{-2})`. -/
theorem zeta_five_universal_rate :
    (fun n : ℕ ↦ correctedDeficiencyEstimator 2 5 n - zetaReal 5) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-2 : ℝ)) :=
  universal_base_two_isBigO (by norm_num)

/-- Optimal specialization (`q = 7`, `p = 6`): `B_n^{(6,7)} - ζ(7) = O(n^{-6})`. -/
theorem zeta_seven_optimal_rate :
    (fun n : ℕ ↦ correctedDeficiencyEstimator 6 7 n - zetaReal 7) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-6 : ℝ)) := by
  have h :=
    correctedDeficiencyEstimator_isBigO (by norm_num : (1 : ℝ) < 6) (by norm_num : (6 : ℝ) < 7)
  have hmin : -min (2 * (6 : ℝ) - 2) ((7 : ℝ) - 1) = -6 := by norm_num
  simpa only [hmin] using h

/-- Universal-base specialization (`q = 7`, `p = 2`): `B_n^{(2,7)} - ζ(7) = O(n^{-2})`. -/
theorem zeta_seven_universal_rate :
    (fun n : ℕ ↦ correctedDeficiencyEstimator 2 7 n - zetaReal 7) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-2 : ℝ)) :=
  universal_base_two_isBigO (by norm_num)

end Papers.arxiv_2604_16530
