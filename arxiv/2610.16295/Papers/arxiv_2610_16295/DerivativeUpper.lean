module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huanjian Zhou, Taiji Suzuki, "On the
   Complexity of Finding Stationary Points of p-th Order Hölder Smooth Functions in One
   Dimension", arXiv:2610.16295 (v1), https://arxiv.org/abs/2610.16295. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_16295.Defs
public import Papers.arxiv_2610_16295.ImportanceSampling
public import Papers.arxiv_2610_16295.Interpolation
public import Papers.arxiv_2610_16295.Normalization
public import Papers.arxiv_2610_16295.QueryProg

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Derivative-Only Upper Bounds via Piecewise Interpolation and Importance Sampling

Deterministic and randomized derivative-only algorithms and worst-case query complexity upper
bounds for finding $\varepsilon$-stationary points of one-dimensional $p$-th order Hölder smooth
functions, proved under standard Lean axioms from Section 5 and Appendix D.1 of Huanjian Zhou
and Taiji Suzuki, *On the Complexity of Finding Stationary Points of $p$-th Order Hölder Smooth
Functions in One Dimension* (`arXiv:2610.16295v1`, `arxiv.tex`).

## Main declarations

- **Bracket refinement subroutine**:
  - `refineBracketLoop`, `refineFuel`, `refineBracketTree`, `refineCostConst`: bisection down to
    length $\varepsilon^{1 / (\nu_r - 1)}$ followed by terminal piecewise-polynomial root
    certification at accuracy $\varepsilon / 2$.
  - `div_two_pow_refineFuel_le`, `runCost_refineBracketTree_le_log`,
    `runCost_refineBracketTree_le_inv`, `isEpsStationary_refineBracketTree`,
    `refineBracketTree_spec`: logarithmic $O_{r,\beta_r}(1 + \log(\varepsilon^{-1}))$ and
    linear $O_{r,\beta_r}(\varepsilon^{-1})$ query-cost bounds and stationarity guarantee.
- **Deterministic derivative search**:
  - `detDerivCoreTree`, `detDerivNormTree`, `detDerivConst`: origin check, reflection reduction,
    and piecewise-polynomial level crossing at $-3\varepsilon / 4$ on $[0, 2 / \varepsilon]$.
  - `runCost_detDerivNormTree_le`, `isEpsStationary_detDerivNormTree`,
    `detQueryComplexity_norm_le`: normalized $O_{r,\beta_r}(\varepsilon^{-\nu_r / (\nu_r - 1)})$
    deterministic upper bound.
- **Randomized derivative search**:
  - `randSampleCount`, `randSampleLoop`, `randDerivCoreTree`, `randDerivNormTree`,
    `randDerivNormAlg`, `randDerivConst`: coarse piecewise-polynomial approximation, inverse-CDF
    importance sampling with $N = \lceil(1 + 4 / \varepsilon)\log 2\rceil$ draws, and bracket
    refinement upon positive derivative detection.
  - `runCost_randDerivNormTree_le`, `randSucceedsIn_randDerivNormAlg`,
    `randQueryComplexity_norm_le`: uniform $O_{r,\beta_r}(\varepsilon^{-1})$ query budget across
    all seeds and $\ge 1 / 2$ success probability.
- **General parameter upper bounds**:
  - `derivUpperConst`, `derivative_only_upper_bounds`, `derivative_only_upper_bounds_toReal`,
    `derivative_only_upper_bounds_oracle1ToP`, `derivative_only_upper_bounds_oracle1ToP_toReal`:
    minimization over active smoothness orders $r \in \mathcal{I}$ via rescaling normalization.

## Source correspondence

- `arxiv.tex`, Section 5 (`sec:5`, lines 1157–1341):
  - Theorem `thm:randomized-derivative-upper-bound` (lines 1166–1194):
    `derivative_only_upper_bounds`, `derivative_only_upper_bounds_toReal`,
    `derivative_only_upper_bounds_oracle1ToP`, `derivative_only_upper_bounds_oracle1ToP_toReal`.
  - Algorithm `alg:derivative-search` (lines 1256–1286): `detDerivCoreTree`, `detDerivNormTree`,
    `randSampleCount`, `randSampleLoop`, `randDerivCoreTree`, `randDerivNormTree`,
    `randDerivNormAlg`.
  - Algorithm `alg:refine-bracket` (lines 1291–1311): `refineBracketLoop`, `refineFuel`,
    `refineBracketTree`.
- `arxiv.tex`, Appendix D.1 (`app:derivative-only-upper`,
  lines 2287–2423): deterministic crossing analysis, importance-sampling weight bounds, bracket
  refinement query budget, and general parameter rescaling.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_16295

open MeasureTheory Set

/-! ### Shared Analytic and Reflection Helpers -/

section SharedHelpers

private lemma csInf_crossing_mem_and_eq {g : ℝ → ℝ} (hg : Continuous g) {a b c : ℝ}
    (hga : g a ≤ c) (hex : ∃ x₁ ∈ Icc a b, c ≤ g x₁) :
    sInf {z ∈ Icc a b | c ≤ g z} ∈ Icc a b ∧ g (sInf {z ∈ Icc a b | c ≤ g z}) = c := by
  set S : Set ℝ := {z ∈ Icc a b | c ≤ g z}
  have hclosed : IsClosed S := isClosed_Icc.inter (isClosed_Ici.preimage hg)
  have hbdd : BddBelow S := ⟨a, fun _ hz ↦ hz.1.1⟩
  obtain ⟨x₁, hx₁, hcx₁⟩ := hex
  have hmem : sInf S ∈ S := hclosed.csInf_mem ⟨x₁, hx₁, hcx₁⟩ hbdd
  refine ⟨hmem.1, le_antisymm ?_ hmem.2⟩
  by_contra hnotle
  have hgt : c < g (sInf S) := lt_of_not_ge hnotle
  have ha_lt : a < sInf S := lt_of_le_of_ne hmem.1.1 (fun heq ↦ by linarith [heq ▸ hga])
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp (isOpen_Ioi.preimage hg) (sInf S) hgt
  set y : ℝ := max a (sInf S - δ / 2)
  have hy_lt : y < sInf S := max_lt ha_lt (by linarith)
  have hy_dist : dist y (sInf S) < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hy_lt)]
    linarith [le_max_right a (sInf S - δ / 2)]
  have hy_mem : y ∈ S := ⟨⟨le_max_left _ _, hy_lt.le.trans hmem.1.2⟩, (hball hy_dist).le⟩
  exact absurd (csInf_le hbdd hy_mem) (not_le.mpr hy_lt)

private lemma runCost_reflect (t : QueryTree ℝ ℝ) (o : ℝ → ℝ) :
    (((t.mapQueryResp Neg.neg Neg.neg).map Neg.neg).runCost o) =
      t.runCost (fun q ↦ -(o (-q))) := by
  rw [QueryTree.runCost_map]
  exact QueryTree.runCost_mapQueryResp Neg.neg Neg.neg (fun _ ↦ rfl) t

private lemma runOut_reflect_oracle1 (t : QueryTree ℝ ℝ) (f : ℝ → ℝ) :
    (((t.mapQueryResp Neg.neg Neg.neg).map Neg.neg).runOut (oracle1 f)) =
      -(t.runOut (oracle1 (fun x ↦ f (-x)))) := by
  rw [QueryTree.runOut_map]
  exact congrArg Neg.neg
    (QueryTree.runOut_mapQueryResp Neg.neg Neg.neg (fun q ↦ (oracle1_neg f q).symm) t)

private lemma differentiable_and_continuous_deriv_of_contDiff {r : ℕ} (hr : 1 ≤ r)
    {f : ℝ → ℝ} (hf : ContDiff ℝ r f) :
    Differentiable ℝ f ∧ Continuous (deriv f) :=
  contDiff_one_iff_deriv.mp (hf.of_le (Nat.cast_le.mpr hr))

private lemma neg_one_le_integral_deriv {r : ℕ} (hr : 1 ≤ r) {β : ℕ → ℝ} {f : ℝ → ℝ}
    (hf : MemHolderSmoothClass r {r} β (fun _ ↦ 1) 1 f) (T : ℝ) :
    -1 ≤ ∫ x in (0 : ℝ)..T, deriv f x := by
  obtain ⟨hdiff, hcont⟩ := differentiable_and_continuous_deriv_of_contDiff hr hf.contDiff
  have hftc : ∫ x in (0 : ℝ)..T, deriv f x = f T - f 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ (hdiff x).hasDerivAt)
      (hcont.intervalIntegrable 0 T)
  linarith [hf.sub_le T]

private lemma one_le_integral_deriv_add_eps {r : ℕ} (hr : 1 ≤ r) {β : ℕ → ℝ} {f : ℝ → ℝ}
    (hf : MemHolderSmoothClass r {r} β (fun _ ↦ 1) 1 f) {ε : ℝ} (hε : 0 < ε) :
    1 ≤ ∫ x in (0 : ℝ)..(2 / ε), (deriv f x + ε) := by
  obtain ⟨_, hcont⟩ := differentiable_and_continuous_deriv_of_contDiff hr hf.contDiff
  rw [intervalIntegral.integral_add (hcont.intervalIntegrable 0 (2 / ε))
      intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul, sub_zero,
    div_mul_cancel₀ 2 hε.ne']
  linarith [neg_one_le_integral_deriv hr hf (2 / ε)]

private lemma eps_le_of_not_abs_lt_of_not_le_neg {d ε : ℝ} (h1 : ¬ |d| < ε) (h2 : ¬ d ≤ -ε) :
    ε ≤ d := by
  by_contra hlt
  exact h1 (abs_lt.mpr ⟨lt_of_not_ge h2, lt_of_not_ge hlt⟩)

private lemma le_neg_eps_of_not_abs_lt_of_not_eps_le {d ε : ℝ} (h1 : ¬ |d| < ε)
    (h2 : ¬ ε ≤ d) : d ≤ -ε := by
  by_contra hgt
  exact h1 (abs_lt.mpr ⟨lt_of_not_ge hgt, lt_of_not_ge h2⟩)

end SharedHelpers

/-! ### 1. Bracket Refinement Subroutine -/

section BracketRefinement

/-- Bisection loop refining a sign-change bracket `[a, b]` down to width at most
`ε ^ (1 / (r + βr - 1))`, then certifying a root of the `(ε / 2)`-accurate derivative
interpolant via `sInf`. -/
noncomputable def refineBracketLoop (r : ℕ) (βr ε : ℝ) : ℕ → ℝ → ℝ → QueryTree ℝ ℝ
  | 0, a, b =>
    (approxDerivativeTree r βr a b (ε / 2)).map fun Q ↦ sInf {z ∈ Icc a b | 0 ≤ Q.eval z}
  | k + 1, a, b =>
    if b - a ≤ ε ^ (1 / ((r : ℝ) + βr - 1)) then
      (approxDerivativeTree r βr a b (ε / 2)).map fun Q ↦ sInf {z ∈ Icc a b | 0 ≤ Q.eval z}
    else
      let m := (a + b) / 2
      (QueryTree.query m).bind fun d ↦
        if |d| < ε then .ret m
        else if d ≤ -ε then refineBracketLoop r βr ε k m b
        else refineBracketLoop r βr ε k a m

/-- Definitional unfolding of `refineBracketLoop`. -/
theorem refineBracketLoop_def (r : ℕ) (βr ε : ℝ) (fuel : ℕ) (a b : ℝ) :
    refineBracketLoop r βr ε fuel a b =
      match fuel with
      | 0 =>
        (approxDerivativeTree r βr a b (ε / 2)).map fun Q ↦ sInf {z ∈ Icc a b | 0 ≤ Q.eval z}
      | k + 1 =>
        if b - a ≤ ε ^ (1 / ((r : ℝ) + βr - 1)) then
          (approxDerivativeTree r βr a b (ε / 2)).map fun Q ↦ sInf {z ∈ Icc a b | 0 ≤ Q.eval z}
        else
          let m := (a + b) / 2
          (QueryTree.query m).bind fun d ↦
            if |d| < ε then .ret m
            else if d ≤ -ε then refineBracketLoop r βr ε k m b
            else refineBracketLoop r βr ε k a m := by
  cases fuel <;> rfl

/-- Zero-fuel terminal case of `refineBracketLoop`. -/
@[simp, grind =]
theorem refineBracketLoop_zero (r : ℕ) (βr ε a b : ℝ) :
    refineBracketLoop r βr ε 0 a b =
      (approxDerivativeTree r βr a b (ε / 2)).map fun Q ↦ sInf {z ∈ Icc a b | 0 ≤ Q.eval z} := by
  rfl

/-- Successor-fuel bisection step of `refineBracketLoop`. -/
@[simp, grind =]
theorem refineBracketLoop_succ (r : ℕ) (βr ε : ℝ) (k : ℕ) (a b : ℝ) :
    refineBracketLoop r βr ε (k + 1) a b =
      if b - a ≤ ε ^ (1 / ((r : ℝ) + βr - 1)) then
        (approxDerivativeTree r βr a b (ε / 2)).map fun Q ↦ sInf {z ∈ Icc a b | 0 ≤ Q.eval z}
      else
        let m := (a + b) / 2
        (QueryTree.query m).bind fun d ↦
          if |d| < ε then .ret m
          else if d ≤ -ε then refineBracketLoop r βr ε k m b
          else refineBracketLoop r βr ε k a m := by
  rfl

/-- Bisection fuel `⌈log_2 (max 1 ((2 / ε) / ε ^ (1 / (r + βr - 1))))⌉₊` sufficient to reduce
any bracket of length at most `2 / ε` below `ε ^ (1 / (r + βr - 1))`. -/
noncomputable def refineFuel (r : ℕ) (βr ε : ℝ) : ℕ :=
  Nat.ceil (Real.log (max 1 ((2 / ε) / (ε ^ (1 / ((r : ℝ) + βr - 1))))) / Real.log 2)

/-- Definitional unfolding of `refineFuel`. -/
theorem refineFuel_def (r : ℕ) (βr ε : ℝ) :
    refineFuel r βr ε =
      Nat.ceil (Real.log (max 1 ((2 / ε) / (ε ^ (1 / ((r : ℝ) + βr - 1))))) / Real.log 2) := by
  rfl

/-- Halving `2 / ε` for `refineFuel r βr ε` steps yields a subinterval length at most
`ε ^ (1 / (r + βr - 1))` whenever `0 < ε`. -/
theorem div_two_pow_refineFuel_le (r : ℕ) (βr : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (2 / ε) / (2 : ℝ) ^ refineFuel r βr ε ≤ ε ^ (1 / ((r : ℝ) + βr - 1)) := by
  set h_ε : ℝ := ε ^ (1 / ((r : ℝ) + βr - 1))
  have hh_pos : 0 < h_ε := Real.rpow_pos_of_pos hε _
  set M : ℝ := max 1 ((2 / ε) / h_ε)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set K : ℕ := refineFuel r βr ε
  have hlog_le : Real.log M ≤ Real.log ((2 : ℝ) ^ K) := by
    rw [Real.log_pow]; exact (div_le_iff₀ hlog2).mp (Nat.le_ceil _)
  have hM_le : M ≤ (2 : ℝ) ^ K := (Real.log_le_log_iff hM_pos (by positivity)).mp hlog_le
  rw [div_le_iff₀ (by positivity), mul_comm]
  exact (div_le_iff₀ hh_pos).mp ((le_max_right 1 _).trans hM_le)

/-- Logarithmic upper bound on `refineFuel r βr ε` for `1 ≤ r`, `0 < βr ≤ 1`, and `0 < ε ≤ 1`. -/
theorem refineFuel_le {r : ℕ} (hr : 1 ≤ r) {βr : ℝ} (hβ : 0 < βr ∧ βr ≤ 1)
    {ε : ℝ} (hε : 0 < ε ∧ ε ≤ 1) :
    (refineFuel r βr ε : ℝ) ≤
      2 + ((1 + 1 / ((r : ℝ) + βr - 1)) / Real.log 2) * Real.log (1 / ε) := by
  have hε0 : 0 < ε := hε.1
  set α : ℝ := (r : ℝ) + βr - 1
  have hα_pos : 0 < α := by
    have hr' : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith [hβ.1]
  set h_ε : ℝ := ε ^ (1 / α)
  have hh_pos : 0 < h_ε := Real.rpow_pos_of_pos hε0 _
  have hh_le_one : h_ε ≤ 1 := Real.rpow_le_one hε0.le hε.2 (one_div_pos.mpr hα_pos).le
  have htwo_ge : 2 ≤ 2 / ε := (le_div_iff₀ hε0).mpr (by linarith [hε.2])
  have hratio_ge : 1 ≤ (2 / ε) / h_ε := (one_le_div hh_pos).mpr (by linarith)
  have hmax_eq : max (1 : ℝ) ((2 / ε) / h_ε) = (2 / ε) / h_ε := max_eq_right hratio_ge
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_inv : Real.log (1 / ε) = -Real.log ε := by rw [one_div, Real.log_inv]
  have hlog_eq : Real.log ((2 / ε) / h_ε) / Real.log 2 =
      1 + ((1 + 1 / α) / Real.log 2) * Real.log (1 / ε) := by
    rw [Real.log_div (by positivity) hh_pos.ne', Real.log_div two_ne_zero hε0.ne',
      Real.log_rpow hε0, hlog_inv]
    field_simp [hlog2_pos.ne']; ring
  have hnonneg : 0 ≤ Real.log ((2 / ε) / h_ε) / Real.log 2 :=
    div_nonneg (Real.log_nonneg hratio_ge) hlog2_pos.le
  have hlt := Nat.ceil_lt_add_one hnonneg
  rw [refineFuel_def, show max 1 ((2 / ε) / ε ^ (1 / ((r : ℝ) + βr - 1))) = (2 / ε) / h_ε from
    hmax_eq]
  linarith

/-- Bracket refinement query tree starting from `refineFuel r βr ε` bisection steps. -/
noncomputable def refineBracketTree (r : ℕ) (βr a b ε : ℝ) : QueryTree ℝ ℝ :=
  refineBracketLoop r βr ε (refineFuel r βr ε) a b

/-- Definitional unfolding of `refineBracketTree`. -/
theorem refineBracketTree_def (r : ℕ) (βr a b ε : ℝ) :
    refineBracketTree r βr a b ε = refineBracketLoop r βr ε (refineFuel r βr ε) a b := by rfl

/-- Explicit constant depending only on `r` and `βr` governing the query cost of
`refineBracketTree`. -/
noncomputable def refineCostConst (r : ℕ) (βr : ℝ) : ℝ :=
  2 + (1 + 1 / ((r : ℝ) + βr - 1)) / Real.log 2 +
    derivInterpConst r βr * (1 + (2 : ℝ) ^ (1 / ((r : ℝ) + βr - 1)))

/-- Definitional unfolding of `refineCostConst`. -/
theorem refineCostConst_def (r : ℕ) (βr : ℝ) :
    refineCostConst r βr =
      2 + (1 + 1 / ((r : ℝ) + βr - 1)) / Real.log 2 +
        derivInterpConst r βr * (1 + (2 : ℝ) ^ (1 / ((r : ℝ) + βr - 1))) := by rfl

/-- `refineCostConst r βr` is strictly positive for `1 ≤ r` and `0 < βr`. -/
theorem refineCostConst_pos {r : ℕ} (hr : 1 ≤ r) {βr : ℝ} (hβ : 0 < βr) :
    0 < refineCostConst r βr := by
  have hα : 0 < (r : ℝ) + βr - 1 := by
    have hr' : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hC : 0 < derivInterpConst r βr := derivInterpConst_pos r βr
  rw [refineCostConst_def]; positivity

private lemma runCost_terminal_approx_le {r : ℕ} (hr : 1 ≤ r) {βr : ℝ} (hβ : 0 < βr ∧ βr ≤ 1)
    {a b ε : ℝ} (hab : a ≤ b) (hε : 0 < ε)
    (hlen : b - a ≤ ε ^ (1 / ((r : ℝ) + βr - 1))) (o : ℝ → ℝ) :
    ((approxDerivativeTree r βr a b (ε / 2)).runCost o : ℝ) ≤
      derivInterpConst r βr * (1 + (2 : ℝ) ^ (1 / ((r : ℝ) + βr - 1))) := by
  set α : ℝ := (r : ℝ) + βr - 1
  have hspec := (approxDerivativeTree_spec hr hβ hab (half_pos hε)).1 o
  have hpow_eq : ε ^ (1 / α) * (ε / 2) ^ (-(1 / α)) = (2 : ℝ) ^ (1 / α) := by
    have hne : ε ^ (1 / α) ≠ 0 := (Real.rpow_pos_of_pos hε _).ne'
    rw [Real.rpow_neg (half_pos hε).le, Real.div_rpow hε.le zero_le_two]
    field_simp [hne]
  have hmul : (b - a) * (ε / 2) ^ (-(1 / α)) ≤ (2 : ℝ) ^ (1 / α) :=
    (mul_le_mul_of_nonneg_right hlen (Real.rpow_nonneg (half_pos hε).le _)).trans_eq hpow_eq
  exact hspec.1.trans (mul_le_mul_of_nonneg_left (by linarith) (derivInterpConst_pos r βr).le)

private lemma runCost_refineBracketLoop_le {r : ℕ} (hr : 1 ≤ r) {βr : ℝ}
    (hβ : 0 < βr ∧ βr ≤ 1) {ε : ℝ} (hε : 0 < ε) (o : ℝ → ℝ) :
    ∀ (k : ℕ) {a b : ℝ}, a ≤ b →
      (b - a) / (2 : ℝ) ^ k ≤ ε ^ (1 / ((r : ℝ) + βr - 1)) →
      ((refineBracketLoop r βr ε k a b).runCost o : ℝ) ≤
        (k : ℝ) + derivInterpConst r βr * (1 + (2 : ℝ) ^ (1 / ((r : ℝ) + βr - 1)))
  | 0, a, b, hab, hlen => by
    rw [pow_zero, div_one] at hlen
    simpa [refineBracketLoop_zero] using runCost_terminal_approx_le hr hβ hab hε hlen o
  | k + 1, a, b, hab, hlen => by
    rw [refineBracketLoop_succ]
    have hC_nn : 0 ≤ derivInterpConst r βr * (1 + (2 : ℝ) ^ (1 / ((r : ℝ) + βr - 1))) :=
      mul_nonneg (derivInterpConst_pos r βr).le
        (add_nonneg zero_le_one (Real.rpow_nonneg zero_le_two _))
    split_ifs with hstop
    · rw [QueryTree.runCost_map]
      linarith [runCost_terminal_approx_le hr hβ hab hε hstop o, Nat.cast_nonneg (α := ℝ) (k + 1)]
    · dsimp only
      rw [QueryTree.runCost_bind, QueryTree.runCost_query, QueryTree.runOut_query, Nat.cast_add,
        Nat.cast_one]
      have hhalf_len : ((b - a) / 2) / (2 : ℝ) ^ k ≤ ε ^ (1 / ((r : ℝ) + βr - 1)) := by
        simpa [div_div, ← pow_succ'] using hlen
      split_ifs with hd1 hd2
      · rw [QueryTree.runCost_ret, Nat.cast_zero]; push_cast; linarith
      · have hm_sub : b - (a + b) / 2 = (b - a) / 2 := by ring
        have ih := runCost_refineBracketLoop_le hr hβ hε o k (by linarith) (hm_sub ▸ hhalf_len)
        push_cast; linarith
      · have ha_sub : (a + b) / 2 - a = (b - a) / 2 := by ring
        have ih := runCost_refineBracketLoop_le hr hβ hε o k (by linarith) (ha_sub ▸ hhalf_len)
        push_cast; linarith

/-- Logarithmic query-cost bound for `refineBracketTree` against any oracle `o : ℝ → ℝ` whenever
`a ≤ b` and `b - a ≤ 2 / ε`. -/
theorem runCost_refineBracketTree_le_log {r : ℕ} (hr : 1 ≤ r) {βr : ℝ}
    (hβ : 0 < βr ∧ βr ≤ 1) {a b ε : ℝ} (hab : a ≤ b) (hlen : b - a ≤ 2 / ε)
    (hε : 0 < ε ∧ ε ≤ 1) (o : ℝ → ℝ) :
    ((refineBracketTree r βr a b ε).runCost o : ℝ) ≤
      refineCostConst r βr * (1 + Real.log (1 / ε)) := by
  have hdiv : (b - a) / (2 : ℝ) ^ refineFuel r βr ε ≤ ε ^ (1 / ((r : ℝ) + βr - 1)) :=
    (div_le_div_of_nonneg_right hlen (by positivity)).trans (div_two_pow_refineFuel_le r βr hε.1)
  have hloop := runCost_refineBracketLoop_le hr hβ hε.1 o (refineFuel r βr ε) hab hdiv
  have hfuel := refineFuel_le hr hβ hε
  have hlog_nn : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε.1).mpr hε.2)
  have hα : 0 < (r : ℝ) + βr - 1 := by
    have hr' : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith [hβ.1]
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hc1 : 0 ≤ (1 + 1 / ((r : ℝ) + βr - 1)) / Real.log 2 := by positivity
  have hc2 : 0 ≤ derivInterpConst r βr * (1 + (2 : ℝ) ^ (1 / ((r : ℝ) + βr - 1))) :=
    mul_nonneg (derivInterpConst_pos r βr).le
      (add_nonneg zero_le_one (Real.rpow_nonneg zero_le_two _))
  rw [refineBracketTree_def, refineCostConst_def]; nlinarith

/-- Linear `O_{r,βr}(ε⁻¹)` query-cost bound for `refineBracketTree` against any oracle `o : ℝ → ℝ`
whenever `a ≤ b` and `b - a ≤ 2 / ε`. -/
theorem runCost_refineBracketTree_le_inv {r : ℕ} (hr : 1 ≤ r) {βr : ℝ}
    (hβ : 0 < βr ∧ βr ≤ 1) {a b ε : ℝ} (hab : a ≤ b) (hlen : b - a ≤ 2 / ε)
    (hε : 0 < ε ∧ ε ≤ 1) (o : ℝ → ℝ) :
    ((refineBracketTree r βr a b ε).runCost o : ℝ) ≤ refineCostConst r βr * ε⁻¹ := by
  have hlog_le : 1 + Real.log (1 / ε) ≤ ε⁻¹ := by
    have h := Real.log_le_sub_one_of_pos (one_div_pos.mpr hε.1)
    rw [one_div] at h ⊢; linarith
  exact (runCost_refineBracketTree_le_log hr hβ hab hlen hε o).trans
    (mul_le_mul_of_nonneg_left hlog_le (refineCostConst_pos hr hβ.1).le)

private lemma isEpsStationary_terminal_root {r : ℕ} (hr : 1 ≤ r) {βr : ℝ}
    (hβ : 0 < βr ∧ βr ≤ 1) {f : ℝ → ℝ} (hf : ContDiff ℝ r f)
    (hhold : ∀ u v : ℝ, |iteratedDeriv r f u - iteratedDeriv r f v| ≤ |u - v| ^ βr)
    {a b ε : ℝ} (hab : a < b) (hε : 0 < ε) (hda : deriv f a ≤ -ε) (hdb : ε ≤ deriv f b) :
    IsEpsStationary ε f
      (((approxDerivativeTree r βr a b (ε / 2)).map fun Q ↦
        sInf {z ∈ Icc a b | 0 ≤ Q.eval z}).runOut (oracle1 f)) := by
  rw [QueryTree.runOut_map]
  set Q := (approxDerivativeTree r βr a b (ε / 2)).runOut (oracle1 f)
  have hspec := approxDerivativeTree_spec hr hβ hab.le (half_pos hε)
  obtain ⟨_, hcont, hQa, hQb⟩ := hspec.1 (oracle1 f)
  rw [oracle1_apply] at hQa hQb
  have hcross := csInf_crossing_mem_and_eq (c := 0) hcont (by linarith)
    ⟨b, ⟨hab.le, le_rfl⟩, by linarith⟩
  have herr := hspec.2 f hf hhold _ hcross.1
  rw [hcross.2, sub_zero] at herr
  rw [isEpsStationary_iff]; linarith

private lemma isEpsStationary_refineBracketLoop {r : ℕ} (hr : 1 ≤ r) {βr : ℝ}
    (hβ : 0 < βr ∧ βr ≤ 1) {f : ℝ → ℝ} (hf : ContDiff ℝ r f)
    (hhold : ∀ u v : ℝ, |iteratedDeriv r f u - iteratedDeriv r f v| ≤ |u - v| ^ βr)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ (k : ℕ) {a b : ℝ}, a < b → deriv f a ≤ -ε → ε ≤ deriv f b →
      IsEpsStationary ε f ((refineBracketLoop r βr ε k a b).runOut (oracle1 f))
  | 0, a, b, hab, hda, hdb => by
    rw [refineBracketLoop_zero]
    exact isEpsStationary_terminal_root hr hβ hf hhold hab hε hda hdb
  | k + 1, a, b, hab, hda, hdb => by
    rw [refineBracketLoop_succ]
    split_ifs with hstop
    · exact isEpsStationary_terminal_root hr hβ hf hhold hab hε hda hdb
    · dsimp only
      rw [QueryTree.runOut_bind, QueryTree.runOut_query, oracle1_apply]
      split_ifs with hd1 hd2
      · rw [QueryTree.runOut_ret, isEpsStationary_iff]; exact hd1
      · exact isEpsStationary_refineBracketLoop hr hβ hf hhold hε k (by linarith) hd2 hdb
      · exact isEpsStationary_refineBracketLoop hr hβ hf hhold hε k (by linarith) hda
          (eps_le_of_not_abs_lt_of_not_le_neg hd1 hd2)

/-- Correctness of `refineBracketTree`: on any bracket `a < b` with `deriv f a ≤ -ε` and
`ε ≤ deriv f b`, `refineBracketTree` outputs an `ε`-stationary point of `f`. -/
theorem isEpsStationary_refineBracketTree {r : ℕ} (hr : 1 ≤ r) {βr : ℝ}
    (hβ : 0 < βr ∧ βr ≤ 1) {f : ℝ → ℝ} (hf : ContDiff ℝ r f)
    (hhold : ∀ u v : ℝ, |iteratedDeriv r f u - iteratedDeriv r f v| ≤ |u - v| ^ βr)
    {a b ε : ℝ} (hab : a < b) (hε : 0 < ε) (hda : deriv f a ≤ -ε) (hdb : ε ≤ deriv f b) :
    IsEpsStationary ε f ((refineBracketTree r βr a b ε).runOut (oracle1 f)) := by
  rw [refineBracketTree_def]
  exact isEpsStationary_refineBracketLoop hr hβ hf hhold hε (refineFuel r βr ε) hab hda hdb

/-- Combined query-cost and correctness specification for `refineBracketTree`. -/
theorem refineBracketTree_spec {r : ℕ} (hr : 1 ≤ r) {βr : ℝ} (hβ : 0 < βr ∧ βr ≤ 1)
    {a b ε : ℝ} (hab : a < b) (hlen : b - a ≤ 2 / ε) (hε : 0 < ε ∧ ε ≤ 1) :
    (∀ o : ℝ → ℝ,
      ((refineBracketTree r βr a b ε).runCost o : ℝ) ≤
          refineCostConst r βr * (1 + Real.log (1 / ε)) ∧
        ((refineBracketTree r βr a b ε).runCost o : ℝ) ≤ refineCostConst r βr * ε⁻¹) ∧
    (∀ f : ℝ → ℝ, ContDiff ℝ r f →
      (∀ u v : ℝ, |iteratedDeriv r f u - iteratedDeriv r f v| ≤ |u - v| ^ βr) →
      deriv f a ≤ -ε → ε ≤ deriv f b →
      IsEpsStationary ε f ((refineBracketTree r βr a b ε).runOut (oracle1 f))) :=
  ⟨fun o ↦ ⟨runCost_refineBracketTree_le_log hr hβ hab.le hlen hε o,
      runCost_refineBracketTree_le_inv hr hβ hab.le hlen hε o⟩,
    fun _ hf hhold hda hdb ↦ isEpsStationary_refineBracketTree hr hβ hf hhold hab hε.1 hda hdb⟩

end BracketRefinement

/-! ### 2. Deterministic Derivative Search -/

section DeterministicSearch

/-- Core deterministic derivative search on `[0, 2 / ε]` assuming `deriv f 0 ≤ -ε`: constructs an
`(ε / 8)`-accurate piecewise-polynomial approximation `P` and returns the first crossing of
`-(3 * ε / 4)`. -/
noncomputable def detDerivCoreTree (r : ℕ) (βr ε : ℝ) : QueryTree ℝ ℝ :=
  let T := 2 / ε
  (approxDerivativeTree r βr 0 T (ε / 8)).map fun P ↦ sInf {z ∈ Icc 0 T | -(3 * ε / 4) ≤ P.eval z}

/-- Definitional unfolding of `detDerivCoreTree`. -/
theorem detDerivCoreTree_def (r : ℕ) (βr ε : ℝ) :
    detDerivCoreTree r βr ε =
      let T := 2 / ε
      (approxDerivativeTree r βr 0 T (ε / 8)).map fun P ↦
        sInf {z ∈ Icc 0 T | -(3 * ε / 4) ≤ P.eval z} := by rfl

/-- Normalized deterministic derivative search: checks the origin and reduces the positive-slope
case `ε ≤ deriv f 0` to `detDerivCoreTree` via domain and derivative reflection. -/
noncomputable def detDerivNormTree (r : ℕ) (βr ε : ℝ) : QueryTree ℝ ℝ :=
  (QueryTree.query 0).bind fun d0 ↦
    if |d0| < ε then .ret 0
    else if d0 ≤ -ε then detDerivCoreTree r βr ε
    else ((detDerivCoreTree r βr ε).mapQueryResp Neg.neg Neg.neg).map Neg.neg

/-- Definitional unfolding of `detDerivNormTree`. -/
theorem detDerivNormTree_def (r : ℕ) (βr ε : ℝ) :
    detDerivNormTree r βr ε =
      (QueryTree.query 0).bind fun d0 ↦
        if |d0| < ε then .ret 0
        else if d0 ≤ -ε then detDerivCoreTree r βr ε
        else ((detDerivCoreTree r βr ε).mapQueryResp Neg.neg Neg.neg).map Neg.neg := by rfl

/-- Explicit constant depending only on `r` and `βr` bounding the query count of
`detDerivNormTree`. -/
noncomputable def detDerivConst (r : ℕ) (βr : ℝ) : ℝ :=
  1 + derivInterpConst r βr * (1 + 2 * (8 : ℝ) ^ (1 / ((r : ℝ) + βr - 1)))

/-- Definitional unfolding of `detDerivConst`. -/
theorem detDerivConst_def (r : ℕ) (βr : ℝ) :
    detDerivConst r βr =
      1 + derivInterpConst r βr * (1 + 2 * (8 : ℝ) ^ (1 / ((r : ℝ) + βr - 1))) := by rfl

/-- `detDerivConst r βr` is at least `1`. -/
theorem one_le_detDerivConst (r : ℕ) (βr : ℝ) : 1 ≤ detDerivConst r βr := by
  rw [detDerivConst_def]
  have hC : 0 ≤ derivInterpConst r βr := (derivInterpConst_pos r βr).le
  have h8 : 0 ≤ (8 : ℝ) ^ (1 / ((r : ℝ) + βr - 1)) := Real.rpow_nonneg (by norm_num) _
  nlinarith

/-- `detDerivConst r βr` is strictly positive. -/
theorem detDerivConst_pos (r : ℕ) (βr : ℝ) : 0 < detDerivConst r βr :=
  lt_of_lt_of_le zero_lt_one (one_le_detDerivConst r βr)

private lemma runCost_detDerivCoreTree_le {r : ℕ} (hr : 1 ≤ r) {βr : ℝ}
    (hβ : 0 < βr ∧ βr ≤ 1) {ε : ℝ} (hε : 0 < ε ∧ ε ≤ 1) (o : ℝ → ℝ) :
    ((detDerivCoreTree r βr ε).runCost o : ℝ) ≤
      derivInterpConst r βr * (1 + 2 * (8 : ℝ) ^ (1 / ((r : ℝ) + βr - 1))) *
        ε ^ (-(((r : ℝ) + βr) / ((r : ℝ) + βr - 1))) := by
  have hε0 : 0 < ε := hε.1
  set α : ℝ := (r : ℝ) + βr - 1
  have hα_pos : 0 < α := by
    have hr' : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith [hβ.1]
  have hT_pos : 0 < 2 / ε := div_pos zero_lt_two hε0
  have hspec := (approxDerivativeTree_spec hr hβ hT_pos.le (by positivity : 0 < ε / 8)).1 o
  rw [detDerivCoreTree_def, QueryTree.runCost_map]
  set E : ℝ := ε ^ (-(((r : ℝ) + βr) / α))
  have hexp_pos : 0 < ((r : ℝ) + βr) / α := div_pos (by linarith) hα_pos
  have hE_ge_one : 1 ≤ E := by
    dsimp only [E]; rw [Real.rpow_neg hε0.le]
    exact (one_le_inv₀ (Real.rpow_pos_of_pos hε0 _)).mpr
      (Real.rpow_le_one hε0.le hε.2 hexp_pos.le)
  have hterm_eq : (2 / ε - 0) * (ε / 8) ^ (-(1 / α)) = 2 * (8 : ℝ) ^ (1 / α) * E := by
    have hpow8 : (ε / 8) ^ (-(1 / α)) = (8 : ℝ) ^ (1 / α) * ε ^ (-(1 / α)) := by
      rw [Real.rpow_neg (by positivity), Real.div_rpow hε0.le (by norm_num), inv_div,
        div_eq_mul_inv, ← Real.rpow_neg hε0.le]
    have heps_mul : ε⁻¹ * ε ^ (-(1 / α)) = E := by
      dsimp only [E]; rw [← Real.rpow_neg_one ε, ← Real.rpow_add hε0]
      congr 1
      rw [show (r : ℝ) + βr = α + 1 by dsimp [α]; ring]
      field_simp [hα_pos.ne']; ring
    rw [sub_zero, hpow8, div_eq_mul_inv]
    calc
      2 * ε⁻¹ * ((8 : ℝ) ^ (1 / α) * ε ^ (-(1 / α))) =
          2 * (8 : ℝ) ^ (1 / α) * (ε⁻¹ * ε ^ (-(1 / α))) := by ring
      _ = 2 * (8 : ℝ) ^ (1 / α) * E := by rw [heps_mul]
  have hC : 0 ≤ derivInterpConst r βr := (derivInterpConst_pos r βr).le
  have h8 : 0 ≤ (8 : ℝ) ^ (1 / α) := Real.rpow_nonneg (by norm_num) _
  exact hspec.1.trans (by rw [hterm_eq]; nlinarith)

/-- Worst-case query-cost upper bound for `detDerivNormTree` against any oracle `o : ℝ → ℝ`. -/
theorem runCost_detDerivNormTree_le {r : ℕ} (hr : 1 ≤ r) {βr : ℝ}
    (hβ : 0 < βr ∧ βr ≤ 1) {ε : ℝ} (hε : 0 < ε ∧ ε ≤ 1) (o : ℝ → ℝ) :
    ((detDerivNormTree r βr ε).runCost o : ℝ) ≤
      detDerivConst r βr * ε ^ (-(((r : ℝ) + βr) / ((r : ℝ) + βr - 1))) := by
  set α : ℝ := (r : ℝ) + βr - 1
  have hα_pos : 0 < α := by
    have hr' : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith [hβ.1]
  set E : ℝ := ε ^ (-(((r : ℝ) + βr) / α))
  have hexp_pos : 0 < ((r : ℝ) + βr) / α := div_pos (by linarith) hα_pos
  have hE_ge_one : 1 ≤ E := by
    dsimp only [E]; rw [Real.rpow_neg hε.1.le]
    exact (one_le_inv₀ (Real.rpow_pos_of_pos hε.1 _)).mpr
      (Real.rpow_le_one hε.1.le hε.2 hexp_pos.le)
  rw [detDerivNormTree_def, detDerivConst_def, QueryTree.runCost_bind, QueryTree.runCost_query,
    QueryTree.runOut_query, Nat.cast_add, Nat.cast_one]
  have hC : 0 ≤ derivInterpConst r βr * (1 + 2 * (8 : ℝ) ^ (1 / α)) :=
    mul_nonneg (derivInterpConst_pos r βr).le (by positivity)
  split_ifs with hd1 hd2
  · rw [QueryTree.runCost_ret, Nat.cast_zero, add_zero]; nlinarith
  · linarith [runCost_detDerivCoreTree_le hr hβ hε o]
  · rw [runCost_reflect]; linarith [runCost_detDerivCoreTree_le hr hβ hε (fun q ↦ -(o (-q)))]

private lemma isEpsStationary_detDerivCoreTree {r : ℕ} (hr : 1 ≤ r) {β : ℕ → ℝ}
    (hβ : 0 < β r ∧ β r ≤ 1) {f : ℝ → ℝ}
    (hf : MemHolderSmoothClass r {r} β (fun _ ↦ 1) 1 f) {ε : ℝ} (hε : 0 < ε)
    (hd0 : deriv f 0 ≤ -ε) :
    IsEpsStationary ε f ((detDerivCoreTree r (β r) ε).runOut (oracle1 f)) := by
  set T : ℝ := 2 / ε
  have hT_pos : 0 < T := div_pos zero_lt_two hε
  rw [detDerivCoreTree_def, QueryTree.runOut_map]
  set P := (approxDerivativeTree r (β r) 0 T (ε / 8)).runOut (oracle1 f)
  have hspec := approxDerivativeTree_spec hr hβ hT_pos.le (by positivity : 0 < ε / 8)
  obtain ⟨_, hcont, hP0, _⟩ := hspec.1 (oracle1 f)
  rw [oracle1_apply] at hP0
  have hhold : ∀ u v : ℝ, |iteratedDeriv r f u - iteratedDeriv r f v| ≤ |u - v| ^ β r :=
    fun u v ↦ by simpa [one_mul] using hf.holder_bound (Finset.mem_singleton_self r) u v
  have hex : ∃ x₁ ∈ Icc 0 T, -(3 * ε / 4) ≤ P.eval x₁ := by
    by_contra hno
    push Not at hno
    obtain ⟨_, hcont_d⟩ := differentiable_and_continuous_deriv_of_contDiff hr hf.contDiff
    have hint_le := intervalIntegral.integral_mono_on (μ := volume) hT_pos.le
      (hcont_d.intervalIntegrable 0 T) (intervalIntegrable_const (c := -(5 * ε / 8))) fun x hx ↦ by
        have herr := (abs_sub_le_iff.mp (hspec.2 f hf.contDiff hhold x hx)).1
        linarith [hno x hx]
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hint_le
    have hval : T * -(5 * ε / 8) = -5 / 4 := by dsimp [T]; field_simp [hε.ne']; ring
    linarith [neg_one_le_integral_deriv hr hf T]
  have hcross := csInf_crossing_mem_and_eq (c := -(3 * ε / 4)) hcont (by linarith) hex
  have herr := hspec.2 f hf.contDiff hhold _ hcross.1
  rw [hcross.2] at herr
  rw [isEpsStationary_iff]
  have habs := abs_sub_le_iff.mp herr
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Correctness of `detDerivNormTree`: for every normalized `f` in
`MemHolderSmoothClass r {r} β (fun _ ↦ 1) 1`, `detDerivNormTree` outputs an `ε`-stationary
point of `f`. -/
theorem isEpsStationary_detDerivNormTree {r : ℕ} (hr : 1 ≤ r) {β : ℕ → ℝ}
    (hβ : 0 < β r ∧ β r ≤ 1) {f : ℝ → ℝ}
    (hf : MemHolderSmoothClass r {r} β (fun _ ↦ 1) 1 f) {ε : ℝ} (hε : 0 < ε) :
    IsEpsStationary ε f ((detDerivNormTree r (β r) ε).runOut (oracle1 f)) := by
  rw [detDerivNormTree_def, QueryTree.runOut_bind, QueryTree.runOut_query, oracle1_apply]
  split_ifs with hd1 hd2
  · rw [QueryTree.runOut_ret, isEpsStationary_iff]; exact hd1
  · exact isEpsStationary_detDerivCoreTree hr hβ hf hε hd2
  · rw [runOut_reflect_oracle1]
    have hd_ge : ε ≤ deriv f 0 := eps_le_of_not_abs_lt_of_not_le_neg hd1 hd2
    set g : ℝ → ℝ := fun x ↦ f (-x)
    have hdg0 : deriv g 0 ≤ -ε := by
      have hd_eq : deriv g 0 = -deriv f 0 := by simpa [g] using oracle1_neg f 0
      linarith
    exact isEpsStationary_neg_iff.mp (isEpsStationary_detDerivCoreTree hr hβ hf.reflection hε hdg0)

/-- Normalized deterministic derivative-only complexity bound at a single smoothness order `r`. -/
theorem detQueryComplexity_norm_le {r : ℕ} (hr : 1 ≤ r) {β : ℕ → ℝ}
    (hβ : 0 < β r ∧ β r ≤ 1) {ε : ℝ} (hε : 0 < ε ∧ ε ≤ 1) :
    (detQueryComplexity r {r} β (fun _ ↦ 1) 1 ε oracle1 : ENNReal) ≤
      ENNReal.ofReal (detDerivConst r (β r) * ε ^ (-(nu β r / (nu β r - 1)))) := by
  set b : ℝ := detDerivConst r (β r) * ε ^ (-(nu β r / (nu β r - 1)))
  have hb_nn : 0 ≤ b := mul_nonneg (detDerivConst_pos r (β r)).le (Real.rpow_nonneg hε.1.le _)
  refine detQueryComplexity_le_ofReal_of_exists ⟨⌊b⌋₊, (detDerivNormTree r (β r) ε).toAlg,
    Nat.floor_le hb_nn, fun f hf ↦ ?_⟩
  have hcost : (detDerivNormTree r (β r) ε).runCost (oracle1 f) ≤ ⌊b⌋₊ :=
    Nat.le_floor (by simpa only [nu_def, b] using runCost_detDerivNormTree_le hr hβ hε (oracle1 f))
  exact ⟨(detDerivNormTree r (β r) ε).runOut (oracle1 f),
    QueryTree.execAux_toAlg_of_runCost_le _ _ hcost,
    isEpsStationary_detDerivNormTree hr hβ hf hε.1⟩

end DeterministicSearch

/-! ### 3. Randomized Derivative Search -/

section RandomizedSearch

/-- Sample count `⌈(1 + 4 / ε) * log 2⌉₊` for importance-sampled derivative search. -/
noncomputable def randSampleCount (ε : ℝ) : ℕ :=
  Nat.ceil ((1 + 4 / ε) * Real.log 2)

/-- Definitional unfolding of `randSampleCount`. -/
theorem randSampleCount_def (ε : ℝ) :
    randSampleCount ε = Nat.ceil ((1 + 4 / ε) * Real.log 2) := by rfl

/-- Sequential `k`-sample loop drawing `X = quantileSample w T (us 0)`, returning `X` if
`|f'(X)| < ε`, invoking `refineBracketTree` on `[0, X]` if `f'(X) ≥ ε`, and continuing
otherwise. -/
noncomputable def randSampleLoop (r : ℕ) (βr ε T : ℝ) (w : ℝ → ℝ) :
    ∀ (k : ℕ), (Fin k → ℝ) → QueryTree ℝ ℝ
  | 0, _ => .ret 0
  | m + 1, us =>
    let X := quantileSample w T (us 0)
    (QueryTree.query X).bind fun d ↦
      if |d| < ε then .ret X
      else if ε ≤ d then refineBracketTree r βr 0 X ε
      else randSampleLoop r βr ε T w m (fun j ↦ us j.succ)

/-- Definitional unfolding of `randSampleLoop`. -/
theorem randSampleLoop_def (r : ℕ) (βr ε T : ℝ) (w : ℝ → ℝ) (k : ℕ) (us : Fin k → ℝ) :
    randSampleLoop r βr ε T w k us =
      match k, us with
      | 0, _ => .ret 0
      | m + 1, us =>
        let X := quantileSample w T (us 0)
        (QueryTree.query X).bind fun d ↦
          if |d| < ε then .ret X
          else if ε ≤ d then refineBracketTree r βr 0 X ε
          else randSampleLoop r βr ε T w m (fun j ↦ us j.succ) := by
  cases k <;> rfl

/-- Zero-sample base case of `randSampleLoop`. -/
@[simp, grind =]
theorem randSampleLoop_zero (r : ℕ) (βr ε T : ℝ) (w : ℝ → ℝ) (us : Fin 0 → ℝ) :
    randSampleLoop r βr ε T w 0 us = .ret 0 := by rfl

/-- Step equation of `randSampleLoop` at `m + 1` remaining draws. -/
@[simp, grind =]
theorem randSampleLoop_succ (r : ℕ) (βr ε T : ℝ) (w : ℝ → ℝ) (m : ℕ) (us : Fin (m + 1) → ℝ) :
    randSampleLoop r βr ε T w (m + 1) us =
      let X := quantileSample w T (us 0)
      (QueryTree.query X).bind fun d ↦
        if |d| < ε then .ret X
        else if ε ≤ d then refineBracketTree r βr 0 X ε
        else randSampleLoop r βr ε T w m (fun j ↦ us j.succ) := by rfl

/-- Core randomized derivative search on `[0, 2 / ε]` for seed `ω : Fin N → ℝ`: builds a unit-error
piecewise-polynomial approximation `P`, forms importance weight `w(x) = max (P(x) + 1 + ε) 0`,
and runs `randSampleLoop`. -/
noncomputable def randDerivCoreTree (r : ℕ) (βr ε : ℝ) {N : ℕ} (ω : Fin N → ℝ) :
    QueryTree ℝ ℝ :=
  let T := 2 / ε
  (approxDerivativeTree r βr 0 T 1).bind fun P ↦
    randSampleLoop r βr ε T (fun x ↦ max (P.eval x + 1 + ε) 0) N ω

/-- Definitional unfolding of `randDerivCoreTree`. -/
theorem randDerivCoreTree_def (r : ℕ) (βr ε : ℝ) {N : ℕ} (ω : Fin N → ℝ) :
    randDerivCoreTree r βr ε ω =
      let T := 2 / ε
      (approxDerivativeTree r βr 0 T 1).bind fun P ↦
        randSampleLoop r βr ε T (fun x ↦ max (P.eval x + 1 + ε) 0) N ω := by rfl

/-- Normalized randomized derivative search query tree for seed `ω`, including origin check and
reflection reduction. -/
noncomputable def randDerivNormTree (r : ℕ) (βr ε : ℝ) {N : ℕ} (ω : Fin N → ℝ) :
    QueryTree ℝ ℝ :=
  (QueryTree.query 0).bind fun d0 ↦
    if |d0| < ε then .ret 0
    else if d0 ≤ -ε then randDerivCoreTree r βr ε ω
    else ((randDerivCoreTree r βr ε ω).mapQueryResp Neg.neg Neg.neg).map Neg.neg

/-- Definitional unfolding of `randDerivNormTree`. -/
theorem randDerivNormTree_def (r : ℕ) (βr ε : ℝ) {N : ℕ} (ω : Fin N → ℝ) :
    randDerivNormTree r βr ε ω =
      (QueryTree.query 0).bind fun d0 ↦
        if |d0| < ε then .ret 0
        else if d0 ≤ -ε then randDerivCoreTree r βr ε ω
        else ((randDerivCoreTree r βr ε ω).mapQueryResp Neg.neg Neg.neg).map Neg.neg := by rfl

/-- Packaged `RandQueryAlgorithm ℝ` driven by `randSampleCount ε` independent uniform `[0, 1]`
draws. -/
@[expose] noncomputable def randDerivNormAlg (r : ℕ) (βr ε : ℝ) : RandQueryAlgorithm ℝ :=
  RandQueryAlgorithm.ofUniformCube (randSampleCount ε)
    (fun ω ↦ (randDerivNormTree r βr ε ω).toAlg)

/-- Definitional unfolding of `randDerivNormAlg`. -/
theorem randDerivNormAlg_def (r : ℕ) (βr ε : ℝ) :
    randDerivNormAlg r βr ε =
      RandQueryAlgorithm.ofUniformCube (randSampleCount ε)
        (fun ω ↦ (randDerivNormTree r βr ε ω).toAlg) := by rfl

/-- Seed probability distribution of `randDerivNormAlg`. -/
@[simp, grind =]
theorem randDerivNormAlg_prob (r : ℕ) (βr ε : ℝ) :
    (randDerivNormAlg r βr ε).prob = uniformCubeMeasure (randSampleCount ε) := by rfl

/-- Seed-indexed deterministic execution of `randDerivNormAlg`. -/
@[simp, grind =]
theorem randDerivNormAlg_run (r : ℕ) (βr ε : ℝ) (ω : Fin (randSampleCount ε) → ℝ) :
    (randDerivNormAlg r βr ε).run ω = (randDerivNormTree r βr ε ω).toAlg := by rfl

/-- Explicit constant depending only on `r` and `βr` bounding the query count of
`randDerivNormTree` across all seeds and oracles. -/
noncomputable def randDerivConst (r : ℕ) (βr : ℝ) : ℝ :=
  2 + 3 * derivInterpConst r βr + 5 * Real.log 2 + refineCostConst r βr

/-- Definitional unfolding of `randDerivConst`. -/
theorem randDerivConst_def (r : ℕ) (βr : ℝ) :
    randDerivConst r βr =
      2 + 3 * derivInterpConst r βr + 5 * Real.log 2 + refineCostConst r βr := by rfl

/-- `randDerivConst r βr` is at least `1` for `1 ≤ r` and `0 < βr`. -/
theorem one_le_randDerivConst {r : ℕ} (hr : 1 ≤ r) {βr : ℝ} (hβ : 0 < βr) :
    1 ≤ randDerivConst r βr := by
  rw [randDerivConst_def]
  linarith [derivInterpConst_pos r βr, Real.log_pos one_lt_two, refineCostConst_pos hr hβ]

/-- `randDerivConst r βr` is strictly positive for `1 ≤ r` and `0 < βr`. -/
theorem randDerivConst_pos {r : ℕ} (hr : 1 ≤ r) {βr : ℝ} (hβ : 0 < βr) :
    0 < randDerivConst r βr :=
  lt_of_lt_of_le zero_lt_one (one_le_randDerivConst hr hβ)

private lemma runCost_randSampleLoop_le {r : ℕ} (hr : 1 ≤ r) {βr : ℝ}
    (hβ : 0 < βr ∧ βr ≤ 1) {ε : ℝ} (hε : 0 < ε ∧ ε ≤ 1) (w o : ℝ → ℝ) :
    ∀ (k : ℕ) (us : Fin k → ℝ),
      ((randSampleLoop r βr ε (2 / ε) w k us).runCost o : ℝ) ≤
        (k : ℝ) + refineCostConst r βr * ε⁻¹
  | 0, _ => by
    rw [randSampleLoop_zero, QueryTree.runCost_ret, Nat.cast_zero, zero_add]
    exact mul_nonneg (refineCostConst_pos hr hβ.1).le (inv_nonneg.mpr hε.1.le)
  | m + 1, us => by
    rw [randSampleLoop_succ, QueryTree.runCost_bind, QueryTree.runCost_query,
      QueryTree.runOut_query, Nat.cast_add, Nat.cast_one]
    have hX := quantileSample_mem_Icc w (div_nonneg zero_le_two hε.1.le) (us 0)
    have href_nn : 0 ≤ refineCostConst r βr * ε⁻¹ :=
      mul_nonneg (refineCostConst_pos hr hβ.1).le (inv_nonneg.mpr hε.1.le)
    split_ifs with hd1 hd2
    · rw [QueryTree.runCost_ret, Nat.cast_zero]; push_cast; linarith
    · have href := runCost_refineBracketTree_le_inv hr hβ hX.1 (by linarith [hX.2]) hε o
      push_cast; linarith
    · have ih := runCost_randSampleLoop_le hr hβ hε w o m (fun j ↦ us j.succ)
      push_cast; linarith

private lemma randSampleCount_le {ε : ℝ} (hε : 0 < ε ∧ ε ≤ 1) :
    (randSampleCount ε : ℝ) ≤ (5 * Real.log 2 + 1) * ε⁻¹ := by
  have hε0 : 0 < ε := hε.1
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1_inv : 1 ≤ ε⁻¹ := (one_le_inv₀ hε0).mpr hε.2
  have hceil := Nat.ceil_lt_add_one (by positivity : 0 ≤ (1 + 4 / ε) * Real.log 2)
  rw [randSampleCount_def]
  have h4 : 4 / ε = 4 * ε⁻¹ := div_eq_mul_inv 4 ε
  nlinarith

private lemma runCost_randDerivCoreTree_le {r : ℕ} (hr : 1 ≤ r) {βr : ℝ}
    (hβ : 0 < βr ∧ βr ≤ 1) {ε : ℝ} (hε : 0 < ε ∧ ε ≤ 1)
    (ω : Fin (randSampleCount ε) → ℝ) (o : ℝ → ℝ) :
    ((randDerivCoreTree r βr ε ω).runCost o : ℝ) ≤
      (1 + 3 * derivInterpConst r βr + 5 * Real.log 2 + refineCostConst r βr) * ε⁻¹ := by
  have hT_pos : 0 < 2 / ε := div_pos zero_lt_two hε.1
  have h1_inv : 1 ≤ ε⁻¹ := (one_le_inv₀ hε.1).mpr hε.2
  have hspec := ((approxDerivativeTree_spec hr hβ hT_pos.le zero_lt_one).1 o).1
  rw [sub_zero, Real.one_rpow, mul_one] at hspec
  have happr : ((approxDerivativeTree r βr 0 (2 / ε) 1).runCost o : ℝ) ≤
      3 * derivInterpConst r βr * ε⁻¹ := by
    nlinarith [(derivInterpConst_pos r βr).le, div_eq_mul_inv 2 ε]
  rw [randDerivCoreTree_def, QueryTree.runCost_bind, Nat.cast_add]
  have hloop := runCost_randSampleLoop_le hr hβ hε
    (fun x ↦ max (((approxDerivativeTree r βr 0 (2 / ε) 1).runOut o).eval x + 1 + ε) 0)
    o (randSampleCount ε) ω
  nlinarith [randSampleCount_le hε]

/-- Uniform worst-case query budget for `randDerivNormTree` across all seeds `ω` and all
oracles `o : ℝ → ℝ`. -/
theorem runCost_randDerivNormTree_le {r : ℕ} (hr : 1 ≤ r) {βr : ℝ}
    (hβ : 0 < βr ∧ βr ≤ 1) {ε : ℝ} (hε : 0 < ε ∧ ε ≤ 1)
    (ω : Fin (randSampleCount ε) → ℝ) (o : ℝ → ℝ) :
    ((randDerivNormTree r βr ε ω).runCost o : ℝ) ≤ randDerivConst r βr * ε⁻¹ := by
  have h1_inv : 1 ≤ ε⁻¹ := (one_le_inv₀ hε.1).mpr hε.2
  have hC1 : 0 < derivInterpConst r βr := derivInterpConst_pos r βr
  have hC2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hC3 : 0 < refineCostConst r βr := refineCostConst_pos hr hβ.1
  rw [randDerivNormTree_def, randDerivConst_def, QueryTree.runCost_bind, QueryTree.runCost_query,
    QueryTree.runOut_query, Nat.cast_add, Nat.cast_one]
  split_ifs with hd1 hd2
  · rw [QueryTree.runCost_ret, Nat.cast_zero, add_zero]; nlinarith
  · linarith [runCost_randDerivCoreTree_le hr hβ hε ω o]
  · rw [runCost_reflect]; linarith [runCost_randDerivCoreTree_le hr hβ hε ω (fun q ↦ -(o (-q)))]

private lemma isEpsStationary_randSampleLoop_iff {r : ℕ} (hr : 1 ≤ r) {βr : ℝ}
    (hβ : 0 < βr ∧ βr ≤ 1) {f : ℝ → ℝ} (hf : ContDiff ℝ r f)
    (hhold : ∀ u v : ℝ, |iteratedDeriv r f u - iteratedDeriv r f v| ≤ |u - v| ^ βr)
    {ε : ℝ} (hε : 0 < ε) (hd0 : deriv f 0 ≤ -ε) (w : ℝ → ℝ) :
    ∀ (k : ℕ) (us : Fin k → ℝ),
      IsEpsStationary ε f ((randSampleLoop r βr ε (2 / ε) w k us).runOut (oracle1 f)) ↔
        ∃ i : Fin k, quantileSample w (2 / ε) (us i) ∈ {x ∈ Icc 0 (2 / ε) | -ε < deriv f x}
  | 0, _ => by
    rw [randSampleLoop_zero, QueryTree.runOut_ret, isEpsStationary_iff]
    exact ⟨fun hlt ↦ by linarith [(abs_lt.mp hlt).1], fun ⟨i, _⟩ ↦ i.elim0⟩
  | m + 1, us => by
    rw [randSampleLoop_succ, QueryTree.runOut_bind, QueryTree.runOut_query, oracle1_apply,
      Fin.exists_fin_succ]
    set X := quantileSample w (2 / ε) (us 0)
    have hX : X ∈ Icc 0 (2 / ε) := quantileSample_mem_Icc w (div_nonneg zero_le_two hε.le) (us 0)
    split_ifs with hd1 hd2
    · rw [QueryTree.runOut_ret, isEpsStationary_iff]
      exact ⟨fun _ ↦ Or.inl ⟨hX, (abs_lt.mp hd1).1⟩, fun _ ↦ hd1⟩
    · have hX_pos : 0 < X := lt_of_le_of_ne hX.1 (fun heq ↦ by linarith [heq ▸ hd0])
      have hst := isEpsStationary_refineBracketTree hr hβ hf hhold hX_pos hε hd0 hd2
      exact ⟨fun _ ↦ Or.inl ⟨hX, by linarith⟩, fun _ ↦ hst⟩
    · have hd_le : deriv f X ≤ -ε := le_neg_eps_of_not_abs_lt_of_not_eps_le hd1 hd2
      have hnot_mem : X ∉ {x ∈ Icc 0 (2 / ε) | -ε < deriv f x} := fun hmem ↦ by linarith [hmem.2]
      rw [isEpsStationary_randSampleLoop_iff hr hβ hf hhold hε hd0 w m (fun j ↦ us j.succ)]
      exact ⟨Or.inr, fun h ↦ h.elim (fun hx ↦ absurd hx hnot_mem) id⟩

private lemma randDerivCore_event_meas_and_prob {r : ℕ} (hr : 1 ≤ r) {β : ℕ → ℝ}
    (hβ : 0 < β r ∧ β r ≤ 1) {f : ℝ → ℝ}
    (hf : MemHolderSmoothClass r {r} β (fun _ ↦ 1) 1 f) {ε : ℝ} (hε : 0 < ε ∧ ε ≤ 1)
    (hd0 : deriv f 0 ≤ -ε) :
    MeasurableSet
        {ω : Fin (randSampleCount ε) → ℝ |
          IsEpsStationary ε f ((randDerivCoreTree r (β r) ε ω).runOut (oracle1 f))} ∧
      (1 / 2 : ℝ) ≤
        (uniformCubeMeasure (randSampleCount ε)).real
          {ω : Fin (randSampleCount ε) → ℝ |
            IsEpsStationary ε f ((randDerivCoreTree r (β r) ε ω).runOut (oracle1 f))} := by
  set T : ℝ := 2 / ε
  have hT_pos : 0 < T := div_pos zero_lt_two hε.1
  set P := (approxDerivativeTree r (β r) 0 T 1).runOut (oracle1 f)
  set w : ℝ → ℝ := fun x ↦ max (P.eval x + 1 + ε) 0
  set G : Set ℝ := {x ∈ Icc 0 T | -ε < deriv f x}
  have hhold : ∀ u v : ℝ, |iteratedDeriv r f u - iteratedDeriv r f v| ≤ |u - v| ^ β r :=
    fun u v ↦ by simpa [one_mul] using hf.holder_bound (Finset.mem_singleton_self r) u v
  have hspec := approxDerivativeTree_spec hr hβ hT_pos.le zero_lt_one
  obtain ⟨_, hcont_deriv⟩ := differentiable_and_continuous_deriv_of_contDiff hr hf.contDiff
  have hG_sub : G ⊆ Icc 0 T := fun _ hx ↦ hx.1
  have hG_meas : MeasurableSet G := by
    change MeasurableSet (Icc 0 T ∩ deriv f ⁻¹' Ioi (-ε))
    exact measurableSet_Icc.inter (measurableSet_Ioi.preimage hcont_deriv.measurable)
  have hevent_eq :
      {ω : Fin (randSampleCount ε) → ℝ |
        IsEpsStationary ε f ((randDerivCoreTree r (β r) ε ω).runOut (oracle1 f))} =
      {ω : Fin (randSampleCount ε) → ℝ |
        ∃ i : Fin (randSampleCount ε), quantileSample w T (ω i) ∈ G} := by
    ext ω
    simp only [mem_ofPred_eq, randDerivCoreTree_def, QueryTree.runOut_bind]
    exact isEpsStationary_randSampleLoop_iff hr hβ hf.contDiff hhold hε.1 hd0 w
      (randSampleCount ε) ω
  rw [hevent_eq]
  refine ⟨measurableSet_exists_quantileSample_mem w T (randSampleCount ε) hG_meas, ?_⟩
  have hw_cont : Continuous w :=
    ((P.continuous_eval.add continuous_const).add continuous_const).max continuous_const
  have hw_nonneg : ∀ x ∈ Icc 0 T, 0 ≤ w x := fun _ _ ↦ le_max_right _ 0
  have hG_lower : 1 ≤ ∫ x in G, w x := by
    set g : ℝ → ℝ := fun x ↦ deriv f x + ε
    have hg_int : IntegrableOn g (Icc 0 T) volume :=
      (hcont_deriv.add continuous_const).continuousOn.integrableOn_Icc
    have hw_int : IntegrableOn w (Icc 0 T) volume := hw_cont.continuousOn.integrableOn_Icc
    have hS_meas : MeasurableSet (Icc 0 T \ G) := measurableSet_Icc.diff hG_meas
    have hint_Icc : 1 ≤ ∫ x in Icc 0 T, g x := by
      have h1 := one_le_integral_deriv_add_eps hr hf hε.1
      rwa [intervalIntegral.integral_of_le hT_pos.le, ← integral_Icc_eq_integral_Ioc] at h1
    have hunion : G ∪ (Icc 0 T \ G) = Icc 0 T := union_sdiff_cancel hG_sub
    have hsplit : ∫ x in Icc 0 T, g x = (∫ x in G, g x) + ∫ x in Icc 0 T \ G, g x := by
      rw [← setIntegral_union disjoint_sdiff_self_right hS_meas
        (hg_int.mono_set hG_sub) (hg_int.mono_set sdiff_subset), hunion]
    have hcompl_le : ∫ x in Icc 0 T \ G, g x ≤ 0 := by
      have hneg_nn : 0 ≤ ∫ x in Icc 0 T \ G, -g x := setIntegral_nonneg hS_meas fun x hx ↦ by
        have hle : deriv f x ≤ -ε := not_lt.mp fun hgt ↦ hx.2 ⟨hx.1, hgt⟩
        dsimp [g]; linarith
      rw [integral_neg] at hneg_nn; linarith
    have hg_le_w : ∫ x in G, g x ≤ ∫ x in G, w x :=
      setIntegral_mono_on (hg_int.mono_set hG_sub) (hw_int.mono_set hG_sub) hG_meas fun x hx ↦ by
        have herr := (abs_sub_le_iff.mp (hspec.2 f hf.contDiff hhold x hx.1)).1
        exact (by dsimp [g]; linarith : g x ≤ P.eval x + 1 + ε).trans (le_max_left _ 0)
    linarith
  have hG_compl : ∫ x in Icc 0 T \ G, w x ≤ 4 / ε := by
    set S : Set ℝ := Icc 0 T \ G
    have hS_meas : MeasurableSet S := measurableSet_Icc.diff hG_meas
    have hw_int_S : IntegrableOn w S volume :=
      hw_cont.continuousOn.integrableOn_Icc.mono_set sdiff_subset
    have hvol_lt : volume (Icc 0 T) < ⊤ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
    have hconst_int_S : IntegrableOn (fun _ : ℝ ↦ (2 : ℝ)) S volume :=
      (integrableOn_const (hs := hvol_lt.ne)).mono_set sdiff_subset
    have hint_le : ∫ x in S, w x ≤ ∫ _x in S, (2 : ℝ) :=
      setIntegral_mono_on hw_int_S hconst_int_S hS_meas fun x hx ↦ by
        have hle : deriv f x ≤ -ε := not_lt.mp fun hgt ↦ hx.2 ⟨hx.1, hgt⟩
        have herr := (abs_sub_le_iff.mp (hspec.2 f hf.contDiff hhold x hx.1)).2
        exact max_le (by linarith) zero_le_two
    rw [setIntegral_const, smul_eq_mul] at hint_le
    have hmeas_le : volume.real S ≤ T :=
      (measureReal_mono sdiff_subset hvol_lt.ne).trans_eq
        (by rw [measureReal_def, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hT_pos.le])
    have h2T : T * 2 = 4 / ε := by dsimp [T]; ring
    nlinarith
  exact uniformCubeMeasure_exists_hit_ge_half_two_div hε.1 hw_cont.continuousOn hw_nonneg
    hG_sub hG_meas hG_lower hG_compl

/-- `randDerivNormAlg` succeeds within `⌊randDerivConst r (β r) * ε⁻¹⌋₊` queries with probability
at least `1 / 2` across `MemHolderSmoothClass r {r} β (fun _ ↦ 1) 1`. -/
theorem randSucceedsIn_randDerivNormAlg {r : ℕ} (hr : 1 ≤ r) {β : ℕ → ℝ}
    (hβ : 0 < β r ∧ β r ≤ 1) {ε : ℝ} (hε : 0 < ε ∧ ε ≤ 1) :
    RandSucceedsIn (randDerivNormAlg r (β r) ε) oracle1 r {r} β (fun _ ↦ 1) 1 ε
      ⌊randDerivConst r (β r) * ε⁻¹⌋₊ := by
  rw [randDerivNormAlg_def, RandQueryAlgorithm.ofUniformCube_def, randSucceedsIn_iff]
  dsimp only
  set B : ℕ := ⌊randDerivConst r (β r) * ε⁻¹⌋₊
  have hexec : ∀ (f : ℝ → ℝ) (ω : Fin (randSampleCount ε) → ℝ),
      execAux (randDerivNormTree r (β r) ε ω).toAlg (oracle1 f) B [] =
        some ((randDerivNormTree r (β r) ε ω).runOut (oracle1 f)) := fun f ω ↦
    QueryTree.execAux_toAlg_of_runCost_le _ _
      (Nat.le_floor (runCost_randDerivNormTree_le hr hβ hε ω (oracle1 f)))
  refine ⟨fun f _ ω ↦ by rw [hexec f ω]; rfl, fun f hf ↦ ?_⟩
  have hev_simp :
      {ω : Fin (randSampleCount ε) → ℝ |
        ∃ x, execAux (randDerivNormTree r (β r) ε ω).toAlg (oracle1 f) B [] = some x ∧
          IsEpsStationary ε f x} =
      {ω : Fin (randSampleCount ε) → ℝ |
        IsEpsStationary ε f ((randDerivNormTree r (β r) ε ω).runOut (oracle1 f))} := by
    ext ω; simp only [mem_ofPred_eq, hexec f ω, Option.some.injEq, exists_eq_left']
  rw [hev_simp]
  by_cases hd1 : |deriv f 0| < ε
  · have huniv :
        {ω : Fin (randSampleCount ε) → ℝ |
          IsEpsStationary ε f ((randDerivNormTree r (β r) ε ω).runOut (oracle1 f))} = univ := by
      ext ω; simp [randDerivNormTree_def, hd1]
    rw [huniv]; refine ⟨MeasurableSet.univ, ?_⟩
    rw [measureReal_def, measure_univ, ENNReal.toReal_one]; norm_num
  · by_cases hd2 : deriv f 0 ≤ -ε
    · have hcore_eq :
          {ω : Fin (randSampleCount ε) → ℝ |
            IsEpsStationary ε f ((randDerivNormTree r (β r) ε ω).runOut (oracle1 f))} =
          {ω : Fin (randSampleCount ε) → ℝ |
            IsEpsStationary ε f ((randDerivCoreTree r (β r) ε ω).runOut (oracle1 f))} := by
        ext ω; simp [randDerivNormTree_def, hd1, hd2]
      rw [hcore_eq]; exact randDerivCore_event_meas_and_prob hr hβ hf hε hd2
    · have hd_ge : ε ≤ deriv f 0 := eps_le_of_not_abs_lt_of_not_le_neg hd1 hd2
      set g : ℝ → ℝ := fun x ↦ f (-x)
      have hdg0 : deriv g 0 ≤ -ε := by
        have hd_eq : deriv g 0 = -deriv f 0 := by simpa [g] using oracle1_neg f 0
        linarith
      have hrefl_eq :
          {ω : Fin (randSampleCount ε) → ℝ |
            IsEpsStationary ε f ((randDerivNormTree r (β r) ε ω).runOut (oracle1 f))} =
          {ω : Fin (randSampleCount ε) → ℝ |
            IsEpsStationary ε g ((randDerivCoreTree r (β r) ε ω).runOut (oracle1 g))} := by
        ext ω
        simp only [mem_ofPred_eq, randDerivNormTree_def, QueryTree.runOut_bind,
          QueryTree.runOut_query, oracle1_apply, hd1, ↓reduceIte, hd2, runOut_reflect_oracle1]
        exact isEpsStationary_neg_iff.symm
      rw [hrefl_eq]; exact randDerivCore_event_meas_and_prob hr hβ hf.reflection hε hdg0

/-- Normalized randomized derivative-only complexity bound at a single smoothness order `r`. -/
theorem randQueryComplexity_norm_le {r : ℕ} (hr : 1 ≤ r) {β : ℕ → ℝ}
    (hβ : 0 < β r ∧ β r ≤ 1) {ε : ℝ} (hε : 0 < ε ∧ ε ≤ 1) :
    (randQueryComplexity r {r} β (fun _ ↦ 1) 1 ε oracle1 : ENNReal) ≤
      ENNReal.ofReal (randDerivConst r (β r) * ε⁻¹) := by
  have hb_nn : 0 ≤ randDerivConst r (β r) * ε⁻¹ :=
    mul_nonneg (randDerivConst_pos hr hβ.1).le (inv_nonneg.mpr hε.1.le)
  exact randQueryComplexity_le_ofReal_of_exists ⟨⌊randDerivConst r (β r) * ε⁻¹⌋₊,
    randDerivNormAlg r (β r) ε, Nat.floor_le hb_nn, randSucceedsIn_randDerivNormAlg hr hβ hε⟩

end RandomizedSearch

/-! ### 4. General Parameters and Main Derivative-Only Upper Bound Theorem -/

section GeneralUpperBounds

/-- Explicit constant depending only on `ℐ` and `β` governing both deterministic and randomized
derivative-only upper bounds across `r ∈ ℐ`. -/
noncomputable def derivUpperConst (ℐ : Finset ℕ) (β : ℕ → ℝ) : ℝ :=
  if h : ℐ.Nonempty then
    ℐ.sup' h (fun r ↦ max (detDerivConst r (β r)) (randDerivConst r (β r)))
  else 1

/-- Definitional unfolding of `derivUpperConst`. -/
theorem derivUpperConst_def (ℐ : Finset ℕ) (β : ℕ → ℝ) :
    derivUpperConst ℐ β =
      if h : ℐ.Nonempty then
        ℐ.sup' h (fun r ↦ max (detDerivConst r (β r)) (randDerivConst r (β r)))
      else 1 := by rfl

/-- `derivUpperConst ℐ β` is strictly positive for all `ℐ` and `β`. -/
theorem derivUpperConst_pos (ℐ : Finset ℕ) (β : ℕ → ℝ) : 0 < derivUpperConst ℐ β := by
  rw [derivUpperConst_def]; split_ifs with h
  · obtain ⟨r, hr⟩ := h
    exact lt_of_lt_of_le (detDerivConst_pos r (β r)) ((le_max_left _ _).trans
      (Finset.le_sup' (fun r ↦ max (detDerivConst r (β r)) (randDerivConst r (β r))) hr))
  · exact zero_lt_one

private lemma detQueryComplexity_mono_single {p r : ℕ} (hrp : r ≤ p) {ℐ : Finset ℕ}
    (hrℐ : r ∈ ℐ) {β L : ℕ → ℝ} (hL1 : L r ≤ 1) (ε : ℝ) :
    detQueryComplexity p ℐ β L 1 ε oracle1 ≤
      detQueryComplexity r {r} β (fun _ ↦ 1) 1 ε oracle1 := by
  rw [detQueryComplexity_def, detQueryComplexity_def]
  refine le_sInf fun k ⟨N, A, hk, hA⟩ ↦ hk ▸ sInf_le ⟨N, A, rfl, fun f hf ↦ hA f ?_⟩
  refine ((hf.mono_p hrp).mono_ℐ (Finset.singleton_subset_iff.mpr hrℐ)).mono_L fun r' hr' ↦ ?_
  rwa [Finset.mem_singleton.mp hr']

private lemma randQueryComplexity_mono_single {p r : ℕ} (hrp : r ≤ p) {ℐ : Finset ℕ}
    (hrℐ : r ∈ ℐ) {β L : ℕ → ℝ} (hL1 : L r ≤ 1) (ε : ℝ) :
    randQueryComplexity p ℐ β L 1 ε oracle1 ≤
      randQueryComplexity r {r} β (fun _ ↦ 1) 1 ε oracle1 := by
  rw [randQueryComplexity_def, randQueryComplexity_def]
  refine le_sInf fun k ⟨N, A, hk, hA⟩ ↦ hk ▸ sInf_le ⟨N, A, rfl, ?_⟩
  have hmem : ∀ f, MemHolderSmoothClass p ℐ β L 1 f →
      MemHolderSmoothClass r {r} β (fun _ ↦ 1) 1 f := fun f hf ↦
    ((hf.mono_p hrp).mono_ℐ (Finset.singleton_subset_iff.mpr hrℐ)).mono_L fun r' hr' ↦ by
      rwa [Finset.mem_singleton.mp hr']
  exact ⟨fun f hf ω ↦ hA.1 f (hmem f hf) ω, fun f hf ↦ hA.2 f (hmem f hf)⟩

private lemma det_single_order_upper {p r : ℕ} (hp : 1 ≤ p) {ℐ : Finset ℕ}
    (hℐ : ∀ r' ∈ ℐ, 1 ≤ r' ∧ r' ≤ p) (hr : r ∈ ℐ) {β L : ℕ → ℝ}
    (hβ : 0 < β r ∧ β r ≤ 1) (hLr : 0 < L r) {Δ ε : ℝ} (hΔ : 0 < Δ) (hε0 : 0 < ε)
    (hε_le : ε ≤ L r ^ (1 / nu β r) * Δ ^ ((nu β r - 1) / nu β r)) :
    (detQueryComplexity p ℐ β L Δ ε oracle1 : ENNReal) ≤
      ENNReal.ofReal (detDerivConst r (β r) *
        (L r ^ (1 / (nu β r - 1)) * Δ * ε ^ (-(nu β r / (nu β r - 1))))) := by
  set ν : ℝ := nu β r
  have hν_gt1 : 1 < ν := one_lt_nu (hℐ r hr).1 hβ.1
  have hν0 : 0 < ν := lt_trans zero_lt_one hν_gt1
  have hν1 : 0 < ν - 1 := sub_pos.mpr hν_gt1
  set S : ℝ := L r ^ (1 / ν) * Δ ^ ((ν - 1) / ν)
  have hS_pos : 0 < S := mul_pos (Real.rpow_pos_of_pos hLr _) (Real.rpow_pos_of_pos hΔ _)
  set εHat : ℝ := ε / S
  have hεHat : 0 < εHat ∧ εHat ≤ 1 := ⟨div_pos hε0 hS_pos, (div_le_one hS_pos).mpr hε_le⟩
  have hresc := detQueryComplexity_rescale_oracle1 (β := β) (L := L) (s := normScale β L Δ r)
    (ε := ε) hp (fun r' hr' ↦ (hℐ r' hr').2) (normScale_pos hΔ hLr) hΔ
  rw [normScale_mul_div_eq hΔ hLr hν0.ne'] at hresc
  have hL_self : rescaleLipschitz (normScale β L Δ r) Δ β L r = 1 :=
    rescaleLipschitz_normScale_self hΔ hLr hν0.ne'
  have hmono : detQueryComplexity p ℐ β L Δ ε oracle1 ≤
      detQueryComplexity r {r} β (fun _ ↦ 1) 1 εHat oracle1 := by
    rw [hresc]; exact detQueryComplexity_mono_single (hℐ r hr).2 hr hL_self.le εHat
  have hnorm := detQueryComplexity_norm_le (hℐ r hr).1 hβ hεHat
  have hpow_eq : εHat ^ (-(ν / (ν - 1))) =
      L r ^ (1 / (ν - 1)) * Δ * ε ^ (-(ν / (ν - 1))) := by
    dsimp only [εHat, S]
    rw [Real.div_rpow hε0.le hS_pos.le, div_eq_mul_inv, ← Real.rpow_neg hS_pos.le, neg_neg,
      Real.mul_rpow (Real.rpow_nonneg hLr.le _) (Real.rpow_nonneg hΔ.le _),
      ← Real.rpow_mul hLr.le, ← Real.rpow_mul hΔ.le,
      show 1 / ν * (ν / (ν - 1)) = 1 / (ν - 1) by field_simp [hν0.ne', hν1.ne'],
      show (ν - 1) / ν * (ν / (ν - 1)) = 1 by field_simp [hν0.ne', hν1.ne'],
      Real.rpow_one]
    ring
  have hmono' : (detQueryComplexity p ℐ β L Δ ε oracle1 : ENNReal) ≤
      (detQueryComplexity r {r} β (fun _ ↦ 1) 1 εHat oracle1 : ENNReal) := by
    exact_mod_cast hmono
  exact hmono'.trans (by simpa only [ν, hpow_eq] using hnorm)

private lemma rand_single_order_upper {p r : ℕ} (hp : 1 ≤ p) {ℐ : Finset ℕ}
    (hℐ : ∀ r' ∈ ℐ, 1 ≤ r' ∧ r' ≤ p) (hr : r ∈ ℐ) {β L : ℕ → ℝ}
    (hβ : 0 < β r ∧ β r ≤ 1) (hLr : 0 < L r) {Δ ε : ℝ} (hΔ : 0 < Δ) (hε0 : 0 < ε)
    (hε_le : ε ≤ L r ^ (1 / nu β r) * Δ ^ ((nu β r - 1) / nu β r)) :
    (randQueryComplexity p ℐ β L Δ ε oracle1 : ENNReal) ≤
      ENNReal.ofReal (randDerivConst r (β r) *
        (L r ^ (1 / nu β r) * Δ ^ ((nu β r - 1) / nu β r)) * ε⁻¹) := by
  set ν : ℝ := nu β r
  have hν_gt1 : 1 < ν := one_lt_nu (hℐ r hr).1 hβ.1
  have hν0 : 0 < ν := lt_trans zero_lt_one hν_gt1
  set S : ℝ := L r ^ (1 / ν) * Δ ^ ((ν - 1) / ν)
  have hS_pos : 0 < S := mul_pos (Real.rpow_pos_of_pos hLr _) (Real.rpow_pos_of_pos hΔ _)
  set εHat : ℝ := ε / S
  have hεHat : 0 < εHat ∧ εHat ≤ 1 := ⟨div_pos hε0 hS_pos, (div_le_one hS_pos).mpr hε_le⟩
  have hresc := randQueryComplexity_rescale_oracle1 (β := β) (L := L) (s := normScale β L Δ r)
    (ε := ε) hp (fun r' hr' ↦ (hℐ r' hr').2) (normScale_pos hΔ hLr) hΔ
  rw [normScale_mul_div_eq hΔ hLr hν0.ne'] at hresc
  have hL_self : rescaleLipschitz (normScale β L Δ r) Δ β L r = 1 :=
    rescaleLipschitz_normScale_self hΔ hLr hν0.ne'
  have hmono : randQueryComplexity p ℐ β L Δ ε oracle1 ≤
      randQueryComplexity r {r} β (fun _ ↦ 1) 1 εHat oracle1 := by
    rw [hresc]; exact randQueryComplexity_mono_single (hℐ r hr).2 hr hL_self.le εHat
  have hnorm := randQueryComplexity_norm_le (hℐ r hr).1 hβ hεHat
  have hinv_eq : randDerivConst r (β r) * εHat⁻¹ = randDerivConst r (β r) * S * ε⁻¹ := by
    dsimp only [εHat]; rw [inv_div]; ring
  have hmono' : (randQueryComplexity p ℐ β L Δ ε oracle1 : ENNReal) ≤
      (randQueryComplexity r {r} β (fun _ ↦ 1) 1 εHat oracle1 : ENNReal) := by
    exact_mod_cast hmono
  exact hmono'.trans (by simpa only [S, ν, hinv_eq] using hnorm)

/-- Deterministic and randomized derivative-only query complexity upper bounds with constant
depending syntactically only on `ℐ` and `β` (uniformly across every ambient smoothness order `p`
containing `ℐ`). -/
theorem derivative_only_upper_bounds_uniform {ℐ : Finset ℕ} (hℐne : ℐ.Nonempty)
    (hℐ1 : ∀ r ∈ ℐ, 1 ≤ r) {β : ℕ → ℝ} (hβ : ∀ r ∈ ℐ, 0 < β r ∧ β r ≤ 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {p : ℕ}, (∀ r ∈ ℐ, r ≤ p) →
      ∀ {L : ℕ → ℝ}, (∀ r ∈ ℐ, 0 < L r) →
      ∀ {Δ ε : ℝ}, 0 < Δ → 0 < ε →
      ε ≤ ℐ.inf' hℐne (fun r ↦ L r ^ (1 / nu β r) * Δ ^ ((nu β r - 1) / nu β r)) →
      (detQueryComplexity p ℐ β L Δ ε oracle1 : ENNReal) ≤
        ENNReal.ofReal (C * ℐ.inf' hℐne
          (fun r ↦ L r ^ (1 / (nu β r - 1)) * Δ * ε ^ (-(nu β r / (nu β r - 1))))) ∧
      (randQueryComplexity p ℐ β L Δ ε oracle1 : ENNReal) ≤
        ENNReal.ofReal (C * ℐ.inf' hℐne
          (fun r ↦ L r ^ (1 / nu β r) * Δ ^ ((nu β r - 1) / nu β r)) * ε⁻¹) := by
  refine ⟨derivUpperConst ℐ β, derivUpperConst_pos ℐ β,
    fun {p} hℐp {L} hL {Δ ε} hΔ hε0 hε_ub ↦ ?_⟩
  have ⟨r₁, hr₁⟩ := hℐne
  have hp : 1 ≤ p := (hℐ1 r₁ hr₁).trans (hℐp r₁ hr₁)
  have hℐ : ∀ r ∈ ℐ, 1 ≤ r ∧ r ≤ p := fun r hr ↦ ⟨hℐ1 r hr, hℐp r hr⟩
  have hC_det : ∀ r ∈ ℐ, detDerivConst r (β r) ≤ derivUpperConst ℐ β := fun r hr ↦ by
    rw [derivUpperConst_def]; split_ifs
    exact (le_max_left _ _).trans
      (Finset.le_sup' (fun r ↦ max (detDerivConst r (β r)) (randDerivConst r (β r))) hr)
  have hC_rand : ∀ r ∈ ℐ, randDerivConst r (β r) ≤ derivUpperConst ℐ β := fun r hr ↦ by
    rw [derivUpperConst_def]; split_ifs
    exact (le_max_right _ _).trans
      (Finset.le_sup' (fun r ↦ max (detDerivConst r (β r)) (randDerivConst r (β r))) hr)
  constructor
  · obtain ⟨r₀, hr₀, hinf_eq⟩ := Finset.exists_mem_eq_inf' hℐne
      (fun r ↦ L r ^ (1 / (nu β r - 1)) * Δ * ε ^ (-(nu β r / (nu β r - 1))))
    have hsingle := det_single_order_upper hp hℐ hr₀ (hβ r₀ hr₀) (hL r₀ hr₀) hΔ hε0
      (hε_ub.trans (Finset.inf'_le _ hr₀))
    refine hsingle.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hinf_eq]
    exact mul_le_mul_of_nonneg_right (hC_det r₀ hr₀)
      (mul_nonneg (mul_nonneg (Real.rpow_nonneg (hL r₀ hr₀).le _) hΔ.le)
        (Real.rpow_nonneg hε0.le _))
  · obtain ⟨r₀, hr₀, hinf_eq⟩ := Finset.exists_mem_eq_inf' hℐne
      (fun r ↦ L r ^ (1 / nu β r) * Δ ^ ((nu β r - 1) / nu β r))
    have hsingle := rand_single_order_upper hp hℐ hr₀ (hβ r₀ hr₀) (hL r₀ hr₀) hΔ hε0
      (hε_ub.trans (Finset.inf'_le _ hr₀))
    refine hsingle.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hinf_eq]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hC_rand r₀ hr₀)
        (mul_nonneg (Real.rpow_nonneg (hL r₀ hr₀).le _) (Real.rpow_nonneg hΔ.le _)))
      (inv_nonneg.mpr hε0.le)

/-- Deterministic and randomized derivative-only query complexity upper bounds across any nonempty
active smoothness set `ℐ ⊆ {1, ..., p}`: there exists `C > 0` depending only on `ℐ` and `β`
bounding `detQueryComplexity` by
`C * min_{r ∈ ℐ} L_r^{1 / (ν_r - 1)} Δ ε^{-ν_r / (ν_r - 1)}` and `randQueryComplexity` by
`C * min_{r ∈ ℐ} L_r^{1 / ν_r} Δ^{(ν_r - 1) / ν_r} ε⁻¹`. -/
theorem derivative_only_upper_bounds {p : ℕ} {ℐ : Finset ℕ} (hℐne : ℐ.Nonempty)
    (hℐ : ∀ r ∈ ℐ, 1 ≤ r ∧ r ≤ p) {β : ℕ → ℝ} (hβ : ∀ r ∈ ℐ, 0 < β r ∧ β r ≤ 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {L : ℕ → ℝ}, (∀ r ∈ ℐ, 0 < L r) →
      ∀ {Δ ε : ℝ}, 0 < Δ → 0 < ε →
      ε ≤ ℐ.inf' hℐne (fun r ↦ L r ^ (1 / nu β r) * Δ ^ ((nu β r - 1) / nu β r)) →
      (detQueryComplexity p ℐ β L Δ ε oracle1 : ENNReal) ≤
        ENNReal.ofReal (C * ℐ.inf' hℐne
          (fun r ↦ L r ^ (1 / (nu β r - 1)) * Δ * ε ^ (-(nu β r / (nu β r - 1))))) ∧
      (randQueryComplexity p ℐ β L Δ ε oracle1 : ENNReal) ≤
        ENNReal.ofReal (C * ℐ.inf' hℐne
          (fun r ↦ L r ^ (1 / nu β r) * Δ ^ ((nu β r - 1) / nu β r)) * ε⁻¹) := by
  obtain ⟨C, hC0, hunif⟩ :=
    derivative_only_upper_bounds_uniform hℐne (fun r hr ↦ (hℐ r hr).1) hβ
  exact ⟨C, hC0, fun {L} hL {Δ ε} hΔ hε0 hε_ub ↦ hunif (fun r hr ↦ (hℐ r hr).2) hL hΔ hε0 hε_ub⟩

private lemma lt_top_and_toReal_le_of_coe_le_ofReal {k : ℕ∞} {b : ℝ} (hb : 0 ≤ b)
    (h : (k : ENNReal) ≤ ENNReal.ofReal b) :
    k < ⊤ ∧ (k : ENNReal).toReal ≤ b := by
  refine ⟨?_, ENNReal.toReal_le_of_le_ofReal hb h⟩
  rw [lt_top_iff_ne_top]
  rintro rfl
  exact ENNReal.ofReal_ne_top (top_le_iff.mp h)

/-- Real-valued (`.toReal` together with `< ⊤` finiteness) form of
`derivative_only_upper_bounds`. -/
theorem derivative_only_upper_bounds_toReal {p : ℕ} {ℐ : Finset ℕ}
    (hℐne : ℐ.Nonempty) (hℐ : ∀ r ∈ ℐ, 1 ≤ r ∧ r ≤ p) {β : ℕ → ℝ}
    (hβ : ∀ r ∈ ℐ, 0 < β r ∧ β r ≤ 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {L : ℕ → ℝ}, (∀ r ∈ ℐ, 0 < L r) →
      ∀ {Δ ε : ℝ}, 0 < Δ → 0 < ε →
      ε ≤ ℐ.inf' hℐne (fun r ↦ L r ^ (1 / nu β r) * Δ ^ ((nu β r - 1) / nu β r)) →
      (detQueryComplexity p ℐ β L Δ ε oracle1 < ⊤ ∧
        (detQueryComplexity p ℐ β L Δ ε oracle1 : ENNReal).toReal ≤
          C * ℐ.inf' hℐne
            (fun r ↦ L r ^ (1 / (nu β r - 1)) * Δ * ε ^ (-(nu β r / (nu β r - 1))))) ∧
      (randQueryComplexity p ℐ β L Δ ε oracle1 < ⊤ ∧
        (randQueryComplexity p ℐ β L Δ ε oracle1 : ENNReal).toReal ≤
          C * ℐ.inf' hℐne
            (fun r ↦ L r ^ (1 / nu β r) * Δ ^ ((nu β r - 1) / nu β r)) * ε⁻¹) := by
  obtain ⟨C, hC0, hmain⟩ := derivative_only_upper_bounds hℐne hℐ hβ
  refine ⟨C, hC0, fun {L} hL {Δ ε} hΔ hε0 hε_ub ↦ ?_⟩
  obtain ⟨hdet, hrand⟩ := hmain hL hΔ hε0 hε_ub
  have hinf1_nn : 0 ≤ ℐ.inf' hℐne
      (fun r ↦ L r ^ (1 / (nu β r - 1)) * Δ * ε ^ (-(nu β r / (nu β r - 1)))) :=
    Finset.le_inf' hℐne _ fun r hr ↦
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (hL r hr).le _) hΔ.le) (Real.rpow_nonneg hε0.le _)
  have hinf2_nn : 0 ≤ ℐ.inf' hℐne
      (fun r ↦ L r ^ (1 / nu β r) * Δ ^ ((nu β r - 1) / nu β r)) :=
    Finset.le_inf' hℐne _ fun r hr ↦
      mul_nonneg (Real.rpow_nonneg (hL r hr).le _) (Real.rpow_nonneg hΔ.le _)
  exact ⟨lt_top_and_toReal_le_of_coe_le_ofReal (mul_nonneg hC0.le hinf1_nn) hdet,
    lt_top_and_toReal_le_of_coe_le_ofReal
      (mul_nonneg (mul_nonneg hC0.le hinf2_nn) (inv_nonneg.mpr hε0.le)) hrand⟩

/-- Higher-order derivative-jet (`oracle1ToP p`) corollary of `derivative_only_upper_bounds`. -/
theorem derivative_only_upper_bounds_oracle1ToP {p : ℕ} {ℐ : Finset ℕ}
    (hℐne : ℐ.Nonempty) (hℐ : ∀ r ∈ ℐ, 1 ≤ r ∧ r ≤ p) {β : ℕ → ℝ}
    (hβ : ∀ r ∈ ℐ, 0 < β r ∧ β r ≤ 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {L : ℕ → ℝ}, (∀ r ∈ ℐ, 0 < L r) →
      ∀ {Δ ε : ℝ}, 0 < Δ → 0 < ε →
      ε ≤ ℐ.inf' hℐne (fun r ↦ L r ^ (1 / nu β r) * Δ ^ ((nu β r - 1) / nu β r)) →
      (detQueryComplexity p ℐ β L Δ ε (oracle1ToP p) : ENNReal) ≤
        ENNReal.ofReal (C * ℐ.inf' hℐne
          (fun r ↦ L r ^ (1 / (nu β r - 1)) * Δ * ε ^ (-(nu β r / (nu β r - 1))))) ∧
      (randQueryComplexity p ℐ β L Δ ε (oracle1ToP p) : ENNReal) ≤
        ENNReal.ofReal (C * ℐ.inf' hℐne
          (fun r ↦ L r ^ (1 / nu β r) * Δ ^ ((nu β r - 1) / nu β r)) * ε⁻¹) := by
  have ⟨r₁, hr₁⟩ := hℐne
  have hp : 1 ≤ p := (hℐ r₁ hr₁).1.trans (hℐ r₁ hr₁).2
  obtain ⟨C, hC0, hmain⟩ := derivative_only_upper_bounds hℐne hℐ hβ
  refine ⟨C, hC0, fun {L} hL {Δ ε} hΔ hε0 hε_ub ↦ ?_⟩
  obtain ⟨hdet, hrand⟩ := hmain hL hΔ hε0 hε_ub
  have hf_det : detQueryComplexity p ℐ β L Δ ε (oracle1ToP p) ≤
      detQueryComplexity p ℐ β L Δ ε oracle1 :=
    detQueryComplexity_le_of_factor (fun v : Fin p → ℝ ↦ v ⟨0, hp⟩)
      fun f _ ↦ oracle1_eq_comp_oracle1ToP hp f
  have hf_rand : randQueryComplexity p ℐ β L Δ ε (oracle1ToP p) ≤
      randQueryComplexity p ℐ β L Δ ε oracle1 :=
    randQueryComplexity_le_of_factor (fun v : Fin p → ℝ ↦ v ⟨0, hp⟩)
      fun f _ ↦ oracle1_eq_comp_oracle1ToP hp f
  exact ⟨(by exact_mod_cast hf_det :
      (detQueryComplexity p ℐ β L Δ ε (oracle1ToP p) : ENNReal) ≤ _).trans hdet,
    (by exact_mod_cast hf_rand :
      (randQueryComplexity p ℐ β L Δ ε (oracle1ToP p) : ENNReal) ≤ _).trans hrand⟩

/-- Real-valued (`.toReal` together with `< ⊤` finiteness) form of
`derivative_only_upper_bounds_oracle1ToP`. -/
theorem derivative_only_upper_bounds_oracle1ToP_toReal {p : ℕ} {ℐ : Finset ℕ}
    (hℐne : ℐ.Nonempty) (hℐ : ∀ r ∈ ℐ, 1 ≤ r ∧ r ≤ p) {β : ℕ → ℝ}
    (hβ : ∀ r ∈ ℐ, 0 < β r ∧ β r ≤ 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {L : ℕ → ℝ}, (∀ r ∈ ℐ, 0 < L r) →
      ∀ {Δ ε : ℝ}, 0 < Δ → 0 < ε →
      ε ≤ ℐ.inf' hℐne (fun r ↦ L r ^ (1 / nu β r) * Δ ^ ((nu β r - 1) / nu β r)) →
      (detQueryComplexity p ℐ β L Δ ε (oracle1ToP p) < ⊤ ∧
        (detQueryComplexity p ℐ β L Δ ε (oracle1ToP p) : ENNReal).toReal ≤
          C * ℐ.inf' hℐne
            (fun r ↦ L r ^ (1 / (nu β r - 1)) * Δ * ε ^ (-(nu β r / (nu β r - 1))))) ∧
      (randQueryComplexity p ℐ β L Δ ε (oracle1ToP p) < ⊤ ∧
        (randQueryComplexity p ℐ β L Δ ε (oracle1ToP p) : ENNReal).toReal ≤
          C * ℐ.inf' hℐne
            (fun r ↦ L r ^ (1 / nu β r) * Δ ^ ((nu β r - 1) / nu β r)) * ε⁻¹) := by
  obtain ⟨C, hC0, hmain⟩ := derivative_only_upper_bounds_oracle1ToP hℐne hℐ hβ
  refine ⟨C, hC0, fun {L} hL {Δ ε} hΔ hε0 hε_ub ↦ ?_⟩
  obtain ⟨hdet, hrand⟩ := hmain hL hΔ hε0 hε_ub
  have hinf1_nn : 0 ≤ ℐ.inf' hℐne
      (fun r ↦ L r ^ (1 / (nu β r - 1)) * Δ * ε ^ (-(nu β r / (nu β r - 1)))) :=
    Finset.le_inf' hℐne _ fun r hr ↦
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (hL r hr).le _) hΔ.le) (Real.rpow_nonneg hε0.le _)
  have hinf2_nn : 0 ≤ ℐ.inf' hℐne
      (fun r ↦ L r ^ (1 / nu β r) * Δ ^ ((nu β r - 1) / nu β r)) :=
    Finset.le_inf' hℐne _ fun r hr ↦
      mul_nonneg (Real.rpow_nonneg (hL r hr).le _) (Real.rpow_nonneg hΔ.le _)
  exact ⟨lt_top_and_toReal_le_of_coe_le_ofReal (mul_nonneg hC0.le hinf1_nn) hdet,
    lt_top_and_toReal_le_of_coe_le_ofReal
      (mul_nonneg (mul_nonneg hC0.le hinf2_nn) (inv_nonneg.mpr hε0.le)) hrand⟩

end GeneralUpperBounds

end Papers.arxiv_2610_16295
