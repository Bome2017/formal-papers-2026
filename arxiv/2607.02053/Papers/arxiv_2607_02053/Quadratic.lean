module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chung-En Tsai, Ilyas Fatkhullin, Liang
   Zhang, Niao He, "Lower Bounds for Anytime Acceleration of Gradient Descent",
   arXiv:2607.02053, https://arxiv.org/abs/2607.02053. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_02053.Defs
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.EReal.Operations
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Papers.arxiv_2607_02053.HelperLemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 2: Quadratic Rate Analysis and Large-Stepsize Bounds

Formalization of Section 2 (`quadratic.tex`) of arXiv:2607.02053:

1. **Convergence rate and sum of stepsizes**:
   - `one_div_four_mul_stepSum_le_quadRate`: $Q_n(\eta) \ge \frac{1}{4(1 + 2\eta_{1:n})}$ for all
     $n \in \mathbb{N}$.
   - `not_isBoundedUnder_of_quadRate_isLittleO_inv`,
     `frequently_lt_of_quadRate_isLittleO_inv`,
     `limsup_ereal_eq_top_of_quadRate_isLittleO_inv`: if $Q_n(\eta) = o(n^{-1})$, then
     $\limsup_{n \to \infty} \eta_n = \infty$ (in `EReal`, avoiding real-valued `limsup`
     totalization).
2. **Upper bound on the number of large stepsizes**:
   - `largeStepCount_le_log_quadRate`: for every $n \ge 1$ and $t > 8$,
     $N_n(t) \le \log Q_n(\eta) + 2\log(6n) + \frac{8n}{\sqrt{t} - 2}$.
3. **Layer-cake identity and upper bound on the sum of stepsizes**:
   - `stepSum_eq_integral_Ioi_largeStepCount`, `stepSum_eq_integral_Ioc_stepMax`:
     $\eta_{1:n} = \int_0^\infty N_n(t)\,dt = \int_0^{M_n} N_n(t)\,dt$.
   - `stepSum_le_explicit`: explicit non-asymptotic upper bound for all $n \ge 1$.
   - `stepSum_eventually_le_universal_of_quadRate_isBigO`,
     `exists_const_stepSum_le_of_quadRate_isBigO`, `stepSum_isBigO_of_quadRate_isBigO`:
     if $Q_n(\eta) = O(1)$, then $\eta_{1:n} = O(n\sqrt{M_n} + M_n \log n + n)$.
   - `not_exists_universal_const_stepSum_le_two_le`,
     `not_exists_universal_const_stepSum_le`: counterexample showing the constant $c > 0$ cannot
     be chosen independent of $\eta$ in the non-asymptotic $\forall n$ statement.

## Source correspondence

Read against `quadratic.tex`:
- `\label{lem:convergence_rate_lower_bound_by_sum_of_stepsizes}` (i):
  `one_div_four_mul_stepSum_le_quadRate`.
- `\label{lem:convergence_rate_lower_bound_by_sum_of_stepsizes}` (ii):
  `not_isBoundedUnder_of_quadRate_isLittleO_inv`, `frequently_lt_of_quadRate_isLittleO_inv`,
  `limsup_ereal_eq_top_of_quadRate_isLittleO_inv`.
- `\label{lem:number_bound}`: `largeStepCount_le_log_quadRate`.
- `\label{lem:bound_on_large_step_to_bound_on_sum}`: `stepSum_eq_integral_Ioi_largeStepCount`,
  `stepSum_eq_integral_Ioc_stepMax`, `stepSum_le_explicit`,
  `stepSum_eventually_le_universal_of_quadRate_isBigO`,
  `exists_const_stepSum_le_of_quadRate_isBigO`, `stepSum_isBigO_of_quadRate_isBigO`, and the
  counterexamples `not_exists_universal_const_stepSum_le_two_le` and
  `not_exists_universal_const_stepSum_le`.

## Formalization Notes

In `quadratic.tex` lines 221--228, the lemma states that for every
$\eta \in (0, \infty)^{\mathbb{N}}$ with $Q_n(\eta) = O(1)$,
$\eta_{1:n} \le c \cdot (n\sqrt{M_n} + M_n \log n + n)$ holds for all $n \in \mathbb{N}$
"for some universal constant $c > 0$". Because $Q_n(\eta) = O(1)$ means
$\exists B > 0,\, \forall n,\, Q_n(\eta) \le B$ with $B$ depending on $\eta$, no single
constant $c > 0$ independent of $\eta$ works for all $n \ge 1$ (or even all $n \ge 2$), as
refuted by `not_exists_universal_const_stepSum_le_two_le`. A schedule-dependent constant $c > 0$
works for all $n \ge 1$ (`exists_const_stepSum_le_of_quadRate_isBigO`), matching
$\eta_{1:n} = O(n\sqrt{M_n} + M_n \log n + n)$ proved on line 271, and a universal constant
$c = 48$ works for all sufficiently large $n$
(`stepSum_eventually_le_universal_of_quadRate_isBigO`).
-/

public section

open scoped BigOperators MeasureTheory Polynomial

namespace Papers.arxiv_2607_02053

/-! ### 1. Convergence rate lower bound by sum of stepsizes (Lemma 2.1) -/

section SumLowerBound

private lemma prod_one_sub_ge {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ k ∈ s, 0 ≤ a k ∧ a k ≤ 1) :
    1 - ∑ k ∈ s, a k ≤ ∏ k ∈ s, (1 - a k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hxs ih =>
    have hax : 0 ≤ a x ∧ a x ≤ 1 := ha x (Finset.mem_insert_self x s)
    have has : ∀ k ∈ s, 0 ≤ a k ∧ a k ≤ 1 :=
      fun k hk ↦ ha k (Finset.mem_insert_of_mem hk)
    have ih' := ih has
    rw [Finset.sum_insert hxs, Finset.prod_insert hxs]
    have hmul : (1 - a x) * (1 - ∑ k ∈ s, a k) ≤ (1 - a x) * ∏ k ∈ s, (1 - a k) :=
      mul_le_mul_of_nonneg_left ih' (sub_nonneg.2 hax.2)
    have hexp : 1 - (a x + ∑ k ∈ s, a k) ≤ (1 - a x) * (1 - ∑ k ∈ s, a k) := by
      have hsum_nn : 0 ≤ ∑ k ∈ s, a k := Finset.sum_nonneg fun k hk ↦ (has k hk).1
      nlinarith [hax.1]
    exact hexp.trans hmul

/-- For every positive stepsize schedule `η` and every `n : ℕ`,
`1 / (4 * (1 + 2 * stepSum η 1 n)) ≤ quadRate η n`. -/
theorem one_div_four_mul_stepSum_le_quadRate {η : ℕ → ℝ} (hη : IsPosSchedule η) (n : ℕ) :
    1 / (4 * (1 + 2 * stepSum η 1 n)) ≤ quadRate η n := by
  let S : ℝ := stepSum η 1 n
  have hS_nn : 0 ≤ S := stepSum_nonneg hη le_rfl n
  let lam₀ : ℝ := 1 / (1 + 2 * S)
  have hden_pos : 0 < 1 + 2 * S := by linarith
  have hlam₀_pos : 0 < lam₀ := one_div_pos.2 hden_pos
  have hlam₀_le : lam₀ ≤ 1 := by
    dsimp only [lam₀]; rw [one_div]; exact inv_le_one_of_one_le₀ (by linarith)
  have ha : ∀ k ∈ Finset.Icc 1 n, 0 ≤ η k * lam₀ ∧ η k * lam₀ ≤ 1 := by
    intro k hk
    have hk_pos : 0 < η k := hη k (Finset.mem_Icc.1 hk).1
    have hk_le : η k ≤ S := by
      dsimp only [S]; rw [stepSum_def]
      exact Finset.single_le_sum (fun j hj ↦ (hη j (Finset.mem_Icc.1 hj).1).le) hk
    refine ⟨mul_nonneg hk_pos.le hlam₀_pos.le, ?_⟩
    have hmul : η k * lam₀ ≤ S * lam₀ := mul_le_mul_of_nonneg_right hk_le hlam₀_pos.le
    have hS_lam : S * lam₀ = S / (1 + 2 * S) := by dsimp only [lam₀]; ring
    have hdiv : S / (1 + 2 * S) ≤ 1 := (div_le_one hden_pos).2 (by linarith)
    linarith
  have hweier : 1 - lam₀ * S ≤ ∏ k ∈ Finset.Icc 1 n, (1 - η k * lam₀) := by
    have hsum : ∑ k ∈ Finset.Icc 1 n, η k * lam₀ = lam₀ * S := by
      dsimp only [S]; rw [stepSum_def, ← Finset.sum_mul, mul_comm]
    simpa only [hsum] using prod_one_sub_ge (Finset.Icc 1 n) (fun k ↦ η k * lam₀) ha
  have hhalf : (1 / 2 : ℝ) ≤ 1 - lam₀ * S := by
    have hid : 1 - lam₀ * S = (1 + S) / (1 + 2 * S) := by
      dsimp only [lam₀]; field_simp [hden_pos.ne']; ring
    rw [hid, le_div_iff₀ hden_pos]; linarith
  have hsq : (1 / 4 : ℝ) ≤ (∏ k ∈ Finset.Icc 1 n, (1 - η k * lam₀)) ^ 2 := by
    have h1 : (1 / 2 : ℝ) ≤ ∏ k ∈ Finset.Icc 1 n, (1 - η k * lam₀) := hhalf.trans hweier
    calc (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 := by norm_num
      _ ≤ (∏ k ∈ Finset.Icc 1 n, (1 - η k * lam₀)) ^ 2 :=
        pow_le_pow_left₀ (by norm_num) h1 2
  have hpoly : 1 / (4 * (1 + 2 * S)) ≤ quadPolyFun η n lam₀ := by
    rw [quadPolyFun_def, Finset.prod_pow]
    have hmul := mul_le_mul_of_nonneg_left hsq hlam₀_pos.le
    have hrewrite : lam₀ * (1 / 4 : ℝ) = 1 / (4 * (1 + 2 * S)) := by
      dsimp only [lam₀]; field_simp
    linarith
  exact hpoly.trans (quadPolyFun_le_quadRate ⟨hlam₀_pos.le, hlam₀_le⟩)

/-- Boundedness formulation: if `η` is positive and `quadRate η n = o(n⁻¹)`,
then `η` is not bounded above. -/
theorem not_isBoundedUnder_of_quadRate_isLittleO_inv {η : ℕ → ℝ} (hη : IsPosSchedule η)
    (ho : (fun n : ℕ ↦ quadRate η n) =o[Filter.atTop] (fun n : ℕ ↦ ((n : ℝ)⁻¹))) :
    ¬ Filter.IsBoundedUnder (· ≤ ·) Filter.atTop η := by
  rintro ⟨M, hM⟩
  rw [Filter.eventually_map, Filter.eventually_atTop] at hM
  obtain ⟨N₀, hN₀⟩ := hM
  let M' : ℝ := max 1 (max M (∑ k ∈ Finset.Icc 1 N₀, η k))
  have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hM_le : M ≤ M' := (le_max_left _ _).trans (le_max_right _ _)
  have hsum_le : ∑ k ∈ Finset.Icc 1 N₀, η k ≤ M' :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hstep_bound : ∀ n : ℕ, 1 ≤ n → 1 + 2 * stepSum η 1 n ≤ (1 + 4 * M') * (n : ℝ) := by
    intro n hn
    have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.Icc 1 N₀, η k :=
      Finset.sum_nonneg fun k hk ↦ (hη k (Finset.mem_Icc.1 hk).1).le
    have hstep_le : stepSum η 1 n ≤ 2 * M' * (n : ℝ) := by
      rw [stepSum_def]
      rcases le_or_gt n N₀ with hnle | hngt
      · have hsub : ∑ k ∈ Finset.Icc 1 n, η k ≤ ∑ k ∈ Finset.Icc 1 N₀, η k :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hnle)
            fun k hk _ ↦ (hη k (Finset.mem_Icc.1 hk).1).le
        nlinarith [hsum_le, h1n, hM'_pos]
      · have hpart : ∑ k ∈ Finset.Icc 1 n, η k =
            ∑ k ∈ Finset.Icc 1 N₀, η k + ∑ k ∈ Finset.Icc (N₀ + 1) n, η k := by
          rw [← stepSum_def, ← stepSum_def, ← stepSum_def]
          exact stepSum_split η (by omega) (by omega)
        have htail : ∑ k ∈ Finset.Icc (N₀ + 1) n, η k ≤ M' * (n : ℝ) := by
          have hle : ∀ k ∈ Finset.Icc (N₀ + 1) n, η k ≤ M' := fun k hk ↦
            (hN₀ k (by have := (Finset.mem_Icc.1 hk).1; omega)).trans hM_le
          calc ∑ k ∈ Finset.Icc (N₀ + 1) n, η k
              ≤ ∑ _ ∈ Finset.Icc (N₀ + 1) n, M' := Finset.sum_le_sum hle
            _ = ((Finset.Icc (N₀ + 1) n).card : ℝ) * M' := by simp
            _ ≤ (n : ℝ) * M' := by
                apply mul_le_mul_of_nonneg_right _ hM'_pos.le
                have hcard : (Finset.Icc (N₀ + 1) n).card ≤ n := by
                  rw [Nat.card_Icc]; omega
                exact_mod_cast hcard
            _ = M' * (n : ℝ) := mul_comm _ _
        nlinarith [hsum_le, htail]
    nlinarith
  let c : ℝ := 1 / (4 * (1 + 4 * M'))
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  have hev := ho.bound (half_pos hc_pos)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₁, hN₁⟩ := hev
  let n : ℕ := max 1 N₁
  have hn1 : 1 ≤ n := le_max_left 1 N₁
  have hqn_bound := hN₁ n (le_max_right 1 N₁)
  have hqn_pos : 0 < quadRate η n := quadRate_pos η n
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  rw [Real.norm_of_nonneg hqn_pos.le, Real.norm_of_nonneg (inv_nonneg.2 hn_pos.le)] at hqn_bound
  have hlower : 1 / (4 * (1 + 2 * stepSum η 1 n)) ≤ quadRate η n :=
    one_div_four_mul_stepSum_le_quadRate hη n
  have hden_le : 4 * (1 + 2 * stepSum η 1 n) ≤ 4 * (1 + 4 * M') * (n : ℝ) := by
    have := hstep_bound n hn1; linarith
  have hstep_nn : 0 ≤ stepSum η 1 n := stepSum_nonneg hη le_rfl n
  have hinv_le : c * (n : ℝ)⁻¹ ≤ 1 / (4 * (1 + 2 * stepSum η 1 n)) := by
    have hc_eq : c * (n : ℝ)⁻¹ = 1 / (4 * (1 + 4 * M') * (n : ℝ)) := by
      dsimp only [c]; field_simp
    rw [hc_eq]
    exact one_div_le_one_div_of_le (by linarith) hden_le
  have hcn_pos : 0 < c * (n : ℝ)⁻¹ := mul_pos hc_pos (inv_pos.2 hn_pos)
  linarith

/-- Frequent large stepsizes: if `η` is positive and `quadRate η n = o(n⁻¹)`,
then for every `M : ℝ`, `M < η n` holds frequently as `n → ∞`. -/
theorem frequently_lt_of_quadRate_isLittleO_inv {η : ℕ → ℝ} (hη : IsPosSchedule η)
    (ho : (fun n : ℕ ↦ quadRate η n) =o[Filter.atTop] (fun n : ℕ ↦ ((n : ℝ)⁻¹)))
    (M : ℝ) :
    ∃ᶠ n : ℕ in Filter.atTop, M < η n := by
  by_contra hnot
  rw [Filter.not_frequently] at hnot
  apply not_isBoundedUnder_of_quadRate_isLittleO_inv hη ho
  refine ⟨M, Filter.eventually_map.2 (hnot.mono fun n hn ↦ not_lt.1 hn)⟩

/-- Extended-real `limsup` formulation: if `η` is positive and `quadRate η n = o(n⁻¹)`,
then `Filter.limsup (fun n ↦ (η n : EReal)) Filter.atTop = ⊤`. -/
theorem limsup_ereal_eq_top_of_quadRate_isLittleO_inv {η : ℕ → ℝ} (hη : IsPosSchedule η)
    (ho : (fun n : ℕ ↦ quadRate η n) =o[Filter.atTop] (fun n : ℕ ↦ ((n : ℝ)⁻¹))) :
    Filter.limsup (fun n : ℕ ↦ (η n : EReal)) Filter.atTop = ⊤ := by
  have hle : ∀ M : ℝ, (M : EReal) ≤ Filter.limsup (fun n : ℕ ↦ (η n : EReal)) Filter.atTop := by
    intro M
    refine Filter.le_limsup_of_frequently_le ?_
    exact (frequently_lt_of_quadRate_isLittleO_inv hη ho M).mono fun n hn ↦
      EReal.coe_le_coe_iff.2 hn.le
  rw [eq_top_iff]
  by_contra! hlt
  have hne_top : Filter.limsup (fun n : ℕ ↦ (η n : EReal)) Filter.atTop ≠ ⊤ := hlt.ne
  have hne_bot : Filter.limsup (fun n : ℕ ↦ (η n : EReal)) Filter.atTop ≠ ⊥ := by
    intro hbot
    have h0 := hle 0
    rw [hbot] at h0
    simp at h0
  let r : ℝ := (Filter.limsup (fun n : ℕ ↦ (η n : EReal)) Filter.atTop).toReal
  have hr : (r : EReal) = Filter.limsup (fun n : ℕ ↦ (η n : EReal)) Filter.atTop :=
    EReal.coe_toReal hne_top hne_bot
  have hr1 := hle (r + 1)
  rw [← hr, EReal.coe_le_coe_iff] at hr1
  linarith

end SumLowerBound

/-! ### 2. Upper bound on the number of large stepsizes (Lemma 2.2) -/

section LargeStepCountBound

private lemma natDegree_prod_one_sub_mul_X_sq_le {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    (∏ k ∈ s, (1 - Polynomial.C (a k) * Polynomial.X) ^ 2).natDegree ≤ 2 * s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hxs ih =>
    rw [Finset.prod_insert hxs, Finset.card_insert_of_notMem hxs]
    have hfac : ((1 - Polynomial.C (a x) * Polynomial.X) ^ 2).natDegree ≤ 2 := by
      refine (Polynomial.natDegree_pow_le).trans ?_
      have hlin : (1 - Polynomial.C (a x) * Polynomial.X : ℝ[X]).natDegree ≤ 1 := by
        refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
        exact (Polynomial.natDegree_mul_le).trans (by simp)
      omega
    exact (Polynomial.natDegree_mul_le).trans (by omega)

private lemma condRatio_two_div_one_eq {θ : ℝ} (hθ : 4 < θ) :
    condRatio (2 / θ) 1 = 1 + 2 * Real.sqrt 2 / (Real.sqrt θ - Real.sqrt 2) := by
  rw [condRatio_def, Real.sqrt_one, Real.sqrt_div zero_le_two]
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 zero_lt_two
  have hsθ : Real.sqrt 2 < Real.sqrt θ := Real.sqrt_lt_sqrt zero_le_two (by linarith)
  have hsθ_pos : 0 < Real.sqrt θ := hs2.trans hsθ
  have hsub_ne : Real.sqrt θ - Real.sqrt 2 ≠ 0 := (sub_pos.2 hsθ).ne'
  have hdiv_ne : 1 - Real.sqrt 2 / Real.sqrt θ ≠ 0 := by
    rw [sub_ne_zero]; exact (div_lt_one hsθ_pos).2 hsθ |>.ne'
  field_simp [hsθ_pos.ne', hsub_ne, hdiv_ne]
  ring

private lemma sqrt_two_mul_sub_two_eq {θ : ℝ} :
    Real.sqrt (2 * θ) - 2 = Real.sqrt 2 * (Real.sqrt θ - Real.sqrt 2) := by
  rw [Real.sqrt_mul zero_le_two θ, mul_sub, ← Real.sqrt_mul zero_le_two 2,
    show (2 : ℝ) * 2 = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]

private lemma exists_smallPoly_log_bound (η : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 8 < t) :
    ∃ lamStar ∈ Set.Icc (2 / (t / 2)) 1,
      0 < lamStar * ∏ k ∈ (Finset.Icc 1 n).filter (fun k ↦ η k ≤ t / 2),
          (1 - η k * lamStar) ^ 2 ∧
        -2 * Real.log (6 * (n : ℝ)) - 8 * (n : ℝ) / (Real.sqrt t - 2) ≤
          Real.log (lamStar * ∏ k ∈ (Finset.Icc 1 n).filter (fun k ↦ η k ≤ t / 2),
            (1 - η k * lamStar) ^ 2) := by
  let θ : ℝ := t / 2
  have hθ : 4 < θ := by dsimp only [θ]; linarith
  let sSmall : Finset ℕ := (Finset.Icc 1 n).filter (fun k ↦ η k ≤ θ)
  have hsSmall_le : sSmall.card ≤ n := by
    calc sSmall.card ≤ (Finset.Icc 1 n).card := Finset.card_filter_le _ _
      _ = n := by rw [Nat.card_Icc]; omega
  let q : ℝ[X] := ∏ k ∈ sSmall, (1 - Polynomial.C (η k) * Polynomial.X) ^ 2
  let pSmall : ℝ[X] := Polynomial.X * q
  let r : ℕ := 2 * sSmall.card + 1
  have hr_pos : 1 ≤ r := by omega
  have hr_le : r ≤ 3 * n := by omega
  have hdeg : pSmall.natDegree ≤ r := by
    have hq_deg : q.natDegree ≤ 2 * sSmall.card := natDegree_prod_one_sub_mul_X_sq_le sSmall η
    have hX : (Polynomial.X : ℝ[X]).natDegree ≤ 1 := by simp
    exact (Polynomial.natDegree_mul_le (p := Polynomial.X) (q := q)).trans (by omega)
  have hderiv : pSmall.derivative.eval 0 = 1 := by
    have hq0 : q.eval 0 = 1 := by
      dsimp only [q]
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_one fun k _ ↦ by simp
    dsimp only [pSmall]
    rw [Polynomial.derivative_mul, Polynomial.derivative_X, one_mul, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_X, zero_mul, add_zero, hq0]
  let μ : ℝ := 2 / θ
  have hμ_pos : 0 < μ := by dsimp only [μ]; positivity
  have hμ_lt : μ < 1 := by
    dsimp only [μ]; rw [div_lt_one (by linarith)]; linarith
  obtain ⟨lamStar, hlam_mem, hlam_max⟩ := exists_mem_Icc_abs_eval_eq_polyInfNorm (p := pSmall)
    hμ_lt.le
  have hmin_norm : (1 - μ) / (2 * (r : ℝ) ^ 2) * (condRatio μ 1 ^ (r - 1))⁻¹ ≤
      |pSmall.eval lamStar| := by
    rw [hlam_max]
    exact condRatio_deriv_bound_le_polyInfNorm hμ_pos hμ_lt hr_pos hdeg hderiv
  have hpSmall_eval : ∀ lam : ℝ,
      pSmall.eval lam = lam * ∏ k ∈ sSmall, (1 - η k * lam) ^ 2 := by
    intro lam
    dsimp only [pSmall, q]
    rw [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_prod]
    congr 1; refine Finset.prod_congr rfl fun k _ ↦ ?_; simp
  have hpSmall_nonneg : 0 ≤ pSmall.eval lamStar := by
    rw [hpSmall_eval]
    exact mul_nonneg (hμ_pos.le.trans hlam_mem.1) (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)
  have hpSmall_pos : 0 < |pSmall.eval lamStar| := by
    have h1 : 0 < (1 - μ) / (2 * (r : ℝ) ^ 2) * (condRatio μ 1 ^ (r - 1))⁻¹ := by
      have hξ : 1 < condRatio μ 1 := one_lt_condRatio hμ_pos hμ_lt
      have hr_r : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_pos
      have h1m : 0 < 1 - μ := sub_pos.2 hμ_lt
      positivity
    exact h1.trans_le hmin_norm
  have hcoeff_lb : ((6 * (n : ℝ)) ^ 2)⁻¹ ≤ (1 - μ) / (2 * (r : ℝ) ^ 2) := by
    have h1m : 1 / 2 ≤ 1 - μ := by
      dsimp only [μ]; have : 2 / θ ≤ 1 / 2 := (div_le_iff₀ (by linarith)).2 (by linarith); linarith
    have hr_r : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_pos
    have hn_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hr_le_r : (r : ℝ) ≤ 3 * (n : ℝ) := by exact_mod_cast hr_le
    have hden_le : 2 * (r : ℝ) ^ 2 ≤ 18 * (n : ℝ) ^ 2 := by nlinarith
    have h1 : (1 / 2 : ℝ) / (18 * (n : ℝ) ^ 2) ≤ (1 - μ) / (2 * (r : ℝ) ^ 2) :=
      div_le_div₀ (by linarith) h1m (by positivity) hden_le
    have heq : (1 / 2 : ℝ) / (18 * (n : ℝ) ^ 2) = ((6 * (n : ℝ)) ^ 2)⁻¹ := by
      field_simp; ring
    linarith
  have hξ_pos : 0 < condRatio μ 1 := zero_lt_one.trans (one_lt_condRatio hμ_pos hμ_lt)
  have hξ_gt : 1 < condRatio μ 1 := one_lt_condRatio hμ_pos hμ_lt
  have hlog_pSmall : -2 * Real.log (6 * (n : ℝ)) - 8 * (n : ℝ) / (Real.sqrt t - 2) ≤
      Real.log |pSmall.eval lamStar| := by
    have hlb : ((6 * (n : ℝ)) ^ 2)⁻¹ * (condRatio μ 1 ^ (r - 1))⁻¹ ≤ |pSmall.eval lamStar| := by
      have h1 : ((6 * (n : ℝ)) ^ 2)⁻¹ * (condRatio μ 1 ^ (r - 1))⁻¹ ≤
          (1 - μ) / (2 * (r : ℝ) ^ 2) * (condRatio μ 1 ^ (r - 1))⁻¹ :=
        mul_le_mul_of_nonneg_right hcoeff_lb (inv_nonneg.2 (pow_nonneg hξ_pos.le (r - 1)))
      exact h1.trans hmin_norm
    have hlb_pos : 0 < ((6 * (n : ℝ)) ^ 2)⁻¹ * (condRatio μ 1 ^ (r - 1))⁻¹ := by
      have hn_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      positivity
    have hlog1 := Real.log_le_log hlb_pos hlb
    have hn_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    rw [Real.log_mul (by positivity) (by positivity), Real.log_inv, Real.log_inv,
      Real.log_pow, Real.log_pow] at hlog1
    simp only [Nat.cast_ofNat] at hlog1
    have hlogξ_nn : 0 ≤ Real.log (condRatio μ 1) := (Real.log_pos hξ_gt).le
    have hlogξ_le : Real.log (condRatio μ 1) ≤ 2 * Real.sqrt 2 / (Real.sqrt θ - Real.sqrt 2) := by
      have hlog_sub := Real.log_le_sub_one_of_pos hξ_pos
      have hcond_eq : condRatio μ 1 =
          1 + 2 * Real.sqrt 2 / (Real.sqrt θ - Real.sqrt 2) :=
        condRatio_two_div_one_eq hθ
      linarith
    have hr1_le : ((r - 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
      have : r - 1 ≤ 2 * n := by omega
      exact_mod_cast this
    have hpow_le : ((r - 1 : ℕ) : ℝ) * Real.log (condRatio μ 1) ≤
        2 * (n : ℝ) * (2 * Real.sqrt 2 / (Real.sqrt θ - Real.sqrt 2)) :=
      mul_le_mul hr1_le hlogξ_le hlogξ_nn (by positivity)
    have hsqrt_t : 2 * (n : ℝ) * (2 * Real.sqrt 2 / (Real.sqrt θ - Real.sqrt 2)) =
        8 * (n : ℝ) / (Real.sqrt t - 2) := by
      have ht_eq : t = 2 * θ := by dsimp only [θ]; ring
      rw [ht_eq, sqrt_two_mul_sub_two_eq]
      have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 zero_lt_two
      have hsθ : Real.sqrt 2 < Real.sqrt θ := Real.sqrt_lt_sqrt zero_le_two (by linarith)
      have hsub_ne : Real.sqrt θ - Real.sqrt 2 ≠ 0 := (sub_pos.2 hsθ).ne'
      have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
      field_simp [hs2.ne', hsub_ne]
      nlinarith [hsq2]
    linarith
  refine ⟨lamStar, hlam_mem, ?_, ?_⟩
  · rw [← hpSmall_eval lamStar, ← abs_of_nonneg hpSmall_nonneg]
    exact hpSmall_pos
  · rw [← hpSmall_eval lamStar, ← abs_of_nonneg hpSmall_nonneg]
    exact hlog_pSmall

private lemma largeStepCount_le_log_largeProd (η : ℕ → ℝ) (n : ℕ) {t lamStar : ℝ}
    (ht : 8 < t) (hlam : 2 / (t / 2) ≤ lamStar) :
    0 < ∏ k ∈ (Finset.Icc 1 n).filter (fun k ↦ t / 2 < η k), (1 - η k * lamStar) ^ 2 ∧
      (largeStepCount η n t : ℝ) ≤
        Real.log (∏ k ∈ (Finset.Icc 1 n).filter (fun k ↦ t / 2 < η k),
          (1 - η k * lamStar) ^ 2) := by
  let θ : ℝ := t / 2
  have hθ : 4 < θ := by dsimp only [θ]; linarith
  let sLarge : Finset ℕ := (Finset.Icc 1 n).filter (fun k ↦ θ < η k)
  let pLarge : ℝ := ∏ k ∈ sLarge, (1 - η k * lamStar) ^ 2
  have hpLarge_fac_gt : ∀ k ∈ sLarge, 1 < (1 - η k * lamStar) ^ 2 := by
    intro k hk
    have hkθ : θ < η k := (Finset.mem_filter.1 hk).2
    have hmul : 2 < η k * lamStar := by
      have h1 : 2 = θ * (2 / θ) := by field_simp [(by linarith : θ ≠ 0)]
      have h2 : θ * (2 / θ) < η k * (2 / θ) := mul_lt_mul_of_pos_right hkθ (by positivity)
      have h3 : η k * (2 / θ) ≤ η k * lamStar :=
        mul_le_mul_of_nonneg_left hlam (by linarith)
      linarith
    nlinarith
  have hpLarge_pos : 0 < pLarge :=
    Finset.prod_pos fun k hk ↦ zero_lt_one.trans (hpLarge_fac_gt k hk)
  have hpLarge_log : Real.log pLarge = ∑ k ∈ sLarge, Real.log ((1 - η k * lamStar) ^ 2) :=
    Real.log_prod fun k hk ↦ (zero_lt_one.trans (hpLarge_fac_gt k hk)).ne'
  have hlog_pLarge : (largeStepCount η n t : ℝ) ≤ Real.log pLarge := by
    rw [hpLarge_log, largeStepCount_def]
    let s2θ : Finset ℕ := (Finset.Icc 1 n).filter (fun k ↦ t < η k)
    have hsub : s2θ ⊆ sLarge := by
      intro k hk
      simp only [s2θ, sLarge, Finset.mem_filter] at hk ⊢
      exact ⟨hk.1, (by dsimp only [θ]; linarith : θ < η k)⟩
    have hterm_ge : ∀ k ∈ s2θ, (1 : ℝ) ≤ Real.log ((1 - η k * lamStar) ^ 2) := by
      intro k hk
      have hkt : t < η k := (Finset.mem_filter.1 hk).2
      have hmul : 4 < η k * lamStar := by
        have h1 : 4 = t * (2 / θ) := by
          dsimp only [θ]; field_simp [(by linarith : t ≠ 0)]; norm_num
        have h2 : t * (2 / θ) < η k * (2 / θ) := mul_lt_mul_of_pos_right hkt (by positivity)
        have h3 : η k * (2 / θ) ≤ η k * lamStar :=
          mul_le_mul_of_nonneg_left hlam (by linarith)
        linarith
      have hsq : Real.exp 1 < (1 - η k * lamStar) ^ 2 := by
        have hexp : Real.exp 1 < 9 := Real.exp_one_lt_d9.trans (by norm_num)
        nlinarith
      exact (Real.log_exp 1 ▸ Real.log_lt_log (Real.exp_pos 1) hsq).le
    have hterm_nn : ∀ k ∈ sLarge, k ∉ s2θ → 0 ≤ Real.log ((1 - η k * lamStar) ^ 2) := by
      intro k hk _
      exact (Real.log_pos (hpLarge_fac_gt k hk)).le
    have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg hsub hterm_nn
    have hones : (s2θ.card : ℝ) ≤ ∑ k ∈ s2θ, Real.log ((1 - η k * lamStar) ^ 2) := by
      simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hterm_ge
    exact hones.trans hsum_le
  exact ⟨hpLarge_pos, hlog_pLarge⟩

/-- For every stepsize schedule `η : ℕ → ℝ`, every `n ≥ 1`, and every `t > 8`,
`largeStepCount η n t ≤ Real.log (quadRate η n) + 2 * Real.log (6 * n) + 8 * n / (√t - 2)`. -/
theorem largeStepCount_le_log_quadRate (η : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 8 < t) :
    (largeStepCount η n t : ℝ) ≤
      Real.log (quadRate η n) + 2 * Real.log (6 * (n : ℝ)) + 8 * (n : ℝ) / (Real.sqrt t - 2) := by
  let θ : ℝ := t / 2
  let sSmall : Finset ℕ := (Finset.Icc 1 n).filter (fun k ↦ η k ≤ θ)
  let sLarge : Finset ℕ := (Finset.Icc 1 n).filter (fun k ↦ θ < η k)
  have hsplit : sSmall ∪ sLarge = Finset.Icc 1 n := by
    ext k; simp only [sSmall, sLarge, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (hk | hk) <;> exact hk.1
    · intro hk; rcases le_or_gt (η k) θ with h | h <;> [exact Or.inl ⟨hk, h⟩; exact Or.inr ⟨hk, h⟩]
  have hdisj : Disjoint sSmall sLarge := by
    rw [Finset.disjoint_left]; intro k hk1 hk2
    simp only [sSmall, sLarge, Finset.mem_filter] at hk1 hk2; linarith
  obtain ⟨lamStar, hlam_mem, hsmall_pos, hlog_small⟩ := exists_smallPoly_log_bound η hn ht
  obtain ⟨hlarge_pos, hlog_large⟩ := largeStepCount_le_log_largeProd η n ht hlam_mem.1
  let pSmall : ℝ := lamStar * ∏ k ∈ sSmall, (1 - η k * lamStar) ^ 2
  let pLarge : ℝ := ∏ k ∈ sLarge, (1 - η k * lamStar) ^ 2
  have hlamStar_Icc : lamStar ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(div_nonneg zero_le_two (by linarith)).trans hlam_mem.1, hlam_mem.2⟩
  have hquad_ge : pSmall * pLarge ≤ quadRate η n := by
    have hprod_split : ∏ k ∈ Finset.Icc 1 n, (1 - η k * lamStar) ^ 2 =
        (∏ k ∈ sSmall, (1 - η k * lamStar) ^ 2) * pLarge := by
      rw [← hsplit, Finset.prod_union hdisj]
    have heq : pSmall * pLarge = quadPolyFun η n lamStar := by
      dsimp only [pSmall, pLarge]
      rw [quadPolyFun_def, hprod_split, mul_assoc]
    rw [heq]
    exact quadPolyFun_le_quadRate hlamStar_Icc
  have hlog_quad : Real.log pSmall + Real.log pLarge ≤ Real.log (quadRate η n) := by
    rw [← Real.log_mul hsmall_pos.ne' hlarge_pos.ne']
    exact Real.log_le_log (mul_pos hsmall_pos hlarge_pos) hquad_ge
  linarith

end LargeStepCountBound

/-! ### 3. Layer-cake identity and upper bound on the sum of stepsizes (Lemma 2.3) -/

section SumUpperBound

/-- Layer-cake identity for the sum of the first `n` stepsizes:
`stepSum η 1 n = ∫ t in Set.Ioi 0, (largeStepCount η n t : ℝ)`. -/
theorem stepSum_eq_integral_Ioi_largeStepCount {η : ℕ → ℝ} (hη : IsPosSchedule η) (n : ℕ) :
    stepSum η 1 n = ∫ t in Set.Ioi (0 : ℝ), (largeStepCount η n t : ℝ) := by
  have hmem_mble : MeasurableSet (Set.Ioi (0 : ℝ)) := isOpen_Ioi.measurableSet
  have hint : MeasureTheory.IntegrableOn (fun x : ℝ ↦ x) (Set.Ioi (0 : ℝ)) (stepMeasure η n) := by
    let B : ℝ := Finset.sum (Finset.Icc 1 n) η
    have hB_nn : 0 ≤ B := Finset.sum_nonneg fun k hk ↦ (hη k (Finset.mem_Icc.1 hk).1).le
    have hbound : ∀ᵐ x ∂((stepMeasure η n).restrict (Set.Ioi 0)), ‖x‖ ≤ B := by
      rw [MeasureTheory.ae_restrict_iff' hmem_mble]
      have hzero : (stepMeasure η n) {x : ℝ | ¬ (x ∈ Set.Ioi 0 → ‖x‖ ≤ B)} = 0 := by
        rw [stepMeasure_apply]
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hk_pos : 0 < η k := hη k (Finset.mem_Icc.1 hk).1
        have hk_le : η k ≤ B :=
          Finset.single_le_sum (fun j hj ↦ (hη j (Finset.mem_Icc.1 hj).1).le) hk
        rw [MeasureTheory.Measure.dirac_apply' _ (by measurability)]
        simp [Set.indicator_of_notMem, Real.norm_eq_abs, abs_of_pos hk_pos, hk_le]
      exact MeasureTheory.ae_iff.2 hzero
    exact MeasureTheory.Integrable.of_bound
      (measurable_id.aestronglyMeasurable) B hbound
  have hlayer := integral_eq_layer_cake hmem_mble hint fun x hx ↦ (Set.mem_Ioi.1 hx).le
  have hcongr : ∫ t in Set.Ioi (0 : ℝ), (stepMeasure η n).real {x ∈ Set.Ioi 0 | t < x} =
      ∫ t in Set.Ioi (0 : ℝ), (largeStepCount η n t : ℝ) := by
    refine MeasureTheory.setIntegral_congr_fun hmem_mble fun t ht ↦ ?_
    have hset : {x ∈ Set.Ioi (0 : ℝ) | t < x} = Set.Ioi t := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_Ioi]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨(Set.mem_Ioi.1 ht).trans h, h⟩⟩
    rw [hset, stepMeasure_real_Ioi_eq_largeStepCount]
  rw [← hcongr, ← hlayer, stepMeasure_def]
  have hint_dirac : ∀ k ∈ Finset.Icc 1 n,
      MeasureTheory.IntegrableOn (fun x : ℝ ↦ x) (Set.Ioi (0 : ℝ))
        (MeasureTheory.Measure.dirac (η k)) := by
    intro k hk
    have hk_pos : 0 < η k := hη k (Finset.mem_Icc.1 hk).1
    refine MeasureTheory.Integrable.of_bound (measurable_id.aestronglyMeasurable)
      (η k) ?_
    rw [MeasureTheory.ae_restrict_iff' hmem_mble, MeasureTheory.ae_iff]
    rw [MeasureTheory.Measure.dirac_apply' _ (by measurability)]
    simp [Real.norm_eq_abs, abs_of_pos hk_pos]
  have hsum_int : ∀ s : Finset ℕ, s ⊆ Finset.Icc 1 n →
      MeasureTheory.IntegrableOn (fun x : ℝ ↦ x) (Set.Ioi (0 : ℝ))
          (∑ k ∈ s, MeasureTheory.Measure.dirac (η k)) ∧
        ∫ x in Set.Ioi (0 : ℝ), x ∂(∑ k ∈ s, MeasureTheory.Measure.dirac (η k)) =
          ∑ k ∈ s, ∫ x in Set.Ioi (0 : ℝ), x ∂MeasureTheory.Measure.dirac (η k) := by
    intro s hs
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, MeasureTheory.IntegrableOn, MeasureTheory.Measure.restrict_zero,
        MeasureTheory.integrable_zero_measure, MeasureTheory.integral_zero_measure, and_self]
    | @insert a s has ih =>
      have ha : a ∈ Finset.Icc 1 n := hs (Finset.mem_insert_self a s)
      have hs' : s ⊆ Finset.Icc 1 n := fun k hk ↦ hs (Finset.mem_insert_of_mem hk)
      obtain ⟨hint_s, heq_s⟩ := ih hs'
      have hint_ins : MeasureTheory.IntegrableOn (fun x : ℝ ↦ x) (Set.Ioi (0 : ℝ))
          (∑ k ∈ insert a s, MeasureTheory.Measure.dirac (η k)) := by
        rw [Finset.sum_insert has]
        exact (hint_dirac a ha).add_measure hint_s
      refine ⟨hint_ins, ?_⟩
      rw [Finset.sum_insert has, Finset.sum_insert has, MeasureTheory.Measure.restrict_add,
        MeasureTheory.integral_add_measure (hint_dirac a ha) hint_s, heq_s]
  rw [(hsum_int (Finset.Icc 1 n) Finset.Subset.rfl).2, stepSum_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_pos : 0 < η k := hη k (Finset.mem_Icc.1 hk).1
  rw [MeasureTheory.setIntegral_dirac' (f := fun x : ℝ ↦ x) (a := η k)
    (measurable_id.stronglyMeasurable) hmem_mble]
  simp [hk_pos]

/-- Layer-cake identity truncated at `M_n := stepMax η n` when `1 ≤ n`:
`stepSum η 1 n = ∫ t in (0 : ℝ)..(stepMax η n), (largeStepCount η n t : ℝ)`. -/
theorem stepSum_eq_integral_Ioc_stepMax {η : ℕ → ℝ} (hη : IsPosSchedule η) {n : ℕ}
    (hn : 1 ≤ n) :
    stepSum η 1 n = ∫ t in (0 : ℝ)..(stepMax η n), (largeStepCount η n t : ℝ) := by
  have hM_nn : 0 ≤ stepMax η n := stepMax_nonneg hη n
  rw [stepSum_eq_integral_Ioi_largeStepCount hη n, intervalIntegral.integral_of_le hM_nn]
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 (stepMax η n) ∪ Set.Ioi (stepMax η n) := by
    ext t; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro ht; rcases le_or_gt t (stepMax η n) with h | h <;>
        [exact Or.inl ⟨ht, h⟩; exact Or.inr h]
    · rintro (⟨ht, _⟩ | ht)
      · exact ht
      · exact hM_nn.trans_lt ht
  have hdisj : Disjoint (Set.Ioc 0 (stepMax η n)) (Set.Ioi (stepMax η n)) := by
    rw [Set.disjoint_left]; intro t ht1 ht2; exact not_lt.2 ht1.2 ht2
  have hint1 : MeasureTheory.IntegrableOn (fun t : ℝ ↦ (largeStepCount η n t : ℝ))
      (Set.Ioc 0 (stepMax η n)) := by
    have hmono : AntitoneOn (fun t : ℝ ↦ (largeStepCount η n t : ℝ)) (Set.Icc 0 (stepMax η n)) :=
      fun _ _ _ _ h ↦ Nat.cast_le.2 (largeStepCount_antitone η n h)
    exact (hmono.integrableOn_isCompact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
  have hzero_on : ∀ t ∈ Set.Ioi (stepMax η n), (largeStepCount η n t : ℝ) = 0 := fun t ht ↦ by
    rw [largeStepCount_eq_zero_of_ge_stepMax hn (le_of_lt ht)]; simp
  have hint2 : MeasureTheory.IntegrableOn (fun t : ℝ ↦ (largeStepCount η n t : ℝ))
      (Set.Ioi (stepMax η n)) :=
    (MeasureTheory.integrableOn_zero.congr_fun (fun t ht ↦ (hzero_on t ht).symm)
      isOpen_Ioi.measurableSet)
  rw [hsplit, MeasureTheory.setIntegral_union hdisj isOpen_Ioi.measurableSet hint1 hint2,
    MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero hzero_on, add_zero]

/-- Explicit non-asymptotic upper bound on `stepSum η 1 n` for every positive schedule `η` and
every `n ≥ 1`:
`stepSum η 1 n ≤ 9 * n + max 0 (log (quadRate η n) + 2 * log (6 * n)) * stepMax η n`
`+ 48 * n * √(stepMax η n)`. -/
theorem stepSum_le_explicit {η : ℕ → ℝ} (hη : IsPosSchedule η) {n : ℕ} (hn : 1 ≤ n) :
    stepSum η 1 n ≤
      9 * (n : ℝ) +
        max 0 (Real.log (quadRate η n) + 2 * Real.log (6 * (n : ℝ))) * stepMax η n +
        48 * (n : ℝ) * Real.sqrt (stepMax η n) := by
  let M : ℝ := stepMax η n
  have hM_nn : 0 ≤ M := stepMax_nonneg hη n
  let C : ℝ := max 0 (Real.log (quadRate η n) + 2 * Real.log (6 * (n : ℝ)))
  have hC_nn : 0 ≤ C := le_max_left _ _
  rcases le_or_gt M 9 with hM9 | hM9
  · have hsum_le : stepSum η 1 n ≤ 9 * (n : ℝ) := by
      rw [stepSum_def]
      calc ∑ k ∈ Finset.Icc 1 n, η k
          ≤ ∑ _ ∈ Finset.Icc 1 n, (9 : ℝ) :=
            Finset.sum_le_sum fun k hk ↦ (le_stepMax hk).trans hM9
        _ = 9 * (n : ℝ) := by simp [Nat.card_Icc]; ring
    have h2 : 0 ≤ C * M := mul_nonneg hC_nn hM_nn
    have h3 : 0 ≤ 48 * (n : ℝ) * Real.sqrt M := by positivity
    linarith
  · have hsum_int : stepSum η 1 n = ∫ t in (0 : ℝ)..M, (largeStepCount η n t : ℝ) :=
      stepSum_eq_integral_Ioc_stepMax hη hn
    have hint_all : IntervalIntegrable (fun t : ℝ ↦ (largeStepCount η n t : ℝ))
        MeasureTheory.volume 0 M := by
      have hmono : AntitoneOn (fun t : ℝ ↦ (largeStepCount η n t : ℝ)) (Set.Icc 0 M) :=
        fun _ _ _ _ h ↦ Nat.cast_le.2 (largeStepCount_antitone η n h)
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hM_nn]
      exact hmono.integrableOn_isCompact isCompact_Icc
    have hint_09 : IntervalIntegrable (fun t : ℝ ↦ (largeStepCount η n t : ℝ))
        MeasureTheory.volume 0 9 :=
      hint_all.mono_set (Set.uIcc_subset_uIcc (Set.left_mem_uIcc)
        (Set.mem_uIcc.2 (Or.inl ⟨by norm_num, hM9.le⟩)))
    have hint_9M : IntervalIntegrable (fun t : ℝ ↦ (largeStepCount η n t : ℝ))
        MeasureTheory.volume 9 M :=
      hint_all.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc.2 (Or.inl ⟨by norm_num, hM9.le⟩))
        Set.right_mem_uIcc)
    have hsplit_int : ∫ t in (0 : ℝ)..M, (largeStepCount η n t : ℝ) =
        (∫ t in (0 : ℝ)..9, (largeStepCount η n t : ℝ)) +
          ∫ t in (9 : ℝ)..M, (largeStepCount η n t : ℝ) :=
      (intervalIntegral.integral_add_adjacent_intervals hint_09 hint_9M).symm
    have hint1_le : ∫ t in (0 : ℝ)..9, (largeStepCount η n t : ℝ) ≤ 9 * (n : ℝ) := by
      have hconst : IntervalIntegrable (fun _ : ℝ ↦ (n : ℝ)) MeasureTheory.volume 0 9 :=
        intervalIntegrable_const
      have hmono := intervalIntegral.integral_mono_on (by norm_num) hint_09 hconst
        fun t _ ↦ by exact_mod_cast largeStepCount_le η n t
      simpa using hmono
    let F : ℝ → ℝ := fun t ↦ C * t + 48 * (n : ℝ) * Real.sqrt t
    let f : ℝ → ℝ := fun t ↦ C + 24 * (n : ℝ) / Real.sqrt t
    have hderiv : ∀ t ∈ Set.uIcc (9 : ℝ) M, HasDerivAt F (f t) t := by
      intro t ht
      have ht_pos : 0 < t := by
        rw [Set.uIcc_of_le hM9.le] at ht; linarith [ht.1]
      have hd1 : HasDerivAt (fun x : ℝ ↦ C * x) C t := by simpa using (hasDerivAt_id t).const_mul C
      have hsqrt_deriv : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt t)) t := by
        have hrpow := (Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ)) (Or.inl ht_pos.ne'))
        have heq_fun : (fun x : ℝ ↦ x ^ (1 / 2 : ℝ)) = Real.sqrt := by
          ext x; exact (Real.sqrt_eq_rpow x).symm
        rw [heq_fun] at hrpow
        refine hrpow.congr_deriv ?_
        have hrneg : t ^ ((1 / 2 : ℝ) - 1) = (Real.sqrt t)⁻¹ := by
          rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num,
            Real.rpow_neg ht_pos.le, Real.sqrt_eq_rpow]
        rw [hrneg]; ring
      have hd2 : HasDerivAt (fun x : ℝ ↦ 48 * (n : ℝ) * Real.sqrt x)
          (24 * (n : ℝ) / Real.sqrt t) t := by
        have hsq := hsqrt_deriv.const_mul (48 * (n : ℝ))
        refine hsq.congr_deriv ?_
        ring
      exact hd1.add hd2
    have hf_cont : ContinuousOn f (Set.uIcc 9 M) := by
      intro t ht
      have ht_ne : Real.sqrt t ≠ 0 := by
        rw [Set.uIcc_of_le hM9.le] at ht
        exact (Real.sqrt_pos.2 (by linarith [ht.1])).ne'
      exact ContinuousAt.continuousWithinAt (by fun_prop (disch := exact ht_ne))
    have hf_int : IntervalIntegrable f MeasureTheory.volume 9 M :=
      hf_cont.intervalIntegrable
    have hftc : ∫ t in (9 : ℝ)..M, f t = F M - F 9 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hf_int
    have hpw : ∀ t ∈ Set.Icc (9 : ℝ) M, (largeStepCount η n t : ℝ) ≤ f t := by
      intro t ht
      have ht8 : 8 < t := by linarith [ht.1]
      have hlem := largeStepCount_le_log_quadRate η hn ht8
      have hs_ge3 : 3 ≤ Real.sqrt t := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
        exact Real.sqrt_le_sqrt (by linarith [ht.1])
      have hs_pos : 0 < Real.sqrt t := by linarith
      have hden_ge : Real.sqrt t / 3 ≤ Real.sqrt t - 2 := by linarith
      have hfrac_le : 8 * (n : ℝ) / (Real.sqrt t - 2) ≤ 24 * (n : ℝ) / Real.sqrt t := by
        have h1 : 8 * (n : ℝ) / (Real.sqrt t - 2) ≤ 8 * (n : ℝ) / (Real.sqrt t / 3) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
        have h2 : 8 * (n : ℝ) / (Real.sqrt t / 3) = 24 * (n : ℝ) / Real.sqrt t := by
          field_simp [hs_pos.ne']; ring
        linarith
      have hC_ge : Real.log (quadRate η n) + 2 * Real.log (6 * (n : ℝ)) ≤ C := le_max_right _ _
      dsimp only [f]
      linarith
    have hint2_le : ∫ t in (9 : ℝ)..M, (largeStepCount η n t : ℝ) ≤ F M - F 9 := by
      rw [← hftc]
      exact intervalIntegral.integral_mono_on hM9.le hint_9M hf_int hpw
    have hF_bound : F M - F 9 ≤ C * M + 48 * (n : ℝ) * Real.sqrt M := by
      dsimp only [F]
      have h9_sqrt : Real.sqrt 9 = 3 := by
        rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h9_sqrt]
      have hn_nn : (0 : ℝ) ≤ (n : ℝ) := by positivity
      nlinarith [hC_nn, hn_nn]
    linarith

/-- Universal-constant asymptotic stepsize-sum bound: if `η` is positive and
`quadRate η n = O(1)`, then eventually
`stepSum η 1 n ≤ 48 * (n * √(stepMax η n) + stepMax η n * log n + n)`. -/
theorem stepSum_eventually_le_universal_of_quadRate_isBigO {η : ℕ → ℝ} (hη : IsPosSchedule η)
    (hQ : (fun n : ℕ ↦ quadRate η n) =O[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ))) :
    ∀ᶠ n : ℕ in Filter.atTop,
      stepSum η 1 n ≤
        48 * ((n : ℝ) * Real.sqrt (stepMax η n) +
          stepMax η n * Real.log (n : ℝ) + (n : ℝ)) := by
  obtain ⟨B, hB⟩ := hQ.bound
  rw [Filter.eventually_atTop] at hB ⊢
  obtain ⟨N₀, hN₀⟩ := hB
  let B' : ℝ := max 1 B
  have hB'_ge1 : 1 ≤ B' := le_max_left _ _
  have hB'_pos : 0 < B' := lt_of_lt_of_le zero_lt_one hB'_ge1
  refine ⟨max N₀ (max 2 (Nat.ceil (Real.exp B'))), fun n hn ↦ ?_⟩
  have hn0 : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 2 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
  have hn_exp : Nat.ceil (Real.exp B') ≤ n :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
  have hn1 : 1 ≤ n := by omega
  have hqn_pos : 0 < quadRate η n := quadRate_pos η n
  have hqn_le : quadRate η n ≤ B' := by
    have hbn := hN₀ n hn0
    rw [Real.norm_of_nonneg hqn_pos.le, norm_one, mul_one] at hbn
    exact hbn.trans (le_max_right _ _)
  have hexp_le : Real.exp B' ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn_exp)
  have hB'_le_log : B' ≤ Real.log (n : ℝ) := by
    have := Real.log_le_log (Real.exp_pos B') hexp_le
    rwa [Real.log_exp] at this
  have hlogQ_le : Real.log (quadRate η n) ≤ Real.log (n : ℝ) := by
    have h1 : Real.log (quadRate η n) ≤ Real.log B' := Real.log_le_log hqn_pos hqn_le
    have h2 : Real.log B' ≤ B' := by linarith [Real.log_le_sub_one_of_pos hB'_pos]
    exact h1.trans (h2.trans hB'_le_log)
  have hlog2_le : Real.log 2 ≤ Real.log (n : ℝ) :=
    Real.log_le_log zero_lt_two (by exact_mod_cast hn2)
  have hlog6_le : Real.log 6 ≤ 3 * Real.log (n : ℝ) := by
    have h1 : Real.log 6 ≤ Real.log (2 ^ 3) := Real.log_le_log (by norm_num) (by norm_num)
    rw [Real.log_pow] at h1
    norm_num at h1
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hlog6n_le : Real.log (6 * (n : ℝ)) ≤ 4 * Real.log (n : ℝ) := by
    rw [Real.log_mul (by norm_num) hn_pos.ne']
    linarith
  have hlog_nn : 0 ≤ Real.log (n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hC_le : max 0 (Real.log (quadRate η n) + 2 * Real.log (6 * (n : ℝ))) ≤
      9 * Real.log (n : ℝ) :=
    max_le (by positivity) (by linarith)
  have hM_nn : 0 ≤ stepMax η n := stepMax_nonneg hη n
  have hexp := stepSum_le_explicit hη hn1
  have hC_mul : max 0 (Real.log (quadRate η n) + 2 * Real.log (6 * (n : ℝ))) * stepMax η n ≤
      9 * (stepMax η n * Real.log (n : ℝ)) := by
    have := mul_le_mul_of_nonneg_right hC_le hM_nn
    linarith
  have hsqrt_nn : 0 ≤ Real.sqrt (stepMax η n) := Real.sqrt_nonneg _
  nlinarith [mul_nonneg hM_nn hlog_nn, mul_nonneg hn_pos.le hsqrt_nn]

/-- Schedule-dependent stepsize-sum bound for all `n ≥ 1`: for every positive stepsize schedule
`η` satisfying `quadRate η n = O(1)`, there exists a constant `c > 0` (depending on `η`) such that
for all `n ≥ 1`, `stepSum η 1 n ≤ c * (n * √(stepMax η n) + stepMax η n * log n + n)`. -/
theorem exists_const_stepSum_le_of_quadRate_isBigO {η : ℕ → ℝ} (hη : IsPosSchedule η)
    (hQ : (fun n : ℕ ↦ quadRate η n) =O[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ))) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
      stepSum η 1 n ≤
        c * ((n : ℝ) * Real.sqrt (stepMax η n) +
          stepMax η n * Real.log (n : ℝ) + (n : ℝ)) := by
  have hev := stepSum_eventually_le_universal_of_quadRate_isBigO hη hQ
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₀, hN₀⟩ := hev
  let c : ℝ := max 48 (Finset.sum (Finset.Icc 1 N₀) η)
  have hc_pos : 0 < c := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨c, hc_pos, fun n hn ↦ ?_⟩
  rcases le_or_gt N₀ n with hn_ge | hn_lt
  · have h1 := hN₀ n hn_ge
    have hden_nn : 0 ≤ (n : ℝ) * Real.sqrt (stepMax η n) +
        stepMax η n * Real.log (n : ℝ) + (n : ℝ) := by
      have hM_nn : 0 ≤ stepMax η n := stepMax_nonneg hη n
      have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
      positivity
    have hc48 : (48 : ℝ) ≤ c := le_max_left _ _
    exact h1.trans (mul_le_mul_of_nonneg_right hc48 hden_nn)
  · have hsum_le : stepSum η 1 n ≤ c := by
      rw [stepSum_def]
      have hsub : ∑ k ∈ Finset.Icc 1 n, η k ≤ ∑ k ∈ Finset.Icc 1 N₀, η k :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hn_lt.le)
          fun k hk _ ↦ (hη k (Finset.mem_Icc.1 hk).1).le
      exact hsub.trans (le_max_right _ _)
    have hM_nn : 0 ≤ stepMax η n := stepMax_nonneg hη n
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
    have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hden_ge1 : 1 ≤ (n : ℝ) * Real.sqrt (stepMax η n) +
        stepMax η n * Real.log (n : ℝ) + (n : ℝ) := by
      have : 0 ≤ (n : ℝ) * Real.sqrt (stepMax η n) + stepMax η n * Real.log (n : ℝ) := by
        positivity
      linarith
    calc stepSum η 1 n ≤ c := hsum_le
      _ = c * 1 := (mul_one c).symm
      _ ≤ c * ((n : ℝ) * Real.sqrt (stepMax η n) +
          stepMax η n * Real.log (n : ℝ) + (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hden_ge1 hc_pos.le

/-- Asymptotic `IsBigO` formulation of the stepsize-sum bound: if `η` is positive and
`quadRate η n = O(1)`, then `stepSum η 1 n = O(n * √(stepMax η n) + stepMax η n * log n + n)`. -/
theorem stepSum_isBigO_of_quadRate_isBigO {η : ℕ → ℝ} (hη : IsPosSchedule η)
    (hQ : (fun n : ℕ ↦ quadRate η n) =O[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ))) :
    (fun n : ℕ ↦ stepSum η 1 n) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) * Real.sqrt (stepMax η n) +
        stepMax η n * Real.log (n : ℝ) + (n : ℝ)) := by
  refine Asymptotics.isBigO_iff.2 ⟨48, ?_⟩
  refine (stepSum_eventually_le_universal_of_quadRate_isBigO hη hQ).and
    (Filter.eventually_ge_atTop 1) |>.mono fun n ⟨hle, hn1⟩ ↦ ?_
  have hM_nn : 0 ≤ stepMax η n := stepMax_nonneg hη n
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
  have hsum_nn : 0 ≤ stepSum η 1 n := stepSum_nonneg hη le_rfl n
  have hden_nn : 0 ≤ (n : ℝ) * Real.sqrt (stepMax η n) +
      stepMax η n * Real.log (n : ℝ) + (n : ℝ) := by positivity
  rwa [Real.norm_of_nonneg hsum_nn, Real.norm_of_nonneg hden_nn]

/-- Counterexample for the uniform-constant stepsize-sum bound on `n ≥ 2`:
no universal constant `c > 0` independent of `η` satisfies
`stepSum η 1 n ≤ c * (n * √(stepMax η n) + stepMax η n * log n + n)` even restricted to `n ≥ 2`
over all positive schedules `η` with `quadRate η n = O(1)`. -/
theorem not_exists_universal_const_stepSum_le_two_le :
    ¬ ∃ c : ℝ, 0 < c ∧
      ∀ (η : ℕ → ℝ), IsPosSchedule η →
        (fun n : ℕ ↦ quadRate η n) =O[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) →
        ∀ n : ℕ, 2 ≤ n →
          stepSum η 1 n ≤
            c * ((n : ℝ) * Real.sqrt (stepMax η n) +
              stepMax η n * Real.log (n : ℝ) + (n : ℝ)) := by
  rintro ⟨c, hc_pos, hbound⟩
  let N : ℕ := max 2 (Nat.ceil (64 * c ^ 2 + 1))
  have hN2 : 2 ≤ N := le_max_left _ _
  have hN_ge : 64 * c ^ 2 + 1 ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hlogN_lt : 2 * c * Real.log (N : ℝ) < (N : ℝ) := by
    have hsqrt_log : Real.log (N : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
      have h1 : Real.log (Real.sqrt (N : ℝ)) ≤ Real.sqrt (N : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hN_pos)
      have h2 : Real.log (N : ℝ) = 2 * Real.log (Real.sqrt (N : ℝ)) := by
        nth_rw 1 [← Real.sq_sqrt hN_pos.le]
        rw [Real.log_pow]
        norm_num
      linarith
    have h4c : 4 * c < Real.sqrt (N : ℝ) := by
      have h1 : (4 * c) ^ 2 < (N : ℝ) := by nlinarith
      have h2 : Real.sqrt ((4 * c) ^ 2) < Real.sqrt (N : ℝ) :=
        Real.sqrt_lt_sqrt (by positivity) h1
      rwa [Real.sqrt_sq (by positivity)] at h2
    have hmul : 4 * c * Real.sqrt (N : ℝ) < (N : ℝ) := by
      have h := mul_lt_mul_of_pos_right h4c (Real.sqrt_pos.2 hN_pos)
      rwa [Real.mul_self_sqrt hN_pos.le] at h
    nlinarith [hc_pos]
  let M : ℝ := (4 * c + 4) ^ 2
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  let η : ℕ → ℝ := fun k ↦ if k ≤ N then M else 1
  have hη_pos : IsPosSchedule η := by
    intro k _; dsimp only [η]; split_ifs <;> [exact hM_pos; exact zero_lt_one]
  have hη_bigO : (fun n : ℕ ↦ quadRate η n) =O[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
    refine Asymptotics.isBigO_iff.2 ⟨(1 + M) ^ (2 * N), Filter.Eventually.of_forall fun m ↦ ?_⟩
    have hqm_pos : 0 < quadRate η m := quadRate_pos η m
    rw [Real.norm_of_nonneg hqm_pos.le, norm_one, mul_one]
    obtain ⟨lam, hlam_mem, hlam_eq⟩ := exists_mem_Icc_quadPolyFun_eq_quadRate η m
    rw [← hlam_eq, quadPolyFun_def]
    have hlam_le1 : lam ≤ 1 := hlam_mem.2
    have hlam_nn : 0 ≤ lam := hlam_mem.1
    have hfac : ∀ k ∈ Finset.Icc 1 m,
        (1 - η k * lam) ^ 2 ≤ if k ≤ N then (1 + M) ^ 2 else 1 := by
      intro k _
      dsimp only [η]
      split_ifs with hk
      · have h1 : -(1 + M) ≤ 1 - M * lam := by
          have : M * lam ≤ M * 1 := mul_le_mul_of_nonneg_left hlam_le1 hM_pos.le
          linarith
        have h2 : 1 - M * lam ≤ 1 + M := by nlinarith [hM_pos, hlam_nn]
        have habs : |1 - M * lam| ≤ 1 + M := abs_le.2 ⟨h1, h2⟩
        calc (1 - M * lam) ^ 2 = |1 - M * lam| ^ 2 := (sq_abs _).symm
          _ ≤ (1 + M) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
      · have h1 : 0 ≤ 1 - 1 * lam := by linarith
        have h2 : 1 - 1 * lam ≤ 1 := by linarith
        nlinarith
    have hprod_le : ∏ k ∈ Finset.Icc 1 m, (1 - η k * lam) ^ 2 ≤
        ∏ k ∈ Finset.Icc 1 m, (if k ≤ N then (1 + M) ^ 2 else (1 : ℝ)) := by
      have hgen : ∀ s : Finset ℕ,
          (∀ k ∈ s, (1 - η k * lam) ^ 2 ≤ if k ≤ N then (1 + M) ^ 2 else (1 : ℝ)) →
          ∏ k ∈ s, (1 - η k * lam) ^ 2 ≤
            ∏ k ∈ s, (if k ≤ N then (1 + M) ^ 2 else (1 : ℝ)) := by
        intro s hs
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s has ih =>
          rw [Finset.prod_insert has, Finset.prod_insert has]
          have ha := hs a (Finset.mem_insert_self a s)
          have hs' := ih fun k hk ↦ hs k (Finset.mem_insert_of_mem hk)
          exact mul_le_mul ha hs' (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
      exact hgen (Finset.Icc 1 m) hfac
    have hprod_const : ∏ k ∈ Finset.Icc 1 m, (if k ≤ N then (1 + M) ^ 2 else (1 : ℝ)) ≤
        (1 + M) ^ (2 * N) := by
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
      have hcard : ((Finset.Icc 1 m).filter (fun k ↦ k ≤ N)).card ≤ N := by
        calc ((Finset.Icc 1 m).filter (fun k ↦ k ≤ N)).card
            ≤ (Finset.Icc 1 N).card := Finset.card_le_card fun k hk ↦ by
              simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
              exact ⟨hk.1.1, hk.2⟩
          _ = N := by rw [Nat.card_Icc]; omega
      calc ((1 + M) ^ 2) ^ ((Finset.Icc 1 m).filter (fun k ↦ k ≤ N)).card
          = (1 + M) ^ (2 * ((Finset.Icc 1 m).filter (fun k ↦ k ≤ N)).card) := by rw [← pow_mul]
        _ ≤ (1 + M) ^ (2 * N) := pow_le_pow_right₀ (by linarith) (by omega)
    nlinarith [Finset.prod_nonneg (s := Finset.Icc 1 m) (f := fun k ↦ (1 - η k * lam) ^ 2)
      (fun _ _ ↦ sq_nonneg _)]
  have hcontr := hbound η hη_pos hη_bigO N hN2
  have hsum_N : stepSum η 1 N = (N : ℝ) * M := by
    rw [stepSum_def]
    have heq : ∀ k ∈ Finset.Icc 1 N, η k = M := fun k hk ↦ by
      simp [η, (Finset.mem_Icc.1 hk).2]
    rw [Finset.sum_congr rfl heq, Finset.sum_const, Nat.card_Icc]
    simp [show N + 1 - 1 = N by omega, nsmul_eq_mul]
  have hmax_N : stepMax η N = M := by
    refine le_antisymm ((stepMax_le_iff η (by omega) M).2 fun k hk ↦ ?_) ?_
    · simp [η, (Finset.mem_Icc.1 hk).2]
    · have h1 := le_stepMax (η := η) (n := N) (k := 1) (Finset.mem_Icc.2 ⟨le_rfl, by omega⟩)
      simpa [η, (by omega : 1 ≤ N)] using h1
  have hsqrtM : Real.sqrt M = 4 * c + 4 := Real.sqrt_sq (by positivity)
  rw [hsum_N, hmax_N, hsqrtM] at hcontr
  have hterm1 : c * M * Real.log (N : ℝ) < (1 / 2 : ℝ) * (N : ℝ) * M := by
    have h1 := mul_lt_mul_of_pos_right hlogN_lt hM_pos
    linarith
  have hterm2 : c * ((N : ℝ) * (4 * c + 4) + (N : ℝ)) ≤ (1 / 2 : ℝ) * (N : ℝ) * M := by
    have : c * (4 * c + 5) ≤ (1 / 2 : ℝ) * (4 * c + 4) ^ 2 := by
      have : 0 ≤ 4 * c ^ 2 + 11 * c + 8 := by positivity
      linarith
    have hmul := mul_le_mul_of_nonneg_left this hN_pos.le
    dsimp only [M]; linarith
  linarith

/-- Counterexample for the uniform-constant stepsize-sum bound on `n ≥ 1`:
no universal constant `c > 0` independent of `η` satisfies
`stepSum η 1 n ≤ c * (n * √(stepMax η n) + stepMax η n * log n + n)` for all `n ≥ 1`
over all positive schedules `η` with `quadRate η n = O(1)`. -/
theorem not_exists_universal_const_stepSum_le :
    ¬ ∃ c : ℝ, 0 < c ∧
      ∀ (η : ℕ → ℝ), IsPosSchedule η →
        (fun n : ℕ ↦ quadRate η n) =O[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) →
        ∀ n : ℕ, 1 ≤ n →
          stepSum η 1 n ≤
            c * ((n : ℝ) * Real.sqrt (stepMax η n) +
              stepMax η n * Real.log (n : ℝ) + (n : ℝ)) := by
  rintro ⟨c, hc, h⟩
  exact not_exists_universal_const_stepSum_le_two_le
    ⟨c, hc, fun η hη hQ n hn ↦ h η hη hQ n (by omega)⟩

end SumUpperBound

end Papers.arxiv_2607_02053
