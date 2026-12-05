module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ze-Chun Hu, Renming Song, Li Wang, "Laws of
   the iterated logarithm for the range of once-reinforced random walk on $\mathbb{Z}$",
   arXiv:2610.36790 (v1), https://arxiv.org/abs/2610.36790v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_36790.GeneratingFunctions
public import Papers.arxiv_2610_36790.ChungLower
public import Papers.arxiv_2610_36790.MonotoneInversion

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Chung-Type Law of the Iterated Logarithm for the Range of Once-Reinforced Random Walk

This module establishes the upper Chung bound for the inverse range `S_k`, combines it with the
lower Chung bound to obtain the exact upper limit of `S_k / (k^2 log log k)`, deduces the
Chung-type law of the iterated logarithm for the range `R_n` of a once-reinforced random walk on
`ℤ` with reinforcement parameter `c > 0`, and records the half-line parametrization and constant
identities comparing the two-sided range law with the reflected half-line setting.

Starting from the closed-form trigonometric generating function `Ψ_k(θ)` and the uniform upper
bound on `psiClosedProd c k (μ / k)` for `μ ∈ (0, π)`, we apply Markov's inequality along
geometric subsequences `k_n = ⌊q^n⌋₊` (`q > 1`), use the quartic cosine-logarithm bound and the
first Borel-Cantelli lemma to control `S_{k_n}`, interpolate `k_n ≤ k < k_{n+1}` via pathwise
monotonicity of `S_k`, pass to countable rational/dyadic limits `μ ↑ π`, `A ↓ 2 / π^2`, and
`q ↓ 1`, and invert via monotone range-inverse duality.

## Main declarations

* `Papers.arxiv_2610_36790.IsOnceReinforcedWalk.exists_psiGenFun_le`,
  `Papers.arxiv_2610_36790.IsOnceReinforcedWalk.exists_psiGenFun_uniform_bound`:
  eventual integrability and uniform upper bound on `Ψ_k(μ / k)` for `0 < μ < π`.
* `Papers.arxiv_2610_36790.IsOnceReinforcedWalk.summable_measureReal_invRange_floor_pow_ge`:
  summability of geometric-subsequence upper-deviation probabilities for `S_{⌊q^n⌋₊}` when
  `q > 1`, `0 < μ < π`, and `A > 2 / μ^2`.
* `Papers.arxiv_2610_36790.IsOnceReinforcedWalk.limsup_ereal_invRange_le`,
  `Papers.arxiv_2610_36790.IsOnceReinforcedWalk.limsup_invRange_le`:
  almost-sure upper Chung bound `limsup_{k → ∞} S_k / (k^2 log log k) ≤ 2 / π^2` in `EReal` and
  in `ℝ` with explicit `IsBoundedUnder`.
* `Papers.arxiv_2610_36790.IsOnceReinforcedWalk.limsup_ereal_invRange_eq`,
  `Papers.arxiv_2610_36790.IsOnceReinforcedWalk.limsup_invRange_eq`:
  exact inverse-range Chung law `limsup_{k → ∞} S_k / (k^2 log log k) = 2 / π^2` almost surely.
* `Papers.arxiv_2610_36790.IsOnceReinforcedWalk.chung_lil_range`,
  `Papers.arxiv_2610_36790.IsOnceReinforcedWalk.chung_lil_range_ereal`,
  `Papers.arxiv_2610_36790.IsOnceReinforcedWalk.chung_lil_range_bounded`,
  `Papers.arxiv_2610_36790.chung_lil_range_canonical`:
  Chung-type law of the iterated logarithm `liminf_{n → ∞} R_n / √(n / log log n) = π / √2`
  almost surely in `ℝ` and `EReal`, together with canonical product-space specialization.
* `Papers.arxiv_2610_36790.serletBeta`,
  `Papers.arxiv_2610_36790.one_le_serletBeta_iff`,
  `Papers.arxiv_2610_36790.half_one_sub_eq_inv_one_add_serletBeta`,
  `Papers.arxiv_2610_36790.pi_div_sqrt_two_eq_two_mul_pi_div_sqrt_eight`:
  Serlet half-line parameter dictionary and doubling relation for the Chung constant.

## Source correspondence

* Theorem 1.1, Remark 1.1, Section 3,
  Proposition 3.1 (`\label{pro-3.1}`, Equation `\eqref{pro-3.1-a}`), Section 3.2, and Lemma 3.3
  (`\label{lem-3.3}`, Equation `\eqref{3.1}`) of
  `arXiv:2610.36790v1`, proved under standard Lean axioms.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2610_36790

/-! ### 1. Uniform upper bound for the trigonometric generating function -/

section UniformPsiBound

/-- For any once-reinforced random walk with parameter `c > 0` and any `μ ∈ (0, π)`, there exist
`k₀ ≥ 1` and `C > 0` such that for all `k ≥ k₀`, `μ / k` lies in the admissible trigonometric
regime, `(cos (μ / k))⁻¹ ^ S_k` is integrable, and `Ψ_k(μ / k) ≤ C`. -/
theorem IsOnceReinforcedWalk.exists_psiGenFun_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ}
    (hX : IsOnceReinforcedWalk P c X) {μ : ℝ} (hμ0 : 0 < μ) (hμπ : μ < Real.pi) :
    ∃ k₀ : ℕ, ∃ C : ℝ, 1 ≤ k₀ ∧ 0 < C ∧ ∀ k ≥ k₀,
      0 < μ / (k : ℝ) ∧
      μ / (k : ℝ) < min (Real.pi / (k : ℝ)) (Real.pi / 2) ∧
      c * Real.tan (μ / (k : ℝ)) *
        Real.tan (((k - 1 : ℕ) : ℝ) * (μ / (k : ℝ)) / 2) < 1 ∧
      Integrable (fun ω ↦ (Real.cos (μ / (k : ℝ)))⁻¹ ^ invRange X k ω) P ∧
      psiGenFun P X k (μ / (k : ℝ)) ≤ C := by
  obtain ⟨k₀, hk₀2, C, hC, hbound⟩ :=
    exists_psiClosedProd_uniform_bound hX.pos_param hμ0 hμπ
  refine ⟨k₀, C, by omega, hC, fun k hk ↦ ?_⟩
  obtain ⟨hθ0, hθ1, htan_half, hleC⟩ := hbound k hk
  have hk1 : 1 ≤ k := by omega
  have htan_lt :
      c * Real.tan (μ / (k : ℝ)) *
        Real.tan (((k - 1 : ℕ) : ℝ) * (μ / (k : ℝ)) / 2) < 1 := by linarith
  refine ⟨hθ0, hθ1, htan_lt,
    hX.integrable_sec_pow_invRange hk1 hθ0 hθ1 htan_lt, ?_⟩
  rwa [hX.psiGenFun_eq hk1 hθ0 hθ1 htan_lt]

/-- Eventual well-definedness (integrability) and `BddAbove` uniform bound for the trigonometric
generating function `k ↦ Ψ_k(μ / k)` on `{k | k₀ ≤ k}` for `μ ∈ (0, π)`. -/
theorem IsOnceReinforcedWalk.exists_psiGenFun_uniform_bound
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ}
    (hX : IsOnceReinforcedWalk P c X) {μ : ℝ} (hμ0 : 0 < μ) (hμπ : μ < Real.pi) :
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧
      (∀ k ≥ k₀,
        0 < μ / (k : ℝ) ∧
        μ / (k : ℝ) < min (Real.pi / (k : ℝ)) (Real.pi / 2) ∧
        c * Real.tan (μ / (k : ℝ)) *
          Real.tan (((k - 1 : ℕ) : ℝ) * (μ / (k : ℝ)) / 2) < 1 ∧
        Integrable (fun ω ↦ (Real.cos (μ / (k : ℝ)))⁻¹ ^ invRange X k ω) P) ∧
      BddAbove ((fun k : ℕ ↦ psiGenFun P X k (μ / (k : ℝ))) '' Set.Ici k₀) := by
  obtain ⟨k₀, C, hk₀1, _, hbound⟩ := hX.exists_psiGenFun_le hμ0 hμπ
  refine ⟨k₀, hk₀1, fun k hk ↦ ?_, ⟨C, ?_⟩⟩
  · obtain ⟨h1, h2, h3, h4, _⟩ := hbound k hk
    exact ⟨h1, h2, h3, h4⟩
  · rintro _ ⟨k, hk, rfl⟩
    exact (hbound k hk).2.2.2.2

end UniformPsiBound

/-! ### 2. Geometric-subsequence and iterated-logarithm helpers -/

section GeometricSubsequenceAsymptotics

private lemma ll_pos_of_ge_three_local {x : ℝ} (hx : 3 ≤ x) : 0 < Real.log (Real.log x) := by
  have he_lt : Real.exp 1 < x := Real.exp_one_lt_d9.trans_le (by linarith)
  exact Real.log_pos (by rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) he_lt)

private lemma sq_mul_ll_mono {x y : ℝ} (hx : 3 ≤ x) (hxy : x ≤ y) :
    x ^ 2 * Real.log (Real.log x) ≤ y ^ 2 * Real.log (Real.log y) := by
  have hx_pos : 0 < x := by linarith
  have hll_pos : 0 < Real.log (Real.log x) := ll_pos_of_ge_three_local hx
  have hll : Real.log (Real.log x) ≤ Real.log (Real.log y) :=
    Real.log_le_log (Real.log_pos (by linarith)) (Real.log_le_log hx_pos hxy)
  exact mul_le_mul (sq_le_sq' (by linarith) hxy) hll hll_pos.le (by positivity)

private lemma tendsto_floor_pow_atTop {q : ℝ} (hq : 1 < q) :
    Tendsto (fun n : ℕ ↦ ⌊q ^ n⌋₊) atTop atTop :=
  tendsto_nat_floor_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt hq)

private lemma monotone_floor_pow {q : ℝ} (hq : 1 < q) : Monotone (fun n : ℕ ↦ ⌊q ^ n⌋₊) :=
  fun _ _ hmn ↦ Nat.floor_mono (pow_le_pow_right₀ hq.le hmn)

private lemma tendsto_floor_pow_succ_div {q : ℝ} (hq : 1 < q) :
    Tendsto (fun n : ℕ ↦ (⌊q ^ (n + 1)⌋₊ : ℝ) / (⌊q ^ n⌋₊ : ℝ)) atTop (𝓝 q) := by
  have hq_pos : 0 < q := by linarith
  have hinv_tend : Tendsto (fun n : ℕ ↦ q⁻¹ ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one
      (by rw [abs_of_pos (inv_pos.mpr hq_pos)]; exact inv_lt_one_of_one_lt₀ hq)
  have hlo : Tendsto (fun n : ℕ ↦ q - q⁻¹ ^ n) atTop (𝓝 q) := by
    simpa using tendsto_const_nhds.sub hinv_tend
  have hhi : Tendsto (fun n : ℕ ↦ q / (1 - q⁻¹ ^ n)) atTop (𝓝 q) := by
    have hden : Tendsto (fun n : ℕ ↦ 1 - q⁻¹ ^ n) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hinv_tend
    rw [sub_zero] at hden
    simpa [div_eq_mul_inv] using (hden.inv₀ one_ne_zero).const_mul q
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt hq).eventually_gt_atTop 1] with n hn1
    have hqn_pos : 0 < q ^ n := by positivity
    have hkn_le : (⌊q ^ n⌋₊ : ℝ) ≤ q ^ n := Nat.floor_le hqn_pos.le
    have hkn1_gt : q ^ (n + 1) - 1 ≤ (⌊q ^ (n + 1)⌋₊ : ℝ) :=
      (Nat.sub_one_lt_floor (q ^ (n + 1))).le
    have hkn_pos : (0 : ℝ) < (⌊q ^ n⌋₊ : ℝ) := by
      exact_mod_cast (Nat.le_floor (by exact_mod_cast hn1.le) : 1 ≤ ⌊q ^ n⌋₊)
    have hnum_nn : 0 ≤ q ^ (n + 1) - 1 := by linarith [one_le_pow₀ hq.le (n := n + 1)]
    calc q - q⁻¹ ^ n = (q ^ (n + 1) - 1) / q ^ n := by rw [inv_pow, pow_succ]; field_simp
      _ ≤ (q ^ (n + 1) - 1) / (⌊q ^ n⌋₊ : ℝ) := div_le_div_of_nonneg_left hnum_nn hkn_pos hkn_le
      _ ≤ (⌊q ^ (n + 1)⌋₊ : ℝ) / (⌊q ^ n⌋₊ : ℝ) := div_le_div_of_nonneg_right hkn1_gt hkn_pos.le
  · filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt hq).eventually_gt_atTop 1] with n hn1
    have hqn_pos : 0 < q ^ n := by positivity
    have hqm1_pos : 0 < q ^ n - 1 := by linarith
    have hkn_ge : q ^ n - 1 ≤ (⌊q ^ n⌋₊ : ℝ) := (Nat.sub_one_lt_floor (q ^ n)).le
    have hkn1_le : (⌊q ^ (n + 1)⌋₊ : ℝ) ≤ q ^ (n + 1) := Nat.floor_le (by positivity)
    have hkn_pos : 0 < (⌊q ^ n⌋₊ : ℝ) := by linarith
    calc (⌊q ^ (n + 1)⌋₊ : ℝ) / (⌊q ^ n⌋₊ : ℝ)
        ≤ q ^ (n + 1) / (⌊q ^ n⌋₊ : ℝ) := div_le_div_of_nonneg_right hkn1_le hkn_pos.le
      _ ≤ q ^ (n + 1) / (q ^ n - 1) := div_le_div_of_nonneg_left (by positivity) hqm1_pos hkn_ge
      _ = q / (1 - q⁻¹ ^ n) := by
          rw [inv_pow, pow_succ]
          have h1 : 1 - (q ^ n)⁻¹ ≠ 0 := fun h0 ↦ by
            linarith [inv_eq_one.mp (by linarith : (q ^ n)⁻¹ = 1)]
          field_simp [hqn_pos.ne', hqm1_pos.ne', h1]

private lemma tendsto_log_floor_pow_div {q : ℝ} (hq : 1 < q) :
    Tendsto (fun n : ℕ ↦ Real.log (⌊q ^ n⌋₊ : ℝ) / ((n : ℝ) * Real.log q)) atTop (𝓝 1) := by
  have hlogq : 0 < Real.log q := Real.log_pos hq
  have hlo : Tendsto (fun n : ℕ ↦ 1 - Real.log 2 / ((n : ℝ) * Real.log q)) atTop (𝓝 1) := by
    have hden := tendsto_natCast_atTop_atTop.atTop_mul_const hlogq
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hden)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1,
      (tendsto_pow_atTop_atTop_of_one_lt hq).eventually_ge_atTop 2] with n hn1 hqn2
    have hden_pos : 0 < (n : ℝ) * Real.log q := mul_pos (Nat.cast_pos.mpr hn1) hlogq
    have hkn_ge : q ^ n / 2 ≤ (⌊q ^ n⌋₊ : ℝ) := by linarith [Nat.sub_one_lt_floor (q ^ n)]
    have hlog_ge : (n : ℝ) * Real.log q - Real.log 2 ≤ Real.log (⌊q ^ n⌋₊ : ℝ) := by
      simpa [Real.log_div (by positivity : q ^ n ≠ 0) two_ne_zero, Real.log_pow] using
        Real.log_le_log (by linarith) hkn_ge
    calc 1 - Real.log 2 / ((n : ℝ) * Real.log q)
        = ((n : ℝ) * Real.log q - Real.log 2) / ((n : ℝ) * Real.log q) := by field_simp
      _ ≤ Real.log (⌊q ^ n⌋₊ : ℝ) / ((n : ℝ) * Real.log q) :=
          div_le_div_of_nonneg_right hlog_ge hden_pos.le
  · filter_upwards [eventually_ge_atTop 1] with n hn1
    have hden_pos : 0 < (n : ℝ) * Real.log q := mul_pos (Nat.cast_pos.mpr hn1) hlogq
    have hkn_pos : (0 : ℝ) < (⌊q ^ n⌋₊ : ℝ) := by
      have h1 : (1 : ℝ) ≤ q ^ n := one_le_pow₀ hq.le
      exact_mod_cast (Nat.le_floor (by exact_mod_cast h1) : 1 ≤ ⌊q ^ n⌋₊)
    have hlog_le : Real.log (⌊q ^ n⌋₊ : ℝ) ≤ (n : ℝ) * Real.log q := by
      simpa [Real.log_pow] using Real.log_le_log hkn_pos (Nat.floor_le (by positivity))
    exact (div_le_one hden_pos).mpr hlog_le

private lemma tendsto_ll_floor_pow_div_log {q : ℝ} (hq : 1 < q) :
    Tendsto (fun n : ℕ ↦ Real.log (Real.log (⌊q ^ n⌋₊ : ℝ)) / Real.log (n : ℝ))
      atTop (𝓝 1) := by
  have hlogq : 0 < Real.log q := Real.log_pos hq
  let r : ℕ → ℝ := fun n ↦ Real.log (⌊q ^ n⌋₊ : ℝ) / ((n : ℝ) * Real.log q)
  have hr_tend : Tendsto r atTop (𝓝 1) := tendsto_log_floor_pow_div hq
  have hlog_r : Tendsto (fun n : ℕ ↦ Real.log (r n)) atTop (𝓝 0) := by
    rw [← Real.log_one]; exact (Real.continuousAt_log one_ne_zero).tendsto.comp hr_tend
  have hnum : Tendsto (fun n : ℕ ↦ Real.log (Real.log q) + Real.log (r n)) atTop
      (𝓝 (Real.log (Real.log q))) := by simpa using tendsto_const_nhds.add hlog_r
  have hlog_top := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hmain : Tendsto
      (fun n : ℕ ↦ 1 + (Real.log (Real.log q) + Real.log (r n)) / Real.log (n : ℝ))
      atTop (𝓝 1) := by simpa using tendsto_const_nhds.add (hnum.div_atTop hlog_top)
  refine hmain.congr' ?_
  filter_upwards [eventually_ge_atTop 2,
      (tendsto_order.mp hr_tend).1 (1 / 2) (by norm_num)] with n hn2 hr_pos
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
  have hrn_pos : 0 < r n := by linarith
  have hid : Real.log (⌊q ^ n⌋₊ : ℝ) = (n : ℝ) * Real.log q * r n := by
    dsimp only [r]; field_simp [(mul_pos hn_pos hlogq).ne']
  rw [hid, Real.log_mul (mul_pos hn_pos hlogq).ne' hrn_pos.ne',
    Real.log_mul hn_pos.ne' hlogq.ne']
  field_simp [hlogn_pos.ne']; ring

private lemma tendsto_log_succ_div_log :
    Tendsto (fun n : ℕ ↦ Real.log ((n + 1 : ℕ) : ℝ) / Real.log (n : ℝ)) atTop (𝓝 1) := by
  have hlog_top := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hhi : Tendsto (fun n : ℕ ↦ 1 + Real.log 2 / Real.log (n : ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hlog_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn2
    have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    rw [one_le_div (Real.log_pos hn_gt1)]
    exact Real.log_le_log (by linarith) (by exact_mod_cast Nat.le_succ n)
  · filter_upwards [eventually_ge_atTop 2] with n hn2
    have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
    have hle2 : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ 2 * n)
    calc Real.log ((n + 1 : ℕ) : ℝ) / Real.log (n : ℝ)
        ≤ Real.log (2 * (n : ℝ)) / Real.log (n : ℝ) :=
          div_le_div_of_nonneg_right (Real.log_le_log (by positivity) hle2) hlogn_pos.le
      _ = 1 + Real.log 2 / Real.log (n : ℝ) := by
          rw [Real.log_mul two_ne_zero (by linarith)]; field_simp [hlogn_pos.ne']; ring

private lemma tendsto_ll_floor_pow_succ_div {q : ℝ} (hq : 1 < q) :
    Tendsto (fun n : ℕ ↦
      Real.log (Real.log (⌊q ^ (n + 1)⌋₊ : ℝ)) / Real.log (Real.log (⌊q ^ n⌋₊ : ℝ)))
      atTop (𝓝 1) := by
  have h1 := (tendsto_ll_floor_pow_div_log hq).comp (tendsto_add_atTop_nat 1)
  have h3 : Tendsto (fun n : ℕ ↦ (Real.log (Real.log (⌊q ^ n⌋₊ : ℝ)) / Real.log (n : ℝ))⁻¹)
      atTop (𝓝 1) := by simpa using (tendsto_ll_floor_pow_div_log hq).inv₀ one_ne_zero
  have hprod : Tendsto (fun n : ℕ ↦
      (Real.log (Real.log (⌊q ^ (n + 1)⌋₊ : ℝ)) / Real.log ((n + 1 : ℕ) : ℝ)) *
        (Real.log ((n + 1 : ℕ) : ℝ) / Real.log (n : ℝ)) *
        (Real.log (Real.log (⌊q ^ n⌋₊ : ℝ)) / Real.log (n : ℝ))⁻¹) atTop (𝓝 1) := by
    simpa using (h1.mul tendsto_log_succ_div_log).mul h3
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 2,
      (tendsto_floor_pow_atTop hq).eventually_ge_atTop 3] with n hn2 hkn3
  have hlogn : Real.log (n : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
  have hlogn1 : Real.log ((n + 1 : ℕ) : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (by omega : 1 < n + 1))).ne'
  have hll_pos : Real.log (Real.log (⌊q ^ n⌋₊ : ℝ)) ≠ 0 :=
    (ll_pos_of_ge_three_local (by exact_mod_cast hkn3)).ne'
  field_simp [hlogn, hlogn1, hll_pos]

private noncomputable def geomBlockIdx (q : ℝ) (k : ℕ) : ℕ :=
  sInf {m : ℕ | k < ⌊q ^ m⌋₊} - 1

private lemma geomBlockIdx_spec {q : ℝ} (hq : 1 < q) {k : ℕ} (hk : 1 ≤ k) :
    ⌊q ^ geomBlockIdx q k⌋₊ ≤ k ∧ k < ⌊q ^ (geomBlockIdx q k + 1)⌋₊ := by
  let S : Set ℕ := {m : ℕ | k < ⌊q ^ m⌋₊}
  have hne : S.Nonempty := ((tendsto_floor_pow_atTop hq).eventually_gt_atTop k).exists
  have hm_mem : sInf S ∈ S := Nat.sInf_mem hne
  have h0_not : (0 : ℕ) ∉ S := by
    simp only [S, Set.mem_ofPred_eq, pow_zero, Nat.floor_one, not_lt]; exact hk
  have hm_pos : 1 ≤ sInf S := by
    by_contra hlt; exact h0_not ((by omega : sInf S = 0) ▸ hm_mem)
  have hprev_not : geomBlockIdx q k ∉ S := fun hmem ↦ by
    have := Nat.sInf_le hmem; dsimp only [geomBlockIdx, S] at this hm_pos; omega
  exact ⟨not_lt.mp hprev_not, Nat.sub_add_cancel hm_pos ▸ hm_mem⟩

private lemma tendsto_geomBlockIdx_atTop {q : ℝ} (hq : 1 < q) :
    Tendsto (geomBlockIdx q) atTop atTop := by
  rw [tendsto_atTop_atTop]; intro N
  refine ⟨max 1 ⌊q ^ N⌋₊, fun k hk ↦ ?_⟩
  have hlt := (geomBlockIdx_spec hq ((le_max_left _ _).trans hk)).2
  have hkN : ⌊q ^ N⌋₊ ≤ k := (le_max_right _ _).trans hk
  by_contra hnot
  have hmono : ⌊q ^ (geomBlockIdx q k + 1)⌋₊ ≤ ⌊q ^ N⌋₊ := monotone_floor_pow hq (by omega)
  omega

end GeometricSubsequenceAsymptotics

/-! ### 3. Upper Chung bound for the inverse range -/

section ChungUpperBound

private lemma ereal_le_coe_of_forall_pos_local {e : EReal} {L : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → e ≤ ((L + ε : ℝ) : EReal)) : e ≤ (L : EReal) := by
  induction e using EReal.rec with
  | bot => exact bot_le
  | coe r =>
    exact EReal.coe_le_coe_iff.mpr
      (le_of_forall_pos_le_add fun ε hε ↦ EReal.coe_le_coe_iff.mp (h ε hε))
  | top => exact absurd (h 1 one_pos) (not_le_of_gt (EReal.coe_lt_top _))

/-- Summability of the upper-tail probabilities `ℙ(S_{k_n} ≥ A k_n^2 log n)` along the geometric
subsequence `k_n = ⌊q^n⌋₊` for `q > 1`, `μ ∈ (0, π)`, and `A > 2 / μ^2`. -/
theorem IsOnceReinforcedWalk.summable_measureReal_invRange_floor_pow_ge
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ}
    (hX : IsOnceReinforcedWalk P c X) {q μ A : ℝ}
    (hq : 1 < q) (hμ0 : 0 < μ) (hμπ : μ < Real.pi) (hA : 2 / μ ^ 2 < A) :
    Summable (fun n : ℕ ↦ P.real
      {ω | A * (⌊q ^ n⌋₊ : ℝ) ^ 2 * Real.log (n : ℝ) ≤ (invRange X ⌊q ^ n⌋₊ ω : ℝ)}) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  obtain ⟨k₀, C, hk₀1, hC_pos, hpsi⟩ := hX.exists_psiGenFun_le hμ0 hμπ
  have hA_pos : 0 < A := lt_trans (by positivity) hA
  have hexp_gt : 1 < A * μ ^ 2 / 2 := by
    linarith [(div_lt_iff₀ (sq_pos_of_pos hμ0)).mp hA]
  have hsum_dom : Summable (fun n : ℕ ↦ C * (n : ℝ) ^ (-(A * μ ^ 2 / 2))) :=
    (Real.summable_nat_rpow.mpr (by linarith)).mul_left C
  have hev : ∀ᶠ n : ℕ in atTop,
      P.real {ω | A * (⌊q ^ n⌋₊ : ℝ) ^ 2 * Real.log (n : ℝ) ≤ (invRange X ⌊q ^ n⌋₊ ω : ℝ)} ≤
        C * (n : ℝ) ^ (-(A * μ ^ 2 / 2)) := by
    obtain ⟨k₁, hk₁⟩ := exists_nat_ge μ
    filter_upwards [eventually_ge_atTop 2,
      (tendsto_floor_pow_atTop hq).eventually_ge_atTop (max k₀ k₁)] with n hn2 hkn
    set kn : ℕ := ⌊q ^ n⌋₊
    have hkn_k0 : k₀ ≤ kn := (le_max_left _ _).trans hkn
    have hkn_pos : (0 : ℝ) < (kn : ℝ) := Nat.cast_pos.mpr (hk₀1.trans hkn_k0)
    obtain ⟨hθ0, hθ1, _, hint, hpsi_le⟩ := hpsi kn hkn_k0
    set θ : ℝ := μ / (kn : ℝ)
    have hθ_le_one : |θ| ≤ 1 := by
      rw [abs_of_pos hθ0]
      exact (div_le_one hkn_pos).mpr (hk₁.trans (Nat.cast_le.mpr ((le_max_right _ _).trans hkn)))
    have hcos_pos : 0 < Real.cos θ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], (lt_min_iff.mp hθ1).2⟩
    have hr_ge_one : 1 ≤ (Real.cos θ)⁻¹ := one_le_inv₀ hcos_pos |>.mpr (Real.cos_le_one θ)
    have hr_pos : 0 < (Real.cos θ)⁻¹ := inv_pos.mpr hcos_pos
    set t : ℝ := A * (kn : ℝ) ^ 2 * Real.log (n : ℝ)
    have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
    have ht_nn : 0 ≤ t := by dsimp only [t]; positivity
    let E : Set Ω := {ω | t ≤ (invRange X kn ω : ℝ)}
    let F : Set Ω := {ω | ((Real.cos θ)⁻¹) ^ t ≤ ((Real.cos θ)⁻¹) ^ invRange X kn ω}
    have hEF : E ⊆ F := fun ω hω ↦ by
      change t ≤ (invRange X kn ω : ℝ) at hω
      change ((Real.cos θ)⁻¹) ^ t ≤ ((Real.cos θ)⁻¹) ^ invRange X kn ω
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hr_ge_one hω
    have hmeas_le : ((Real.cos θ)⁻¹) ^ t * P.real E ≤ C :=
      (mul_le_mul_of_nonneg_left (measureReal_mono hEF) (Real.rpow_nonneg hr_pos.le t)).trans <|
        (mul_meas_ge_le_integral_of_nonneg
          (Filter.Eventually.of_forall fun _ ↦ by positivity) hint _).trans
          ((psiGenFun_def P X kn θ).symm ▸ hpsi_le)
    have hrpow_inv : (((Real.cos θ)⁻¹) ^ t)⁻¹ = Real.exp (t * Real.log (Real.cos θ)) := by
      rw [Real.rpow_def_of_pos hr_pos, Real.log_inv, neg_mul, Real.exp_neg, inv_inv, mul_comm]
    have hlog_cos : t * Real.log (Real.cos θ) ≤ -(A * μ ^ 2 / 2) * Real.log (n : ℝ) := by
      calc t * Real.log (Real.cos θ)
          ≤ t * (-θ ^ 2 / 2) := mul_le_mul_of_nonneg_left (log_cos_bounds hθ_le_one).2 ht_nn
        _ = -(A * μ ^ 2 / 2) * Real.log (n : ℝ) := by dsimp only [t, θ]; field_simp [hkn_pos.ne']
    calc P.real E
        ≤ C * (((Real.cos θ)⁻¹) ^ t)⁻¹ :=
          (le_mul_inv_iff₀' (Real.rpow_pos_of_pos hr_pos t)).mpr hmeas_le
      _ = C * Real.exp (t * Real.log (Real.cos θ)) := by rw [hrpow_inv]
      _ ≤ C * Real.exp (-(A * μ ^ 2 / 2) * Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hlog_cos) hC_pos.le
      _ = C * (n : ℝ) ^ (-(A * μ ^ 2 / 2)) := by
          rw [Real.rpow_def_of_pos hn_pos, mul_comm (Real.log (n : ℝ))]
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  rw [← summable_nat_add_iff N]
  exact Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg)
    (fun m ↦ hN (m + N) (Nat.le_add_left N m)) ((summable_nat_add_iff N).mpr hsum_dom)

private lemma ae_eventually_invRange_floor_pow_lt
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ}
    (hX : IsOnceReinforcedWalk P c X) {q μ A : ℝ}
    (hq : 1 < q) (hμ0 : 0 < μ) (hμπ : μ < Real.pi) (hA : 2 / μ ^ 2 < A) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      (invRange X ⌊q ^ n⌋₊ ω : ℝ) < A * (⌊q ^ n⌋₊ : ℝ) ^ 2 * Real.log (n : ℝ) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let E : ℕ → Set Ω := fun n ↦
    {ω | A * (⌊q ^ n⌋₊ : ℝ) ^ 2 * Real.log (n : ℝ) ≤ (invRange X ⌊q ^ n⌋₊ ω : ℝ)}
  have hsum := hX.summable_measureReal_invRange_floor_pow_ge hq hμ0 hμπ hA
  have htsum_ne_top : (∑' n : ℕ, P (E n)) ≠ ⊤ := by
    have heq : (fun n : ℕ ↦ P (E n)) = fun n : ℕ ↦ ENNReal.ofReal (P.real (E n)) :=
      funext fun n ↦ (ENNReal.ofReal_toReal (measure_ne_top P (E n))).symm
    rw [heq, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsum]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem htsum_ne_top] with ω hω
  exact hω.mono fun _ hn ↦ not_le.mp hn

private lemma limsup_ereal_invRange_floor_pow_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ}
    (hX : IsOnceReinforcedWalk P c X) {q : ℝ} (hq : 1 < q) :
    ∀ᵐ ω ∂P, Filter.limsup
      (fun n : ℕ ↦
        (((invRange X ⌊q ^ n⌋₊ ω : ℝ) /
          ((⌊q ^ n⌋₊ : ℝ) ^ 2 * Real.log (Real.log (⌊q ^ n⌋₊ : ℝ))) : ℝ) : EReal))
      atTop ≤ ((2 / Real.pi ^ 2 : ℝ) : EReal) := by
  have hlog_div : Tendsto
      (fun n : ℕ ↦ Real.log (n : ℝ) / Real.log (Real.log (⌊q ^ n⌋₊ : ℝ))) atTop (𝓝 1) := by
    have hinv := (tendsto_ll_floor_pow_div_log hq).inv₀ one_ne_zero
    rw [inv_one] at hinv
    exact hinv.congr' ((eventually_ge_atTop 2).mono fun _ _ ↦ inv_div _ _)
  have hstep_A : ∀ {μ A : ℝ}, 0 < μ → μ < Real.pi → 2 / μ ^ 2 < A →
      ∀ᵐ ω ∂P, Filter.limsup
        (fun n : ℕ ↦
          (((invRange X ⌊q ^ n⌋₊ ω : ℝ) /
            ((⌊q ^ n⌋₊ : ℝ) ^ 2 * Real.log (Real.log (⌊q ^ n⌋₊ : ℝ))) : ℝ) : EReal))
        atTop ≤ (A : EReal) := by
    intro μ A hμ0 hμπ hA
    have hA_pos : 0 < A := lt_trans (by positivity) hA
    filter_upwards [ae_eventually_invRange_floor_pow_lt hX hq hμ0 hμπ hA] with ω hω
    refine ereal_le_coe_of_forall_pos_local fun ε hε ↦ limsup_le_of_le isCobounded_le_of_bot ?_
    have hratio := (tendsto_order.mp hlog_div).2 (1 + ε / A) (by linarith [div_pos hε hA_pos])
    filter_upwards [hω, hratio, eventually_ge_atTop 2,
      (tendsto_floor_pow_atTop hq).eventually_ge_atTop 3] with n hn_lt hn_rat _ hkn3
    have hkn_pos : (0 : ℝ) < (⌊q ^ n⌋₊ : ℝ) := by exact_mod_cast (by omega : 0 < ⌊q ^ n⌋₊)
    have hll_pos : 0 < Real.log (Real.log (⌊q ^ n⌋₊ : ℝ)) :=
      ll_pos_of_ge_three_local (by exact_mod_cast hkn3)
    refine EReal.coe_le_coe_iff.mpr ?_
    calc (invRange X ⌊q ^ n⌋₊ ω : ℝ) /
          ((⌊q ^ n⌋₊ : ℝ) ^ 2 * Real.log (Real.log (⌊q ^ n⌋₊ : ℝ)))
        ≤ (A * (⌊q ^ n⌋₊ : ℝ) ^ 2 * Real.log (n : ℝ)) /
            ((⌊q ^ n⌋₊ : ℝ) ^ 2 * Real.log (Real.log (⌊q ^ n⌋₊ : ℝ))) :=
          div_le_div_of_nonneg_right hn_lt.le (by positivity)
      _ = A * (Real.log (n : ℝ) / Real.log (Real.log (⌊q ^ n⌋₊ : ℝ))) := by
          field_simp [hkn_pos.ne', hll_pos.ne']
      _ ≤ A * (1 + ε / A) := mul_le_mul_of_nonneg_left hn_rat.le hA_pos.le
      _ = A + ε := by field_simp [hA_pos.ne']
  let μseq : ℕ → ℝ := fun m ↦ Real.pi * (((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ))
  let Aseq : ℕ → ℝ := fun m ↦ 2 / (μseq m) ^ 2 + 1 / ((m + 1 : ℕ) : ℝ)
  have hμ_pos : ∀ m : ℕ, 0 < μseq m := fun m ↦ by
    dsimp only [μseq]; have := Real.pi_pos; positivity
  have hμ_lt : ∀ m : ℕ, μseq m < Real.pi := fun m ↦ by
    dsimp only [μseq]
    have hfrac : (((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)) < 1 :=
      (div_lt_one (by positivity)).mpr (by exact_mod_cast Nat.lt_succ_self (m + 1))
    nlinarith [Real.pi_pos]
  have hA_gt : ∀ m : ℕ, 2 / (μseq m) ^ 2 < Aseq m := fun m ↦ by
    dsimp only [Aseq]; linarith [show (0 : ℝ) < 1 / ((m + 1 : ℕ) : ℝ) by positivity]
  have hμ_tend : Tendsto μseq atTop (𝓝 Real.pi) := by
    have hrat : Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun m : ℕ ↦ (1 : ℝ) - 1 / ((m + 2 : ℕ) : ℝ)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)))
      rw [sub_zero] at h1
      refine h1.congr fun m ↦ ?_
      have hpos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
      push_cast; field_simp [hpos.ne']; ring
    simpa only [μseq, mul_one] using hrat.const_mul Real.pi
  have hA_tend : Tendsto Aseq atTop (𝓝 (2 / Real.pi ^ 2)) := by
    have h1 : Tendsto (fun m : ℕ ↦ 2 / (μseq m) ^ 2) atTop (𝓝 (2 / Real.pi ^ 2)) :=
      tendsto_const_nhds.div (hμ_tend.pow 2) (sq_pos_of_pos Real.pi_pos).ne'
    have h2 : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    simpa only [Aseq, add_zero] using h1.add h2
  filter_upwards [ae_all_iff.mpr fun m ↦ hstep_A (hμ_pos m) (hμ_lt m) (hA_gt m)] with ω hω
  refine ereal_le_coe_of_forall_pos_local fun ε hε ↦ ?_
  obtain ⟨m, hm⟩ := ((tendsto_order.mp hA_tend).2 (2 / Real.pi ^ 2 + ε) (by linarith)).exists
  exact (hω m).trans (EReal.coe_le_coe_iff.mpr hm.le)

private lemma limsup_ereal_invRange_le_mul_sq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ}
    (hX : IsOnceReinforcedWalk P c X) {q : ℝ} (hq : 1 < q) :
    ∀ᵐ ω ∂P, Filter.limsup
      (fun k : ℕ ↦
        (((invRange X k ω : ℝ) / ((k : ℝ) ^ 2 * Real.log (Real.log k)) : ℝ) : EReal))
      atTop ≤ ((q ^ 2 * (2 / Real.pi ^ 2) : ℝ) : EReal) := by
  have hratio_tend : Tendsto (fun n : ℕ ↦
      ((⌊q ^ (n + 1)⌋₊ : ℝ) / (⌊q ^ n⌋₊ : ℝ)) ^ 2 *
        (Real.log (Real.log (⌊q ^ (n + 1)⌋₊ : ℝ)) /
          Real.log (Real.log (⌊q ^ n⌋₊ : ℝ)))) atTop (𝓝 (q ^ 2)) := by
    simpa using ((tendsto_floor_pow_succ_div hq).pow 2).mul (tendsto_ll_floor_pow_succ_div hq)
  filter_upwards [hX.ae_invRange_eq_one_add_sum,
    limsup_ereal_invRange_floor_pow_le hX hq] with ω hsum hsub_sup
  have hinv_mono : ∀ {a b : ℕ}, 1 ≤ a → a ≤ b → invRange X a ω ≤ invRange X b ω := by
    intro a b ha hab; rw [hsum a ha, hsum b (ha.trans hab)]
    exact Nat.add_le_add_left (Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_right hab)) 1
  have hcont : Continuous (fun δ : ℝ ↦ (q ^ 2 + δ) * (2 / Real.pi ^ 2 + δ)) := by fun_prop
  refine ereal_le_coe_of_forall_pos_local fun ε hε ↦ ?_
  have hlim_δ : Tendsto (fun δ : ℝ ↦ (q ^ 2 + δ) * (2 / Real.pi ^ 2 + δ))
      (𝓝[>] 0) (𝓝 (q ^ 2 * (2 / Real.pi ^ 2))) := by
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨δ, hδ_lt, hδ_pos⟩ :=
    (((tendsto_order.mp hlim_δ).2 (q ^ 2 * (2 / Real.pi ^ 2) + ε) (by linarith)).and
      self_mem_nhdsWithin).exists
  have hlt_sub := lt_of_le_of_lt hsub_sup
    (EReal.coe_lt_coe_iff.mpr (by linarith : 2 / Real.pi ^ 2 < 2 / Real.pi ^ 2 + δ))
  have hev_sub : ∀ᶠ n : ℕ in atTop,
      (invRange X ⌊q ^ (n + 1)⌋₊ ω : ℝ) /
        ((⌊q ^ (n + 1)⌋₊ : ℝ) ^ 2 * Real.log (Real.log (⌊q ^ (n + 1)⌋₊ : ℝ))) ≤
      2 / Real.pi ^ 2 + δ :=
    (tendsto_add_atTop_nat 1).eventually
      ((eventually_lt_of_limsup_lt hlt_sub).mono fun _ hm ↦ (EReal.coe_lt_coe_iff.mp hm).le)
  have hev_n := hev_sub.and (((tendsto_order.mp hratio_tend).2 (q ^ 2 + δ) (by linarith)).and
    ((tendsto_floor_pow_atTop hq).eventually_ge_atTop 3))
  refine limsup_le_of_le isCobounded_le_of_bot ?_
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_geomBlockIdx_atTop hq).eventually hev_n] with k hk1 ⟨hsub_n, hrat_n, hkn3⟩
  set n : ℕ := geomBlockIdx q k
  rcases geomBlockIdx_spec hq hk1 with ⟨hkn_le_k, hk_lt_kn1⟩
  have hkn1_ge3 : 3 ≤ ⌊q ^ (n + 1)⌋₊ := hkn3.trans (monotone_floor_pow hq (Nat.le_succ n))
  have hS_le : (invRange X k ω : ℝ) ≤ (invRange X ⌊q ^ (n + 1)⌋₊ ω : ℝ) := by
    exact_mod_cast hinv_mono hk1 hk_lt_kn1.le
  have hll_kn_pos : 0 < Real.log (Real.log (⌊q ^ n⌋₊ : ℝ)) :=
    ll_pos_of_ge_three_local (by exact_mod_cast hkn3)
  have hll_kn1_pos : 0 < Real.log (Real.log (⌊q ^ (n + 1)⌋₊ : ℝ)) :=
    ll_pos_of_ge_three_local (by exact_mod_cast hkn1_ge3)
  have hkn_pos : (0 : ℝ) < (⌊q ^ n⌋₊ : ℝ) := by exact_mod_cast (by omega : 0 < ⌊q ^ n⌋₊)
  have hkn1_pos : (0 : ℝ) < (⌊q ^ (n + 1)⌋₊ : ℝ) := by
    exact_mod_cast (by omega : 0 < ⌊q ^ (n + 1)⌋₊)
  have hden_kn_pos : 0 < (⌊q ^ n⌋₊ : ℝ) ^ 2 * Real.log (Real.log (⌊q ^ n⌋₊ : ℝ)) := by positivity
  have hden_mono := sq_mul_ll_mono (by exact_mod_cast hkn3 : (3 : ℝ) ≤ (⌊q ^ n⌋₊ : ℝ))
    (by exact_mod_cast hkn_le_k : (⌊q ^ n⌋₊ : ℝ) ≤ (k : ℝ))
  refine EReal.coe_le_coe_iff.mpr ?_
  calc (invRange X k ω : ℝ) / ((k : ℝ) ^ 2 * Real.log (Real.log (k : ℝ)))
      ≤ (invRange X ⌊q ^ (n + 1)⌋₊ ω : ℝ) /
          ((⌊q ^ n⌋₊ : ℝ) ^ 2 * Real.log (Real.log (⌊q ^ n⌋₊ : ℝ))) :=
        (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hden_kn_pos hden_mono).trans
          (div_le_div_of_nonneg_right hS_le hden_kn_pos.le)
    _ = (((⌊q ^ (n + 1)⌋₊ : ℝ) / (⌊q ^ n⌋₊ : ℝ)) ^ 2 *
          (Real.log (Real.log (⌊q ^ (n + 1)⌋₊ : ℝ)) / Real.log (Real.log (⌊q ^ n⌋₊ : ℝ)))) *
        ((invRange X ⌊q ^ (n + 1)⌋₊ ω : ℝ) /
          ((⌊q ^ (n + 1)⌋₊ : ℝ) ^ 2 * Real.log (Real.log (⌊q ^ (n + 1)⌋₊ : ℝ)))) := by
        field_simp [hkn_pos.ne', hkn1_pos.ne', hll_kn_pos.ne', hll_kn1_pos.ne']
    _ ≤ (q ^ 2 + δ) * (2 / Real.pi ^ 2 + δ) :=
        mul_le_mul hrat_n.le hsub_n (by positivity) (by positivity)
    _ ≤ q ^ 2 * (2 / Real.pi ^ 2) + ε := hδ_lt.le

/-- Almost-sure upper Chung bound for the inverse range of a once-reinforced random walk in
`EReal`: `limsup_{k → ∞} S_k / (k^2 log log k) ≤ 2 / π^2` almost surely. -/
theorem IsOnceReinforcedWalk.limsup_ereal_invRange_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ}
    (hX : IsOnceReinforcedWalk P c X) :
    ∀ᵐ ω ∂P, Filter.limsup
      (fun k : ℕ ↦
        (((invRange X k ω : ℝ) / ((k : ℝ) ^ 2 * Real.log (Real.log k)) : ℝ) : EReal))
      atTop ≤ ((2 / Real.pi ^ 2 : ℝ) : EReal) := by
  let qseq : ℕ → ℝ := fun m ↦ 1 + 1 / ((m + 1 : ℕ) : ℝ)
  have hq_gt : ∀ m : ℕ, 1 < qseq m := fun m ↦ by
    dsimp only [qseq]; linarith [show (0 : ℝ) < 1 / ((m + 1 : ℕ) : ℝ) by positivity]
  have hq_tend : Tendsto (fun m : ℕ ↦ (qseq m) ^ 2 * (2 / Real.pi ^ 2)) atTop
      (𝓝 (2 / Real.pi ^ 2)) := by
    have h0 : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    have h1 : Tendsto qseq atTop (𝓝 1) := by simpa [qseq] using tendsto_const_nhds.add h0
    simpa using (h1.pow 2).mul_const (2 / Real.pi ^ 2)
  filter_upwards [ae_all_iff.mpr fun m ↦ limsup_ereal_invRange_le_mul_sq hX (hq_gt m)] with ω hω
  refine ereal_le_coe_of_forall_pos_local fun ε hε ↦ ?_
  obtain ⟨m, hm⟩ := ((tendsto_order.mp hq_tend).2 (2 / Real.pi ^ 2 + ε) (by linarith)).exists
  exact (hω m).trans (EReal.coe_le_coe_iff.mpr hm.le)

/-- Almost-sure upper Chung bound for the inverse range of a once-reinforced random walk in `ℝ`:
`S_k / (k^2 log log k)` is almost surely bounded above along `atTop` and its real `limsup` is at
most `2 / π^2`. -/
theorem IsOnceReinforcedWalk.limsup_invRange_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ}
    (hX : IsOnceReinforcedWalk P c X) :
    ∀ᵐ ω ∂P,
      IsBoundedUnder (· ≤ ·) atTop
        (fun k : ℕ ↦ (invRange X k ω : ℝ) / ((k : ℝ) ^ 2 * Real.log (Real.log k))) ∧
      Filter.limsup
        (fun k : ℕ ↦ (invRange X k ω : ℝ) / ((k : ℝ) ^ 2 * Real.log (Real.log k)))
        atTop ≤ 2 / Real.pi ^ 2 := by
  filter_upwards [hX.limsup_ereal_invRange_le] with ω hω
  exact (ereal_limsup_le_coe_iff ((eventually_ge_atTop 3).mono fun k hk3 ↦ div_nonneg
    (Nat.cast_nonneg _) (mul_nonneg (sq_nonneg _)
      (ll_pos_of_ge_three_local (by exact_mod_cast hk3)).le))).mp hω

end ChungUpperBound

/-! ### 4. Chung-type law of the iterated logarithm for the range and half-line comparison -/

section ChungRangeLILAndSerletComparison

/-- Exact almost-sure Chung law for the inverse range in `EReal`:
`limsup_{k → ∞} S_k / (k^2 log log k) = 2 / π^2` almost surely. -/
theorem IsOnceReinforcedWalk.limsup_ereal_invRange_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ}
    (hX : IsOnceReinforcedWalk P c X) :
    ∀ᵐ ω ∂P, Filter.limsup
      (fun k : ℕ ↦
        (((invRange X k ω : ℝ) / ((k : ℝ) ^ 2 * Real.log (Real.log k)) : ℝ) : EReal))
      atTop = ((2 / Real.pi ^ 2 : ℝ) : EReal) := by
  filter_upwards [hX.limsup_ereal_invRange_le, hX.le_limsup_ereal_invRange] with _ hle hge
  exact le_antisymm hle hge

/-- Exact almost-sure Chung law for the inverse range in `ℝ`:
`limsup_{k → ∞} S_k / (k^2 log log k) = 2 / π^2` almost surely. -/
theorem IsOnceReinforcedWalk.limsup_invRange_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ}
    (hX : IsOnceReinforcedWalk P c X) :
    ∀ᵐ ω ∂P, Filter.limsup
      (fun k : ℕ ↦ (invRange X k ω : ℝ) / ((k : ℝ) ^ 2 * Real.log (Real.log k)))
      atTop = 2 / Real.pi ^ 2 := by
  have hbdd := hX.limsup_invRange_le.mono fun _ h ↦ h.1
  filter_upwards [hX.limsup_invRange_le, hX.le_limsup_invRange_of_isBoundedUnder hbdd]
    with _ hle hge
  exact le_antisymm hle.2 hge

private lemma two_div_pi_sq_rpow_neg_half :
    (2 / Real.pi ^ 2) ^ (-(1 / 2 : ℝ)) = Real.pi / Real.sqrt 2 := by
  have hpos : 0 ≤ 2 / Real.pi ^ 2 := by positivity
  rw [Real.rpow_neg hpos, ← Real.inv_rpow hpos, inv_div, ← Real.sqrt_eq_rpow,
    Real.sqrt_div (sq_nonneg _), Real.sqrt_sq Real.pi_pos.le]

/-- Chung-type law of the iterated logarithm for the range `R_n` of a once-reinforced random walk
on `ℤ` with reinforcement parameter `c > 0`: almost surely,
`liminf_{n → ∞} R_n / √(n / log log n) = π / √2`. -/
theorem IsOnceReinforcedWalk.chung_lil_range
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ}
    (hX : IsOnceReinforcedWalk P c X) :
    ∀ᵐ ω ∂P, Filter.liminf
      (fun n : ℕ ↦ (rangeWalk X n ω : ℝ) / Real.sqrt ((n : ℝ) / Real.log (Real.log n)))
      atTop = Real.pi / Real.sqrt 2 := by
  filter_upwards [liminf_rangeWalk_div_sqrt_div_of_limsup_invRange_of_ae
    hX.ae_isNearestNeighborPath (div_pos two_pos (sq_pos_of_pos Real.pi_pos))
    hX.limsup_invRange_eq] with _ hω
  rwa [two_div_pi_sq_rpow_neg_half] at hω

/-- Chung-type law of the iterated logarithm in `EReal` for the range `R_n` of a once-reinforced
random walk on `ℤ` with reinforcement parameter `c > 0`. -/
theorem IsOnceReinforcedWalk.chung_lil_range_ereal
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ}
    (hX : IsOnceReinforcedWalk P c X) :
    ∀ᵐ ω ∂P, Filter.liminf
      (fun n : ℕ ↦
        (((rangeWalk X n ω : ℝ) / Real.sqrt ((n : ℝ) / Real.log (Real.log n)) : ℝ) : EReal))
      atTop = ((Real.pi / Real.sqrt 2 : ℝ) : EReal) := by
  filter_upwards [liminf_ereal_rangeWalk_div_sqrt_div_of_limsup_ereal_invRange_of_ae
    hX.ae_isNearestNeighborPath (div_pos two_pos (sq_pos_of_pos Real.pi_pos))
    hX.limsup_ereal_invRange_eq] with _ hω
  rwa [two_div_pi_sq_rpow_neg_half] at hω

/-- Chung-type law of the iterated logarithm in `ℝ` for the range `R_n`, bundled with explicit
boundedness below and coboundedness below of `R_n / √(n / log log n)` along `atTop`. -/
theorem IsOnceReinforcedWalk.chung_lil_range_bounded
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ}
    (hX : IsOnceReinforcedWalk P c X) :
    ∀ᵐ ω ∂P,
      IsBoundedUnder (· ≥ ·) atTop
        (fun n : ℕ ↦ (rangeWalk X n ω : ℝ) / Real.sqrt ((n : ℝ) / Real.log (Real.log n))) ∧
      IsCoboundedUnder (· ≥ ·) atTop
        (fun n : ℕ ↦ (rangeWalk X n ω : ℝ) / Real.sqrt ((n : ℝ) / Real.log (Real.log n))) ∧
      Filter.liminf
        (fun n : ℕ ↦ (rangeWalk X n ω : ℝ) / Real.sqrt ((n : ℝ) / Real.log (Real.log n)))
        atTop = Real.pi / Real.sqrt 2 := by
  filter_upwards [liminf_rangeWalk_div_sqrt_div_bounded_of_limsup_ereal_invRange_of_ae
    hX.ae_isNearestNeighborPath (div_pos two_pos (sq_pos_of_pos Real.pi_pos))
    hX.limsup_ereal_invRange_eq] with _ ⟨hb, hc, hω⟩
  exact ⟨hb, hc, two_div_pi_sq_rpow_neg_half ▸ hω⟩

/-- Specialization of the Chung-type law of the iterated logarithm to the canonical product-space
once-reinforced random walk `(canonicalORRWMeasure c, canonicalORRWWalk)` for every `c > 0`. -/
theorem chung_lil_range_canonical {c : ℝ} (hc : 0 < c) :
    ∀ᵐ ω ∂canonicalORRWMeasure c, Filter.liminf
      (fun n : ℕ ↦
        (rangeWalk canonicalORRWWalk n ω : ℝ) / Real.sqrt ((n : ℝ) / Real.log (Real.log n)))
      atTop = Real.pi / Real.sqrt 2 :=
  (isOnceReinforcedWalk_canonical hc).chung_lil_range

/-- Serlet's reflected half-line reinforcement parameter `β(r) = (1 + r) / (1 - r)`. -/
noncomputable def serletBeta (r : ℝ) : ℝ := (1 + r) / (1 - r)

theorem serletBeta_def (r : ℝ) : serletBeta r = (1 + r) / (1 - r) := by rfl

@[simp]
theorem serletBeta_apply (r : ℝ) : serletBeta r = (1 + r) / (1 - r) := by rfl

/-- For `r < 1`, the self-attractive regime `r ∈ [0, 1)` corresponds to
`serletBeta r ∈ [1, ∞)`. -/
theorem one_le_serletBeta_iff {r : ℝ} (hr1 : r < 1) : 1 ≤ serletBeta r ↔ 0 ≤ r := by
  rw [serletBeta_def, one_le_div (by linarith)]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Boundary transition probability identity `(1 - r) / 2 = 1 / (1 + serletBeta r)` for `r ≠ 1`,
identifying `serletBeta r` with the boundary parameter `c` in `1 / (1 + c)`. -/
theorem half_one_sub_eq_inv_one_add_serletBeta {r : ℝ} (hr1 : r ≠ 1) :
    (1 - r) / 2 = 1 / (1 + serletBeta r) := by
  have hsub : 1 - r ≠ 0 := sub_ne_zero.mpr hr1.symm
  rw [serletBeta_def]; field_simp [hsub]; ring

/-- Doubling relation `π / √2 = 2 * (π / √8)` between the sharp Chung constant for the two-sided
range on `ℤ` and the sharp Chung constant for the reflected half-line walk on `ℤ_+`. -/
theorem pi_div_sqrt_two_eq_two_mul_pi_div_sqrt_eight :
    Real.pi / Real.sqrt 2 = 2 * (Real.pi / Real.sqrt 8) := by
  have h8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
    rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq two_pos.le]
  have hs2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
  rw [h8]; field_simp [hs2]

end ChungRangeLILAndSerletComparison

end Papers.arxiv_2610_36790
