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

public import Mathlib.MeasureTheory.Measure.WithDensity
public import Papers.arxiv_2610_36790.GeneratingFunctions
public import Papers.arxiv_2610_36790.AnalyticEstimates
public import Papers.arxiv_2610_36790.MonotoneInversion

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Hyperbolic Generating Asymptotics, Lower Inverse-Range Bound, and Tilted Block Deviations

This module establishes the hyperbolic generating-function asymptotics, the almost-sure lower
liminf bound for the inverse range `S_k`, and the exponential change-of-measure concentration
estimates for inverse-range blocks `B_n = S_{k_n} - S_{k_{n-1}}` of a once-reinforced random walk
on `ℤ` with reinforcement parameter `c > 0`, proved unconditionally under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_36790.IsOnceReinforcedWalk.log_phiGenFun_sub_two_mul_log_cosh_isLittleO`,
  `Papers.arxiv_2610_36790.IsOnceReinforcedWalk.log_phiGenFun_add_mul_isLittleO`:
  logarithmic little-`o` asymptotics of the hyperbolic generating function `Φ_k(μ_k / k)`.
* `Papers.arxiv_2610_36790.IsOnceReinforcedWalk.le_liminf_ereal_invRange`,
  `Papers.arxiv_2610_36790.le_liminf_of_coe_le_ereal_liminf`,
  `Papers.arxiv_2610_36790.IsOnceReinforcedWalk.le_liminf_invRange_of_isCoboundedUnder`:
  almost-sure lower `liminf` bound `(c^2 / 2) ≤ liminf_{k → ∞} S_k log log k / k^2` in `EReal`
  and `ℝ`.
* `Papers.arxiv_2610_36790.blockInvRange`, `Papers.arxiv_2610_36790.blockLogMGF`,
  `Papers.arxiv_2610_36790.tiltedBlockMeasure`:
  inverse-range block increments `B_n`, block logarithmic moment-generating function `H_n(μ)`,
  and exponentially tilted block measures `Q_n`.
* `Papers.arxiv_2610_36790.IsOnceReinforcedWalk.ae_blockInvRange_eq_sum`,
  `Papers.arxiv_2610_36790.IsOnceReinforcedWalk.isProbabilityMeasure_tiltedBlockMeasure`,
  `Papers.arxiv_2610_36790.IsOnceReinforcedWalk.blockLogMGF_sub_two_mul_log_cosh_isLittleO`,
  `Papers.arxiv_2610_36790.IsOnceReinforcedWalk.blockLogMGF_add_mul_isLittleO`:
  block increment sum decomposition, probability normalization of `Q_n`, and block logarithmic
  generating asymptotics.
* `Papers.arxiv_2610_36790.IsOnceReinforcedWalk.exists_tiltedBlockMeasure_tail_bounds`,
  `Papers.arxiv_2610_36790.IsOnceReinforcedWalk.tendsto_tiltedBlockMeasure_window_one`,
  `Papers.arxiv_2610_36790.IsOnceReinforcedWalk.mul_tiltedBlockMeasure_real_le_measureReal`:
  exponential tail bounds and concentration under `Q_n`, together with the reverse
  change-of-measure lower bound for `P.real F`.

## Source correspondence

* Section 4, Proposition 4.1 (`\label{pro-4.1}`, Equation `\eqref{pro-4.1-a}`),
  Section 4.2, Lemma 4.3, Section 4.3,
  Lemma 4.4 (`\label{lem-4.4}`, Equations `\eqref{4.2-a}` and `\eqref{4.3}`), Equations
  `\eqref{4.4}` and `\eqref{4.5}`, and Lemma 4.5 (`\label{lem-4.5}`, Equations
  `\eqref{4.6}`–`\eqref{4.16-a}`) of `arXiv:2610.36790v1`, proved under standard Lean axioms.

## Formalization Notes

None.
-/

public section

open Asymptotics Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2610_36790

/-! ### 1. Hyperbolic generating function asymptotics -/

section HyperbolicGenFunAsymptotics

/-- Logarithmic little-`o` asymptotic expansion
`log (phiGenFun P X k (μ_k / k)) = -2 c log (cosh (μ_k / 2)) + o(μ_k)` for a once-reinforced
random walk when `μ_k → ∞` and `μ_k = o(k)`. -/
theorem IsOnceReinforcedWalk.log_phiGenFun_sub_two_mul_log_cosh_isLittleO
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ}
    (hX : IsOnceReinforcedWalk P c X) {μ : ℕ → ℝ}
    (hμ_top : Tendsto μ atTop atTop) (hμ_o : μ =o[atTop] (fun k : ℕ ↦ (k : ℝ))) :
    (fun k : ℕ ↦ Real.log (phiGenFun P X k (μ k / (k : ℝ))) -
      (-2 * c * Real.log (Real.cosh (μ k / 2)))) =o[atTop] μ := by
  refine (log_phiClosedProd_sub_two_mul_log_cosh_isLittleO hX.pos_param hμ_top hμ_o).congr' ?_
    EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 1, hμ_top.eventually_gt_atTop 0] with k hk1 hμk
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  rw [hX.phiGenFun_eq hk1 (div_pos hμk hk_pos)]

/-- Linear logarithmic little-`o` asymptotic expansion
`log (phiGenFun P X k (μ_k / k)) + c μ_k = o(μ_k)` for a once-reinforced random walk when
`μ_k → ∞` and `μ_k = o(k)`. -/
theorem IsOnceReinforcedWalk.log_phiGenFun_add_mul_isLittleO
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ}
    (hX : IsOnceReinforcedWalk P c X) {μ : ℕ → ℝ}
    (hμ_top : Tendsto μ atTop atTop) (hμ_o : μ =o[atTop] (fun k : ℕ ↦ (k : ℝ))) :
    (fun k : ℕ ↦ Real.log (phiGenFun P X k (μ k / (k : ℝ))) + c * μ k) =o[atTop] μ := by
  refine (log_phiClosedProd_add_mul_isLittleO hX.pos_param hμ_top hμ_o).congr' ?_
    EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 1, hμ_top.eventually_gt_atTop 0] with k hk1 hμk
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  rw [hX.phiGenFun_eq hk1 (div_pos hμk hk_pos)]
  ring

end HyperbolicGenFunAsymptotics

/-! ### 2. Almost-sure lower `liminf` bound for the inverse range -/

section LowerLiminfInvRange

private lemma one_le_cosh_local (x : ℝ) : 1 ≤ Real.cosh x := by
  have hdiff : Real.cosh x - 1 = (Real.exp x - 1) ^ 2 / (2 * Real.exp x) := by
    rw [Real.cosh_eq]
    field_simp [(Real.exp_pos x).ne']
    have hexp : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
    nlinarith [hexp]
  have hnn : 0 ≤ (Real.exp x - 1) ^ 2 / (2 * Real.exp x) := by positivity
  linarith

private lemma cosh_le_cosh_of_nonneg {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    Real.cosh x ≤ Real.cosh y := by
  have hdiff : Real.cosh y - Real.cosh x =
      (Real.exp y - Real.exp x) * (1 - Real.exp (-(y + x))) / 2 := by
    rw [Real.cosh_eq, Real.cosh_eq]
    have h1 : Real.exp y * Real.exp (-(y + x)) = Real.exp (-x) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp x * Real.exp (-(y + x)) = Real.exp (-y) := by
      rw [← Real.exp_add]; congr 1; ring
    linarith
  have he1 : 0 ≤ Real.exp y - Real.exp x := sub_nonneg.mpr (Real.exp_le_exp.mpr hxy)
  have he2 : 0 ≤ 1 - Real.exp (-(y + x)) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  linarith [div_nonneg (mul_nonneg he1 he2) (by norm_num : (0 : ℝ) ≤ 2)]

private lemma measureReal_le_one_local {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (s : Set Ω) : μ.real s ≤ 1 :=
  (measureReal_mono (Set.subset_univ s) (measure_ne_top μ Set.univ)).trans (by simp)

private lemma inv_cosh_pow_eq_exp (θ : ℝ) (m : ℕ) :
    (Real.cosh θ)⁻¹ ^ m = Real.exp (-(m : ℝ) * Real.log (Real.cosh θ)) := by
  rw [show -(m : ℝ) * Real.log (Real.cosh θ) = (m : ℝ) * (-Real.log (Real.cosh θ)) by ring,
    Real.exp_nat_mul, Real.exp_neg, Real.exp_log (Real.cosh_pos θ)]

private lemma cosh_rpow_eq_exp (θ x : ℝ) :
    (Real.cosh θ) ^ x = Real.exp (x * Real.log (Real.cosh θ)) := by
  rw [Real.rpow_def_of_pos (Real.cosh_pos θ), mul_comm]

private lemma ae_eventually_notMem_of_summable_measureReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {E : ℕ → Set Ω}
    (hsum : Summable (fun n : ℕ ↦ P.real (E n))) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ω ∉ E n := by
  have htsum_ne : (∑' n : ℕ, P (E n)) ≠ ⊤ := by
    have heq : ∀ n : ℕ, P (E n) = ENNReal.ofReal (P.real (E n)) :=
      fun n ↦ (ENNReal.ofReal_toReal (measure_ne_top P (E n))).symm
    simp_rw [heq]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsum]
    exact ENNReal.ofReal_ne_top
  have hnull : P (Filter.limsup E atTop) = 0 := measure_limsup_atTop_eq_zero htsum_ne
  have hsub : {ω | ¬ ∀ᶠ n : ℕ in atTop, ω ∉ E n} ≤ Filter.limsup E atTop := by
    rw [Filter.limsup_eq]
    refine le_sInf fun u hu ω hω ↦ ?_
    by_contra hωu
    exact hω (hu.mono fun n hn hmem ↦ hωu (hn hmem))
  exact ae_iff.mpr (measure_mono_null hsub hnull)

private lemma coe_le_ereal_of_forall_pos_local {e : EReal} {L : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ((L - ε : ℝ) : EReal) ≤ e) : (L : EReal) ≤ e := by
  induction e using EReal.rec with
  | bot => exact absurd (h 1 one_pos) (not_le_of_gt (EReal.bot_lt_coe _))
  | coe r =>
    refine EReal.coe_le_coe_iff.mpr (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    linarith [EReal.coe_le_coe_iff.mp (h ε hε)]
  | top => exact le_top

private lemma log_log_pos_of_ge_three_local {t : ℝ} (ht : 3 ≤ t) :
    0 < Real.log (Real.log t) := by
  have he3 : Real.exp 1 < t := Real.exp_one_lt_d9.trans_le (by linarith)
  have hlog1 : 1 < Real.log t := by
    rwa [← Real.log_exp 1, Real.log_lt_log_iff (Real.exp_pos 1) (by linarith)]
  exact Real.log_pos hlog1

private lemma log_log_mono_of_ge_three_local {s t : ℝ} (hs : 3 ≤ s) (hst : s ≤ t) :
    Real.log (Real.log s) ≤ Real.log (Real.log t) := by
  have he3 : Real.exp 1 < s := Real.exp_one_lt_d9.trans_le (by linarith)
  have hlog1 : 1 < Real.log s := by
    rwa [← Real.log_exp 1, Real.log_lt_log_iff (Real.exp_pos 1) (by linarith)]
  exact Real.log_le_log (zero_lt_one.trans hlog1) (Real.log_le_log (by linarith) hst)

private lemma geomFloor_strictMono_and_pos {q : ℝ} (hq : 1 < q) :
    ∃ N₀ : ℕ, StrictMonoOn (fun n : ℕ ↦ Nat.floor (q ^ n)) (Set.Ici N₀) ∧
      ∀ n ≥ N₀, 1 ≤ Nat.floor (q ^ n) := by
  have hq_top : Tendsto (fun n : ℕ ↦ q ^ n) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt hq
  have hdiff_top : Tendsto (fun n : ℕ ↦ (q - 1) * q ^ n) atTop atTop :=
    Tendsto.const_mul_atTop (sub_pos.mpr hq) hq_top
  rcases eventually_atTop.mp (hq_top.eventually_ge_atTop 1 |>.and
      (hdiff_top.eventually_ge_atTop 1)) with ⟨N₀, hN₀⟩
  refine ⟨N₀, ?_, fun n hn ↦ Nat.one_le_iff_ne_zero.mpr <|
    Nat.pos_iff_ne_zero.mp (Nat.floor_pos.mpr (hN₀ n hn).1)⟩
  have hstep : ∀ n ≥ N₀, Nat.floor (q ^ n) < Nat.floor (q ^ (n + 1)) := by
    intro n hn
    have hle : ((Nat.floor (q ^ n) + 1 : ℕ) : ℝ) ≤ q ^ (n + 1) := by
      push_cast
      have hfl : (Nat.floor (q ^ n) : ℝ) ≤ q ^ n := Nat.floor_le (by positivity)
      have hd : 1 ≤ (q - 1) * q ^ n := (hN₀ n hn).2
      calc (Nat.floor (q ^ n) : ℝ) + 1 ≤ q ^ n + (q - 1) * q ^ n := add_le_add hfl hd
        _ = q ^ (n + 1) := by rw [pow_succ]; ring
    exact Nat.lt_of_succ_le (Nat.le_floor hle)
  have hrec : ∀ {a b : ℕ}, N₀ ≤ a → a < b → Nat.floor (q ^ a) < Nat.floor (q ^ b) := by
    intro a b ha hab
    induction b, hab using Nat.le_induction with
    | base => exact hstep a ha
    | succ m ham ih => exact ih.trans (hstep m (by omega))
  exact fun a ha b _ hab ↦ hrec ha hab

private lemma geomFloor_asymptotics {q : ℝ} (hq : 1 < q) :
    let k : ℕ → ℕ := fun n ↦ Nat.floor (q ^ n)
    Tendsto k atTop atTop ∧
      Tendsto (fun n : ℕ ↦ (k n : ℝ) / q ^ n) atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ ↦ ((k n : ℝ) / (k (n + 1) : ℝ)) ^ 2) atTop (𝓝 (q⁻¹ ^ 2)) ∧
      Tendsto (fun n : ℕ ↦ Real.log (Real.log (k n : ℝ)) / Real.log (n : ℝ)) atTop (𝓝 1) ∧
      ∀ b > 0, (fun n : ℕ ↦ b * Real.log (n : ℝ)) =o[atTop] (fun n : ℕ ↦ (k n : ℝ)) := by
  intro k
  have hq_top : Tendsto (fun n : ℕ ↦ q ^ n) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt hq
  have hk_real_top : Tendsto (fun n : ℕ ↦ (k n : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono (fun n ↦ (Nat.sub_one_lt_floor (q ^ n)).le) ?_
    exact tendsto_atTop_add_const_right atTop (-1) hq_top
  have hk_top : Tendsto k atTop atTop := tendsto_natCast_atTop_iff.mp hk_real_top
  have hratio_q : Tendsto (fun n : ℕ ↦ (k n : ℝ) / q ^ n) atTop (𝓝 1) := by
    have hlo : Tendsto (fun n : ℕ ↦ 1 - (q ^ n)⁻¹) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp hq_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
      (Eventually.of_forall fun n ↦ ?_) (Eventually.of_forall fun n ↦ ?_)
    · have hqn : 0 < q ^ n := pow_pos (zero_lt_one.trans hq) n
      have h1 : q ^ n - 1 ≤ (k n : ℝ) := (Nat.sub_one_lt_floor (q ^ n)).le
      rw [le_div_iff₀ hqn, sub_mul, one_mul, inv_mul_cancel₀ hqn.ne']
      exact h1
    · exact (div_le_one (pow_pos (zero_lt_one.trans hq) n)).mpr
        (Nat.floor_le (pow_nonneg (zero_le_one.trans hq.le) n))
  have hstep_sq : Tendsto (fun n : ℕ ↦ ((k n : ℝ) / (k (n + 1) : ℝ)) ^ 2) atTop
      (𝓝 (q⁻¹ ^ 2)) := by
    have h1 : Tendsto (fun n : ℕ ↦ ((k n : ℝ) / q ^ n) /
        ((k (n + 1) : ℝ) / q ^ (n + 1)) * q⁻¹) atTop (𝓝 q⁻¹) := by
      simpa using (hratio_q.div (hratio_q.comp (tendsto_add_atTop_nat 1)) one_ne_zero).mul
        tendsto_const_nhds
    have hstep : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (k (n + 1) : ℝ)) atTop (𝓝 q⁻¹) := by
      refine h1.congr' ?_
      filter_upwards [hq_top.eventually_ge_atTop 1] with n _hqn1
      have hq_ne : q ≠ 0 := (zero_lt_one.trans hq).ne'
      have hqn_ne : q ^ n ≠ 0 := pow_ne_zero n hq_ne
      have hkn1_pos : (0 : ℝ) < (k (n + 1) : ℝ) := by
        have : 1 ≤ q ^ (n + 1) := one_le_pow₀ hq.le
        exact Nat.cast_pos.mpr (Nat.floor_pos.mpr this)
      rw [pow_succ]
      field_simp [hq_ne, hqn_ne, hkn1_pos.ne']
    exact hstep.pow 2
  have hll_div : Tendsto (fun n : ℕ ↦ Real.log (Real.log (k n : ℝ)) / Real.log (n : ℝ))
      atTop (𝓝 1) := by
    have hlogq : 0 < Real.log q := Real.log_pos hq
    have hlogn_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hlo_lim : Tendsto (fun n : ℕ ↦ 1 + Real.log (Real.log q / 2) / Real.log (n : ℝ))
        atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hlogn_top)
    have hhi_lim : Tendsto (fun n : ℕ ↦ 1 + Real.log (Real.log q) / Real.log (n : ℝ))
        atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hlogn_top)
    have hn_lin : Tendsto (fun n : ℕ ↦ (Real.log q / 2) * (n : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop (half_pos hlogq) tendsto_natCast_atTop_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
    · filter_upwards [hq_top.eventually_ge_atTop 2,
        hn_lin.eventually_gt_atTop (max 1 (Real.log 2)), eventually_ge_atTop 2]
        with n hqn2 hlin hn2
      have hkn_lo : q ^ n / 2 ≤ (k n : ℝ) := by
        linarith [(Nat.sub_one_lt_floor (q ^ n)).le]
      have hqn_pos : 0 < q ^ n := by positivity
      have hlog_kn_lo : (Real.log q / 2) * (n : ℝ) ≤ Real.log (k n : ℝ) := by
        have h1 : (n : ℝ) * Real.log q - Real.log 2 ≤ Real.log (k n : ℝ) := by
          have h := Real.log_le_log (half_pos hqn_pos) hkn_lo
          rwa [Real.log_div hqn_pos.ne' two_ne_zero, Real.log_pow] at h
        have h2 : Real.log 2 < (Real.log q / 2) * (n : ℝ) := (max_lt_iff.mp hlin).2
        linarith
      have _hlin_gt1 : 1 < (Real.log q / 2) * (n : ℝ) := (max_lt_iff.mp hlin).1
      have hlogn_pos : 0 < Real.log (n : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hll_lo : Real.log (Real.log q / 2) + Real.log (n : ℝ) ≤
          Real.log (Real.log (k n : ℝ)) := by
        rw [← Real.log_mul (half_pos hlogq).ne' hn_pos.ne']
        exact Real.log_le_log (by positivity) hlog_kn_lo
      rw [le_div_iff₀ hlogn_pos, add_mul, one_mul, div_mul_cancel₀ _ hlogn_pos.ne']
      linarith
    · filter_upwards [hq_top.eventually_ge_atTop 4,
        hn_lin.eventually_gt_atTop (max 1 (Real.log 2)), eventually_ge_atTop 2]
        with n hqn4 _hlin hn2
      have hkn_pos : 0 < (k n : ℝ) := by linarith [(Nat.sub_one_lt_floor (q ^ n)).le]
      have hkn_hi : (k n : ℝ) ≤ q ^ n := Nat.floor_le (by positivity)
      have hlog_kn_pos : 0 < Real.log (k n : ℝ) := by
        have hkn_gt1 : 1 < (k n : ℝ) := by linarith [(Nat.sub_one_lt_floor (q ^ n)).le]
        exact Real.log_pos hkn_gt1
      have hlog_kn_hi : Real.log (k n : ℝ) ≤ Real.log q * (n : ℝ) := by
        have h := Real.log_le_log hkn_pos hkn_hi
        rwa [Real.log_pow, mul_comm] at h
      have hlogn_pos : 0 < Real.log (n : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hll_hi : Real.log (Real.log (k n : ℝ)) ≤
          Real.log (Real.log q) + Real.log (n : ℝ) := by
        rw [← Real.log_mul hlogq.ne' hn_pos.ne']
        exact Real.log_le_log hlog_kn_pos hlog_kn_hi
      rw [div_le_iff₀ hlogn_pos, add_mul, one_mul, div_mul_cancel₀ _ hlogn_pos.ne']
      linarith
  refine ⟨hk_top, hratio_q, hstep_sq, hll_div, fun b hb ↦ ?_⟩
  rw [Asymptotics.isLittleO_iff_tendsto']
  · have hpow0 : Tendsto (fun n : ℕ ↦ 2 * b * ((n : ℝ) ^ (1 : ℝ) / q ^ n)) atTop (𝓝 0) := by
      simpa using (tendsto_pow_const_div_const_pow_of_one_lt 1 hq).const_mul (2 * b)
    refine squeeze_zero_norm' ?_ hpow0
    filter_upwards [hq_top.eventually_ge_atTop 2, eventually_ge_atTop 1] with n hqn2 hn1
    have hkn_lo : q ^ n / 2 ≤ (k n : ℝ) := by linarith [(Nat.sub_one_lt_floor (q ^ n)).le]
    have hkn_pos : 0 < (k n : ℝ) := by linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
    have hlog_le : Real.log (n : ℝ) ≤ (n : ℝ) :=
      (Real.log_le_sub_one_of_pos hn_pos).trans (by linarith)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.rpow_one]
    calc b * Real.log (n : ℝ) / (k n : ℝ)
        ≤ b * (n : ℝ) / (q ^ n / 2) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hlog_le hb.le)
            (by positivity) hkn_lo
      _ = 2 * b * ((n : ℝ) / q ^ n) := by ring
  · filter_upwards [hq_top.eventually_ge_atTop 2] with n hqn2 h0
    linarith [(Nat.sub_one_lt_floor (q ^ n)).le]

private lemma log_phiGenFun_add_mul_subseq_isLittleO
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ}
    (hX : IsOnceReinforcedWalk P c X) {k : ℕ → ℕ} {N₀ : ℕ}
    (hk_mono : StrictMonoOn k (Set.Ici N₀)) (hk_top : Tendsto k atTop atTop)
    {μ : ℕ → ℝ} (hμ_top : Tendsto μ atTop atTop)
    (hμ_o : μ =o[atTop] (fun n : ℕ ↦ (k n : ℝ))) :
    (fun n : ℕ ↦ Real.log (phiGenFun P X (k n) (μ n / (k n : ℝ))) + c * μ n) =o[atTop] μ := by
  classical
  let M : ℕ → ℝ := fun m ↦
    if h : ∃ n ≥ N₀, k n = m then μ (Nat.find h) else Real.sqrt (m : ℝ)
  have hM_eq : ∀ n ≥ N₀, M (k n) = μ n := by
    intro n hn
    dsimp only [M]
    split_ifs with hex
    · rcases Nat.find_spec hex with ⟨hn', hkeq⟩
      have heq_n : Nat.find hex = n := by
        rcases lt_trichotomy (Nat.find hex) n with hlt | heq | hgt
        · exact absurd hkeq (hk_mono hn' hn hlt).ne
        · exact heq
        · exact absurd hkeq.symm (hk_mono hn hn' hgt).ne
      rw [heq_n]
    · exact absurd ⟨n, hn, rfl⟩ hex
  have hM_top : Tendsto M atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro B
    rcases eventually_atTop.mp (hμ_top.eventually_ge_atTop B) with ⟨N₁, hN₁⟩
    let N₂ := max N₀ N₁
    obtain ⟨m₁, hm₁⟩ := exists_nat_ge (max 0 B ^ 2)
    refine ⟨max (k N₂) m₁, fun m hm ↦ ?_⟩
    dsimp only [M]
    split_ifs with hex
    · rcases Nat.find_spec hex with ⟨hn0, hkm⟩
      have hge_k : k N₂ ≤ k (Nat.find hex) := hkm.symm ▸ (le_max_left _ _).trans hm
      have hn_ge : N₂ ≤ Nat.find hex := by
        by_contra hlt; push Not at hlt
        exact absurd hge_k (not_le_of_gt (hk_mono hn0 (le_max_left N₀ N₁) hlt))
      exact hN₁ _ ((le_max_right N₀ N₁).trans hn_ge)
    · have hm_ge : max 0 B ^ 2 ≤ (m : ℝ) :=
        hm₁.trans (Nat.cast_le.mpr ((le_max_right _ _).trans hm))
      have hsqrt : max 0 B ≤ Real.sqrt (m : ℝ) := by
        rw [← Real.sqrt_sq (le_max_left 0 B)]
        exact Real.sqrt_le_sqrt hm_ge
      exact (le_max_right 0 B).trans hsqrt
  have hM_o : M =o[atTop] (fun m : ℕ ↦ (m : ℝ)) := by
    rw [Asymptotics.isLittleO_iff_tendsto']
    · rw [Metric.tendsto_atTop]
      intro ε hε
      rcases Metric.tendsto_atTop.mp hμ_o.tendsto_div_nhds_zero ε hε with ⟨N₁, hN₁⟩
      let N₂ := max N₀ N₁
      obtain ⟨m₁, hm₁⟩ := exists_nat_gt ((1 / ε) ^ 2)
      refine ⟨max (max 1 (k N₂)) m₁, fun m hm ↦ ?_⟩
      have hm1 : 1 ≤ m := (le_max_left 1 (k N₂)).trans ((le_max_left _ _).trans hm)
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
      dsimp only [M]
      split_ifs with hex
      · let idx := Nat.find hex
        rcases Nat.find_spec hex with ⟨hn0, hkm⟩
        have hge_k : k N₂ ≤ k idx :=
          hkm.symm ▸ (le_max_right 1 (k N₂)).trans ((le_max_left _ _).trans hm)
        have hn_ge : N₂ ≤ idx := by
          by_contra hlt; push Not at hlt
          exact absurd hge_k (not_le_of_gt (hk_mono hn0 (le_max_left N₀ N₁) hlt))
        have hdist := hN₁ idx ((le_max_right N₀ N₁).trans hn_ge)
        rwa [hkm] at hdist
      · rw [Real.dist_eq, sub_zero]
        have hm_gt : (1 / ε) ^ 2 < (m : ℝ) :=
          hm₁.trans_le (Nat.cast_le.mpr ((le_max_right _ _).trans hm))
        have hsqrt_gt : 1 / ε < Real.sqrt (m : ℝ) := by
          rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / ε)]
          exact Real.sqrt_lt_sqrt (by positivity) hm_gt
        have hdiv : Real.sqrt (m : ℝ) / (m : ℝ) = 1 / Real.sqrt (m : ℝ) := by
          rw [div_eq_div_iff hm_pos.ne' (Real.sqrt_pos.mpr hm_pos).ne',
            Real.mul_self_sqrt hm_pos.le, one_mul]
        rw [abs_of_pos (by positivity), hdiv, one_div_lt (Real.sqrt_pos.mpr hm_pos) hε]
        exact hsqrt_gt
    · filter_upwards [eventually_ge_atTop 1] with m hm1 h0
      have : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
      linarith
  have hbase := (hX.log_phiGenFun_add_mul_isLittleO hM_top hM_o).comp_tendsto hk_top
  refine hbase.congr' ?_ ?_
  · filter_upwards [eventually_ge_atTop N₀] with n hn
    dsimp only [Function.comp_apply]
    rw [hM_eq n hn]
  · filter_upwards [eventually_ge_atTop N₀] with n hn
    dsimp only [Function.comp_apply]
    rw [hM_eq n hn]

private lemma ae_eventually_geomFloor_invRange_gt
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ}
    (hX : IsOnceReinforcedWalk P c X) {q A : ℝ} (hq : 1 < q) (hA0 : 0 < A)
    (hAc : A < c ^ 2 / 2) :
    let k : ℕ → ℕ := fun n ↦ Nat.floor (q ^ n)
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      A < (invRange X (k n) ω : ℝ) * Real.log (n : ℝ) / (k n : ℝ) ^ 2 := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  intro k
  have hc : 0 < c := hX.pos_param
  let b : ℝ := c / A
  have hb : 0 < b := div_pos hc hA0
  have hp_lt : A * b ^ 2 / 2 - c * b < -1 := by
    dsimp only [b]
    have hcalc : A * (c / A) ^ 2 / 2 - c * (c / A) = -(c ^ 2 / (2 * A)) := by
      field_simp [hA0.ne']; ring
    rw [hcalc, neg_lt_neg_iff, one_lt_div (by positivity)]
    linarith
  set p : ℝ := A * b ^ 2 / 2 - c * b
  let η : ℝ := (-1 - p) / 2
  have hη : 0 < η := by dsimp only [η]; linarith
  have hpη : p + η < -1 := by dsimp only [η]; linarith
  let μ : ℕ → ℝ := fun n ↦ b * Real.log (n : ℝ)
  have hμ_top : Tendsto μ atTop atTop :=
    Tendsto.const_mul_atTop hb (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  rcases geomFloor_strictMono_and_pos hq with ⟨N₀, hk_mono, hk_pos⟩
  rcases geomFloor_asymptotics hq with ⟨hk_top, _, _, _, hk_o⟩
  have hlog_o := log_phiGenFun_add_mul_subseq_isLittleO hX hk_mono hk_top hμ_top (hk_o b hb)
  have hev_o := (Asymptotics.isLittleO_iff.mp hlog_o) (show 0 < η / b from div_pos hη hb)
  let E : ℕ → Set Ω := fun n ↦
    {ω | (invRange X (k n) ω : ℝ) * Real.log (n : ℝ) / (k n : ℝ) ^ 2 ≤ A}
  have hbound : ∀ᶠ n : ℕ in atTop, P.real (E n) ≤ (n : ℝ) ^ (p + η) := by
    filter_upwards [eventually_ge_atTop (max N₀ 3), hev_o] with n hn hno
    have hn0 : N₀ ≤ n := (le_max_left N₀ 3).trans hn
    have hn3 : 3 ≤ n := (le_max_right N₀ 3).trans hn
    have hkn1 : 1 ≤ k n := hk_pos n hn0
    have hkn_pos : (0 : ℝ) < (k n : ℝ) := Nat.cast_pos.mpr hkn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlogn_pos : 0 < Real.log (n : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hμn_pos : 0 < μ n := mul_pos hb hlogn_pos
    set θ : ℝ := μ n / (k n : ℝ)
    have hθ_pos : 0 < θ := div_pos hμn_pos hkn_pos
    set x : ℝ := A * (k n : ℝ) ^ 2 / Real.log (n : ℝ)
    have hx_pos : 0 < x := by positivity
    have hE_meas : MeasurableSet (E n) :=
      measurable_invRange hX.measurable_walk (k n)
        (t := {m : ℕ | (m : ℝ) * Real.log (n : ℝ) / (k n : ℝ) ^ 2 ≤ A})
        MeasurableSet.of_discrete
    have hmarkov : Real.exp (-x * Real.log (Real.cosh θ)) * P.real (E n) ≤
        phiGenFun P X (k n) θ := by
      have hint : Integrable (fun ω ↦ (Real.cosh θ)⁻¹ ^ invRange X (k n) ω) P :=
        hX.integrable_sech_pow_invRange (k n) θ
      have hle_on : ∀ ω ∈ E n,
          Real.exp (-x * Real.log (Real.cosh θ)) ≤ (Real.cosh θ)⁻¹ ^ invRange X (k n) ω := by
        intro ω hω
        have hS_le : (invRange X (k n) ω : ℝ) ≤ x := by
          change (invRange X (k n) ω : ℝ) * Real.log (n : ℝ) / (k n : ℝ) ^ 2 ≤ A at hω
          rw [div_le_iff₀ (sq_pos_of_pos hkn_pos)] at hω
          rw [le_div_iff₀ hlogn_pos]
          linarith
        rw [inv_cosh_pow_eq_exp, Real.exp_le_exp]
        have hlc_nn : 0 ≤ Real.log (Real.cosh θ) := Real.log_nonneg (one_le_cosh_local θ)
        nlinarith
      calc Real.exp (-x * Real.log (Real.cosh θ)) * P.real (E n)
          = ∫ _ω in E n, Real.exp (-x * Real.log (Real.cosh θ)) ∂P := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ ω in E n, (Real.cosh θ)⁻¹ ^ invRange X (k n) ω ∂P :=
            setIntegral_mono_on integrableOn_const hint.integrableOn hE_meas hle_on
        _ ≤ ∫ ω, (Real.cosh θ)⁻¹ ^ invRange X (k n) ω ∂P :=
            setIntegral_le_integral hint (Eventually.of_forall fun _ ↦ by positivity)
        _ = phiGenFun P X (k n) θ := (phiGenFun_def P X (k n) θ).symm
    have hphi_pos : 0 < phiGenFun P X (k n) θ := by
      rw [hX.phiGenFun_eq hkn1 hθ_pos]
      exact phiClosedProd_pos hc hθ_pos (k n)
    have hPE_exp : P.real (E n) ≤
        Real.exp (x * Real.log (Real.cosh θ) + Real.log (phiGenFun P X (k n) θ)) := by
      have h1 : P.real (E n) ≤
          Real.exp (x * Real.log (Real.cosh θ)) * phiGenFun P X (k n) θ := by
        have hm := mul_le_mul_of_nonneg_left hmarkov
          (Real.exp_pos (x * Real.log (Real.cosh θ))).le
        rwa [← mul_assoc, ← Real.exp_add,
          show x * Real.log (Real.cosh θ) + -x * Real.log (Real.cosh θ) = 0 by ring,
          Real.exp_zero, one_mul] at hm
      rwa [← Real.exp_log hphi_pos, ← Real.exp_add] at h1
    have hx_cosh : x * Real.log (Real.cosh θ) ≤ (A * b ^ 2 / 2) * Real.log (n : ℝ) := by
      calc x * Real.log (Real.cosh θ)
          ≤ x * (θ ^ 2 / 2) :=
            mul_le_mul_of_nonneg_left (log_cosh_bounds θ).2 hx_pos.le
        _ = (A * b ^ 2 / 2) * Real.log (n : ℝ) := by
            dsimp only [x, θ, μ]
            field_simp [hlogn_pos.ne', hkn_pos.ne']
    have hlog_phi_ub : Real.log (phiGenFun P X (k n) θ) ≤
        (-c * b + η) * Real.log (n : ℝ) := by
      simp only [Real.norm_eq_abs, abs_of_pos hμn_pos] at hno
      have h1 : Real.log (phiGenFun P X (k n) θ) + c * μ n ≤ (η / b) * μ n :=
        (le_abs_self _).trans hno
      have h2 : (η / b) * μ n = η * Real.log (n : ℝ) := by
        dsimp only [μ]; field_simp [hb.ne']
      dsimp only [μ] at h1
      linarith
    calc P.real (E n)
        ≤ Real.exp (x * Real.log (Real.cosh θ) + Real.log (phiGenFun P X (k n) θ)) := hPE_exp
      _ ≤ Real.exp ((p + η) * Real.log (n : ℝ)) := by
          rw [Real.exp_le_exp]
          dsimp only [p]
          linarith
      _ = (n : ℝ) ^ (p + η) := by
          rw [Real.rpow_def_of_pos hn_pos, mul_comm]
  have hsum_rpow : Summable (fun n : ℕ ↦ (n : ℝ) ^ (p + η)) :=
    Real.summable_nat_rpow.mpr hpη
  rcases eventually_atTop.mp hbound with ⟨M, hM⟩
  have hsum_shift : Summable (fun m : ℕ ↦ P.real (E (m + M))) :=
    Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg)
      (fun m ↦ hM (m + M) (Nat.le_add_left M m))
      ((summable_nat_add_iff M).mpr hsum_rpow)
  have hsum_E : Summable (fun n : ℕ ↦ P.real (E n)) :=
    (summable_nat_add_iff M).mp hsum_shift
  filter_upwards [ae_eventually_notMem_of_summable_measureReal hsum_E] with ω hω
  refine hω.mono fun n hn ↦ ?_
  dsimp only [E] at hn
  rw [Set.mem_ofPred_eq, not_le] at hn
  exact hn

private lemma ae_liminf_invRange_ge_of_one_lt
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ}
    (hX : IsOnceReinforcedWalk P c X) {q : ℝ} (hq : 1 < q) :
    ∀ᵐ ω ∂P, ((q⁻¹ ^ 2 * (c ^ 2 / 2) : ℝ) : EReal) ≤ Filter.liminf
      (fun m : ℕ ↦
        (((invRange X m ω : ℝ) * Real.log (Real.log m) / (m : ℝ) ^ 2 : ℝ) : EReal))
      atTop := by
  have hc : 0 < c := hX.pos_param
  have hc2 : 0 < c ^ 2 / 2 := by positivity
  let k : ℕ → ℕ := fun n ↦ Nat.floor (q ^ n)
  rcases geomFloor_strictMono_and_pos hq with ⟨N₀, _hk_mono, _⟩
  rcases geomFloor_asymptotics hq with ⟨hk_top, _, hstep_sq, hll_div, _⟩
  let Aseq : ℕ → ℝ := fun j ↦ (c ^ 2 / 2) * (((j + 1 : ℕ) : ℝ) / ((j + 2 : ℕ) : ℝ))
  have hA0 : ∀ j : ℕ, 0 < Aseq j := fun j ↦ by dsimp only [Aseq]; positivity
  have hAc : ∀ j : ℕ, Aseq j < c ^ 2 / 2 := fun j ↦ by
    dsimp only [Aseq]
    have hlt1 : (((j + 1 : ℕ) : ℝ) / ((j + 2 : ℕ) : ℝ)) < 1 := by
      rw [div_lt_one (by positivity)]; exact_mod_cast Nat.lt_succ_self (j + 1)
    nlinarith
  have hall := ae_all_iff.mpr fun j ↦ ae_eventually_geomFloor_invRange_gt hX hq (hA0 j) (hAc j)
  filter_upwards [hX.ae_isNearestNeighborPath, hX.ae_forall_exists_rangeWalk, hall]
    with ω hnn hfin hω
  have hfin_path : ∀ m : ℕ, ∃ t : ℕ, pathRange (fun s ↦ X s ω) t = m := by
    intro m; simpa only [rangeWalk_def] using hfin m
  have hS_mono : Monotone (fun m : ℕ ↦ invRange X m ω) := by
    intro a b hab
    simp only [invRange_def]
    exact (hnn.strictMono_pathInvRange hfin_path).monotone hab
  refine coe_le_ereal_of_forall_pos_local fun ε hε ↦ ?_
  have hq2_pos : 0 < q⁻¹ ^ 2 := by positivity
  obtain ⟨j, hj⟩ := exists_nat_gt ((q⁻¹ ^ 2 * (c ^ 2 / 2)) / (ε / 2))
  have hj2 : (q⁻¹ ^ 2 * (c ^ 2 / 2)) / (ε / 2) < ((j + 2 : ℕ) : ℝ) :=
    hj.trans (by exact_mod_cast (by omega : j < j + 2))
  have hgap : q⁻¹ ^ 2 * (c ^ 2 / 2 - Aseq j) < ε / 2 := by
    have hid : c ^ 2 / 2 - Aseq j = (c ^ 2 / 2) / ((j + 2 : ℕ) : ℝ) := by
      dsimp only [Aseq]
      have hpos : (0 : ℝ) < ((j + 2 : ℕ) : ℝ) := by positivity
      push_cast; field_simp [hpos.ne']; ring
    rw [hid, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
    linarith [(div_lt_iff₀ (half_pos hε)).mp hj2]
  have hprod_lim : Tendsto
      (fun n : ℕ ↦ ((k n : ℝ) / (k (n + 1) : ℝ)) ^ 2 *
        (Real.log (Real.log (k n : ℝ)) / Real.log (n : ℝ)) * Aseq j)
      atTop (𝓝 (q⁻¹ ^ 2 * Aseq j)) := by
    simpa using (hstep_sq.mul hll_div).mul_const (Aseq j)
  have hev_n : ∀ᶠ n : ℕ in atTop,
      q⁻¹ ^ 2 * (c ^ 2 / 2) - ε ≤
        ((k n : ℝ) / (k (n + 1) : ℝ)) ^ 2 *
          ((invRange X (k n) ω : ℝ) * Real.log (Real.log (k n : ℝ)) / (k n : ℝ) ^ 2) := by
    have hgt_lim : q⁻¹ ^ 2 * (c ^ 2 / 2) - ε < q⁻¹ ^ 2 * Aseq j := by linarith
    filter_upwards [hω j, (tendsto_order.mp hprod_lim).1 _ hgt_lim,
      hk_top.eventually_ge_atTop 3, eventually_ge_atTop 2] with n hn_S hn_lim hkn3 hn2
    have hkn3' : 3 ≤ k n := hkn3
    have hkn_pos : (0 : ℝ) < (k n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hll_pos : 0 < Real.log (Real.log (k n : ℝ)) :=
      log_log_pos_of_ge_three_local (by exact_mod_cast hkn3')
    have hlogn_pos : 0 < Real.log (n : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have h1 : Aseq j * (Real.log (Real.log (k n : ℝ)) / Real.log (n : ℝ)) ≤
        (invRange X (k n) ω : ℝ) * Real.log (Real.log (k n : ℝ)) / (k n : ℝ) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_right hn_S.le (div_pos hll_pos hlogn_pos).le
      calc Aseq j * (Real.log (Real.log (k n : ℝ)) / Real.log (n : ℝ))
          ≤ ((invRange X (k n) ω : ℝ) * Real.log (n : ℝ) / (k n : ℝ) ^ 2) *
              (Real.log (Real.log (k n : ℝ)) / Real.log (n : ℝ)) := hmul
        _ = (invRange X (k n) ω : ℝ) * Real.log (Real.log (k n : ℝ)) / (k n : ℝ) ^ 2 := by
            field_simp [hlogn_pos.ne', hkn_pos.ne']
    calc q⁻¹ ^ 2 * (c ^ 2 / 2) - ε
        ≤ ((k n : ℝ) / (k (n + 1) : ℝ)) ^ 2 *
            (Real.log (Real.log (k n : ℝ)) / Real.log (n : ℝ)) * Aseq j := hn_lim.le
      _ = ((k n : ℝ) / (k (n + 1) : ℝ)) ^ 2 *
            (Aseq j * (Real.log (Real.log (k n : ℝ)) / Real.log (n : ℝ))) := by ring
      _ ≤ ((k n : ℝ) / (k (n + 1) : ℝ)) ^ 2 *
            ((invRange X (k n) ω : ℝ) * Real.log (Real.log (k n : ℝ)) / (k n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
  rcases eventually_atTop.mp (hev_n.and (hk_top.eventually_ge_atTop 3)) with ⟨N₁, hN₁⟩
  let M : ℕ := max N₀ N₁
  have hev_m : ∀ᶠ m : ℕ in atTop,
      q⁻¹ ^ 2 * (c ^ 2 / 2) - ε ≤
        (invRange X m ω : ℝ) * Real.log (Real.log m) / (m : ℝ) ^ 2 := by
    filter_upwards [eventually_ge_atTop (k M)] with m hm
    have hex_gt : ∃ r : ℕ, M ≤ r ∧ m < k r := by
      rcases eventually_atTop.mp (hk_top.eventually_gt_atTop m) with ⟨R, hR⟩
      exact ⟨max M R, le_max_left M R, hR _ (le_max_right M R)⟩
    classical
    let r : ℕ := Nat.find hex_gt
    rcases Nat.find_spec hex_gt with ⟨hrM, hmr⟩
    have hr_gt_M : M < r := by
      by_contra hle; push Not at hle
      have hrm : r = M := le_antisymm hle hrM
      change m < k r at hmr
      rw [hrm] at hmr; omega
    let n : ℕ := r - 1
    have hn1 : n + 1 = r := by omega
    have hnM : M ≤ n := by omega
    have hkn_le_m : k n ≤ m := by
      by_contra hlt; push Not at hlt
      exact Nat.find_min hex_gt (show n < r by omega) ⟨hnM, hlt⟩
    have hm_lt_kn1 : m < k (n + 1) := by rwa [hn1]
    rcases hN₁ n ((le_max_right N₀ N₁).trans hnM) with ⟨hn_bd, hkn3⟩
    have hkn3' : 3 ≤ k n := hkn3
    have hkn_pos : (0 : ℝ) < (k n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hkn1_pos : (0 : ℝ) < (k (n + 1) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hS_le : (invRange X (k n) ω : ℝ) ≤ (invRange X m ω : ℝ) :=
      Nat.cast_le.mpr (hS_mono hkn_le_m)
    have hll_pos : 0 < Real.log (Real.log (k n : ℝ)) :=
      log_log_pos_of_ge_three_local (by exact_mod_cast hkn3)
    have hll_le : Real.log (Real.log (k n : ℝ)) ≤ Real.log (Real.log (m : ℝ)) :=
      log_log_mono_of_ge_three_local (by exact_mod_cast hkn3) (Nat.cast_le.mpr hkn_le_m)
    have hsq_le : (m : ℝ) ^ 2 ≤ (k (n + 1) : ℝ) ^ 2 :=
      pow_le_pow_left₀ hm_pos.le (Nat.cast_le.mpr hm_lt_kn1.le) 2
    calc q⁻¹ ^ 2 * (c ^ 2 / 2) - ε
        ≤ ((k n : ℝ) / (k (n + 1) : ℝ)) ^ 2 *
            ((invRange X (k n) ω : ℝ) * Real.log (Real.log (k n : ℝ)) / (k n : ℝ) ^ 2) := hn_bd
      _ = (invRange X (k n) ω : ℝ) * Real.log (Real.log (k n : ℝ)) / (k (n + 1) : ℝ) ^ 2 := by
            field_simp [hkn_pos.ne', hkn1_pos.ne']
      _ ≤ (invRange X m ω : ℝ) * Real.log (Real.log (m : ℝ)) / (k (n + 1) : ℝ) ^ 2 := by
            refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
            exact mul_le_mul hS_le hll_le hll_pos.le (Nat.cast_nonneg _)
      _ ≤ (invRange X m ω : ℝ) * Real.log (Real.log (m : ℝ)) / (m : ℝ) ^ 2 := by
            refine div_le_div_of_nonneg_left ?_ (sq_pos_of_pos hm_pos) hsq_le
            exact mul_nonneg (Nat.cast_nonneg _) (hll_pos.le.trans hll_le)
  exact le_liminf_of_le isCobounded_ge_of_top (hev_m.mono fun _ hk ↦ EReal.coe_le_coe_iff.mpr hk)

/-- Almost-sure lower `liminf` bound in `EReal` for the inverse range of a once-reinforced random
walk on `ℤ` with reinforcement parameter `c > 0`:
`(c ^ 2 / 2) ≤ liminf_{k → ∞} S_k log log k / k ^ 2` almost surely. -/
theorem IsOnceReinforcedWalk.le_liminf_ereal_invRange
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ}
    (hX : IsOnceReinforcedWalk P c X) :
    ∀ᵐ ω ∂P, ((c ^ 2 / 2 : ℝ) : EReal) ≤ Filter.liminf
      (fun k : ℕ ↦
        (((invRange X k ω : ℝ) * Real.log (Real.log k) / (k : ℝ) ^ 2 : ℝ) : EReal))
      atTop := by
  let qseq : ℕ → ℝ := fun j ↦ 1 + 1 / ((j + 1 : ℕ) : ℝ)
  have hq : ∀ j : ℕ, 1 < qseq j := fun j ↦ by
    dsimp only [qseq]; linarith [show (0 : ℝ) < 1 / ((j + 1 : ℕ) : ℝ) by positivity]
  have hlim_q : Tendsto (fun j : ℕ ↦ (qseq j)⁻¹ ^ 2 * (c ^ 2 / 2)) atTop (𝓝 (c ^ 2 / 2)) := by
    have hq1 : Tendsto qseq atTop (𝓝 1) := by
      dsimp only [qseq]
      have h0 : Tendsto (fun j : ℕ ↦ 1 / ((j + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).comp (tendsto_add_atTop_nat 1)
      simpa using tendsto_const_nhds.add h0
    simpa using ((hq1.inv₀ one_ne_zero).pow 2).mul_const (c ^ 2 / 2)
  have hall := ae_all_iff.mpr fun j ↦ ae_liminf_invRange_ge_of_one_lt hX (hq j)
  filter_upwards [hall] with ω hω
  refine coe_le_ereal_of_forall_pos_local fun ε hε ↦ ?_
  rcases eventually_atTop.mp
      ((tendsto_order.mp hlim_q).1 (c ^ 2 / 2 - ε) (by linarith)) with ⟨j, hj⟩
  exact (EReal.coe_le_coe_iff.mpr (hj j le_rfl).le).trans (hω j)

/-- Deterministic extraction of a real `liminf` lower bound from an `EReal` `liminf` lower bound
for an eventually nonnegative sequence that is cobounded below along `atTop`. -/
theorem le_liminf_of_coe_le_ereal_liminf {u : ℕ → ℝ} {b : ℝ}
    (hu : ∀ᶠ k : ℕ in atTop, 0 ≤ u k) (hcob : IsCoboundedUnder (· ≥ ·) atTop u)
    (hE : (b : EReal) ≤ Filter.liminf (fun k : ℕ ↦ (u k : EReal)) atTop) :
    b ≤ Filter.liminf u atTop := by
  have hbdd : IsBoundedUnder (· ≥ ·) atTop u := ⟨0, hu⟩
  rwa [ereal_liminf_eq_coe_of_bounded hbdd hcob, EReal.coe_le_coe_iff] at hE

/-- Almost-sure real lower `liminf` bound for the inverse range `S_k` of a once-reinforced random
walk whenever `S_k * log log k / k ^ 2` is almost surely cobounded below along `atTop`. -/
theorem IsOnceReinforcedWalk.le_liminf_invRange_of_isCoboundedUnder
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ}
    (hX : IsOnceReinforcedWalk P c X)
    (hcob : ∀ᵐ ω ∂P, IsCoboundedUnder (· ≥ ·) atTop
      (fun k : ℕ ↦ (invRange X k ω : ℝ) * Real.log (Real.log k) / (k : ℝ) ^ 2)) :
    ∀ᵐ ω ∂P, c ^ 2 / 2 ≤ Filter.liminf
      (fun k : ℕ ↦ (invRange X k ω : ℝ) * Real.log (Real.log k) / (k : ℝ) ^ 2) atTop := by
  filter_upwards [hX.le_liminf_ereal_invRange, hcob] with ω hE hω_cob
  refine le_liminf_of_coe_le_ereal_liminf ?_ hω_cob hE
  refine (eventually_ge_atTop 3).mono fun k hk3 ↦ div_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (log_log_pos_of_ge_three_local (by exact_mod_cast hk3)).le)
    (sq_nonneg _)

end LowerLiminfInvRange

/-! ### 3. Block increments, tilted measures, and exponential deviation bounds -/

section TiltedBlockDeviations

/-- Block increment `invRange X (k n) ω - invRange X (k (n - 1)) ω` of the inverse range along an
index sequence `k : ℕ → ℕ`. -/
noncomputable def blockInvRange {Ω : Type*} (X : ℕ → Ω → ℤ) (k : ℕ → ℕ) (n : ℕ) (ω : Ω) : ℕ :=
  invRange X (k n) ω - invRange X (k (n - 1)) ω

theorem blockInvRange_def {Ω : Type*} (X : ℕ → Ω → ℤ) (k : ℕ → ℕ) (n : ℕ) (ω : Ω) :
    blockInvRange X k n ω = invRange X (k n) ω - invRange X (k (n - 1)) ω := by rfl

theorem measurable_blockInvRange {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℤ}
    (hX : ∀ m : ℕ, Measurable (X m)) (k : ℕ → ℕ) (n : ℕ) :
    Measurable (blockInvRange X k n) :=
  (measurable_invRange hX (k n)).sub (measurable_invRange hX (k (n - 1)))

/-- Almost surely, for every `n ≥ 2` along a strictly increasing positive sequence `k`, the block
increment `blockInvRange X k n ω` equals
`∑ i ∈ Finset.Ico (k (n - 1)) (k n), rangeIncrement X i ω`. -/
theorem IsOnceReinforcedWalk.ae_blockInvRange_eq_sum {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ} (hX : IsOnceReinforcedWalk P c X)
    {k : ℕ → ℕ} (hk_mono : StrictMonoOn k (Set.Ici 1)) (hk_pos : ∀ m ≥ 1, 1 ≤ k m) :
    ∀ᵐ ω ∂P, ∀ n ≥ 2,
      blockInvRange X k n ω = ∑ i ∈ Finset.Ico (k (n - 1)) (k n), rangeIncrement X i ω := by
  filter_upwards [hX.ae_invRange_eq_one_add_sum] with ω hω n hn2
  have ha : 1 ≤ k (n - 1) := hk_pos (n - 1) (by omega)
  have hab : k (n - 1) ≤ k n := (hk_mono (by omega : 1 ≤ n - 1) (by omega : 1 ≤ n) (by omega)).le
  rw [blockInvRange_def, hω (k (n - 1)) ha, hω (k n) (ha.trans hab),
    ← Finset.sum_Ico_consecutive (fun i ↦ rangeIncrement X i ω) ha hab]
  omega

/-- Block logarithmic generating function
`log ∫ ω, (cosh (μ / k n))⁻¹ ^ blockInvRange X k n ω ∂P`. -/
noncomputable def blockLogMGF {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → ℤ) (k : ℕ → ℕ) (n : ℕ) (μ : ℝ) : ℝ :=
  Real.log (∫ ω, (Real.cosh (μ / (k n : ℝ)))⁻¹ ^ blockInvRange X k n ω ∂P)

theorem blockLogMGF_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → ℤ) (k : ℕ → ℕ) (n : ℕ) (μ : ℝ) :
    blockLogMGF P X k n μ =
      Real.log (∫ ω, (Real.cosh (μ / (k n : ℝ)))⁻¹ ^ blockInvRange X k n ω ∂P) := by rfl

/-- Exponentially tilted block measure with density
`(cosh (μ n / k n))⁻¹ ^ blockInvRange X k n ω / exp (blockLogMGF P X k n (μ n))`
with respect to `P`. -/
noncomputable def tiltedBlockMeasure {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → ℤ) (k : ℕ → ℕ) (μ : ℕ → ℝ) (n : ℕ) : Measure Ω :=
  P.withDensity (fun ω ↦ ENNReal.ofReal
    ((Real.cosh (μ n / (k n : ℝ)))⁻¹ ^ blockInvRange X k n ω /
      Real.exp (blockLogMGF P X k n (μ n))))

theorem tiltedBlockMeasure_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → ℤ) (k : ℕ → ℕ) (μ : ℕ → ℝ) (n : ℕ) :
    tiltedBlockMeasure P X k μ n =
      P.withDensity (fun ω ↦ ENNReal.ofReal
        ((Real.cosh (μ n / (k n : ℝ)))⁻¹ ^ blockInvRange X k n ω /
          Real.exp (blockLogMGF P X k n (μ n)))) := by rfl

/-- Closed-form evaluation of `blockLogMGF` via `phiBlockClosedProd` when `1 ≤ k (n - 1) ≤ k n`
and `0 < μ`. -/
theorem IsOnceReinforcedWalk.blockLogMGF_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ} (hX : IsOnceReinforcedWalk P c X)
    {k : ℕ → ℕ} {n : ℕ} (ha : 1 ≤ k (n - 1)) (hab : k (n - 1) ≤ k n) {μ : ℝ} (hμ : 0 < μ) :
    blockLogMGF P X k n μ =
      Real.log (phiBlockClosedProd c (k (n - 1)) (k n) (μ / (k n : ℝ))) := by
  have hk_pos : (0 : ℝ) < (k n : ℝ) := Nat.cast_pos.mpr (ha.trans hab)
  rw [blockLogMGF_def]
  simp_rw [blockInvRange_def]
  rw [hX.integral_sech_pow_invRange_sub ha hab (div_pos hμ hk_pos)]

private lemma tiltedBlockMeasure_apply_eq_ofReal_setIntegral
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ}
    (hX : IsOnceReinforcedWalk P c X) (k : ℕ → ℕ) (μ : ℕ → ℝ) (n : ℕ)
    {s : Set Ω} (hs : MeasurableSet s) :
    tiltedBlockMeasure P X k μ n s =
      ENNReal.ofReal
        ((∫ ω in s, (Real.cosh (μ n / (k n : ℝ)))⁻¹ ^ blockInvRange X k n ω ∂P) /
          Real.exp (blockLogMGF P X k n (μ n))) := by
  let d : Ω → ℝ := fun ω ↦
    (Real.cosh (μ n / (k n : ℝ)))⁻¹ ^ blockInvRange X k n ω /
      Real.exp (blockLogMGF P X k n (μ n))
  have hd_int : Integrable d P := by
    dsimp only [d]
    simp_rw [blockInvRange_def]
    exact (hX.integrable_sech_pow_invRange_sub (k (n - 1)) (k n) (μ n / (k n : ℝ))).div_const _
  have hd_nn : ∀ ω, 0 ≤ d ω := fun ω ↦ by dsimp only [d]; positivity
  rw [tiltedBlockMeasure_def, withDensity_apply _ hs,
    ← ofReal_integral_eq_lintegral_ofReal hd_int.integrableOn (Eventually.of_forall hd_nn)]
  dsimp only [d]
  rw [integral_div]

private lemma tiltedBlockMeasure_real_eq_setIntegral
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ}
    (hX : IsOnceReinforcedWalk P c X) (k : ℕ → ℕ) (μ : ℕ → ℝ) (n : ℕ)
    {s : Set Ω} (hs : MeasurableSet s) :
    (tiltedBlockMeasure P X k μ n).real s =
      (∫ ω in s, (Real.cosh (μ n / (k n : ℝ)))⁻¹ ^ blockInvRange X k n ω ∂P) /
        Real.exp (blockLogMGF P X k n (μ n)) := by
  rw [Measure.real, tiltedBlockMeasure_apply_eq_ofReal_setIntegral hX k μ n hs]
  refine ENNReal.toReal_ofReal (div_nonneg ?_ (Real.exp_pos _).le)
  exact setIntegral_nonneg hs fun _ _ ↦ by positivity

/-- For `1 ≤ k (n - 1) ≤ k n` and `0 < μ n`, the exponentially tilted measure
`tiltedBlockMeasure P X k μ n` is a probability measure. -/
theorem IsOnceReinforcedWalk.isProbabilityMeasure_tiltedBlockMeasure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ}
    (hX : IsOnceReinforcedWalk P c X) {k : ℕ → ℕ} {μ : ℕ → ℝ} {n : ℕ}
    (ha : 1 ≤ k (n - 1)) (hab : k (n - 1) ≤ k n) (hμ : 0 < μ n) :
    IsProbabilityMeasure (tiltedBlockMeasure P X k μ n) := by
  have hk_pos : (0 : ℝ) < (k n : ℝ) := Nat.cast_pos.mpr (ha.trans hab)
  have hθ_pos : 0 < μ n / (k n : ℝ) := div_pos hμ hk_pos
  have hint_eq : ∫ ω, (Real.cosh (μ n / (k n : ℝ)))⁻¹ ^ blockInvRange X k n ω ∂P =
      phiBlockClosedProd c (k (n - 1)) (k n) (μ n / (k n : ℝ)) := by
    simp_rw [blockInvRange_def]
    exact hX.integral_sech_pow_invRange_sub ha hab hθ_pos
  have hpos : 0 < ∫ ω, (Real.cosh (μ n / (k n : ℝ)))⁻¹ ^ blockInvRange X k n ω ∂P := by
    rw [hint_eq]
    exact phiBlockClosedProd_pos hX.pos_param hθ_pos (k (n - 1)) (k n)
  refine ⟨?_⟩
  rw [tiltedBlockMeasure_apply_eq_ofReal_setIntegral hX k μ n MeasurableSet.univ,
    Measure.restrict_univ, blockLogMGF_def, Real.exp_log hpos, div_self hpos.ne',
    ENNReal.ofReal_one]

/-- Block logarithmic generating function asymptotic expansion
`blockLogMGF P X k n (μ n) = -2 c log (cosh (μ n / 2)) + o(μ n)` for a once-reinforced random
walk along a strictly increasing positive sequence `k` and positive parameters `μ_n → ∞` with
`μ_n = o(k_n)` and `k_{n-1} μ_n / k_n → 0`. -/
theorem IsOnceReinforcedWalk.blockLogMGF_sub_two_mul_log_cosh_isLittleO
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ}
    (hX : IsOnceReinforcedWalk P c X) {k : ℕ → ℕ}
    (hk_mono : StrictMonoOn k (Set.Ici 1)) (hk_pos : ∀ n ≥ 1, 1 ≤ k n)
    {μ : ℕ → ℝ} (hμ_pos : ∀ n ≥ 2, 0 < μ n) (hμ_top : Tendsto μ atTop atTop)
    (hμ_o : μ =o[atTop] (fun n : ℕ ↦ (k n : ℝ)))
    (hμ_prev : Tendsto (fun n : ℕ ↦ (k (n - 1) : ℝ) * μ n / (k n : ℝ)) atTop (𝓝 0)) :
    (fun n : ℕ ↦ blockLogMGF P X k n (μ n) -
      (-2 * c * Real.log (Real.cosh (μ n / 2)))) =o[atTop] μ := by
  refine (log_phiBlockClosedProd_sub_two_mul_log_cosh_isLittleO
    hX.pos_param hk_mono hk_pos hμ_pos hμ_top hμ_o hμ_prev).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 2] with n hn2
  have ha : 1 ≤ k (n - 1) := hk_pos (n - 1) (by omega)
  have hab : k (n - 1) ≤ k n := (hk_mono (by omega : 1 ≤ n - 1) (by omega : 1 ≤ n) (by omega)).le
  rw [hX.blockLogMGF_eq ha hab (hμ_pos n hn2)]

/-- Linear block logarithmic generating function asymptotic expansion
`blockLogMGF P X k n (μ n) + c * μ n = o(μ n)` under the block growth hypotheses. -/
theorem IsOnceReinforcedWalk.blockLogMGF_add_mul_isLittleO
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ}
    (hX : IsOnceReinforcedWalk P c X) {k : ℕ → ℕ}
    (hk_mono : StrictMonoOn k (Set.Ici 1)) (hk_pos : ∀ n ≥ 1, 1 ≤ k n)
    {μ : ℕ → ℝ} (hμ_pos : ∀ n ≥ 2, 0 < μ n) (hμ_top : Tendsto μ atTop atTop)
    (hμ_o : μ =o[atTop] (fun n : ℕ ↦ (k n : ℝ)))
    (hμ_prev : Tendsto (fun n : ℕ ↦ (k (n - 1) : ℝ) * μ n / (k n : ℝ)) atTop (𝓝 0)) :
    (fun n : ℕ ↦ blockLogMGF P X k n (μ n) + c * μ n) =o[atTop] μ := by
  refine (log_phiBlockClosedProd_add_mul_isLittleO
    hX.pos_param hk_mono hk_pos hμ_pos hμ_top hμ_o hμ_prev).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 2] with n hn2
  have ha : 1 ≤ k (n - 1) := hk_pos (n - 1) (by omega)
  have hab : k (n - 1) ≤ k n := (hk_mono (by omega : 1 ≤ n - 1) (by omega : 1 ≤ n) (by omega)).le
  rw [hX.blockLogMGF_eq ha hab (hμ_pos n hn2)]
  ring

private lemma tiltedBlockMeasure_event_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ}
    (hX : IsOnceReinforcedWalk P c X) {k : ℕ → ℕ} {μ μ' : ℕ → ℝ} {n : ℕ}
    (ha : 1 ≤ k (n - 1)) (hab : k (n - 1) ≤ k n) (hμ' : 0 < μ' n) {x : ℝ} {s : Set Ω}
    (hs : MeasurableSet s)
    (hlog : ∀ ω ∈ s,
      ((blockInvRange X k n ω : ℝ) - x) *
        (Real.log (Real.cosh (μ' n / (k n : ℝ))) -
          Real.log (Real.cosh (μ n / (k n : ℝ)))) ≤ 0) :
    (tiltedBlockMeasure P X k μ n).real s ≤
      Real.exp (blockLogMGF P X k n (μ' n) - blockLogMGF P X k n (μ n) +
        x * (Real.log (Real.cosh (μ' n / (k n : ℝ))) -
          Real.log (Real.cosh (μ n / (k n : ℝ))))) := by
  set θ : ℝ := μ n / (k n : ℝ)
  set θ' : ℝ := μ' n / (k n : ℝ)
  set H : ℝ := blockLogMGF P X k n (μ n)
  set H' : ℝ := blockLogMGF P X k n (μ' n)
  have _hprob' : IsProbabilityMeasure (tiltedBlockMeasure P X k μ' n) :=
    hX.isProbabilityMeasure_tiltedBlockMeasure ha hab hμ'
  set E : ℝ := H' - H + x * (Real.log (Real.cosh θ') - Real.log (Real.cosh θ))
  have hpt : ∀ ω ∈ s,
      (Real.cosh θ)⁻¹ ^ blockInvRange X k n ω / Real.exp H ≤
        Real.exp E * ((Real.cosh θ')⁻¹ ^ blockInvRange X k n ω / Real.exp H') := by
    intro ω hω
    have hω_le := hlog ω hω
    rw [inv_cosh_pow_eq_exp θ, inv_cosh_pow_eq_exp θ', div_eq_mul_inv, div_eq_mul_inv,
      ← Real.exp_neg, ← Real.exp_neg, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
      Real.exp_le_exp]
    dsimp only [E]
    linarith
  have hint : Integrable
      (fun ω ↦ (Real.cosh θ)⁻¹ ^ blockInvRange X k n ω / Real.exp H) P := by
    simp_rw [blockInvRange_def]
    exact (hX.integrable_sech_pow_invRange_sub (k (n - 1)) (k n) θ).div_const _
  have hint' : Integrable
      (fun ω ↦ Real.exp E * ((Real.cosh θ')⁻¹ ^ blockInvRange X k n ω / Real.exp H')) P := by
    simp_rw [blockInvRange_def]
    exact ((hX.integrable_sech_pow_invRange_sub (k (n - 1)) (k n) θ').div_const _).const_mul _
  calc (tiltedBlockMeasure P X k μ n).real s
      = ∫ ω in s, ((Real.cosh θ)⁻¹ ^ blockInvRange X k n ω / Real.exp H) ∂P := by
        rw [tiltedBlockMeasure_real_eq_setIntegral hX k μ n hs, ← integral_div]
    _ ≤ ∫ ω in s, Real.exp E * ((Real.cosh θ')⁻¹ ^ blockInvRange X k n ω / Real.exp H') ∂P :=
        setIntegral_mono_on hint.integrableOn hint'.integrableOn hs hpt
    _ = Real.exp E * (tiltedBlockMeasure P X k μ' n).real s := by
        rw [integral_const_mul, integral_div,
          ← tiltedBlockMeasure_real_eq_setIntegral hX k μ' n hs]
    _ ≤ Real.exp E * 1 :=
        mul_le_mul_of_nonneg_left (measureReal_le_one_local s) (Real.exp_pos E).le
    _ = Real.exp E := mul_one _

private lemma tiltedBlockMeasure_left_tail_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ}
    (hX : IsOnceReinforcedWalk P c X) {k : ℕ → ℕ} {μ μ' : ℕ → ℝ} {n : ℕ}
    (ha : 1 ≤ k (n - 1)) (hab : k (n - 1) ≤ k n) (hμ : 0 < μ n) (hμμ' : μ n ≤ μ' n) (x : ℝ) :
    (tiltedBlockMeasure P X k μ n).real {ω | (blockInvRange X k n ω : ℝ) ≤ x} ≤
      Real.exp (blockLogMGF P X k n (μ' n) - blockLogMGF P X k n (μ n) +
        x * (Real.log (Real.cosh (μ' n / (k n : ℝ))) -
          Real.log (Real.cosh (μ n / (k n : ℝ))))) := by
  have hk_pos : (0 : ℝ) < (k n : ℝ) := Nat.cast_pos.mpr (ha.trans hab)
  have hθ_pos : 0 < μ n / (k n : ℝ) := div_pos hμ hk_pos
  have hθ_le : μ n / (k n : ℝ) ≤ μ' n / (k n : ℝ) := div_le_div_of_nonneg_right hμμ' hk_pos.le
  have hlog_nn : 0 ≤
      Real.log (Real.cosh (μ' n / (k n : ℝ))) - Real.log (Real.cosh (μ n / (k n : ℝ))) :=
    sub_nonneg.mpr (Real.log_le_log (Real.cosh_pos _) (cosh_le_cosh_of_nonneg hθ_pos.le hθ_le))
  refine tiltedBlockMeasure_event_le hX ha hab (hμ.trans_le hμμ')
    (measurable_blockInvRange hX.measurable_walk k n (t := {m : ℕ | (m : ℝ) ≤ x})
      MeasurableSet.of_discrete)
    fun ω hω ↦ mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hω) hlog_nn

private lemma tiltedBlockMeasure_right_tail_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ}
    (hX : IsOnceReinforcedWalk P c X) {k : ℕ → ℕ} {μ μ' : ℕ → ℝ} {n : ℕ}
    (ha : 1 ≤ k (n - 1)) (hab : k (n - 1) ≤ k n) (hμ' : 0 < μ' n) (hμ'μ : μ' n ≤ μ n) (x : ℝ) :
    (tiltedBlockMeasure P X k μ n).real {ω | x ≤ (blockInvRange X k n ω : ℝ)} ≤
      Real.exp (blockLogMGF P X k n (μ' n) - blockLogMGF P X k n (μ n) +
        x * (Real.log (Real.cosh (μ' n / (k n : ℝ))) -
          Real.log (Real.cosh (μ n / (k n : ℝ))))) := by
  have hk_pos : (0 : ℝ) < (k n : ℝ) := Nat.cast_pos.mpr (ha.trans hab)
  have hθ'_pos : 0 < μ' n / (k n : ℝ) := div_pos hμ' hk_pos
  have hθ'_le : μ' n / (k n : ℝ) ≤ μ n / (k n : ℝ) := div_le_div_of_nonneg_right hμ'μ hk_pos.le
  have hlog_np :
      Real.log (Real.cosh (μ' n / (k n : ℝ))) - Real.log (Real.cosh (μ n / (k n : ℝ))) ≤ 0 :=
    sub_nonpos.mpr (Real.log_le_log (Real.cosh_pos _) (cosh_le_cosh_of_nonneg hθ'_pos.le hθ'_le))
  refine tiltedBlockMeasure_event_le hX ha hab hμ'
    (measurable_blockInvRange hX.measurable_walk k n (t := {m : ℕ | x ≤ (m : ℝ)})
      MeasurableSet.of_discrete)
    fun ω hω ↦ mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hω) hlog_np

private lemma tilted_exponent_asymptotic_isLittleO
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ}
    (hX : IsOnceReinforcedWalk P c X) {k : ℕ → ℕ}
    (hk_mono : StrictMonoOn k (Set.Ici 1)) (hk_pos : ∀ n ≥ 1, 1 ≤ k n)
    {μ : ℕ → ℝ} (hμ_pos : ∀ n ≥ 2, 0 < μ n) (hμ_top : Tendsto μ atTop atTop)
    (hμ_o : μ =o[atTop] (fun n : ℕ ↦ (k n : ℝ)))
    (hμ_prev : Tendsto (fun n : ℕ ↦ (k (n - 1) : ℝ) * μ n / (k n : ℝ)) atTop (𝓝 0))
    {r : ℝ} (hr : 0 < r) (s : ℝ) :
    (fun n : ℕ ↦
      (blockLogMGF P X k n (r * μ n) - blockLogMGF P X k n (μ n) +
        (s * (c * (k n : ℝ) ^ 2 / μ n)) *
          (Real.log (Real.cosh ((r * μ n) / (k n : ℝ))) -
            Real.log (Real.cosh (μ n / (k n : ℝ))))) -
        ((-c * (r - 1) + s * c * (r ^ 2 - 1) / 2) * μ n)) =o[atTop] μ := by
  let μ' : ℕ → ℝ := fun n ↦ r * μ n
  have hμ'_pos : ∀ n ≥ 2, 0 < μ' n := fun n hn ↦ mul_pos hr (hμ_pos n hn)
  have hμ'_top : Tendsto μ' atTop atTop := Tendsto.const_mul_atTop hr hμ_top
  have hμ'_o : μ' =o[atTop] (fun n : ℕ ↦ (k n : ℝ)) := hμ_o.const_mul_left r
  have hμ'_prev : Tendsto (fun n : ℕ ↦ (k (n - 1) : ℝ) * μ' n / (k n : ℝ)) atTop (𝓝 0) := by
    have h := hμ_prev.const_mul r
    rw [mul_zero] at h
    exact h.congr fun n ↦ by dsimp only [μ']; ring
  have hH_r_raw := hX.blockLogMGF_add_mul_isLittleO hk_mono hk_pos hμ'_pos hμ'_top hμ'_o hμ'_prev
  have hH_r : (fun n : ℕ ↦ blockLogMGF P X k n (r * μ n) + c * (r * μ n)) =o[atTop] μ :=
    hH_r_raw.trans_isBigO ((isBigO_refl μ atTop).const_mul_left r)
  have hH_1 := hX.blockLogMGF_add_mul_isLittleO hk_mono hk_pos hμ_pos hμ_top hμ_o hμ_prev
  have hH_diff : (fun n : ℕ ↦
      blockLogMGF P X k n (r * μ n) - blockLogMGF P X k n (μ n) - (-c * (r - 1) * μ n)) =o[atTop]
      μ := by
    convert hH_r.sub hH_1 using 1
    ext n; ring
  let θ : ℕ → ℝ := fun n ↦ μ n / (k n : ℝ)
  have hθ0 : Tendsto θ atTop (𝓝 0) := hμ_o.tendsto_div_nhds_zero
  have hcosh_o := log_cosh_mul_sub_log_cosh_isLittleO r hθ0
  let x : ℕ → ℝ := fun n ↦ s * (c * (k n : ℝ) ^ 2 / μ n)
  have hx_cosh_raw : (fun n : ℕ ↦
      x n * (Real.log (Real.cosh (r * θ n)) - Real.log (Real.cosh (θ n)) -
        (r ^ 2 - 1) * (θ n) ^ 2 / 2)) =o[atTop] (fun n : ℕ ↦ x n * (θ n) ^ 2) :=
    (isBigO_refl x atTop).mul_isLittleO hcosh_o
  have hxθ_bigO : (fun n : ℕ ↦ x n * (θ n) ^ 2) =O[atTop] μ := by
    refine Asymptotics.IsBigO.congr' ((isBigO_refl μ atTop).const_mul_left (s * c)) ?_
      EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop 2] with n hn2
    have hkn_pos : (0 : ℝ) < (k n : ℝ) := Nat.cast_pos.mpr (hk_pos n (by omega))
    have hμn_pos : 0 < μ n := hμ_pos n hn2
    dsimp only [x, θ]
    field_simp [hkn_pos.ne', hμn_pos.ne']
  have hx_cosh : (fun n : ℕ ↦
      x n * (Real.log (Real.cosh ((r * μ n) / (k n : ℝ))) -
        Real.log (Real.cosh (μ n / (k n : ℝ)))) -
        (s * c * (r ^ 2 - 1) / 2) * μ n) =o[atTop] μ := by
    refine (hx_cosh_raw.trans_isBigO hxθ_bigO).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop 2] with n hn2
    have hkn_pos : (0 : ℝ) < (k n : ℝ) := Nat.cast_pos.mpr (hk_pos n (by omega))
    have hμn_pos : 0 < μ n := hμ_pos n hn2
    dsimp only [x, θ]
    rw [show r * (μ n / (k n : ℝ)) = (r * μ n) / (k n : ℝ) by ring]
    field_simp [hkn_pos.ne', hμn_pos.ne']
  convert hH_diff.add hx_cosh using 1
  ext n; dsimp only [x]; ring

/-- Exponential left-tail and right-tail bounds under the tilted block measure
`tiltedBlockMeasure P X k μ n` around `c * (k n)^2 / μ n` for `0 < ε < 1 / 2`. -/
theorem IsOnceReinforcedWalk.exists_tiltedBlockMeasure_tail_bounds
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ}
    (hX : IsOnceReinforcedWalk P c X) {k : ℕ → ℕ}
    (hk_mono : StrictMonoOn k (Set.Ici 1)) (hk_pos : ∀ n ≥ 1, 1 ≤ k n)
    {μ : ℕ → ℝ} (hμ_pos : ∀ n ≥ 2, 0 < μ n) (hμ_top : Tendsto μ atTop atTop)
    (hμ_o : μ =o[atTop] (fun n : ℕ ↦ (k n : ℝ)))
    (hμ_prev : Tendsto (fun n : ℕ ↦ (k (n - 1) : ℝ) * μ n / (k n : ℝ)) atTop (𝓝 0))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∃ γ > 0, ∀ᶠ n : ℕ in atTop,
      (tiltedBlockMeasure P X k μ n).real
        {ω | (blockInvRange X k n ω : ℝ) ≤ (1 - ε) * (c * (k n : ℝ) ^ 2 / μ n)} ≤
        Real.exp (-γ * μ n) ∧
      (tiltedBlockMeasure P X k μ n).real
        {ω | (1 + ε) * (c * (k n : ℝ) ^ 2 / μ n) ≤ (blockInvRange X k n ω : ℝ)} ≤
        Real.exp (-γ * μ n) := by
  have hc : 0 < c := hX.pos_param
  let γ : ℝ := (c / 4) * min (ε ^ 2 + ε ^ 3) (ε ^ 2 - ε ^ 3)
  have hε_diff_pos : 0 < ε ^ 2 - ε ^ 3 := by
    have : ε ^ 2 - ε ^ 3 = ε ^ 2 * (1 - ε) := by ring
    rw [this]; exact mul_pos (sq_pos_of_pos hε0) (by linarith)
  have hγ_pos : 0 < γ :=
    mul_pos (by positivity) (lt_min (by positivity) hε_diff_pos)
  refine ⟨γ, hγ_pos, ?_⟩
  have hL_o := tilted_exponent_asymptotic_isLittleO hX hk_mono hk_pos hμ_pos hμ_top hμ_o hμ_prev
    (show 0 < 1 + ε by linarith) (1 - ε)
  have hR_o := tilted_exponent_asymptotic_isLittleO hX hk_mono hk_pos hμ_pos hμ_top hμ_o hμ_prev
    (show 0 < 1 - ε by linarith) (1 + ε)
  filter_upwards [eventually_ge_atTop 2,
    (Asymptotics.isLittleO_iff.mp hL_o) hγ_pos,
    (Asymptotics.isLittleO_iff.mp hR_o) hγ_pos] with n hn2 hL_err hR_err
  have ha : 1 ≤ k (n - 1) := hk_pos (n - 1) (by omega)
  have hab : k (n - 1) ≤ k n := (hk_mono (by omega : 1 ≤ n - 1) (by omega : 1 ≤ n) (by omega)).le
  have hμn : 0 < μ n := hμ_pos n hn2
  simp only [Real.norm_eq_abs, abs_of_pos hμn] at hL_err hR_err
  refine ⟨?_, ?_⟩
  · have htail := tiltedBlockMeasure_left_tail_le hX ha hab hμn
      (μ' := fun m ↦ (1 + ε) * μ m) (by nlinarith) ((1 - ε) * (c * (k n : ℝ) ^ 2 / μ n))
    refine htail.trans (Real.exp_le_exp.mpr ?_)
    have herr := (le_abs_self _).trans hL_err
    have hcoef : -c * ((1 + ε) - 1) + (1 - ε) * c * ((1 + ε) ^ 2 - 1) / 2 =
        -(c / 2) * (ε ^ 2 + ε ^ 3) := by ring
    have hγ_le : γ ≤ (c / 4) * (ε ^ 2 + ε ^ 3) :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
    rw [hcoef] at herr
    nlinarith
  · have htail := tiltedBlockMeasure_right_tail_le hX ha hab
      (μ' := fun m ↦ (1 - ε) * μ m) (mul_pos (by linarith) hμn) (by nlinarith)
      ((1 + ε) * (c * (k n : ℝ) ^ 2 / μ n))
    refine htail.trans (Real.exp_le_exp.mpr ?_)
    have herr := (le_abs_self _).trans hR_err
    have hcoef : -c * ((1 - ε) - 1) + (1 + ε) * c * ((1 - ε) ^ 2 - 1) / 2 =
        -(c / 2) * (ε ^ 2 - ε ^ 3) := by ring
    have hγ_le : γ ≤ (c / 4) * (ε ^ 2 - ε ^ 3) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
    rw [hcoef] at herr
    nlinarith

/-- Under the tilted block measure `tiltedBlockMeasure P X k μ n`, the probability that
`blockInvRange X k n` lies in `[(1 - ε) c k_n^2 / μ_n, (1 + ε) c k_n^2 / μ_n]` converges to `1`
as `n → ∞`. -/
theorem IsOnceReinforcedWalk.tendsto_tiltedBlockMeasure_window_one
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ}
    (hX : IsOnceReinforcedWalk P c X) {k : ℕ → ℕ}
    (hk_mono : StrictMonoOn k (Set.Ici 1)) (hk_pos : ∀ n ≥ 1, 1 ≤ k n)
    {μ : ℕ → ℝ} (hμ_pos : ∀ n ≥ 2, 0 < μ n) (hμ_top : Tendsto μ atTop atTop)
    (hμ_o : μ =o[atTop] (fun n : ℕ ↦ (k n : ℝ)))
    (hμ_prev : Tendsto (fun n : ℕ ↦ (k (n - 1) : ℝ) * μ n / (k n : ℝ)) atTop (𝓝 0))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    Tendsto (fun n : ℕ ↦ (tiltedBlockMeasure P X k μ n).real
      {ω | (1 - ε) * (c * (k n : ℝ) ^ 2 / μ n) ≤ (blockInvRange X k n ω : ℝ) ∧
        (blockInvRange X k n ω : ℝ) ≤ (1 + ε) * (c * (k n : ℝ) ^ 2 / μ n)})
      atTop (𝓝 1) := by
  rcases hX.exists_tiltedBlockMeasure_tail_bounds hk_mono hk_pos hμ_pos hμ_top hμ_o hμ_prev
      hε0 hε1 with ⟨γ, hγ_pos, htails⟩
  have hexp0 : Tendsto (fun n : ℕ ↦ 1 - 2 * Real.exp (-γ * μ n)) atTop (𝓝 1) := by
    have hbot : Tendsto (fun n : ℕ ↦ -γ * μ n) atTop atBot := by
      have h1 : Tendsto (fun n : ℕ ↦ -(γ * μ n)) atTop atBot :=
        tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop hγ_pos hμ_top)
      exact h1.congr fun n ↦ by ring
    simpa using tendsto_const_nhds.sub ((Real.tendsto_exp_atBot.comp hbot).const_mul 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hexp0 tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 2, htails] with n hn2 ⟨hL, hR⟩
    let Q := tiltedBlockMeasure P X k μ n
    have ha : 1 ≤ k (n - 1) := hk_pos (n - 1) (by omega)
    have hab : k (n - 1) ≤ k n :=
      (hk_mono (by omega : 1 ≤ n - 1) (by omega : 1 ≤ n) (by omega)).le
    have : IsProbabilityMeasure Q :=
      hX.isProbabilityMeasure_tiltedBlockMeasure ha hab (hμ_pos n hn2)
    set t : ℝ := c * (k n : ℝ) ^ 2 / μ n
    let W : Set Ω :=
      {ω | (1 - ε) * t ≤ (blockInvRange X k n ω : ℝ) ∧
        (blockInvRange X k n ω : ℝ) ≤ (1 + ε) * t}
    let L : Set Ω := {ω | (blockInvRange X k n ω : ℝ) ≤ (1 - ε) * t}
    let R : Set Ω := {ω | (1 + ε) * t ≤ (blockInvRange X k n ω : ℝ)}
    have hW_meas : MeasurableSet W :=
      measurable_blockInvRange hX.measurable_walk k n
        (t := {m : ℕ | (1 - ε) * t ≤ (m : ℝ) ∧ (m : ℝ) ≤ (1 + ε) * t})
        MeasurableSet.of_discrete
    have hcompl_sub : Wᶜ ⊆ L ∪ R := by
      intro ω hω
      simp only [W, L, R, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_union, not_and_or,
        not_le] at hω ⊢
      exact hω.imp le_of_lt le_of_lt
    have hcompl_le : Q.real Wᶜ ≤ 2 * Real.exp (-γ * μ n) := by
      calc Q.real Wᶜ ≤ Q.real (L ∪ R) := measureReal_mono hcompl_sub (measure_ne_top Q _)
        _ ≤ Q.real L + Q.real R := measureReal_union_le L R
        _ ≤ Real.exp (-γ * μ n) + Real.exp (-γ * μ n) := add_le_add hL hR
        _ = 2 * Real.exp (-γ * μ n) := by ring
    rw [probReal_compl_eq_one_sub hW_meas] at hcompl_le
    linarith
  · filter_upwards [eventually_ge_atTop 2] with n hn2
    have ha : 1 ≤ k (n - 1) := hk_pos (n - 1) (by omega)
    have hab : k (n - 1) ≤ k n :=
      (hk_mono (by omega : 1 ≤ n - 1) (by omega : 1 ≤ n) (by omega)).le
    have : IsProbabilityMeasure (tiltedBlockMeasure P X k μ n) :=
      hX.isProbabilityMeasure_tiltedBlockMeasure ha hab (hμ_pos n hn2)
    exact measureReal_le_one_local _

/-- Reverse change-of-measure lower bound for `P.real F` in terms of
`tiltedBlockMeasure P X k μ n`: on any measurable event `F` where `x ≤ blockInvRange X k n ω`,
`exp (blockLogMGF P X k n (μ n)) * (cosh (μ n / k n)) ^ x * (tiltedBlockMeasure P X k μ n).real F
≤ P.real F`. -/
theorem IsOnceReinforcedWalk.mul_tiltedBlockMeasure_real_le_measureReal
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ}
    (hX : IsOnceReinforcedWalk P c X) (k : ℕ → ℕ) (μ : ℕ → ℝ) (n : ℕ)
    {x : ℝ} {F : Set Ω} (hF : MeasurableSet F)
    (hsub : F ⊆ {ω | x ≤ (blockInvRange X k n ω : ℝ)}) :
    Real.exp (blockLogMGF P X k n (μ n)) *
        (Real.cosh (μ n / (k n : ℝ))) ^ x *
        (tiltedBlockMeasure P X k μ n).real F ≤
      P.real F := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  set θ : ℝ := μ n / (k n : ℝ)
  set H : ℝ := blockLogMGF P X k n (μ n)
  have hlog_nn : 0 ≤ Real.log (Real.cosh θ) := Real.log_nonneg (one_le_cosh_local θ)
  have hpt : ∀ ω ∈ F,
      (Real.cosh θ)⁻¹ ^ blockInvRange X k n ω ≤ ((Real.cosh θ) ^ x)⁻¹ := by
    intro ω hω
    have hxB : x ≤ (blockInvRange X k n ω : ℝ) := hsub hω
    rw [inv_cosh_pow_eq_exp, cosh_rpow_eq_exp, ← Real.exp_neg, Real.exp_le_exp]
    nlinarith
  have hint : Integrable (fun ω ↦ (Real.cosh θ)⁻¹ ^ blockInvRange X k n ω) P := by
    simp_rw [blockInvRange_def]
    exact hX.integrable_sech_pow_invRange_sub (k (n - 1)) (k n) θ
  have hset_le : ∫ ω in F, (Real.cosh θ)⁻¹ ^ blockInvRange X k n ω ∂P ≤
      ((Real.cosh θ) ^ x)⁻¹ * P.real F := by
    calc ∫ ω in F, (Real.cosh θ)⁻¹ ^ blockInvRange X k n ω ∂P
        ≤ ∫ _ω in F, ((Real.cosh θ) ^ x)⁻¹ ∂P :=
          setIntegral_mono_on hint.integrableOn integrableOn_const hF hpt
      _ = ((Real.cosh θ) ^ x)⁻¹ * P.real F := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
  rw [tiltedBlockMeasure_real_eq_setIntegral hX k μ n hF]
  have hexp_pos : 0 < Real.exp H := Real.exp_pos H
  have hrpow_pos : 0 < (Real.cosh θ) ^ x := Real.rpow_pos_of_pos (Real.cosh_pos θ) x
  calc Real.exp H * (Real.cosh θ) ^ x *
        ((∫ ω in F, (Real.cosh θ)⁻¹ ^ blockInvRange X k n ω ∂P) / Real.exp H)
      = (Real.cosh θ) ^ x * ∫ ω in F, (Real.cosh θ)⁻¹ ^ blockInvRange X k n ω ∂P := by
        field_simp [hexp_pos.ne']
    _ ≤ (Real.cosh θ) ^ x * (((Real.cosh θ) ^ x)⁻¹ * P.real F) :=
        mul_le_mul_of_nonneg_left hset_le hrpow_pos.le
    _ = P.real F := by field_simp [hrpow_pos.ne']

end TiltedBlockDeviations

end Papers.arxiv_2610_36790
