module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pjotr Buys, "Density of reliability roots
   of simple graphs in the unit disk", arXiv:2604.07541, https://arxiv.org/abs/2604.07541.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Complex.Conformal.Rouche

/-!
# Density of Roots of Perturbed Power Asymptotics (`RootsLemma`)

This module formalizes the complex-analytic roots-density lemma from Section 3 of
Pjotr Buys, *"Density of reliability roots of simple graphs in the unit disk"*
(`arXiv:2604.07541`) in Lean with standard axioms.

Given sequences `{f_n}_{n ≥ 1}` and `{g_n}_{n ≥ 1}` of holomorphic functions on the open unit
disk `Metric.ball (0 : ℂ) 1` such that `f_n → 1` uniformly on compact subsets of the open unit
disk and `g_n(z) / z ^ n → c ≠ 0` uniformly on compact subsets of `Metric.ball (0 : ℂ) 1 \ {0}`,
the zero set
`rootsLemmaZeroSet f g = {z ∈ Metric.ball 0 1 | ∃ n ≥ 1, ∃ m ≥ 3, f n z + m * g n z = 0}`
is dense in the open (and hence closed) unit disk. Moreover, if `f_n` and `g_n` are real-valued
on `(-1, 0)`, then the real zeros in `(-1, 0)` are dense in `[-1, 0]`.

## Main declarations

* `Papers.arxiv_2604_07541.rootsLemmaZeroSet`: the zero set in the open unit disk of
  `z ↦ f n z + m * g n z` over `n ≥ 1` and `m ≥ 3`.
* `Papers.arxiv_2604_07541.ball_subset_closure_rootsLemmaZeroSet` and
  `Papers.arxiv_2604_07541.rootsLemma`: density of `rootsLemmaZeroSet f g` in the open unit
  disk `Metric.ball (0 : ℂ) 1`.
* `Papers.arxiv_2604_07541.closedBall_subset_closure_rootsLemmaZeroSet`: density in the closed
  unit disk `Metric.closedBall (0 : ℂ) 1`.
* `Papers.arxiv_2604_07541.real_Icc_subset_closure_rootsLemmaZeroSet` and
  `Papers.arxiv_2604_07541.ofReal_Icc_subset_closure_rootsLemmaZeroSet`: density of real zeros
  in `Set.Icc (-1 : ℝ) 0` when `f_n` and `g_n` are real-valued on `Set.Ioo (-1 : ℝ) 0`.
* `Papers.arxiv_2604_07541.rootsLemma_of_quotient`: quotient-factored specialization where
  `g n z = z ^ n * q n z` on `Metric.ball (0 : ℂ) 1` and `q n → c` uniformly on compact subsets.

## Source correspondence

* `lem:rootslemma` (Section 3): `ball_subset_closure_rootsLemmaZeroSet`, `rootsLemma`,
  `closedBall_subset_closure_rootsLemmaZeroSet`, `real_Icc_subset_closure_rootsLemmaZeroSet`,
  `ofReal_Icc_subset_closure_rootsLemmaZeroSet`, and `rootsLemma_of_quotient`.
  Note that uniform convergence of `g n z / z ^ n` is formulated over compact subsets of
  `Metric.ball (0 : ℂ) 1 \ {0}` so that Lean's totalized division `0 / 0 = 0` at `z = 0` does not
  interfere; `rootsLemma_of_quotient` recovers the factored form across `Metric.ball (0 : ℂ) 1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_07541

open Complex Filter Metric
open scoped Topology

/-- The set of points `z` in the open unit disk satisfying `f n z + (m : ℂ) * g n z = 0` for some
`n ≥ 1` and `m ≥ 3`. -/
def rootsLemmaZeroSet (f g : ℕ → ℂ → ℂ) : Set ℂ :=
  {z ∈ Metric.ball (0 : ℂ) 1 |
    ∃ n : ℕ, 1 ≤ n ∧ ∃ m : ℕ, 3 ≤ m ∧ f n z + (m : ℂ) * g n z = 0}

/-- Definitional unfolding lemma for `rootsLemmaZeroSet`. -/
theorem rootsLemmaZeroSet_def (f g : ℕ → ℂ → ℂ) :
    rootsLemmaZeroSet f g =
      {z ∈ Metric.ball (0 : ℂ) 1 |
        ∃ n : ℕ, 1 ≤ n ∧ ∃ m : ℕ, 3 ≤ m ∧ f n z + (m : ℂ) * g n z = 0} := by
  exact rfl

/-- Membership characterization for `rootsLemmaZeroSet`. -/
@[simp, grind =]
theorem mem_rootsLemmaZeroSet_iff (f g : ℕ → ℂ → ℂ) (z : ℂ) :
    z ∈ rootsLemmaZeroSet f g ↔
      z ∈ Metric.ball (0 : ℂ) 1 ∧
        ∃ n : ℕ, 1 ≤ n ∧ ∃ m : ℕ, 3 ≤ m ∧ f n z + (m : ℂ) * g n z = 0 := by
  exact Iff.rfl

/-! ### Private analytic and asymptotic helpers -/

/-- Choice of cycle length `m n = ⌊1 / (‖c‖ * ρ ^ n)⌋` for a target modulus `ρ ∈ (0, 1)`. -/
private noncomputable def mulCount (c : ℂ) (ρ : ℝ) (n : ℕ) : ℕ :=
  Nat.floor (1 / (‖c‖ * ρ ^ n))

/-- The cycle length `mulCount c ρ n` diverges to `+∞` when `c ≠ 0` and `0 < ρ < 1`. -/
private lemma tendsto_mulCount_atTop {c : ℂ} {ρ : ℝ} (hc : c ≠ 0) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    Tendsto (mulCount c ρ) atTop atTop := by
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hpow : Tendsto (fun n : ℕ ↦ ‖c‖ * ρ ^ n) atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun n ↦ mul_pos hc_pos (pow_pos hρ0 n)⟩
    simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1)
  have hinv : Tendsto (fun n : ℕ ↦ 1 / (‖c‖ * ρ ^ n)) atTop atTop := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_nhdsGT_zero.comp hpow
  exact tendsto_nat_floor_atTop.comp hinv

/-- For `c ≠ 0` and `0 < ρ < 1`, `(mulCount c ρ n : ℝ) * ‖c‖ * ρ ^ n → 1`. -/
private lemma tendsto_mulCount_mul_norm_mul_pow {c : ℂ} {ρ : ℝ} (hc : c ≠ 0) (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) :
    Tendsto (fun n : ℕ ↦ (mulCount c ρ n : ℝ) * ‖c‖ * ρ ^ n) atTop (𝓝 1) := by
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hpow : Tendsto (fun n : ℕ ↦ ‖c‖ * ρ ^ n) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1)
  have hlo : Tendsto (fun n : ℕ ↦ 1 - ‖c‖ * ρ ^ n) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hpow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds (fun n ↦ ?_) (fun n ↦ ?_)
  · have hpos : 0 < ‖c‖ * ρ ^ n := mul_pos hc_pos (pow_pos hρ0 n)
    have hmul := mul_le_mul_of_nonneg_right
      (Nat.sub_one_lt_floor (1 / (‖c‖ * ρ ^ n))).le hpos.le
    rw [sub_mul, one_div_mul_cancel hpos.ne', one_mul] at hmul
    exact (le_of_le_of_eq hmul (mul_assoc _ _ _).symm)
  · have hpos : 0 < ‖c‖ * ρ ^ n := mul_pos hc_pos (pow_pos hρ0 n)
    have hmul := mul_le_mul_of_nonneg_right
      (Nat.floor_le (div_nonneg zero_le_one hpos.le) : (mulCount c ρ n : ℝ) ≤ _) hpos.le
    rw [one_div_mul_cancel hpos.ne'] at hmul
    exact (le_of_eq_of_le (mul_assoc _ _ _) hmul)

/-- Approximate root modulus `((mulCount c ρ n : ℝ) * ‖c‖)⁻¹ ^ ((n : ℝ)⁻¹)`. -/
private noncomputable def approxRadius (c : ℂ) (ρ : ℝ) (n : ℕ) : ℝ :=
  ((mulCount c ρ n : ℝ) * ‖c‖)⁻¹ ^ ((n : ℝ)⁻¹)

private lemma approxRadius_pos {c : ℂ} {ρ : ℝ} {n : ℕ} (hc : c ≠ 0)
    (hm : 1 ≤ mulCount c ρ n) : 0 < approxRadius c ρ n :=
  Real.rpow_pos_of_pos (inv_pos.mpr (mul_pos (Nat.cast_pos.mpr hm) (norm_pos_iff.mpr hc))) _

private lemma approxRadius_pow {c : ℂ} {ρ : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hm : 1 ≤ mulCount c ρ n) (hc : c ≠ 0) :
    approxRadius c ρ n ^ n = ((mulCount c ρ n : ℝ) * ‖c‖)⁻¹ := by
  have hbase : 0 ≤ ((mulCount c ρ n : ℝ) * ‖c‖)⁻¹ :=
    inv_nonneg.mpr (mul_pos (Nat.cast_pos.mpr hm) (norm_pos_iff.mpr hc)).le
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold approxRadius
  rw [← Real.rpow_natCast, ← Real.rpow_mul hbase, inv_mul_cancel₀ hn0, Real.rpow_one]

private lemma tendsto_approxRadius {c : ℂ} {ρ : ℝ} (hc : c ≠ 0) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    Tendsto (approxRadius c ρ) atTop (𝓝 ρ) := by
  have ha_lim := tendsto_mulCount_mul_norm_mul_pow hc hρ0 hρ1
  have hev_m : ∀ᶠ n : ℕ in atTop, 1 ≤ mulCount c ρ n :=
    (tendsto_mulCount_atTop hc hρ0 hρ1).eventually_ge_atTop 1
  have hev_eq : ∀ᶠ n : ℕ in atTop,
      approxRadius c ρ n = ρ / (((mulCount c ρ n : ℝ) * ‖c‖ * ρ ^ n) ^ ((n : ℝ)⁻¹)) := by
    filter_upwards [eventually_ge_atTop 1, hev_m] with n hn hm
    have ha_pos : 0 < (mulCount c ρ n : ℝ) * ‖c‖ * ρ ^ n :=
      mul_pos (mul_pos (Nat.cast_pos.mpr hm) (norm_pos_iff.mpr hc)) (pow_pos hρ0 n)
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hbase : ((mulCount c ρ n : ℝ) * ‖c‖)⁻¹ =
        ρ ^ n / ((mulCount c ρ n : ℝ) * ‖c‖ * ρ ^ n) := by
      field_simp [(mul_pos (Nat.cast_pos.mpr hm) (norm_pos_iff.mpr hc)).ne', (pow_pos hρ0 n).ne']
    unfold approxRadius
    rw [hbase, Real.div_rpow (pow_pos hρ0 n).le ha_pos.le, ← Real.rpow_natCast ρ n,
      ← Real.rpow_mul hρ0.le, mul_inv_cancel₀ hn0, Real.rpow_one]
  have hdenom : Tendsto (fun n : ℕ ↦ ((mulCount c ρ n : ℝ) * ‖c‖ * ρ ^ n) ^ ((n : ℝ)⁻¹))
      atTop (𝓝 1) := by
    have hev_pos : ∀ᶠ n : ℕ in atTop, 0 < (mulCount c ρ n : ℝ) * ‖c‖ * ρ ^ n :=
      hev_m.mono fun n hm ↦
        mul_pos (mul_pos (Nat.cast_pos.mpr hm) (norm_pos_iff.mpr hc)) (pow_pos hρ0 n)
    have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp ha_lim
    rw [Real.log_one] at hlog
    have hinv_n : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hexp := Real.continuous_exp.continuousAt.tendsto.comp (hlog.mul hinv_n)
    rw [mul_zero, Real.exp_zero] at hexp
    exact hexp.congr' (hev_pos.mono fun n ha_pos ↦ (Real.rpow_def_of_pos ha_pos _).symm)
  have hdiv := (tendsto_const_nhds (x := ρ)).div hdenom one_ne_zero
  rw [div_one] at hdiv
  exact hdiv.congr' (hev_eq.mono fun _ h ↦ h.symm)

private lemma one_add_inv_pow_le_exp_one {n : ℕ} (hn : 1 ≤ n) :
    (1 + (n : ℝ)⁻¹) ^ n ≤ Real.exp 1 := by
  have h1 : 1 + (n : ℝ)⁻¹ ≤ Real.exp ((n : ℝ)⁻¹) := by
    simpa [add_comm] using Real.add_one_le_exp ((n : ℝ)⁻¹)
  calc
    (1 + (n : ℝ)⁻¹) ^ n ≤ (Real.exp ((n : ℝ)⁻¹)) ^ n := pow_le_pow_left₀ (by positivity) h1 n
    _ = Real.exp 1 := by
      rw [← Real.exp_nat_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega))]

private lemma one_sub_inv_pow_le_exp_neg_one {n : ℕ} (hn : 1 ≤ n) :
    (1 - (n : ℝ)⁻¹) ^ n ≤ Real.exp (-1) := by
  have h0 : 0 ≤ 1 - (n : ℝ)⁻¹ := by
    linarith [inv_le_one_of_one_le₀ (by exact_mod_cast hn : (1 : ℝ) ≤ n)]
  have h1 : 1 - (n : ℝ)⁻¹ ≤ Real.exp (-(n : ℝ)⁻¹) := by
    simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(n : ℝ)⁻¹)
  calc
    (1 - (n : ℝ)⁻¹) ^ n ≤ (Real.exp (-(n : ℝ)⁻¹)) ^ n := pow_le_pow_left₀ h0 h1 n
    _ = Real.exp (-1) := by
      rw [← Real.exp_nat_mul, mul_neg, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega))]

private lemma one_add_pow_succ {R : Type*} [CommRing R] (x : R) (k : ℕ) :
    (1 + x) ^ (k + 1) = 1 + (k + 1 : R) * x +
      ∑ j ∈ Finset.range k, (Nat.choose (k + 1) (j + 2) : R) * x ^ (j + 2) := by
  rw [add_comm 1 x, add_pow x 1 (k + 1)]
  simp only [one_pow, mul_one]
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, zero_add, pow_one,
    Nat.choose_one_right]
  have hsum :
      ∑ j ∈ Finset.range k, x ^ (j + 1 + 1) * (Nat.choose (k + 1) (j + 1 + 1) : R) =
        ∑ j ∈ Finset.range k, (Nat.choose (k + 1) (j + 2) : R) * x ^ (j + 2) :=
    Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  rw [hsum]
  push_cast
  ring

private lemma norm_one_sub_one_add_pow_ge {n : ℕ} (hn : 1 ≤ n) {u : ℂ}
    (hu : ‖u‖ = (n : ℝ)⁻¹) : 3 - Real.exp 1 ≤ ‖1 - (1 + u) ^ n‖ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hn0 : (k + 1 : ℝ) ≠ 0 := by positivity
  have hpow_c := one_add_pow_succ u k
  have hpow_r := one_add_pow_succ (((k + 1 : ℕ) : ℝ)⁻¹) k
  have hmul : ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ)⁻¹) = 1 := by
    push_cast
    exact mul_inv_cancel₀ hn0
  set S_c : ℂ := ∑ j ∈ Finset.range k, ((Nat.choose (k + 1) (j + 2) : ℂ) * u ^ (j + 2))
  set S_r : ℝ := ∑ j ∈ Finset.range k,
    ((Nat.choose (k + 1) (j + 2) : ℝ) * (((k + 1 : ℕ) : ℝ)⁻¹) ^ (j + 2))
  have hS_le : ‖S_c‖ ≤ S_r := by
    refine (norm_sum_le _ _).trans_eq ?_
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [norm_mul, Complex.norm_natCast, norm_pow, hu]
  have hSr_le : S_r ≤ Real.exp 1 - 2 := by
    have h1 := one_add_inv_pow_le_exp_one (n := k + 1) (Nat.succ_pos k)
    have hpow_r' : (1 + ((k + 1 : ℕ) : ℝ)⁻¹) ^ (k + 1) = 2 + S_r := by
      rw [hpow_r]
      push_cast at hmul ⊢
      linarith
    linarith
  have hmain_norm : ‖((k + 1 : ℂ) * u)‖ = 1 := by
    rw [norm_mul, ← Nat.cast_succ, Complex.norm_natCast, hu]
    push_cast
    exact mul_inv_cancel₀ hn0
  have hsub : (1 + u) ^ (k + 1) - 1 = (k + 1 : ℂ) * u + S_c := by
    rw [hpow_c]
    ring
  have htri : ‖(k + 1 : ℂ) * u‖ - ‖S_c‖ ≤ ‖(1 + u) ^ (k + 1) - 1‖ := by
    have hle : ‖(k + 1 : ℂ) * u‖ ≤ ‖(k + 1 : ℂ) * u + S_c‖ + ‖S_c‖ := by
      simpa using norm_add_le ((k + 1 : ℂ) * u + S_c) (-S_c)
    rw [hsub]
    linarith
  rw [norm_sub_rev]
  linarith

private lemma annulus_isCompact (δ₁ δ₂ : ℝ) :
    IsCompact (Metric.closedBall (0 : ℂ) δ₂ \ Metric.ball (0 : ℂ) δ₁) :=
  (isCompact_closedBall 0 δ₂).diff Metric.isOpen_ball

private lemma annulus_subset_ball_diff_zero {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : δ₂ < 1) :
    Metric.closedBall (0 : ℂ) δ₂ \ Metric.ball (0 : ℂ) δ₁ ⊆ Metric.ball (0 : ℂ) 1 \ {0} := by
  intro z hz
  rw [Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball, dist_zero_right, not_lt] at hz
  refine ⟨?_, ?_⟩
  · rw [Metric.mem_ball, dist_zero_right]
    exact hz.1.trans_lt hδ₂
  · rw [Set.mem_singleton_iff]
    intro h0
    rw [h0, norm_zero] at hz
    linarith

private lemma norm_perturbation_le {f g : ℕ → ℂ → ℂ} {c : ℂ} {ρ : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hm : 1 ≤ mulCount c ρ n) (hc : c ≠ 0) {z₀ z : ℂ} (hz₀ : ‖z₀‖ = approxRadius c ρ n)
    (hz : z ∈ Metric.closedBall z₀ (‖z₀‖ / (n : ℝ))) (hz_ne : z ≠ 0) :
    ‖f n z + (mulCount c ρ n : ℂ) * g n z - (1 + (mulCount c ρ n : ℂ) * c * z ^ n)‖ ≤
      ‖f n z - 1‖ + (Real.exp 1 / ‖c‖) * ‖g n z / z ^ n - c‖ := by
  have hzn_ne : z ^ n ≠ 0 := pow_ne_zero n hz_ne
  have hid : f n z + (mulCount c ρ n : ℂ) * g n z - (1 + (mulCount c ρ n : ℂ) * c * z ^ n) =
      (f n z - 1) + ((mulCount c ρ n : ℂ) * z ^ n) * (g n z / z ^ n - c) := by
    field_simp [hzn_ne]
    ring
  rw [hid]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
  gcongr
  have hz_bound : ‖z‖ ≤ ‖z₀‖ * (1 + (n : ℝ)⁻¹) := by
    have hdist : ‖z - z₀‖ ≤ ‖z₀‖ / (n : ℝ) := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    calc
      ‖z‖ = ‖z₀ + (z - z₀)‖ := by ring_nf
      _ ≤ ‖z₀‖ + ‖z - z₀‖ := norm_add_le _ _
      _ ≤ ‖z₀‖ + ‖z₀‖ / (n : ℝ) := add_le_add_right hdist _
      _ = ‖z₀‖ * (1 + (n : ℝ)⁻¹) := by ring
  have hpow_bound : ‖z‖ ^ n ≤ ‖z₀‖ ^ n * Real.exp 1 := by
    calc
      ‖z‖ ^ n ≤ (‖z₀‖ * (1 + (n : ℝ)⁻¹)) ^ n := pow_le_pow_left₀ (norm_nonneg z) hz_bound n
      _ = ‖z₀‖ ^ n * (1 + (n : ℝ)⁻¹) ^ n := mul_pow _ _ _
      _ ≤ ‖z₀‖ ^ n * Real.exp 1 := by
        gcongr
        exact one_add_inv_pow_le_exp_one hn
  have hpow_z₀ : ‖z₀‖ ^ n = ((mulCount c ρ n : ℝ) * ‖c‖)⁻¹ := by
    rw [hz₀, approxRadius_pow hn hm hc]
  have hm0 : (mulCount c ρ n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc0 : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc
  calc
    (mulCount c ρ n : ℝ) * ‖z‖ ^ n ≤ (mulCount c ρ n : ℝ) * (‖z₀‖ ^ n * Real.exp 1) := by
      gcongr
    _ = Real.exp 1 / ‖c‖ := by
      rw [hpow_z₀]
      field_simp [hm0, hc0]

private lemma norm_perturbation_lt_of_unif {f g : ℕ → ℂ → ℂ} {c : ℂ} {ρ δ : ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hm : 1 ≤ mulCount c ρ n) (hc : c ≠ 0) {z₀ z : ℂ}
    (hz₀ : ‖z₀‖ = approxRadius c ρ n) (hz : z ∈ Metric.closedBall z₀ (‖z₀‖ / (n : ℝ)))
    (hz_ne : z ≠ 0) (hf_u : ‖f n z - 1‖ < δ / 2)
    (hg_u : ‖g n z / z ^ n - c‖ < (δ / 2) * (‖c‖ / Real.exp 1)) :
    ‖f n z + (mulCount c ρ n : ℂ) * g n z - (1 + (mulCount c ρ n : ℂ) * c * z ^ n)‖ < δ := by
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hpert := norm_perturbation_le (f := f) (g := g) hn hm hc hz₀ hz hz_ne
  have hbound : (Real.exp 1 / ‖c‖) * ‖g n z / z ^ n - c‖ < δ / 2 := by
    calc
      (Real.exp 1 / ‖c‖) * ‖g n z / z ^ n - c‖ <
          (Real.exp 1 / ‖c‖) * ((δ / 2) * (‖c‖ / Real.exp 1)) := by gcongr
      _ = δ / 2 := by field_simp [hexp_pos.ne', hc_pos.ne']
  calc
    ‖f n z + (mulCount c ρ n : ℂ) * g n z - (1 + (mulCount c ρ n : ℂ) * c * z ^ n)‖
      ≤ ‖f n z - 1‖ + (Real.exp 1 / ‖c‖) * ‖g n z / z ^ n - c‖ := hpert
    _ < δ / 2 + δ / 2 := add_lt_add hf_u hbound
    _ = δ := add_halves δ

private lemma eventually_unif_perturbation_bounds {f g : ℕ → ℂ → ℂ} {c : ℂ} {K : Set ℂ} {δ : ℝ}
    (hc : c ≠ 0) (hδ : 0 < δ) (hK_sub : K ⊆ Metric.ball (0 : ℂ) 1 \ {0}) (hK_cpct : IsCompact K)
    (hf_lim : ∀ K : Set ℂ, K ⊆ Metric.ball 0 1 → IsCompact K →
      TendstoUniformlyOn f (fun _ ↦ 1) Filter.atTop K)
    (hg_lim : ∀ K : Set ℂ, K ⊆ Metric.ball 0 1 \ {0} → IsCompact K →
      TendstoUniformlyOn (fun n z ↦ g n z / z ^ n) (fun _ ↦ c) Filter.atTop K) :
    ∀ᶠ n : ℕ in atTop,
      (∀ z ∈ K, ‖f n z - 1‖ < δ / 2) ∧
      (∀ z ∈ K, ‖g n z / z ^ n - c‖ < (δ / 2) * (‖c‖ / Real.exp 1)) := by
  have hf_u : ∀ᶠ n : ℕ in atTop, ∀ z ∈ K, ‖f n z - 1‖ < δ / 2 := by
    have hu := (Metric.tendstoUniformlyOn_iff.mp
      (hf_lim K (hK_sub.trans Set.sdiff_subset) hK_cpct)) (δ / 2) (half_pos hδ)
    filter_upwards [hu] with n hn z hz
    have h := hn z hz
    rwa [dist_comm, dist_eq_norm] at h
  have hg_u : ∀ᶠ n : ℕ in atTop, ∀ z ∈ K,
      ‖g n z / z ^ n - c‖ < (δ / 2) * (‖c‖ / Real.exp 1) := by
    have hpos : 0 < (δ / 2) * (‖c‖ / Real.exp 1) :=
      mul_pos (half_pos hδ) (div_pos (norm_pos_iff.mpr hc) (Real.exp_pos 1))
    have hu := (Metric.tendstoUniformlyOn_iff.mp (hg_lim K hK_sub hK_cpct)) _ hpos
    filter_upwards [hu] with n hn z hz
    have h := hn z hz
    rwa [dist_comm, dist_eq_norm] at h
  exact hf_u.and hg_u

/-! ### Complex density in the open and closed unit disk -/

private lemma ball_diff_zero_subset_closure_rootsLemmaZeroSet
    {f g : ℕ → ℂ → ℂ} {c : ℂ}
    (hf_ana : ∀ n : ℕ, 1 ≤ n → AnalyticOnNhd ℂ (f n) (Metric.ball 0 1))
    (hg_ana : ∀ n : ℕ, 1 ≤ n → AnalyticOnNhd ℂ (g n) (Metric.ball 0 1))
    (hc : c ≠ 0)
    (hf_lim : ∀ K : Set ℂ, K ⊆ Metric.ball 0 1 → IsCompact K →
      TendstoUniformlyOn f (fun _ ↦ 1) Filter.atTop K)
    (hg_lim : ∀ K : Set ℂ, K ⊆ Metric.ball 0 1 \ {0} → IsCompact K →
      TendstoUniformlyOn (fun n z ↦ g n z / z ^ n) (fun _ ↦ c) Filter.atTop K) :
    Metric.ball (0 : ℂ) 1 \ {0} ⊆ closure (rootsLemmaZeroSet f g) := by
  intro z₀ hz₀
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨hz₀_ball, hz₀_ne⟩ := hz₀
  rw [Metric.mem_ball, dist_zero_right] at hz₀_ball
  rw [Set.mem_singleton_iff] at hz₀_ne
  set ρ : ℝ := ‖z₀‖
  have hρ0 : 0 < ρ := norm_pos_iff.mpr hz₀_ne
  have hρ1 : ρ < 1 := hz₀_ball
  set δ₁ : ℝ := ρ / 2
  set δ₂ : ℝ := (1 + ρ) / 2
  have hδ₁ : 0 < δ₁ := half_pos hρ0
  have hδ₁_lt : δ₁ < ρ := half_lt_self hρ0
  have hδ₂_gt : ρ < δ₂ := by dsimp [δ₂]; linarith
  have hδ₂ : δ₂ < 1 := by dsimp [δ₂]; linarith
  set K : Set ℂ := Metric.closedBall (0 : ℂ) δ₂ \ Metric.ball (0 : ℂ) δ₁
  have hK_cpct : IsCompact K := annulus_isCompact δ₁ δ₂
  have hK_sub_diff : K ⊆ Metric.ball (0 : ℂ) 1 \ {0} := annulus_subset_ball_diff_zero hδ₁ hδ₂
  have hK_sub_ball : K ⊆ Metric.ball (0 : ℂ) 1 := hK_sub_diff.trans Set.sdiff_subset
  set u₀ : ℂ := z₀ / (ρ : ℂ)
  have hu₀_norm : ‖u₀‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ0, div_self hρ0.ne']
  have hu₀_ne : u₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [hu₀_norm]; exact one_ne_zero)
  have hz₀_eq : (ρ : ℂ) * u₀ = z₀ := by
    simp only [u₀]
    field_simp [Complex.ofReal_ne_zero.mpr hρ0.ne']
  let w : ℕ → ℂ := fun n ↦ -((‖c‖ : ℂ) / c) * u₀⁻¹ ^ n
  let φ : ℕ → ℝ := fun n ↦ Complex.arg (w n)
  let zn : ℕ → ℂ := fun n ↦
    (approxRadius c ρ n : ℂ) * u₀ * Complex.exp (((φ n / (n : ℝ) : ℝ) : ℂ) * Complex.I)
  have hw_norm : ∀ n : ℕ, ‖w n‖ = 1 := fun n ↦ by
    simp only [w, norm_mul, norm_neg, norm_div, Complex.norm_real, norm_norm, norm_pow, norm_inv,
      hu₀_norm, inv_one, one_pow, mul_one]
    exact div_self (norm_ne_zero_iff.mpr hc)
  have hexp_w : ∀ n : ℕ, Complex.exp ((φ n : ℂ) * Complex.I) = w n := fun n ↦ by
    simpa [hw_norm n] using Complex.norm_mul_exp_arg_mul_I (w n)
  have hφ_bound : ∀ n : ℕ, |φ n| ≤ Real.pi := fun n ↦
    abs_le.mpr ⟨(Complex.neg_pi_lt_arg (w n)).le, Complex.arg_le_pi (w n)⟩
  have hr_lim : Tendsto (approxRadius c ρ) atTop (𝓝 ρ) := tendsto_approxRadius hc hρ0 hρ1
  have harg_lim : Tendsto (fun n : ℕ ↦ φ n / (n : ℝ)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (g := fun n : ℕ ↦ Real.pi / (n : ℝ))
      (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ?_)
    · rw [Real.norm_eq_abs, abs_div, Nat.abs_cast]
      exact div_le_div_of_nonneg_right (hφ_bound n) (Nat.cast_nonneg n)
    · simpa using tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hzn_lim : Tendsto zn atTop (𝓝 z₀) := by
    have h0 : Tendsto (fun n : ℕ ↦ ((φ n / (n : ℝ) : ℝ) : ℂ) * Complex.I) atTop (𝓝 0) := by
      simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp harg_lim).mul
        tendsto_const_nhds
    have hexp_lim := Complex.continuous_exp.continuousAt.tendsto.comp h0
    rw [Complex.exp_zero] at hexp_lim
    have hr_c : Tendsto (fun n : ℕ ↦ (approxRadius c ρ n : ℂ) * u₀) atTop (𝓝 z₀) := by
      rw [← hz₀_eq]
      exact (Complex.continuous_ofReal.continuousAt.tendsto.comp hr_lim).mul tendsto_const_nhds
    simpa [zn] using hr_c.mul hexp_lim
  have hzn_norm : ∀ᶠ n : ℕ in atTop, ‖zn n‖ = approxRadius c ρ n := by
    filter_upwards [(tendsto_mulCount_atTop hc hρ0 hρ1).eventually_ge_atTop 1] with n hm
    simp only [zn, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (approxRadius_pos hc hm), hu₀_norm, mul_one, Complex.norm_exp_ofReal_mul_I]
  have hzn_root : ∀ᶠ n : ℕ in atTop, (mulCount c ρ n : ℂ) * c * zn n ^ n = -1 := by
    filter_upwards [eventually_ge_atTop 1,
      (tendsto_mulCount_atTop hc hρ0 hρ1).eventually_ge_atTop 1] with n hn hm
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hm0 : (mulCount c ρ n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hc_norm0 : (‖c‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hc)
    have hr_pow : (approxRadius c ρ n : ℂ) ^ n = (((mulCount c ρ n : ℝ) * ‖c‖)⁻¹ : ℂ) := by
      norm_cast; exact approxRadius_pow hn hm hc
    have hexp_pow : (Complex.exp (((φ n / (n : ℝ) : ℝ) : ℂ) * Complex.I)) ^ n = w n := by
      rw [← Complex.exp_nat_mul]
      have harg_eq : (n : ℂ) * (((φ n / (n : ℝ) : ℝ) : ℂ) * Complex.I) =
          (φ n : ℂ) * Complex.I := by push_cast; field_simp [hn0]
      rw [harg_eq, hexp_w n]
    calc
      (mulCount c ρ n : ℂ) * c * zn n ^ n = (mulCount c ρ n : ℂ) * c *
          ((((mulCount c ρ n : ℝ) * ‖c‖)⁻¹ : ℂ) * u₀ ^ n * (-((‖c‖ : ℂ) / c) * u₀⁻¹ ^ n)) := by
        simp only [zn, mul_pow, hr_pow, hexp_pow, w]
      _ = -((u₀ * u₀⁻¹) ^ n) * (((mulCount c ρ n : ℂ) / (mulCount c ρ n : ℂ)) * (c / c) *
            ((‖c‖ : ℂ) / (‖c‖ : ℂ))) := by push_cast; ring_nf
      _ = -1 := by
        rw [mul_inv_cancel₀ hu₀_ne, one_pow, div_self hm0, div_self hc, div_self hc_norm0]; ring
  have hinv_lim : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hsub_K : ∀ᶠ n : ℕ in atTop, Metric.closedBall (zn n) (‖zn n‖ / (n : ℝ)) ⊆ K := by
    have hlo_lim : Tendsto (fun n : ℕ ↦ approxRadius c ρ n * (1 - (n : ℝ)⁻¹)) atTop (𝓝 ρ) := by
      have h := hr_lim.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv_lim)
      rwa [sub_zero, mul_one] at h
    have hhi_lim : Tendsto (fun n : ℕ ↦ approxRadius c ρ n * (1 + (n : ℝ)⁻¹)) atTop (𝓝 ρ) := by
      have h := hr_lim.mul ((tendsto_const_nhds (x := (1 : ℝ))).add hinv_lim)
      rwa [add_zero, mul_one] at h
    filter_upwards [hzn_norm, hlo_lim.eventually (eventually_ge_nhds hδ₁_lt),
      hhi_lim.eventually (eventually_le_nhds hδ₂_gt)] with n hzn_r hlo hhi z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    rw [Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball, dist_zero_right, not_lt]
    refine ⟨?_, ?_⟩
    · calc
        ‖z‖ = ‖zn n + (z - zn n)‖ := by ring_nf
        _ ≤ ‖zn n‖ + ‖z - zn n‖ := norm_add_le _ _
        _ ≤ ‖zn n‖ + ‖zn n‖ / (n : ℝ) := add_le_add_right hz _
        _ = approxRadius c ρ n * (1 + (n : ℝ)⁻¹) := by rw [hzn_r]; ring
        _ ≤ δ₂ := hhi
    · calc
        δ₁ ≤ approxRadius c ρ n * (1 - (n : ℝ)⁻¹) := hlo
        _ = ‖zn n‖ - ‖zn n‖ / (n : ℝ) := by rw [hzn_r]; ring
        _ ≤ ‖zn n‖ - ‖z - zn n‖ := sub_le_sub_left hz _
        _ ≤ ‖z‖ := by
          have := norm_add_le z (zn n - z)
          have h1 : z + (zn n - z) = zn n := by ring
          rw [h1, norm_sub_rev] at this
          linarith
  have hball_eps : ∀ᶠ n : ℕ in atTop, Metric.ball (zn n) (‖zn n‖ / (n : ℝ)) ⊆ Metric.ball z₀ ε := by
    have hrad_lim : Tendsto (fun n : ℕ ↦ approxRadius c ρ n / (n : ℝ)) atTop (𝓝 0) := by
      have h := hr_lim.mul hinv_lim
      rw [mul_zero] at h
      simpa only [div_eq_mul_inv] using h
    filter_upwards [hzn_norm, hzn_lim.eventually (Metric.ball_mem_nhds z₀ (half_pos hε)),
      hrad_lim.eventually (Iio_mem_nhds (half_pos hε))] with n hzn_r hdist hrad z hz
    rw [Metric.mem_ball] at hz ⊢
    calc
      dist z z₀ ≤ dist z (zn n) + dist (zn n) z₀ := dist_triangle z (zn n) z₀
      _ < ‖zn n‖ / (n : ℝ) + ε / 2 := add_lt_add hz hdist
      _ = approxRadius c ρ n / (n : ℝ) + ε / 2 := by rw [hzn_r]
      _ < ε / 2 + ε / 2 := by linarith
      _ = ε := add_halves ε
  set η : ℝ := 3 - Real.exp 1
  have hη : 0 < η := sub_pos.mpr Real.exp_one_lt_three
  have hbounds :=
    eventually_unif_perturbation_bounds hc hη hK_sub_diff hK_cpct hf_lim hg_lim
  have hev : ∀ᶠ n : ℕ in atTop,
      1 ≤ n ∧ 3 ≤ mulCount c ρ n ∧ ‖zn n‖ = approxRadius c ρ n ∧
      (mulCount c ρ n : ℂ) * c * zn n ^ n = -1 ∧
      Metric.closedBall (zn n) (‖zn n‖ / (n : ℝ)) ⊆ K ∧
      Metric.ball (zn n) (‖zn n‖ / (n : ℝ)) ⊆ Metric.ball z₀ ε ∧
      (∀ z ∈ K, ‖f n z - 1‖ < η / 2) ∧
      (∀ z ∈ K, ‖g n z / z ^ n - c‖ < (η / 2) * (‖c‖ / Real.exp 1)) := by
    filter_upwards [eventually_ge_atTop 1,
      (tendsto_mulCount_atTop hc hρ0 hρ1).eventually_ge_atTop 3,
      hzn_norm, hzn_root, hsub_K, hball_eps, hbounds] with
      n hn hm hzn_r hzn_rt hK_sub heps_sub hb
    exact ⟨hn, hm, hzn_r, hzn_rt, hK_sub, heps_sub, hb.1, hb.2⟩
  obtain ⟨n, hn, hm, hzn_r, hzn_rt, hK_sub, heps_sub, hf_u, hg_u⟩ := hev.exists
  have hm1 : 1 ≤ mulCount c ρ n := by omega
  let pn : ℂ → ℂ := fun z ↦ 1 + (mulCount c ρ n : ℂ) * c * z ^ n
  let qn : ℂ → ℂ := fun z ↦ f n z + (mulCount c ρ n : ℂ) * g n z
  have hpn_ana : AnalyticOnNhd ℂ pn (Metric.closedBall (zn n) (‖zn n‖ / (n : ℝ))) :=
    analyticOnNhd_const.add
      ((analyticOnNhd_const.mul analyticOnNhd_const).mul (analyticOnNhd_id.pow n))
  have hqn_ana : AnalyticOnNhd ℂ qn (Metric.closedBall (zn n) (‖zn n‖ / (n : ℝ))) :=
    ((hf_ana n hn).add (analyticOnNhd_const.mul (hg_ana n hn))).mono (hK_sub.trans hK_sub_ball)
  have hs : ∀ z ∈ Metric.sphere (zn n) (‖zn n‖ / (n : ℝ)), ‖pn z - qn z‖ < ‖pn z‖ := by
    intro z hz
    have hzn_pos : 0 < ‖zn n‖ := by rw [hzn_r]; exact approxRadius_pos hc hm1
    have hzn_ne : zn n ≠ 0 := norm_ne_zero_iff.mp hzn_pos.ne'
    have hz_cb : z ∈ Metric.closedBall (zn n) (‖zn n‖ / (n : ℝ)) :=
      Metric.sphere_subset_closedBall hz
    have hz_K : z ∈ K := hK_sub hz_cb
    have hz_ne : z ≠ 0 := (hK_sub_diff hz_K).2
    let u : ℂ := (z - zn n) / zn n
    have hu_norm : ‖u‖ = (n : ℝ)⁻¹ := by
      have hz_dist : ‖z - zn n‖ = ‖zn n‖ / (n : ℝ) := by
        simpa [Metric.mem_sphere, dist_eq_norm] using hz
      rw [norm_div, hz_dist, div_div, mul_comm (n : ℝ) ‖zn n‖, ← div_div,
        div_self hzn_pos.ne', one_div]
    have hzu : z = zn n * (1 + u) := by simp only [u]; field_simp [hzn_ne]; ring
    have hpn_val : pn z = 1 - (1 + u) ^ n := by
      calc
        pn z = 1 + ((mulCount c ρ n : ℂ) * c * zn n ^ n) * (1 + u) ^ n := by
          dsimp [pn]; rw [hzu, mul_pow]; ring
        _ = 1 - (1 + u) ^ n := by rw [hzn_rt]; ring
    have hpn_ge : η ≤ ‖pn z‖ := by rw [hpn_val]; exact norm_one_sub_one_add_pow_ge hn hu_norm
    have hdiff_lt : ‖pn z - qn z‖ < η := by
      rw [norm_sub_rev]
      exact norm_perturbation_lt_of_unif hn hm1 hc hzn_r hz_cb hz_ne (hf_u z hz_K) (hg_u z hz_K)
    exact hdiff_lt.trans_le hpn_ge
  have hrouche := TauCeti.rouche_exists_eq_zero_iff hpn_ana hqn_ana hs
  have hp_has_zero : ∃ z ∈ Metric.ball (zn n) (‖zn n‖ / (n : ℝ)), pn z = 0 := by
    refine ⟨zn n, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_self]
      have hzn_pos : 0 < ‖zn n‖ := by rw [hzn_r]; exact approxRadius_pos hc hm1
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      exact div_pos hzn_pos hn_pos
    · dsimp [pn]
      linear_combination hzn_rt
  obtain ⟨z_star, hz_star_ball, hz_star_zero⟩ := hrouche.mp hp_has_zero
  refine ⟨z_star, ⟨?_, ?_⟩⟩
  · have hz_star_K : z_star ∈ K := hK_sub (Metric.ball_subset_closedBall hz_star_ball)
    exact ⟨hK_sub_ball hz_star_K, n, hn, mulCount c ρ n, hm, hz_star_zero⟩
  · rw [dist_comm]
    exact Metric.mem_ball.mp (heps_sub hz_star_ball)

/-- If `f n → 1` uniformly on compact subsets of the open unit disk and `g n z / z ^ n → c ≠ 0`
uniformly on compact subsets of `Metric.ball (0 : ℂ) 1 \ {0}`, then `rootsLemmaZeroSet f g` is
dense in the open unit disk `Metric.ball (0 : ℂ) 1`. -/
theorem ball_subset_closure_rootsLemmaZeroSet
    {f g : ℕ → ℂ → ℂ} {c : ℂ}
    (hf_ana : ∀ n : ℕ, 1 ≤ n → AnalyticOnNhd ℂ (f n) (Metric.ball 0 1))
    (hg_ana : ∀ n : ℕ, 1 ≤ n → AnalyticOnNhd ℂ (g n) (Metric.ball 0 1))
    (hc : c ≠ 0)
    (hf_lim : ∀ K : Set ℂ, K ⊆ Metric.ball 0 1 → IsCompact K →
      TendstoUniformlyOn f (fun _ ↦ 1) Filter.atTop K)
    (hg_lim : ∀ K : Set ℂ, K ⊆ Metric.ball 0 1 \ {0} → IsCompact K →
      TendstoUniformlyOn (fun n z ↦ g n z / z ^ n) (fun _ ↦ c) Filter.atTop K) :
    Metric.ball (0 : ℂ) 1 ⊆ closure (rootsLemmaZeroSet f g) := by
  have hdiff := ball_diff_zero_subset_closure_rootsLemmaZeroSet hf_ana hg_ana hc hf_lim hg_lim
  have h0 : (0 : ℂ) ∈ closure (Metric.ball (0 : ℂ) 1 \ {0}) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    refine ⟨((min (ε / 2) (1 / 2) : ℝ) : ℂ), ?_, ?_⟩
    · have hmin_pos : 0 < min (ε / 2) (1 / 2) := lt_min (half_pos hε) (by norm_num)
      have hmin_lt : min (ε / 2) (1 / 2) < 1 := (min_le_right _ _).trans_lt (by norm_num)
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hmin_pos]
        exact hmin_lt
      · rw [Set.mem_singleton_iff, Complex.ofReal_eq_zero]
        exact hmin_pos.ne'
    · have hmin_pos : 0 < min (ε / 2) (1 / 2) := lt_min (half_pos hε) (by norm_num)
      rw [dist_comm, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hmin_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hε)
  intro z hz
  by_cases hz0 : z = 0
  · subst hz0
    exact closure_minimal hdiff isClosed_closure h0
  · exact hdiff ⟨hz, hz0⟩

/-- Complex roots density in the open unit disk (main lemma). -/
theorem rootsLemma
    {f g : ℕ → ℂ → ℂ} {c : ℂ}
    (hf_ana : ∀ n : ℕ, 1 ≤ n → AnalyticOnNhd ℂ (f n) (Metric.ball 0 1))
    (hg_ana : ∀ n : ℕ, 1 ≤ n → AnalyticOnNhd ℂ (g n) (Metric.ball 0 1))
    (hc : c ≠ 0)
    (hf_lim : ∀ K : Set ℂ, K ⊆ Metric.ball 0 1 → IsCompact K →
      TendstoUniformlyOn f (fun _ ↦ 1) Filter.atTop K)
    (hg_lim : ∀ K : Set ℂ, K ⊆ Metric.ball 0 1 \ {0} → IsCompact K →
      TendstoUniformlyOn (fun n z ↦ g n z / z ^ n) (fun _ ↦ c) Filter.atTop K) :
    Metric.ball (0 : ℂ) 1 ⊆ closure (rootsLemmaZeroSet f g) :=
  ball_subset_closure_rootsLemmaZeroSet hf_ana hg_ana hc hf_lim hg_lim

/-- Density of `rootsLemmaZeroSet f g` in the closed unit disk `Metric.closedBall (0 : ℂ) 1`. -/
theorem closedBall_subset_closure_rootsLemmaZeroSet
    {f g : ℕ → ℂ → ℂ} {c : ℂ}
    (hf_ana : ∀ n : ℕ, 1 ≤ n → AnalyticOnNhd ℂ (f n) (Metric.ball 0 1))
    (hg_ana : ∀ n : ℕ, 1 ≤ n → AnalyticOnNhd ℂ (g n) (Metric.ball 0 1))
    (hc : c ≠ 0)
    (hf_lim : ∀ K : Set ℂ, K ⊆ Metric.ball 0 1 → IsCompact K →
      TendstoUniformlyOn f (fun _ ↦ 1) Filter.atTop K)
    (hg_lim : ∀ K : Set ℂ, K ⊆ Metric.ball 0 1 \ {0} → IsCompact K →
      TendstoUniformlyOn (fun n z ↦ g n z / z ^ n) (fun _ ↦ c) Filter.atTop K) :
    Metric.closedBall (0 : ℂ) 1 ⊆ closure (rootsLemmaZeroSet f g) := by
  rw [← closure_ball (0 : ℂ) one_ne_zero]
  exact closure_minimal
    (ball_subset_closure_rootsLemmaZeroSet hf_ana hg_ana hc hf_lim hg_lim) isClosed_closure

/-! ### Real density on `[-1, 0]` -/

private lemma im_limit_eq_zero_of_real
    {g : ℕ → ℂ → ℂ} {c : ℂ}
    (hg_lim : ∀ K : Set ℂ, K ⊆ Metric.ball 0 1 \ {0} → IsCompact K →
      TendstoUniformlyOn (fun n z ↦ g n z / z ^ n) (fun _ ↦ c) Filter.atTop K)
    (hg_real : ∀ n : ℕ, 1 ≤ n → ∀ x ∈ Set.Ioo (-1 : ℝ) 0, (g n (x : ℂ)).im = 0) :
    c.im = 0 := by
  let x₀ : ℝ := -1 / 2
  have hx₀ : x₀ ∈ Set.Ioo (-1 : ℝ) 0 := by constructor <;> norm_num [x₀]
  have hsub : ({(x₀ : ℂ)} : Set ℂ) ⊆ Metric.ball 0 1 \ {0} := by
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    subst hz
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
      norm_num [x₀]
    · rw [Set.mem_singleton_iff, Complex.ofReal_eq_zero]
      norm_num [x₀]
  have htend : Tendsto (fun n : ℕ ↦ g n (x₀ : ℂ) / (x₀ : ℂ) ^ n) atTop (𝓝 c) :=
    (hg_lim {(x₀ : ℂ)} hsub isCompact_singleton).tendsto_at (Set.mem_singleton _)
  have him_tend : Tendsto (fun n : ℕ ↦ (g n (x₀ : ℂ) / (x₀ : ℂ) ^ n).im) atTop (𝓝 c.im) :=
    Complex.continuous_im.continuousAt.tendsto.comp htend
  have him_zero : ∀ᶠ n : ℕ in atTop, (g n (x₀ : ℂ) / (x₀ : ℂ) ^ n).im = 0 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hgim := hg_real n hn x₀ hx₀
    have hg_eq : g n (x₀ : ℂ) = ((g n (x₀ : ℂ)).re : ℂ) := Complex.ext rfl hgim
    have hpow_eq : (x₀ : ℂ) ^ n = ((x₀ ^ n : ℝ) : ℂ) := by norm_cast
    rw [hg_eq, hpow_eq, ← Complex.ofReal_div, Complex.ofReal_im]
  exact tendsto_nhds_unique him_tend (tendsto_const_nhds.congr' (him_zero.mono fun _ h ↦ h.symm))

/-- If in addition `f n` and `g n` are real-valued on `(-1, 0)`, then the real zeros of
`f n z + m * g n z` in `(-1, 0)` (with `n ≥ 1` and `m ≥ 3`) are dense in `[-1, 0]`. -/
theorem real_Icc_subset_closure_rootsLemmaZeroSet
    {f g : ℕ → ℂ → ℂ} {c : ℂ}
    (hf_ana : ∀ n : ℕ, 1 ≤ n → AnalyticOnNhd ℂ (f n) (Metric.ball 0 1))
    (hg_ana : ∀ n : ℕ, 1 ≤ n → AnalyticOnNhd ℂ (g n) (Metric.ball 0 1))
    (hc : c ≠ 0)
    (hf_lim : ∀ K : Set ℂ, K ⊆ Metric.ball 0 1 → IsCompact K →
      TendstoUniformlyOn f (fun _ ↦ 1) Filter.atTop K)
    (hg_lim : ∀ K : Set ℂ, K ⊆ Metric.ball 0 1 \ {0} → IsCompact K →
      TendstoUniformlyOn (fun n z ↦ g n z / z ^ n) (fun _ ↦ c) Filter.atTop K)
    (hreal : ∀ n : ℕ, 1 ≤ n → ∀ x ∈ Set.Ioo (-1 : ℝ) 0,
      (f n (x : ℂ)).im = 0 ∧ (g n (x : ℂ)).im = 0) :
    Set.Icc (-1 : ℝ) 0 ⊆
      closure {x : ℝ | x ∈ Set.Ioo (-1 : ℝ) 0 ∧ (x : ℂ) ∈ rootsLemmaZeroSet f g} := by
  have hc_im : c.im = 0 := im_limit_eq_zero_of_real hg_lim fun n hn x hx ↦ (hreal n hn x hx).2
  have hc_eq : c = (c.re : ℂ) := Complex.ext rfl hc_im
  have hc_re_ne : c.re ≠ 0 := by
    intro hre
    exact hc (Complex.ext hre hc_im)
  have hIoo_sub : Set.Ioo (-1 : ℝ) 0 ⊆
      closure {x : ℝ | x ∈ Set.Ioo (-1 : ℝ) 0 ∧ (x : ℂ) ∈ rootsLemmaZeroSet f g} := by
    intro x₀ hx₀
    rw [Metric.mem_closure_iff]
    intro ε hε
    set ρ : ℝ := -x₀
    have hρ0 : 0 < ρ := by dsimp [ρ]; linarith [hx₀.2]
    have hρ1 : ρ < 1 := by dsimp [ρ]; linarith [hx₀.1]
    set δ₁ : ℝ := ρ / 2
    set δ₂ : ℝ := (1 + ρ) / 2
    have hδ₁ : 0 < δ₁ := half_pos hρ0
    have hδ₁_lt : δ₁ < ρ := half_lt_self hρ0
    have hδ₂_gt : ρ < δ₂ := by dsimp [δ₂]; linarith
    have hδ₂ : δ₂ < 1 := by dsimp [δ₂]; linarith
    set K : Set ℂ := Metric.closedBall (0 : ℂ) δ₂ \ Metric.ball (0 : ℂ) δ₁
    have hK_cpct : IsCompact K := annulus_isCompact δ₁ δ₂
    have hK_sub_diff : K ⊆ Metric.ball (0 : ℂ) 1 \ {0} := annulus_subset_ball_diff_zero hδ₁ hδ₂
    have hK_sub_ball : K ⊆ Metric.ball (0 : ℂ) 1 := hK_sub_diff.trans Set.sdiff_subset
    let idx : ℕ → ℕ := fun k ↦ if 0 < c.re then 2 * k + 3 else 2 * k + 2
    have hidx_ge : ∀ k : ℕ, 2 ≤ idx k := fun k ↦ by dsimp only [idx]; split_ifs <;> omega
    have hidx_top : Tendsto idx atTop atTop := by
      rw [tendsto_atTop_atTop]
      exact fun b ↦ ⟨b, fun k hk ↦ by dsimp only [idx]; split_ifs <;> omega⟩
    have hr_idx_lim : Tendsto (fun k : ℕ ↦ approxRadius c ρ (idx k)) atTop (𝓝 ρ) :=
      (tendsto_approxRadius hc hρ0 hρ1).comp hidx_top
    let xn : ℕ → ℝ := fun k ↦ -approxRadius c ρ (idx k)
    have hxn_lim : Tendsto xn atTop (𝓝 x₀) := by simpa [xn, ρ] using hr_idx_lim.neg
    have hinv_idx : Tendsto (fun k : ℕ ↦ (idx k : ℝ)⁻¹) atTop (𝓝 0) :=
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).comp hidx_top
    let an : ℕ → ℝ := fun k ↦ xn k * (1 + (idx k : ℝ)⁻¹)
    let bn : ℕ → ℝ := fun k ↦ xn k * (1 - (idx k : ℝ)⁻¹)
    have han_lim : Tendsto an atTop (𝓝 x₀) := by
      have h := hxn_lim.mul ((tendsto_const_nhds (x := (1 : ℝ))).add hinv_idx)
      rwa [add_zero, mul_one] at h
    have hbn_lim : Tendsto bn atTop (𝓝 x₀) := by
      have h := hxn_lim.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv_idx)
      rwa [sub_zero, mul_one] at h
    have hm_top : Tendsto (fun k : ℕ ↦ mulCount c ρ (idx k)) atTop atTop :=
      (tendsto_mulCount_atTop hc hρ0 hρ1).comp hidx_top
    have hxn_root : ∀ᶠ k : ℕ in atTop,
        (mulCount c ρ (idx k) : ℂ) * c * (xn k : ℂ) ^ (idx k) = -1 := by
      filter_upwards [hm_top.eventually_ge_atTop 1] with k hm
      have hn1 : 1 ≤ idx k := by have := hidx_ge k; omega
      have hpow := approxRadius_pow hn1 hm hc
      have hm0 : (mulCount c ρ (idx k) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hc0 : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc
      have hc_norm : ‖c‖ = |c.re| := by
        conv_lhs => rw [hc_eq]
        rw [Complex.norm_real, Real.norm_eq_abs]
      have hmul_norm_c : ((mulCount c ρ (idx k) : ℂ) * (‖c‖ : ℂ)) *
          ((approxRadius c ρ (idx k) ^ (idx k) : ℝ) : ℂ) = 1 := by
        exact_mod_cast show ((mulCount c ρ (idx k) : ℝ) * ‖c‖) *
            approxRadius c ρ (idx k) ^ (idx k) = 1 by rw [hpow]; field_simp [hm0, hc0]
      by_cases hcre : 0 < c.re
      · have hodd : Odd (idx k) := ⟨k + 1, by simp [idx, hcre]; ring⟩
        have hneg_pow : (xn k : ℂ) ^ (idx k) =
            -((approxRadius c ρ (idx k) ^ (idx k) : ℝ) : ℂ) := by
          dsimp [xn]; push_cast; rw [hodd.neg_pow]
        have hc1 : (‖c‖ : ℂ) = c := by rw [hc_norm, abs_of_pos hcre, ← hc_eq]
        have hmc : (mulCount c ρ (idx k) : ℂ) * c = (mulCount c ρ (idx k) : ℂ) * (‖c‖ : ℂ) :=
          congrArg ((mulCount c ρ (idx k) : ℂ) * ·) hc1.symm
        rw [hneg_pow, hmc, mul_neg, hmul_norm_c]
      · have hcre_neg : c.re < 0 := lt_of_le_of_ne (not_lt.mp hcre) hc_re_ne
        have heven : Even (idx k) := ⟨k + 1, by simp [idx, hcre]; ring⟩
        have hpos_pow : (xn k : ℂ) ^ (idx k) =
            ((approxRadius c ρ (idx k) ^ (idx k) : ℝ) : ℂ) := by
          dsimp [xn]; push_cast; rw [heven.neg_pow]
        have hc1 : -(‖c‖ : ℂ) = c := by
          rw [hc_norm, abs_of_neg hcre_neg]; push_cast; rw [neg_neg, ← hc_eq]
        have hmc : (mulCount c ρ (idx k) : ℂ) * c =
            -((mulCount c ρ (idx k) : ℂ) * (‖c‖ : ℂ)) := by
          have := congrArg ((mulCount c ρ (idx k) : ℂ) * ·) hc1.symm
          rwa [mul_neg] at this
        rw [hpos_pow, hmc, neg_mul, hmul_norm_c]
    have hIcc_sub_K : ∀ᶠ k : ℕ in atTop, ∀ x ∈ Set.Icc (an k) (bn k), (x : ℂ) ∈ K := by
      have hlo_lim : Tendsto (fun k : ℕ ↦ approxRadius c ρ (idx k) * (1 - (idx k : ℝ)⁻¹))
          atTop (𝓝 ρ) := by
        have h := hr_idx_lim.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv_idx)
        rwa [sub_zero, mul_one] at h
      have hhi_lim : Tendsto (fun k : ℕ ↦ approxRadius c ρ (idx k) * (1 + (idx k : ℝ)⁻¹))
          atTop (𝓝 ρ) := by
        have h := hr_idx_lim.mul ((tendsto_const_nhds (x := (1 : ℝ))).add hinv_idx)
        rwa [add_zero, mul_one] at h
      filter_upwards [hm_top.eventually_ge_atTop 1, hlo_lim.eventually (eventually_ge_nhds hδ₁_lt),
        hhi_lim.eventually (eventually_le_nhds hδ₂_gt)] with k hm hlo hhi x hx
      have hr_pos := approxRadius_pos hc hm
      have h1m : 0 < 1 - (idx k : ℝ)⁻¹ := by
        have : (idx k : ℝ)⁻¹ ≤ 1 / 2 := by
          rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hidx_ge k)
        linarith
      have hbn_neg : bn k < 0 := by dsimp [bn, xn]; nlinarith
      have hnorm_x : ‖(x : ℂ)‖ = -x := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (hx.2.trans_lt hbn_neg)]
      rw [Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball, dist_zero_right, not_lt, hnorm_x]
      have ha_eq : -an k = approxRadius c ρ (idx k) * (1 + (idx k : ℝ)⁻¹) := by
        dsimp [an, xn]; ring
      have hb_eq : -bn k = approxRadius c ρ (idx k) * (1 - (idx k : ℝ)⁻¹) := by
        dsimp [bn, xn]; ring
      exact ⟨by linarith [neg_le_neg hx.1], by linarith [neg_le_neg hx.2]⟩
    have hbounds := hidx_top.eventually
      (eventually_unif_perturbation_bounds hc (by norm_num : (0 : ℝ) < 1 / 4)
        hK_sub_diff hK_cpct hf_lim hg_lim)
    have hev : ∀ᶠ k : ℕ in atTop,
        3 ≤ mulCount c ρ (idx k) ∧
        (mulCount c ρ (idx k) : ℂ) * c * (xn k : ℂ) ^ (idx k) = -1 ∧
        (∀ x ∈ Set.Icc (an k) (bn k), (x : ℂ) ∈ K) ∧
        an k ∈ Metric.ball x₀ ε ∧
        bn k ∈ Metric.ball x₀ ε ∧
        (∀ z ∈ K, ‖f (idx k) z - 1‖ < (1 / 4 : ℝ) / 2) ∧
        (∀ z ∈ K, ‖g (idx k) z / z ^ (idx k) - c‖ < ((1 / 4 : ℝ) / 2) * (‖c‖ / Real.exp 1)) := by
      filter_upwards [hm_top.eventually_ge_atTop 3, hxn_root, hIcc_sub_K,
        han_lim.eventually (Metric.ball_mem_nhds x₀ hε),
        hbn_lim.eventually (Metric.ball_mem_nhds x₀ hε), hbounds] with
        k hm hrt hsub ha_ball hb_ball hb
      exact ⟨hm, hrt, hsub, ha_ball, hb_ball, hb.1, hb.2⟩
    obtain ⟨k, hm, hrt, hsub, ha_ball, hb_ball, hf_u, hg_u⟩ := hev.exists
    set n : ℕ := idx k
    have hn2 : 2 ≤ n := hidx_ge k
    have hn1 : 1 ≤ n := by omega
    have hm1 : 1 ≤ mulCount c ρ n := by omega
    have hr_pos : 0 < approxRadius c ρ n := approxRadius_pos hc hm1
    have han_lt_bn : an k ≤ bn k := by
      dsimp [an, bn, xn]
      nlinarith [inv_pos.mpr (Nat.cast_pos.mpr hn1 : (0 : ℝ) < n)]
    let qn : ℂ → ℂ := fun z ↦ f n z + (mulCount c ρ n : ℂ) * g n z
    let pn : ℂ → ℂ := fun z ↦ 1 + (mulCount c ρ n : ℂ) * c * z ^ n
    have hnorm_xn : ‖(xn k : ℂ)‖ = approxRadius c ρ n := by
      dsimp [xn]; rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hr_pos]
    have hcb : ∀ s : ℝ, |s| = 1 →
        ((xn k * (1 + s * (n : ℝ)⁻¹) : ℝ) : ℂ) ∈
          Metric.closedBall (xn k : ℂ) (‖(xn k : ℂ)‖ / (n : ℝ)) := by
      intro s hs
      rw [Metric.mem_closedBall, dist_eq_norm, hnorm_xn]
      have heq : ((xn k * (1 + s * (n : ℝ)⁻¹) : ℝ) : ℂ) - (xn k : ℂ) =
          ((xn k * s * (n : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; ring
      rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, hs, mul_one, abs_inv,
        Nat.abs_cast, show |xn k| = approxRadius c ρ n by
          dsimp [xn, n]; rw [abs_neg, abs_of_pos hr_pos], div_eq_mul_inv]
    have ha_cb : (an k : ℂ) ∈ Metric.closedBall (xn k : ℂ) (‖(xn k : ℂ)‖ / (n : ℝ)) := by
      simpa [an, n] using hcb 1 (by norm_num)
    have hb_cb : (bn k : ℂ) ∈ Metric.closedBall (xn k : ℂ) (‖(xn k : ℂ)‖ / (n : ℝ)) := by
      simpa [bn, n, sub_eq_add_neg] using hcb (-1) (by norm_num)
    have ha_K : (an k : ℂ) ∈ K := hsub (an k) ⟨le_rfl, han_lt_bn⟩
    have hb_K : (bn k : ℂ) ∈ K := hsub (bn k) ⟨han_lt_bn, le_rfl⟩
    have herr_bound : ∀ z ∈ K, z ∈ Metric.closedBall (xn k : ℂ) (‖(xn k : ℂ)‖ / (n : ℝ)) →
        ‖qn z - pn z‖ < 1 / 4 := fun z hz_K hz_cb ↦
      norm_perturbation_lt_of_unif hn1 hm1 hc hnorm_xn hz_cb (hK_sub_diff hz_K).2
        (hf_u z hz_K) (hg_u z hz_K)
    have hp_end : ∀ t : ℝ, pn ((xn k * t : ℝ) : ℂ) = ((1 - t ^ n : ℝ) : ℂ) := by
      intro t
      calc
        pn ((xn k * t : ℝ) : ℂ) =
            1 + ((mulCount c ρ n : ℂ) * c * (xn k : ℂ) ^ n) * ((t : ℂ) ^ n) := by
          dsimp [pn]; push_cast; rw [mul_pow]; ring
        _ = ((1 - t ^ n : ℝ) : ℂ) := by rw [hrt]; push_cast; ring
    have hpa_re : (pn (an k : ℂ)).re ≤ -1 := by
      have hpa := hp_end (1 + (n : ℝ)⁻¹)
      change pn (an k : ℂ) = _ at hpa
      rw [hpa, Complex.ofReal_re]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      have hbern : 1 + (n : ℝ) * (n : ℝ)⁻¹ ≤ (1 + (n : ℝ)⁻¹) ^ n :=
        one_add_mul_le_pow (by linarith [inv_pos.mpr hn_pos]) n
      rw [mul_inv_cancel₀ hn_pos.ne'] at hbern
      linarith
    have hpb_re : 1 / 2 < (pn (bn k : ℂ)).re := by
      have hpb := hp_end (1 - (n : ℝ)⁻¹)
      change pn (bn k : ℂ) = _ at hpb
      rw [hpb, Complex.ofReal_re]
      have hle := one_sub_inv_pow_le_exp_neg_one hn1
      have hexp_lt : Real.exp (-1) < 1 / 2 := by
        rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
        norm_num
        exact Real.exp_one_gt_two
      linarith
    have hqa_neg : (qn (an k : ℂ)).re < 0 := by
      have herr := Complex.abs_re_le_norm (qn (an k : ℂ) - pn (an k : ℂ))
      rw [Complex.sub_re] at herr
      linarith [(abs_lt.mp (herr.trans_lt (herr_bound (an k : ℂ) ha_K ha_cb))).2]
    have hqb_pos : 0 < (qn (bn k : ℂ)).re := by
      have herr := Complex.abs_re_le_norm (qn (bn k : ℂ) - pn (bn k : ℂ))
      rw [Complex.sub_re] at herr
      linarith [(abs_lt.mp (herr.trans_lt (herr_bound (bn k : ℂ) hb_K hb_cb))).1]
    have hcont : ContinuousOn (fun x : ℝ ↦ (qn (x : ℂ)).re) (Set.Icc (an k) (bn k)) :=
      Complex.continuous_re.comp_continuousOn
        (((hf_ana n hn1).add (analyticOnNhd_const.mul (hg_ana n hn1))).continuousOn.comp
          Complex.continuous_ofReal.continuousOn fun x hx ↦ (hK_sub_diff (hsub x hx)).1)
    obtain ⟨x_star, hx_star_Icc, hx_star_re⟩ :=
      intermediate_value_Icc han_lt_bn hcont ⟨hqa_neg.le, hqb_pos.le⟩
    have hx_star_Ioo : x_star ∈ Set.Ioo (-1 : ℝ) 0 := by
      have hzball := (hK_sub_diff (hsub x_star hx_star_Icc)).1
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_lt] at hzball
      have h1m : 0 < 1 - (n : ℝ)⁻¹ := by
        have : (n : ℝ)⁻¹ ≤ 1 / 2 := by
          rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hn2)
        linarith
      have hbn_neg : bn k < 0 := by dsimp [bn, xn, n]; nlinarith
      exact ⟨hzball.1, hx_star_Icc.2.trans_lt hbn_neg⟩
    have hx_star_im : (qn (x_star : ℂ)).im = 0 := by
      have hreals := hreal n hn1 x_star hx_star_Ioo
      dsimp [qn]
      simp [hreals.1, hreals.2]
    have hx_star_zero : qn (x_star : ℂ) = 0 := Complex.ext hx_star_re hx_star_im
    refine ⟨x_star, ⟨hx_star_Ioo, ?_⟩, ?_⟩
    · refine ⟨(hK_sub_diff (hsub x_star hx_star_Icc)).1, n, hn1, mulCount c ρ n, hm,
        hx_star_zero⟩
    · rw [dist_comm, Real.dist_eq, abs_lt]
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ha_ball hb_ball
      exact ⟨by linarith [hx_star_Icc.1, ha_ball.1], by linarith [hx_star_Icc.2, hb_ball.2]⟩
  rw [← closure_Ioo (by norm_num : (-1 : ℝ) ≠ 0)]
  exact closure_minimal hIoo_sub isClosed_closure

/-- Complex-embedded formulation of real root density on `[-1, 0]`. -/
theorem ofReal_Icc_subset_closure_rootsLemmaZeroSet
    {f g : ℕ → ℂ → ℂ} {c : ℂ}
    (hf_ana : ∀ n : ℕ, 1 ≤ n → AnalyticOnNhd ℂ (f n) (Metric.ball 0 1))
    (hg_ana : ∀ n : ℕ, 1 ≤ n → AnalyticOnNhd ℂ (g n) (Metric.ball 0 1))
    (hc : c ≠ 0)
    (hf_lim : ∀ K : Set ℂ, K ⊆ Metric.ball 0 1 → IsCompact K →
      TendstoUniformlyOn f (fun _ ↦ 1) Filter.atTop K)
    (hg_lim : ∀ K : Set ℂ, K ⊆ Metric.ball 0 1 \ {0} → IsCompact K →
      TendstoUniformlyOn (fun n z ↦ g n z / z ^ n) (fun _ ↦ c) Filter.atTop K)
    (hreal : ∀ n : ℕ, 1 ≤ n → ∀ x ∈ Set.Ioo (-1 : ℝ) 0,
      (f n (x : ℂ)).im = 0 ∧ (g n (x : ℂ)).im = 0) :
    (Complex.ofReal '' Set.Icc (-1 : ℝ) 0) ⊆
      closure (rootsLemmaZeroSet f g ∩ (Complex.ofReal '' Set.Ioo (-1 : ℝ) 0)) := by
  have hreal_sub := real_Icc_subset_closure_rootsLemmaZeroSet hf_ana hg_ana hc hf_lim hg_lim hreal
  have hcont := image_closure_subset_closure_image (s :=
    {x : ℝ | x ∈ Set.Ioo (-1 : ℝ) 0 ∧ (x : ℂ) ∈ rootsLemmaZeroSet f g}) Complex.continuous_ofReal
  have himg : Complex.ofReal ''
      {x : ℝ | x ∈ Set.Ioo (-1 : ℝ) 0 ∧ (x : ℂ) ∈ rootsLemmaZeroSet f g} =
      rootsLemmaZeroSet f g ∩ (Complex.ofReal '' Set.Ioo (-1 : ℝ) 0) := by
    ext z
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_inter_iff]
    exact ⟨fun ⟨x, ⟨hx1, hx2⟩, hx⟩ ↦ hx ▸ ⟨hx2, x, hx1, rfl⟩,
      fun ⟨hz, x, hx1, hx⟩ ↦ ⟨x, ⟨hx1, hx ▸ hz⟩, hx⟩⟩
  rw [himg] at hcont
  exact (Set.image_mono hreal_sub).trans hcont

/-! ### Quotient-factored corollaries -/

private lemma tendstoUniformlyOn_div_of_quotient
    {g q : ℕ → ℂ → ℂ} {c : ℂ}
    (hq_eq : ∀ n : ℕ, 1 ≤ n → ∀ z ∈ Metric.ball (0 : ℂ) 1, g n z = z ^ n * q n z)
    (hq_lim : ∀ K : Set ℂ, K ⊆ Metric.ball 0 1 → IsCompact K →
      TendstoUniformlyOn q (fun _ ↦ c) Filter.atTop K) :
    ∀ K : Set ℂ, K ⊆ Metric.ball 0 1 \ {0} → IsCompact K →
      TendstoUniformlyOn (fun n z ↦ g n z / z ^ n) (fun _ ↦ c) Filter.atTop K := by
  intro K hK_sub hK_cpct
  refine (hq_lim K (hK_sub.trans Set.sdiff_subset) hK_cpct).congr ?_
  filter_upwards [eventually_ge_atTop 1] with n hn z hz
  dsimp only
  rw [hq_eq n hn z (hK_sub hz).1, mul_div_cancel_left₀ _ (pow_ne_zero n (hK_sub hz).2)]

/-- Quotient-factored form of `rootsLemma`, where `g n z = z ^ n * q n z` on the open unit
disk and `q n → c ≠ 0` uniformly on compact subsets of `Metric.ball (0 : ℂ) 1`. -/
theorem rootsLemma_of_quotient
    {f g q : ℕ → ℂ → ℂ} {c : ℂ}
    (hf_ana : ∀ n : ℕ, 1 ≤ n → AnalyticOnNhd ℂ (f n) (Metric.ball 0 1))
    (hg_ana : ∀ n : ℕ, 1 ≤ n → AnalyticOnNhd ℂ (g n) (Metric.ball 0 1))
    (hc : c ≠ 0)
    (hq_eq : ∀ n : ℕ, 1 ≤ n → ∀ z ∈ Metric.ball (0 : ℂ) 1, g n z = z ^ n * q n z)
    (hf_lim : ∀ K : Set ℂ, K ⊆ Metric.ball 0 1 → IsCompact K →
      TendstoUniformlyOn f (fun _ ↦ 1) Filter.atTop K)
    (hq_lim : ∀ K : Set ℂ, K ⊆ Metric.ball 0 1 → IsCompact K →
      TendstoUniformlyOn q (fun _ ↦ c) Filter.atTop K) :
    Metric.ball (0 : ℂ) 1 ⊆ closure (rootsLemmaZeroSet f g) :=
  ball_subset_closure_rootsLemmaZeroSet hf_ana hg_ana hc hf_lim
    (tendstoUniformlyOn_div_of_quotient hq_eq hq_lim)

/-- Quotient-factored density in the closed unit disk `Metric.closedBall (0 : ℂ) 1`. -/
theorem closedBall_subset_closure_rootsLemmaZeroSet_of_quotient
    {f g q : ℕ → ℂ → ℂ} {c : ℂ}
    (hf_ana : ∀ n : ℕ, 1 ≤ n → AnalyticOnNhd ℂ (f n) (Metric.ball 0 1))
    (hg_ana : ∀ n : ℕ, 1 ≤ n → AnalyticOnNhd ℂ (g n) (Metric.ball 0 1))
    (hc : c ≠ 0)
    (hq_eq : ∀ n : ℕ, 1 ≤ n → ∀ z ∈ Metric.ball (0 : ℂ) 1, g n z = z ^ n * q n z)
    (hf_lim : ∀ K : Set ℂ, K ⊆ Metric.ball 0 1 → IsCompact K →
      TendstoUniformlyOn f (fun _ ↦ 1) Filter.atTop K)
    (hq_lim : ∀ K : Set ℂ, K ⊆ Metric.ball 0 1 → IsCompact K →
      TendstoUniformlyOn q (fun _ ↦ c) Filter.atTop K) :
    Metric.closedBall (0 : ℂ) 1 ⊆ closure (rootsLemmaZeroSet f g) :=
  closedBall_subset_closure_rootsLemmaZeroSet hf_ana hg_ana hc hf_lim
    (tendstoUniformlyOn_div_of_quotient hq_eq hq_lim)

/-- Quotient-factored real density on `Set.Icc (-1 : ℝ) 0`. -/
theorem real_Icc_subset_closure_rootsLemmaZeroSet_of_quotient
    {f g q : ℕ → ℂ → ℂ} {c : ℂ}
    (hf_ana : ∀ n : ℕ, 1 ≤ n → AnalyticOnNhd ℂ (f n) (Metric.ball 0 1))
    (hg_ana : ∀ n : ℕ, 1 ≤ n → AnalyticOnNhd ℂ (g n) (Metric.ball 0 1))
    (hc : c ≠ 0)
    (hq_eq : ∀ n : ℕ, 1 ≤ n → ∀ z ∈ Metric.ball (0 : ℂ) 1, g n z = z ^ n * q n z)
    (hf_lim : ∀ K : Set ℂ, K ⊆ Metric.ball 0 1 → IsCompact K →
      TendstoUniformlyOn f (fun _ ↦ 1) Filter.atTop K)
    (hq_lim : ∀ K : Set ℂ, K ⊆ Metric.ball 0 1 → IsCompact K →
      TendstoUniformlyOn q (fun _ ↦ c) Filter.atTop K)
    (hreal : ∀ n : ℕ, 1 ≤ n → ∀ x ∈ Set.Ioo (-1 : ℝ) 0,
      (f n (x : ℂ)).im = 0 ∧ (g n (x : ℂ)).im = 0) :
    Set.Icc (-1 : ℝ) 0 ⊆
      closure {x : ℝ | x ∈ Set.Ioo (-1 : ℝ) 0 ∧ (x : ℂ) ∈ rootsLemmaZeroSet f g} :=
  real_Icc_subset_closure_rootsLemmaZeroSet hf_ana hg_ana hc hf_lim
    (tendstoUniformlyOn_div_of_quotient hq_eq hq_lim) hreal

/-- Quotient-factored complex-embedded real density on `[-1, 0]`. -/
theorem ofReal_Icc_subset_closure_rootsLemmaZeroSet_of_quotient
    {f g q : ℕ → ℂ → ℂ} {c : ℂ}
    (hf_ana : ∀ n : ℕ, 1 ≤ n → AnalyticOnNhd ℂ (f n) (Metric.ball 0 1))
    (hg_ana : ∀ n : ℕ, 1 ≤ n → AnalyticOnNhd ℂ (g n) (Metric.ball 0 1))
    (hc : c ≠ 0)
    (hq_eq : ∀ n : ℕ, 1 ≤ n → ∀ z ∈ Metric.ball (0 : ℂ) 1, g n z = z ^ n * q n z)
    (hf_lim : ∀ K : Set ℂ, K ⊆ Metric.ball 0 1 → IsCompact K →
      TendstoUniformlyOn f (fun _ ↦ 1) Filter.atTop K)
    (hq_lim : ∀ K : Set ℂ, K ⊆ Metric.ball 0 1 → IsCompact K →
      TendstoUniformlyOn q (fun _ ↦ c) Filter.atTop K)
    (hreal : ∀ n : ℕ, 1 ≤ n → ∀ x ∈ Set.Ioo (-1 : ℝ) 0,
      (f n (x : ℂ)).im = 0 ∧ (g n (x : ℂ)).im = 0) :
    (Complex.ofReal '' Set.Icc (-1 : ℝ) 0) ⊆
      closure (rootsLemmaZeroSet f g ∩ (Complex.ofReal '' Set.Ioo (-1 : ℝ) 0)) :=
  ofReal_Icc_subset_closure_rootsLemmaZeroSet hf_ana hg_ana hc hf_lim
    (tendstoUniformlyOn_div_of_quotient hq_eq hq_lim) hreal

end Papers.arxiv_2604_07541
