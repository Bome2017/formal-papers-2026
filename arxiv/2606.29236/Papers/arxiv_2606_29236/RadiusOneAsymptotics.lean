module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoang Ta, Van Khu Vu, "Near-Optimal
   Covering Sequences", arXiv:2606.29236, https://arxiv.org/abs/2606.29236. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_29236.RadiusOneCSC

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Section 2 (Part 3): Asymptotics of the Radius-One Construction

This module formalizes Lemma 2.6 (`lem:radius-one-asymptotics`) of Hoang Ta and Van Khu Vu,
*Near-Optimal Covering Sequences* (`arXiv:2606.29236`), proving the asymptotic bounds on the total
cyclic length $Q(\mathcal{F}_m)$ (`eq:Q-upper-explicit`, `eq:Qm-bounds`), the component count
$D(\mathcal{F}_m)$ (`eq:Dm-asymptotic`), and the resulting radius-one covering sequence length
$\mathcal{L}_q(m, 1)$ (`eq:L-radius-one-bound`) under standard Lean axioms.

## Main declarations

* `tendsto_rParam_div`: $r_q(m) / m \to 0$ as $m \to \infty$.
* `totalCyclicLength_radiusOneCSC_upper_explicit` (`eq:Q-upper-explicit`).
* `exists_eps_totalCyclicLength_upper`, `totalCyclicLength_radiusOneCSC_upper_asymptotic`,
  `totalCyclicLength_radiusOneCSC_asymptotic` (`eq:Qm-bounds`).
* `exists_eps_numComponents_radiusOneCSC`, `numComponents_radiusOneCSC_asymptotic`
  (`eq:Dm-asymptotic`).
* `coveringSequenceMinLength_radius_one_asymptotic` (`eq:L-radius-one-bound`).
-/

public section

namespace Papers.arxiv_2606_29236

open Filter

/-! ### Elementary growth bounds for `rParam` -/

section GrowthBounds

private lemma cube_le_six_mul_two_pow : ∀ n : ℕ, n ^ 3 ≤ 6 * 2 ^ n
  | 0 => by norm_num
  | 1 => by norm_num
  | 2 => by norm_num
  | 3 => by norm_num
  | 4 => by norm_num
  | n + 5 => by
    have ih := cube_le_six_mul_two_pow (n + 4)
    have hstep : (n + 5) ^ 3 ≤ 2 * (n + 4) ^ 3 := by
      have hid : (n + 5) ^ 3 + (n ^ 3 + 9 * n ^ 2 + 21 * n + 3) = 2 * (n + 4) ^ 3 := by ring
      omega
    calc (n + 5) ^ 3
        ≤ 2 * (n + 4) ^ 3 := hstep
      _ ≤ 2 * (6 * 2 ^ (n + 4)) := Nat.mul_le_mul_left 2 ih
      _ = 6 * 2 ^ (n + 5) := by ring

private lemma four_mul_rParam_le_sqrt {q m : ℕ} (hq : 2 ≤ q) (hm : q + 1 ≤ m)
    (hm_large : 147456 ≤ m) :
    4 * (rParam q m : ℝ) ≤ Real.sqrt (m : ℝ) := by
  set r := rParam q m
  have hr2 : 2 ^ r ≤ m := (Nat.pow_le_pow_left hq r).trans (pow_rParam_le hm)
  have hr3 : r ^ 3 ≤ 6 * m := (cube_le_six_mul_two_pow r).trans (Nat.mul_le_mul_left 6 hr2)
  have hcube : (16 * r ^ 2) ^ 3 ≤ m ^ 3 := by
    calc (16 * r ^ 2) ^ 3
        = 4096 * (r ^ 3) ^ 2 := by ring
      _ ≤ 4096 * (6 * m) ^ 2 := Nat.mul_le_mul_left 4096 (Nat.pow_le_pow_left hr3 2)
      _ = 147456 * m ^ 2 := by ring
      _ ≤ m * m ^ 2 := Nat.mul_le_mul_right (m ^ 2) hm_large
      _ = m ^ 3 := by ring
  have hsq_nat : 16 * r ^ 2 ≤ m := by
    by_contra hlt
    push Not at hlt
    have : m ^ 3 < (16 * r ^ 2) ^ 3 := Nat.pow_lt_pow_left hlt (by norm_num)
    omega
  have hsq : (4 * (r : ℝ)) ^ 2 ≤ (m : ℝ) := by
    have hcast : ((16 * r ^ 2 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hsq_nat
    push_cast at hcast
    linarith
  exact Real.le_sqrt_of_sq_le hsq

private lemma tendsto_sqrt_natCast_atTop :
    Filter.Tendsto (fun m : ℕ ↦ Real.sqrt (m : ℝ)) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  obtain ⟨N, hN⟩ := exists_nat_gt ((max b 0) ^ 2)
  refine ⟨N, fun m hm ↦ ?_⟩
  have hbm : (max b 0) ^ 2 ≤ (m : ℝ) := hN.le.trans (by exact_mod_cast hm)
  exact (le_max_left b 0).trans (Real.le_sqrt_of_sq_le hbm)

private lemma tendsto_const_div_sqrt (c : ℝ) :
    Filter.Tendsto (fun m : ℕ ↦ c / Real.sqrt (m : ℝ)) Filter.atTop (nhds 0) :=
  tendsto_const_nhds.div_atTop tendsto_sqrt_natCast_atTop

/-- The redundancy ratio $r_q(m) / m$ tends to $0$ as $m \to \infty$ for every alphabet size
$q \ge 2$. -/
theorem tendsto_rParam_div (q : ℕ) (hq : 2 ≤ q) :
    Filter.Tendsto (fun m : ℕ ↦ (rParam q m : ℝ) / (m : ℝ)) Filter.atTop (nhds 0) := by
  refine squeeze_zero' (Filter.Eventually.of_forall fun m ↦ by positivity) ?_
    (tendsto_const_div_sqrt 1)
  rw [Filter.eventually_atTop]
  refine ⟨max (q + 1) 147456, fun m hm ↦ ?_⟩
  have hmq : q + 1 ≤ m := (le_max_left _ _).trans hm
  have hml : 147456 ≤ m := (le_max_right _ _).trans hm
  have hr : 4 * (rParam q m : ℝ) ≤ Real.sqrt (m : ℝ) := four_mul_rParam_le_sqrt hq hmq hml
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : (0 : ℝ) < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hsqrt_sq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) :=
    Real.mul_self_sqrt (Nat.cast_nonneg m)
  rw [div_le_div_iff₀ hm_pos hsqrt_pos]
  calc (rParam q m : ℝ) * Real.sqrt (m : ℝ)
      ≤ Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) hsqrt_pos.le
    _ = 1 * (m : ℝ) := by rw [one_mul, hsqrt_sq]

end GrowthBounds

/-! ### Total cyclic length asymptotics (`eq:Q-upper-explicit`, `eq:Qm-bounds`) -/

section TotalLengthAsymptotics

/-- Explicit upper bound on the total cyclic length:
$Q(\mathcal{F}_m) < q^{m+1} / (m - 2 r_q(m) - 1)$ whenever $2 r_q(m) + 1 < m$. -/
theorem totalCyclicLength_radiusOneCSC_upper_explicit (q m : ℕ) [NeZero q]
    (hq : 2 ≤ q) (hm : q + 1 ≤ m) (hsub : 2 * rParam q m + 1 < m) :
    (totalCyclicLength (radiusOneCSC q m hq hm) : ℝ) <
      (q : ℝ) ^ (m + 1) / ((m : ℝ) - 2 * (rParam q m : ℝ) - 1) := by
  rw [totalCyclicLength_radiusOneCSC]
  have hsub_r : (2 * (rParam q m : ℝ) + 1 : ℝ) < (m : ℝ) := by
    have hcast : ((2 * rParam q m + 1 : ℕ) : ℝ) < (m : ℝ) := by exact_mod_cast hsub
    push_cast at hcast
    exact hcast
  have hden_pos : (0 : ℝ) < (m : ℝ) - 2 * (rParam q m : ℝ) - 1 := by linarith
  rw [lt_div_iff₀ hden_pos]
  have hsucc : (m : ℝ) < (q : ℝ) ^ (rParam q m + 1) + 2 * (rParam q m : ℝ) + 1 := by
    have hcast : (m : ℝ) < ((q ^ (rParam q m + 1) + 2 * rParam q m + 1 : ℕ) : ℝ) := by
      exact_mod_cast lt_rParam_succ_bound hq hm
    push_cast at hcast
    exact hcast
  have hlt : (m : ℝ) - 2 * (rParam q m : ℝ) - 1 < (q : ℝ) ^ (rParam q m + 1) := by linarith
  have hqk_pos : (0 : ℝ) < (q : ℝ) ^ kParam q m := by
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
    exact pow_pos hq_pos _
  have hmk : rParam q m + kParam q m = m := rParam_add_kParam hm
  have hpow : (q : ℝ) ^ kParam q m * (q : ℝ) ^ (rParam q m + 1) = (q : ℝ) ^ (m + 1) := by
    rw [← pow_add]
    congr 1
    omega
  calc ((q ^ kParam q m : ℕ) : ℝ) * ((m : ℝ) - 2 * (rParam q m : ℝ) - 1)
      = (q : ℝ) ^ kParam q m * ((m : ℝ) - 2 * (rParam q m : ℝ) - 1) := by push_cast; rfl
    _ < (q : ℝ) ^ kParam q m * (q : ℝ) ^ (rParam q m + 1) :=
        mul_lt_mul_of_pos_left hlt hqk_pos
    _ = (q : ℝ) ^ (m + 1) := hpow

private lemma pow_kParam_le_explicit {q m : ℕ} (hq : 2 ≤ q) (hm : q + 1 ≤ m)
    (hm_large : 147456 ≤ m) :
    (q : ℝ) ^ kParam q m ≤
      ((q : ℝ) + 2 * (q : ℝ) / Real.sqrt (m : ℝ)) * ((q : ℝ) ^ m / (m : ℝ)) := by
  have : NeZero q := ⟨by omega⟩
  have hr : 4 * (rParam q m : ℝ) ≤ Real.sqrt (m : ℝ) := four_mul_rParam_le_sqrt hq hm hm_large
  have hsqrt_ge : (384 : ℝ) ≤ Real.sqrt (m : ℝ) := by
    refine Real.le_sqrt_of_sq_le ?_
    have hcast : ((147456 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_large
    norm_num at hcast ⊢
    linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : (0 : ℝ) < Real.sqrt (m : ℝ) := by linarith
  have hsqrt_sq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) :=
    Real.mul_self_sqrt (Nat.cast_nonneg m)
  have h2r1_le : 2 * (rParam q m : ℝ) + 1 ≤ Real.sqrt (m : ℝ) := by linarith
  have hsub_r : 2 * (rParam q m : ℝ) + 1 < (m : ℝ) := by nlinarith
  have hsub : 2 * rParam q m + 1 < m := by
    have hcast : ((2 * rParam q m + 1 : ℕ) : ℝ) < (m : ℝ) := by push_cast; exact hsub_r
    exact_mod_cast hcast
  have hexp := totalCyclicLength_radiusOneCSC_upper_explicit q m hq hm hsub
  rw [totalCyclicLength_radiusOneCSC] at hexp
  have hden_pos : (0 : ℝ) < (m : ℝ) - 2 * (rParam q m : ℝ) - 1 := by linarith
  have hinv : 1 / ((m : ℝ) - 2 * (rParam q m : ℝ) - 1) ≤
      (1 + 2 / Real.sqrt (m : ℝ)) / (m : ℝ) := by
    rw [div_le_div_iff₀ hden_pos hm_pos]
    have h1 : (m : ℝ) - Real.sqrt (m : ℝ) ≤ (m : ℝ) - 2 * (rParam q m : ℝ) - 1 := by linarith
    have h2 : (1 + 2 / Real.sqrt (m : ℝ)) * ((m : ℝ) - Real.sqrt (m : ℝ)) =
        (m : ℝ) + Real.sqrt (m : ℝ) - 2 := by
      field_simp [hsqrt_pos.ne']
      nlinarith
    have hpos : (0 : ℝ) ≤ 1 + 2 / Real.sqrt (m : ℝ) := by positivity
    have hmul : (1 + 2 / Real.sqrt (m : ℝ)) * ((m : ℝ) - Real.sqrt (m : ℝ)) ≤
        (1 + 2 / Real.sqrt (m : ℝ)) * ((m : ℝ) - 2 * (rParam q m : ℝ) - 1) :=
      mul_le_mul_of_nonneg_left h1 hpos
    linarith
  have hqpow_nonneg : (0 : ℝ) ≤ (q : ℝ) ^ (m + 1) := by positivity
  calc (q : ℝ) ^ kParam q m
      = ((q ^ kParam q m : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ (q : ℝ) ^ (m + 1) / ((m : ℝ) - 2 * (rParam q m : ℝ) - 1) := hexp.le
    _ = (q : ℝ) ^ (m + 1) * (1 / ((m : ℝ) - 2 * (rParam q m : ℝ) - 1)) := by ring
    _ ≤ (q : ℝ) ^ (m + 1) * ((1 + 2 / Real.sqrt (m : ℝ)) / (m : ℝ)) :=
        mul_le_mul_of_nonneg_left hinv hqpow_nonneg
    _ = ((q : ℝ) + 2 * (q : ℝ) / Real.sqrt (m : ℝ)) * ((q : ℝ) ^ m / (m : ℝ)) := by
        rw [pow_succ]
        ring

/-- Nonnegative-$o_q(1)$ upper bound on $Q(\mathcal{F}_m)$ for $m \to \infty$. -/
theorem exists_eps_totalCyclicLength_upper (q : ℕ) [NeZero q] (hq : 2 ≤ q) :
    ∃ ε : ℕ → ℝ, (∀ m, 0 ≤ ε m) ∧ Filter.Tendsto ε Filter.atTop (nhds 0) ∧
      ∀ᶠ m in Filter.atTop, ∀ (hm : q + 1 ≤ m),
        (totalCyclicLength (radiusOneCSC q m hq hm) : ℝ) ≤
          ((q : ℝ) + ε m) * ((q : ℝ) ^ m / (m : ℝ)) := by
  refine ⟨fun m ↦ 2 * (q : ℝ) / Real.sqrt (m : ℝ), fun m ↦ by positivity,
    tendsto_const_div_sqrt (2 * (q : ℝ)), ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨max (q + 1) 147456, fun m hm hmq ↦ ?_⟩
  rw [totalCyclicLength_radiusOneCSC]
  simpa using pow_kParam_le_explicit hq hmq ((le_max_right _ _).trans hm)

/-- Non-`[NeZero q]` asymptotic upper bound on $q^{k_q(m)} = Q(\mathcal{F}_m)$ with an explicitly
nonnegative $o_q(1)$ error term. -/
theorem totalCyclicLength_radiusOneCSC_upper_asymptotic (q : ℕ) (hq : 2 ≤ q) :
    ∃ ε : ℕ → ℝ, (∀ m, 0 ≤ ε m) ∧ Filter.Tendsto ε Filter.atTop (nhds 0) ∧
      ∀ᶠ m in Filter.atTop,
        (q : ℝ) ^ kParam q m ≤ ((q : ℝ) + ε m) * ((q : ℝ) ^ m / (m : ℝ)) := by
  refine ⟨fun m ↦ 2 * (q : ℝ) / Real.sqrt (m : ℝ), fun m ↦ by positivity,
    tendsto_const_div_sqrt (2 * (q : ℝ)), ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨max (q + 1) 147456, fun m hm ↦ ?_⟩
  exact pow_kParam_le_explicit hq ((le_max_left _ _).trans hm) ((le_max_right _ _).trans hm)

/-- Asymptotic two-sided bounds on the total cyclic length $Q(\mathcal{F}_m)$:
$q^m / m \le Q(\mathcal{F}_m) \le (q + o_q(1)) \cdot q^m / m$. -/
theorem totalCyclicLength_radiusOneCSC_asymptotic (q : ℕ) [NeZero q] (hq : 2 ≤ q) :
    ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧
      ∀ᶠ m in Filter.atTop, ∀ (hm : q + 1 ≤ m),
        (q : ℝ) ^ m / (m : ℝ) ≤ (totalCyclicLength (radiusOneCSC q m hq hm) : ℝ) ∧
        (totalCyclicLength (radiusOneCSC q m hq hm) : ℝ) ≤
          ((q : ℝ) + ε m) * ((q : ℝ) ^ m / (m : ℝ)) := by
  obtain ⟨ε, _, hlim, hev⟩ := exists_eps_totalCyclicLength_upper q hq
  refine ⟨ε, hlim, ?_⟩
  filter_upwards [hev] with m hm hmq
  exact ⟨totalCyclicLength_radiusOneCSC_lower q m hq hmq, hm hmq⟩

end TotalLengthAsymptotics

/-! ### Component count and radius-one covering sequence asymptotics -/

section ComponentAndLengthAsymptotics

/-- Nonnegative-$o_q(1)$ asymptotic bound on the number of components $D(\mathcal{F}_m)$:
$D(\mathcal{F}_m) \le (1 + o_q(1)) \cdot Q(\mathcal{F}_m) / m$. -/
theorem exists_eps_numComponents_radiusOneCSC (q : ℕ) [NeZero q] (hq : 2 ≤ q) :
    ∃ ε : ℕ → ℝ, (∀ m, 0 ≤ ε m) ∧ Filter.Tendsto ε Filter.atTop (nhds 0) ∧
      ∀ᶠ m in Filter.atTop, ∀ (hm : q + 1 ≤ m),
        (numComponents (radiusOneCSC q m hq hm) : ℝ) ≤
          (1 + ε m) * ((totalCyclicLength (radiusOneCSC q m hq hm) : ℝ) / (m : ℝ)) := by
  refine ⟨fun m ↦ 52 / Real.sqrt (m : ℝ), fun m ↦ by positivity,
    tendsto_const_div_sqrt 52, ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨max (q + 1) 147456, fun m hm hmq ↦ ?_⟩
  have hml : 147456 ≤ m := (le_max_right _ _).trans hm
  have hr : 4 * (rParam q m : ℝ) ≤ Real.sqrt (m : ℝ) := four_mul_rParam_le_sqrt hq hmq hml
  have hsqrt_ge : (384 : ℝ) ≤ Real.sqrt (m : ℝ) := by
    refine Real.le_sqrt_of_sq_le ?_
    have hcast : ((147456 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hml
    norm_num at hcast ⊢
    linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : (0 : ℝ) < Real.sqrt (m : ℝ) := by linarith
  have hsqrt_sq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) :=
    Real.mul_self_sqrt (Nat.cast_nonneg m)
  set h : ℕ := Nat.floor ((m : ℝ) - Real.sqrt (m : ℝ))
  have h2sqrt_le_m : 2 * Real.sqrt (m : ℝ) ≤ (m : ℝ) :=
    calc 2 * Real.sqrt (m : ℝ)
        ≤ Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) hsqrt_pos.le
      _ = (m : ℝ) := hsqrt_sq
  have hm_sub_ge : (1 : ℝ) ≤ (m : ℝ) - Real.sqrt (m : ℝ) := by linarith
  have hh1 : 1 ≤ h := Nat.le_floor (by simpa using hm_sub_ge)
  have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh1
  have hh_le : (h : ℝ) ≤ (m : ℝ) - Real.sqrt (m : ℝ) := Nat.floor_le (by linarith)
  have hh_gt : (m : ℝ) - Real.sqrt (m : ℝ) - 1 < (h : ℝ) := Nat.sub_one_lt_floor _
  have hcomp := numComponents_radiusOneCSC_le q m hq hmq hh1
  have hQeq : (totalCyclicLength (radiusOneCSC q m hq hmq) : ℝ) = (q : ℝ) ^ kParam q m := by
    rw [totalCyclicLength_radiusOneCSC]
    push_cast
    rfl
  rw [hQeq]
  have hterm1 : (q : ℝ) ^ kParam q m / (h : ℝ) ≤
      (1 + 4 / Real.sqrt (m : ℝ)) * ((q : ℝ) ^ kParam q m / (m : ℝ)) := by
    have hinv : 1 / (h : ℝ) ≤ (1 + 4 / Real.sqrt (m : ℝ)) / (m : ℝ) := by
      rw [div_le_div_iff₀ hh_pos hm_pos]
      have h1 : (m : ℝ) - 2 * Real.sqrt (m : ℝ) ≤ (h : ℝ) := by linarith
      set s : ℝ := Real.sqrt (m : ℝ)
      have h2 : (1 + 4 / s) * ((m : ℝ) - 2 * s) = (m : ℝ) + 2 * s - 8 := by
        calc (1 + 4 / s) * ((m : ℝ) - 2 * s)
            = (1 + 4 / s) * (s * s - 2 * s) := by rw [← hsqrt_sq]
          _ = s * s + 2 * s - 8 := by field_simp [hsqrt_pos.ne']; ring
          _ = (m : ℝ) + 2 * s - 8 := by rw [hsqrt_sq]
      have hpos : (0 : ℝ) ≤ 1 + 4 / Real.sqrt (m : ℝ) := by positivity
      have hmul : (1 + 4 / Real.sqrt (m : ℝ)) * ((m : ℝ) - 2 * Real.sqrt (m : ℝ)) ≤
          (1 + 4 / Real.sqrt (m : ℝ)) * (h : ℝ) :=
        mul_le_mul_of_nonneg_left h1 hpos
      linarith
    have hqk_nonneg : (0 : ℝ) ≤ (q : ℝ) ^ kParam q m := by positivity
    calc (q : ℝ) ^ kParam q m / (h : ℝ)
        = (q : ℝ) ^ kParam q m * (1 / (h : ℝ)) := by ring
      _ ≤ (q : ℝ) ^ kParam q m * ((1 + 4 / Real.sqrt (m : ℝ)) / (m : ℝ)) :=
          mul_le_mul_of_nonneg_left hinv hqk_nonneg
      _ = (1 + 4 / Real.sqrt (m : ℝ)) * ((q : ℝ) ^ kParam q m / (m : ℝ)) := by ring
  have hterm2 : (q : ℝ) ^ h / ((q : ℝ) - 1) ≤
      (48 / Real.sqrt (m : ℝ)) * ((q : ℝ) ^ kParam q m / (m : ℝ)) := by
    have hmk : (rParam q m : ℝ) + (kParam q m : ℝ) = (m : ℝ) := by
      exact_mod_cast rParam_add_kParam hmq
    have hkh_r : Real.sqrt (m : ℝ) / 2 ≤ (kParam q m : ℝ) - (h : ℝ) := by linarith
    have hle_kh : h ≤ kParam q m := by
      have : (h : ℝ) ≤ (kParam q m : ℝ) := by linarith
      exact_mod_cast this
    set d : ℕ := kParam q m - h
    have hd_cast : (d : ℝ) = (kParam q m : ℝ) - (h : ℝ) := Nat.cast_sub hle_kh
    have hsqrt_le_2d : Real.sqrt (m : ℝ) ≤ 2 * (d : ℝ) := by linarith
    have hpow_split : (q : ℝ) ^ kParam q m = (q : ℝ) ^ h * (q : ℝ) ^ d := by
      rw [← pow_add, Nat.add_sub_of_le hle_kh]
    have hcube_d : (d : ℝ) ^ 3 ≤ 6 * (2 : ℝ) ^ d := by
      exact_mod_cast cube_le_six_mul_two_pow d
    have h2_le_q : (2 : ℝ) ^ d ≤ (q : ℝ) ^ d := by
      have hq_r : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      exact pow_le_pow_left₀ (by norm_num) hq_r d
    have hmsqrt_le : (m : ℝ) * Real.sqrt (m : ℝ) ≤ 48 * (q : ℝ) ^ d := by
      calc (m : ℝ) * Real.sqrt (m : ℝ)
          = (Real.sqrt (m : ℝ)) ^ 3 := by
              rw [pow_succ, pow_two, hsqrt_sq]
        _ ≤ (2 * (d : ℝ)) ^ 3 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le_2d 3
        _ = 8 * (d : ℝ) ^ 3 := by ring
        _ ≤ 8 * (6 * (2 : ℝ) ^ d) := by linarith
        _ = 48 * (2 : ℝ) ^ d := by ring
        _ ≤ 48 * (q : ℝ) ^ d := by linarith
    have hq1_ge : (1 : ℝ) ≤ (q : ℝ) - 1 := by
      have hq_r : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      linarith
    have hqh_nonneg : (0 : ℝ) ≤ (q : ℝ) ^ h := by positivity
    have hdiv_le : (q : ℝ) ^ h / ((q : ℝ) - 1) ≤ (q : ℝ) ^ h :=
      div_le_self hqh_nonneg hq1_ge
    have hone_le : (1 : ℝ) ≤ 48 * (q : ℝ) ^ d / (Real.sqrt (m : ℝ) * (m : ℝ)) := by
      rw [le_div_iff₀ (mul_pos hsqrt_pos hm_pos)]
      linarith
    calc (q : ℝ) ^ h / ((q : ℝ) - 1)
        ≤ (q : ℝ) ^ h := hdiv_le
      _ = (q : ℝ) ^ h * 1 := (mul_one _).symm
      _ ≤ (q : ℝ) ^ h * (48 * (q : ℝ) ^ d / (Real.sqrt (m : ℝ) * (m : ℝ))) :=
          mul_le_mul_of_nonneg_left hone_le hqh_nonneg
      _ = (48 / Real.sqrt (m : ℝ)) * ((q : ℝ) ^ kParam q m / (m : ℝ)) := by
          rw [hpow_split]
          ring
  have hsum : (1 + 4 / Real.sqrt (m : ℝ)) * ((q : ℝ) ^ kParam q m / (m : ℝ)) +
      (48 / Real.sqrt (m : ℝ)) * ((q : ℝ) ^ kParam q m / (m : ℝ)) =
      (1 + 52 / Real.sqrt (m : ℝ)) * ((q : ℝ) ^ kParam q m / (m : ℝ)) := by ring
  linarith

/-- Asymptotic upper bound on the number of components of the radius-one CSC:
$D(\mathcal{F}_m) \le (1 + o_q(1)) \cdot Q(\mathcal{F}_m) / m$. -/
theorem numComponents_radiusOneCSC_asymptotic (q : ℕ) [NeZero q] (hq : 2 ≤ q) :
    ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧
      ∀ᶠ m in Filter.atTop, ∀ (hm : q + 1 ≤ m),
        (numComponents (radiusOneCSC q m hq hm) : ℝ) ≤
          (1 + ε m) * ((totalCyclicLength (radiusOneCSC q m hq hm) : ℝ) / (m : ℝ)) := by
  obtain ⟨ε, _, hlim, hev⟩ := exists_eps_numComponents_radiusOneCSC q hq
  exact ⟨ε, hlim, hev⟩

/-- Asymptotic upper bound on the minimum length of a radius-one covering sequence:
$\mathcal{L}_q(m, 1) \le (2q + o_q(1)) \cdot q^m / m$. -/
theorem coveringSequenceMinLength_radius_one_asymptotic (q : ℕ) (hq : 2 ≤ q) :
    ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧
      ∀ᶠ m in Filter.atTop,
        (coveringSequenceMinLength q m 1 : ℝ) ≤
          (2 * (q : ℝ) + ε m) * ((q : ℝ) ^ m / (m : ℝ)) := by
  have : NeZero q := ⟨by omega⟩
  obtain ⟨ε₁, hε₁_nonneg, hε₁_lim, hε₁_ev⟩ := exists_eps_totalCyclicLength_upper q hq
  obtain ⟨ε₂, hε₂_nonneg, hε₂_lim, hε₂_ev⟩ := exists_eps_numComponents_radiusOneCSC q hq
  refine ⟨fun m ↦ 2 * ε₁ m + (q : ℝ) * ε₂ m + ε₁ m * ε₂ m, ?_, ?_⟩
  · have hlim : Filter.Tendsto (fun m ↦ 2 * ε₁ m + (q : ℝ) * ε₂ m + ε₁ m * ε₂ m)
        Filter.atTop (nhds (2 * 0 + (q : ℝ) * 0 + 0 * 0)) :=
      ((hε₁_lim.const_mul 2).add (hε₂_lim.const_mul (q : ℝ))).add (hε₁_lim.mul hε₂_lim)
    simpa using hlim
  · filter_upwards [hε₁_ev, hε₂_ev, Filter.eventually_ge_atTop (q + 1)] with m hQ hD hm
    have hconcat_nat : coveringSequenceMinLength q m 1 ≤
        totalCyclicLength (radiusOneCSC q m hq hm) +
          (m - 1) * numComponents (radiusOneCSC q m hq hm) :=
      coveringSequenceMinLength_le_of_isIndexedCSC (by omega)
        (isIndexedCSC_radiusOneCSC q m hq hm)
    have hconcat_m : coveringSequenceMinLength q m 1 ≤
        totalCyclicLength (radiusOneCSC q m hq hm) +
          m * numComponents (radiusOneCSC q m hq hm) :=
      hconcat_nat.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le m 1)) _)
    have hconcat : (coveringSequenceMinLength q m 1 : ℝ) ≤
        (totalCyclicLength (radiusOneCSC q m hq hm) : ℝ) +
          (m : ℝ) * (numComponents (radiusOneCSC q m hq hm) : ℝ) := by
      exact_mod_cast hconcat_m
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hD_mul : (m : ℝ) * (numComponents (radiusOneCSC q m hq hm) : ℝ) ≤
        (1 + ε₂ m) * (totalCyclicLength (radiusOneCSC q m hq hm) : ℝ) := by
      calc (m : ℝ) * (numComponents (radiusOneCSC q m hq hm) : ℝ)
          ≤ (m : ℝ) * ((1 + ε₂ m) *
              ((totalCyclicLength (radiusOneCSC q m hq hm) : ℝ) / (m : ℝ))) :=
            mul_le_mul_of_nonneg_left (hD hm) hm_pos.le
        _ = (1 + ε₂ m) * (totalCyclicLength (radiusOneCSC q m hq hm) : ℝ) := by
            field_simp [hm_pos.ne']
    have hstep1 : (coveringSequenceMinLength q m 1 : ℝ) ≤
        (2 + ε₂ m) * (totalCyclicLength (radiusOneCSC q m hq hm) : ℝ) := by linarith
    have h2pos : (0 : ℝ) ≤ 2 + ε₂ m := by linarith [hε₂_nonneg m]
    calc (coveringSequenceMinLength q m 1 : ℝ)
        ≤ (2 + ε₂ m) * (totalCyclicLength (radiusOneCSC q m hq hm) : ℝ) := hstep1
      _ ≤ (2 + ε₂ m) * (((q : ℝ) + ε₁ m) * ((q : ℝ) ^ m / (m : ℝ))) :=
          mul_le_mul_of_nonneg_left (hQ hm) h2pos
      _ = (2 * (q : ℝ) + (2 * ε₁ m + (q : ℝ) * ε₂ m + ε₁ m * ε₂ m)) *
            ((q : ℝ) ^ m / (m : ℝ)) := by ring

end ComponentAndLengthAsymptotics

end Papers.arxiv_2606_29236
