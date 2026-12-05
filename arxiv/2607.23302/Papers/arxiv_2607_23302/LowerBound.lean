module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ricky Cipollini, "Optimality of Wouter van
   Doorn's Upper Bound for the Mayer-Erdős Farey Problem", arXiv:2607.23302,
   https://arxiv.org/abs/2607.23302. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_23302.SmallRationalCase

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4.2 Lower Bound and Asymptotic Lower Bound for the Mayer–Erdős Farey Problem

This module completes Section 4 of Ricky Cipollini's preprint *Optimality of Wouter van Doorn's
Upper Bound for the Mayer--Erdős Farey Problem* (`arXiv:2607.23302`), formalizing the
no-small-rational regime (`Section 4.2`), the enclosing-gap assembly for $b > n / \log^2 n$,
the uniform elementary interval lower bound `\label{eq:target}`, and the asymptotic lower bound
$f(n) \ge (1/4 - o(1)) n$:

- **Small endpoint on the right** (Section 4.2.1):
  `elemIntervalCount_ge_of_no_small_rational_right`, combining `weightedTruncatedSum_ge`,
  `weightedTruncatedSum_sub_shifted_le`, and the `r = 0` totient bound via `totientS_ge_of_two_le`.
- **Small endpoint on the left** (Section 4.2.2): `elemIntervalCount_ge_of_no_small_rational_left`,
  establishing the matching lower bound via `weightedTruncatedSum_ge` and the `r = 0` bound.
- **Enclosing-gap assembly**: `elemIntervalCount_ge_of_b_gt`, uniting the small-rational and
  no-small-rational regimes for $b > n / \log^2 n$.
- **Uniform asymptotic lower bounds**: `elemIntervalCount_uniform_lower_bound` and
  `minBadlyOrderedCount_lower_bound`, proving $N_n(a, b) \ge (1/4 - \varepsilon) n$ uniformly in
  admissible $(a, b)$ and $f(n) \ge (1/4 - \varepsilon) n$ for all sufficiently large $n$.

## Main declarations

- `Papers.arxiv_2607_23302.elemIntervalCount_ge_of_no_small_rational_right`
- `Papers.arxiv_2607_23302.elemIntervalCount_ge_of_no_small_rational_left`
- `Papers.arxiv_2607_23302.elemIntervalCount_ge_of_b_gt`
- `Papers.arxiv_2607_23302.elemIntervalCount_uniform_lower_bound`
- `Papers.arxiv_2607_23302.minBadlyOrderedCount_lower_bound`

## Source correspondence

- `Erdos1005.tex`:
  - Section 4.2.1: `elemIntervalCount_ge_of_no_small_rational_right`.
  - Section 4.2.2:
    `elemIntervalCount_ge_of_no_small_rational_left`.
  - Section 4.2: `elemIntervalCount_ge_of_b_gt`.
  - Section 2 / Section 4, Section 6:
    `elemIntervalCount_uniform_lower_bound`, `minBadlyOrderedCount_lower_bound`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_23302

/-! ### Private Arithmetic, Power, and Divisor-Sum Helpers -/

private lemma rpow_one_third_mul_two_thirds {b : ℝ} (hb : 0 < b) :
    b ^ ((1 : ℝ) / 3) * b ^ ((2 : ℝ) / 3) = b := by
  rw [← Real.rpow_add hb]
  norm_num

private lemma rpow_two_thirds_cube {b : ℝ} (hb : 0 ≤ b) :
    (b ^ ((2 : ℝ) / 3)) ^ 3 = b ^ 2 := by
  calc
    (b ^ ((2 : ℝ) / 3)) ^ 3 = (b ^ ((2 : ℝ) / 3)) ^ ((3 : ℕ) : ℝ) := (Real.rpow_natCast _ 3).symm
    _ = b ^ (((2 : ℝ) / 3) * (3 : ℕ)) := (Real.rpow_mul hb _ _).symm
    _ = b ^ ((2 : ℕ) : ℝ) := by norm_num
    _ = b ^ 2 := Real.rpow_natCast b 2

private lemma mul_log_add_one_le_of_le {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    x * (Real.log x + 1) ≤ y * (Real.log y + 1) := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hy0 : 0 ≤ y := le_trans (by positivity) hxy
  have hlog_nn : 0 ≤ Real.log x + 1 := by linarith [Real.log_nonneg hx]
  have hlog_le : Real.log x ≤ Real.log y := Real.log_le_log hx0 hxy
  gcongr

private lemma mul_w_log_le_twelve {μ : ℝ} (hμ : 1 ≤ μ) {w b : ℕ} (hw : 1 ≤ w)
    (hw_le : (w : ℝ) ≤ 12 * (b : ℝ) ^ ((1 : ℝ) / 3)) :
    μ * (w : ℝ) * (Real.log (μ * (w : ℝ)) + 1) ≤
      12 * μ * (b : ℝ) ^ ((1 : ℝ) / 3) *
        (Real.log (12 * μ * (b : ℝ) ^ ((1 : ℝ) / 3)) + 1) := by
  have hw1 : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
  have hμw1 : 1 ≤ μ * (w : ℝ) := one_le_mul_of_one_le_of_one_le hμ hw1
  have hμ_pos : 0 < μ := lt_of_lt_of_le zero_lt_one hμ
  have hle : μ * (w : ℝ) ≤ 12 * μ * (b : ℝ) ^ ((1 : ℝ) / 3) := by
    calc
      μ * (w : ℝ) ≤ μ * (12 * (b : ℝ) ^ ((1 : ℝ) / 3)) :=
        mul_le_mul_of_nonneg_left hw_le hμ_pos.le
      _ = 12 * μ * (b : ℝ) ^ ((1 : ℝ) / 3) := by ring
  exact mul_log_add_one_le_of_le hμw1 hle

private lemma sum_card_divisors_Ico_mul_le {μ : ℝ} (hμ : 1 ≤ μ) {m b : ℕ} (hm : 1 ≤ m)
    (hm_le : (m : ℝ) ≤ 12 * (b : ℝ) ^ ((1 : ℝ) / 3)) :
    ∑ e ∈ Finset.Ico 1 ⌈μ * (m : ℝ)⌉₊, (e.divisors.card : ℝ) ≤
      12 * μ * (b : ℝ) ^ ((1 : ℝ) / 3) *
        (Real.log (12 * μ * (b : ℝ) ^ ((1 : ℝ) / 3)) + 1) := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hμm1 : 1 ≤ μ * (m : ℝ) := one_le_mul_of_one_le_of_one_le hμ hm1
  exact (sum_card_divisors_Ico_le hμm1).trans (mul_w_log_le_twelve hμ hm hm_le)

private lemma admissible_params_bounds {n a b : ℕ} (hadm : IsAdmissibleElemParams n a b) :
    1 ≤ a ∧ a + 2 ≤ b ∧ b ≤ n ∧ 3 ≤ b ∧ 1 ≤ b ∧ (0 : ℝ) < (b : ℝ) := by
  rw [isAdmissibleElemParams_def] at hadm
  rcases hadm with ⟨ha1, hab2, _, hbn⟩
  exact ⟨ha1, hab2, hbn, by omega, by omega, Nat.cast_pos.mpr (by omega)⟩

private lemma fareyFinset_rat_repr {Q : ℕ} {q : ℚ} (hq : q ∈ Rat.fareyFinset Q) :
    1 ≤ q.den ∧ (q.num.natAbs : ℚ) / (q.den : ℚ) = q ∧
      (q.num.natAbs : ℝ) / (q.den : ℝ) = (q : ℝ) ∧ q.num.natAbs ≤ q.den ∧
      Nat.Coprime q.num.natAbs q.den := by
  have hmem := Rat.mem_fareyFinset.mp hq
  have hs1 : 1 ≤ q.den := q.den_pos
  have hh_cast : (q.num.natAbs : ℤ) = q.num := Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hmem.1.1)
  have hq_eq : (q.num.natAbs : ℚ) / (q.den : ℚ) = q := by
    have hcast : (q.num.natAbs : ℚ) = (q.num : ℚ) := congrArg (Int.cast : ℤ → ℚ) hh_cast
    rw [hcast, Rat.num_div_den]
  have hq_eqR : (q.num.natAbs : ℝ) / (q.den : ℝ) = (q : ℝ) := by
    have hcast := congrArg (Rat.cast : ℚ → ℝ) hq_eq
    simpa [Rat.cast_div, Rat.cast_natCast] using hcast
  have hle : q.num.natAbs ≤ q.den := by
    have hle1 : (q.num.natAbs : ℚ) / (q.den : ℚ) ≤ 1 := hq_eq.symm ▸ hmem.1.2
    exact_mod_cast (div_le_one (by exact_mod_cast hs1 : (0 : ℚ) < (q.den : ℚ))).mp hle1
  exact ⟨hs1, hq_eq, hq_eqR, hle, q.reduced⟩

private lemma div_mul_sq_mul_div_four_ge {n b s w : ℕ} (hb : 1 ≤ b) (hs : 1 ≤ s)
    (hbn : b ≤ n) (hsw : s ≤ w) :
    (n : ℝ) / 4 ≤ (b : ℝ) / (s : ℝ) * (((n : ℝ) / (b : ℝ)) ^ 2 * (w : ℝ) / 4) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have hbnR : (b : ℝ) ≤ (n : ℝ) := by exact_mod_cast hbn
  have hswR : (s : ℝ) ≤ (w : ℝ) := by exact_mod_cast hsw
  have h1 : (1 : ℝ) ≤ (n : ℝ) / (b : ℝ) := (one_le_div hb_pos).mpr hbnR
  have h2 : (1 : ℝ) ≤ (w : ℝ) / (s : ℝ) := (one_le_div hs_pos).mpr hswR
  have hprod : (1 : ℝ) ≤ ((n : ℝ) / (b : ℝ)) * ((w : ℝ) / (s : ℝ)) :=
    one_le_mul_of_one_le_of_one_le h1 h2
  have hid : (b : ℝ) / (s : ℝ) * (((n : ℝ) / (b : ℝ)) ^ 2 * (w : ℝ) / 4) =
      ((n : ℝ) / 4) * (((n : ℝ) / (b : ℝ)) * ((w : ℝ) / (s : ℝ))) := by
    field_simp
  rw [hid]
  nlinarith [show (0 : ℝ) ≤ (n : ℝ) / 4 by positivity]

private lemma sum_card_primitiveProgFinset_ge_of_r_zero {hZ : ℤ} {s b n w : ℕ}
    (hs : 1 ≤ s) (hb : 1 ≤ b) (hbn : b ≤ n) (hw : 2 ≤ w) (hsw : s ≤ w)
    (hcop : Nat.Coprime hZ.natAbs s) :
    (n : ℝ) / 4 -
        ((n : ℝ) / (b : ℝ)) * (w : ℝ) * (Real.log (((n : ℝ) / (b : ℝ)) * (w : ℝ)) + 1) ≤
      ∑ e ∈ Finset.Ico 1 ⌈((n : ℝ) / (b : ℝ)) * (w : ℝ)⌉₊,
        ((primitiveProgFinset hZ s e ((b : ℝ) * (e : ℝ) / (w : ℝ)) (n : ℝ)).card : ℝ) := by
  set μ : ℝ := (n : ℝ) / (b : ℝ)
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (le_trans hb hbn)
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have hw_pos : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr (by omega)
  have hμ1 : 1 ≤ μ := (one_le_div hb_pos).mpr (by exact_mod_cast hbn)
  have hw2 : (2 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
  have hμw2 : 2 ≤ μ * (w : ℝ) := by nlinarith
  have hμw1 : 1 ≤ μ * (w : ℝ) := by linarith
  have hμw_pos : 0 < μ * (w : ℝ) := by linarith
  have hterm : ∀ e ∈ Finset.Ico 1 ⌈μ * (w : ℝ)⌉₊,
      ((b : ℝ) / (s : ℝ)) *
          (μ * ((1 - (e : ℝ) / (μ * (w : ℝ))) * ((e.totient : ℝ) / (e : ℝ)))) -
        (e.divisors.card : ℝ) ≤
      ((primitiveProgFinset hZ s e ((b : ℝ) * (e : ℝ) / (w : ℝ)) (n : ℝ)).card : ℝ) := by
    intro e he
    rw [Finset.mem_Ico] at he
    have he_pos : 0 < e := he.1
    have he_lt : (e : ℝ) < μ * (w : ℝ) := Nat.lt_ceil.mp he.2
    have hAB : (b : ℝ) * (e : ℝ) / (w : ℝ) < (n : ℝ) := by
      rw [div_lt_iff₀ hw_pos]
      have h1 : (b : ℝ) * (e : ℝ) < (b : ℝ) * (μ * (w : ℝ)) := mul_lt_mul_of_pos_left he_lt hb_pos
      have h2 : (b : ℝ) * (μ * (w : ℝ)) = (n : ℝ) * (w : ℝ) := by
        dsimp [μ]
        field_simp
      linarith
    have herr := abs_card_primitiveProgFinset_sub_le hs he_pos hcop hAB
    have hlow := (abs_le.mp herr).1
    have hid : ((e.totient : ℝ) / (e : ℝ)) * (((n : ℝ) - (b : ℝ) * (e : ℝ) / (w : ℝ)) / (s : ℝ)) =
        ((b : ℝ) / (s : ℝ)) *
          (μ * ((1 - (e : ℝ) / (μ * (w : ℝ))) * ((e.totient : ℝ) / (e : ℝ)))) := by
      dsimp [μ]
      field_simp
    linarith
  have hsum_le := Finset.sum_le_sum hterm
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_le
  have htot_eq :
      ∑ e ∈ Finset.Ico 1 ⌈μ * (w : ℝ)⌉₊,
          (1 - (e : ℝ) / (μ * (w : ℝ))) * ((e.totient : ℝ) / (e : ℝ)) =
        totientS (μ * (w : ℝ)) := by
    rw [totientS_def, ite_eq_left hμw_pos]
  rw [htot_eq] at hsum_le
  have htot_ge : μ * (w : ℝ) / 4 ≤ totientS (μ * (w : ℝ)) := totientS_ge_of_two_le hμw2
  have hmain_ge : (n : ℝ) / 4 ≤ ((b : ℝ) / (s : ℝ)) * (μ * totientS (μ * (w : ℝ))) := by
    have hcoeff : 0 ≤ (b : ℝ) / (s : ℝ) * μ := by positivity
    have hmul : ((b : ℝ) / (s : ℝ)) * (μ * (μ * (w : ℝ) / 4)) ≤
        ((b : ℝ) / (s : ℝ)) * (μ * totientS (μ * (w : ℝ))) := by nlinarith
    have hge : (n : ℝ) / 4 ≤ (b : ℝ) / (s : ℝ) * (μ ^ 2 * (w : ℝ) / 4) :=
      div_mul_sq_mul_div_four_ge hb hs hbn hsw
    have heq : (b : ℝ) / (s : ℝ) * (μ ^ 2 * (w : ℝ) / 4) =
        ((b : ℝ) / (s : ℝ)) * (μ * (μ * (w : ℝ) / 4)) := by ring
    linarith
  have hdiv_le : ∑ e ∈ Finset.Ico 1 ⌈μ * (w : ℝ)⌉₊, (e.divisors.card : ℝ) ≤
      (μ * (w : ℝ)) * (Real.log (μ * (w : ℝ)) + 1) := sum_card_divisors_Ico_le hμw1
  linarith

/-! ### Subsection 4.2.1: Small Endpoint on the Right -/

/-- Lower bound on `elemIntervalCount n a b` when the small-denominator endpoint $r_1$ of the
enclosing Farey gap lies on the right of $I_{a, b}$. -/
theorem elemIntervalCount_ge_of_no_small_rational_right {n a b Q s₀ : ℕ}
    (hadm : IsAdmissibleElemParams n a b) {r₁ : ℚ} (hr₁ : r₁ ∈ Rat.fareyFinset Q)
    (hright : ((a : ℚ) + 1) / ((b : ℚ) - 1) ≤ r₁)
    (hden : (r₁.den : ℝ) < 4 * (b : ℝ) ^ ((1 : ℝ) / 3))
    (hs₀ : (b : ℝ) ^ ((2 : ℝ) / 3) / 4 < (s₀ : ℝ))
    (hgap : (r₁ : ℝ) - ((a : ℝ) + 1) / ((b : ℝ) - 1) ≤ 1 / ((r₁.den : ℝ) * (s₀ : ℝ))) :
    (n : ℝ) / 4 - ((n : ℝ) / (b : ℝ)) ^ 2 * (12 * (b : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 -
        12 * ((n : ℝ) / (b : ℝ)) * (b : ℝ) ^ ((1 : ℝ) / 3) *
          (Real.log (12 * ((n : ℝ) / (b : ℝ)) * (b : ℝ) ^ ((1 : ℝ) / 3)) + 1) ≤
      (elemIntervalCount n a b : ℝ) := by
  rcases admissible_params_bounds hadm with ⟨ha1, hab2, hbn, hb3, hb1, hb_pos⟩
  have hb1_pos : (0 : ℝ) < (b : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb3
    linarith
  set h : ℕ := r₁.num.natAbs
  set s : ℕ := r₁.den
  have hs1 : 1 ≤ s := r₁.den_pos
  have hcop : Nat.Coprime h s := r₁.reduced
  rcases fareyFinset_rat_repr hr₁ with ⟨_, hr₁_eq, hr₁_eqR, h_le_s, _⟩
  change (h : ℚ) / (s : ℚ) = r₁ at hr₁_eq
  change (h : ℝ) / (s : ℝ) = (r₁ : ℝ) at hr₁_eqR
  change h ≤ s at h_le_s
  have hh1 : 1 ≤ h := by
    by_contra! hh0
    have h0 : h = 0 := by omega
    have hr0 : r₁ = 0 := by rw [← hr₁_eq, h0]; simp
    have hpos_right : (0 : ℚ) < ((a : ℚ) + 1) / ((b : ℚ) - 1) := by
      have hb1Q : (0 : ℚ) < (b : ℚ) - 1 := by
        have : (3 : ℚ) ≤ (b : ℚ) := by exact_mod_cast hb3
        linarith
      exact div_pos (by positivity) hb1Q
    linarith [hr0 ▸ hright]
  have has_le_bh : (a + 1) * s ≤ (b - 1) * h := by
    have hq := hright
    have hb1_posQ : (0 : ℚ) < (b : ℚ) - 1 := by
      have : (3 : ℚ) ≤ (b : ℚ) := by exact_mod_cast hb3
      linarith
    rw [← hr₁_eq, div_le_div_iff₀ hb1_posQ (by exact_mod_cast hs1)] at hq
    have hcast : ((b - 1 : ℕ) : ℚ) = (b : ℚ) - 1 := by exact_mod_cast Int.ofNat_sub hb1
    rw [← hcast] at hq
    exact_mod_cast (by linarith : ((a : ℚ) + 1) * (s : ℚ) ≤ ((b - 1 : ℕ) : ℚ) * (h : ℚ))
  set r : ℕ := (b - 1) * h - (a + 1) * s
  set w : ℕ := s + h
  have hw2 : 2 ≤ w := by omega
  have hsw : s ≤ w := by omega
  have hrw_pos : 1 ≤ r + w := by omega
  have hrw_eqZ : (r : ℤ) = ((b : ℤ) - 1) * (h : ℤ) - ((a : ℤ) + 1) * (s : ℤ) := by
    have hZ1 : (r : ℤ) = (((b - 1) * h : ℕ) : ℤ) - (((a + 1) * s : ℕ) : ℤ) :=
      Int.ofNat_sub has_le_bh
    have hZ2 : ((b - 1 : ℕ) : ℤ) = (b : ℤ) - 1 := Int.ofNat_sub hb1
    rw [hZ1, Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one, hZ2]
  have hbh_sub_as : a * s < b * h ∧ b * h - a * s = r + w := by
    have hidZ : (b : ℤ) * (h : ℤ) - (a : ℤ) * (s : ℤ) = (r : ℤ) + (w : ℤ) := by
      rw [hrw_eqZ]
      push_cast [w]
      ring
    have hlt : a * s < b * h := by omega
    have hsub : b * h - a * s = r + w := by omega
    exact ⟨hlt, hsub⟩
  have hs_lt : (s : ℝ) < 4 * (b : ℝ) ^ ((1 : ℝ) / 3) := hden
  have hw_le : (w : ℝ) ≤ 8 * (b : ℝ) ^ ((1 : ℝ) / 3) := by
    have hw_le_2s : (w : ℝ) ≤ 2 * (s : ℝ) := by exact_mod_cast (by omega : w ≤ 2 * s)
    linarith
  have hr_lt : (r : ℝ) < 4 * (b : ℝ) ^ ((1 : ℝ) / 3) := by
    have hs₀_pos : (0 : ℝ) < (s₀ : ℝ) := lt_trans (by positivity) hs₀
    have hr_diff : (r : ℝ) / (((b : ℝ) - 1) * (s : ℝ)) =
        (r₁ : ℝ) - ((a : ℝ) + 1) / ((b : ℝ) - 1) := by
      rw [← hr₁_eqR]
      have hr_cast : (r : ℝ) = ((b : ℝ) - 1) * (h : ℝ) - ((a : ℝ) + 1) * (s : ℝ) := by
        exact_mod_cast hrw_eqZ
      rw [hr_cast]
      field_simp
    have hdiv_le : (r : ℝ) / (((b : ℝ) - 1) * (s : ℝ)) ≤ 1 / ((s : ℝ) * (s₀ : ℝ)) := by
      rw [hr_diff]
      exact hgap
    have hr_le_b1 : (r : ℝ) ≤ ((b : ℝ) - 1) / (s₀ : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hdiv_le (by positivity : 0 ≤ ((b : ℝ) - 1) * (s : ℝ))
      have hL : (r : ℝ) / (((b : ℝ) - 1) * (s : ℝ)) * (((b : ℝ) - 1) * (s : ℝ)) = (r : ℝ) := by
        field_simp
      have hR : 1 / ((s : ℝ) * (s₀ : ℝ)) * (((b : ℝ) - 1) * (s : ℝ)) =
          ((b : ℝ) - 1) / (s₀ : ℝ) := by
        field_simp
      linarith
    have hb1_lt_b : ((b : ℝ) - 1) / (s₀ : ℝ) < (b : ℝ) / (s₀ : ℝ) :=
      div_lt_div_of_pos_right (by linarith) hs₀_pos
    have hb_div_lt : (b : ℝ) / (s₀ : ℝ) < (b : ℝ) / ((b : ℝ) ^ ((2 : ℝ) / 3) / 4) :=
      div_lt_div_of_pos_left hb_pos (by positivity) hs₀
    have hpow_eq : (b : ℝ) / ((b : ℝ) ^ ((2 : ℝ) / 3) / 4) = 4 * (b : ℝ) ^ ((1 : ℝ) / 3) := by
      have hmul := rpow_one_third_mul_two_thirds hb_pos
      have hpow_pos : 0 < (b : ℝ) ^ ((2 : ℝ) / 3) := by positivity
      field_simp
      linarith
    linarith
  have hrw_le : (r : ℝ) + (w : ℝ) ≤ 12 * (b : ℝ) ^ ((1 : ℝ) / 3) := by linarith
  set μ : ℝ := (n : ℝ) / (b : ℝ)
  have hμ1 : 1 ≤ μ := (one_le_div hb_pos).mpr (by exact_mod_cast hbn)
  have hfilter_sub :
      ((Rat.fareyFinset n).filter fun q : ℚ ↦
          (a : ℚ) / (b : ℚ) < q ∧ q < (h : ℚ) / (s : ℚ) ∧
            q < ((a : ℚ) + 1) / ((b : ℚ) - 1)).card ≤
        elemIntervalCount n a b := by
    rw [elemIntervalCount_def]
    refine Finset.card_le_card fun q hq ↦ ?_
    simp only [Finset.mem_filter] at hq ⊢
    exact ⟨hq.1, hq.2.1, hq.2.2.2⟩
  by_cases hr0 : r = 0
  · have hw_bh : b * h - a * s = w := by rw [hbh_sub_as.2, hr0, zero_add]
    have hreq : (h : ℚ) / (s : ℚ) = ((a : ℚ) + 1) / ((b : ℚ) - 1) := by
      have hrZ0 : ((b : ℤ) - 1) * (h : ℤ) - ((a : ℤ) + 1) * (s : ℤ) = 0 := by
        rw [← hrw_eqZ, hr0, Nat.cast_zero]
      have hb1_posQ : (0 : ℚ) < (b : ℚ) - 1 := by
        have : (3 : ℚ) ≤ (b : ℚ) := by exact_mod_cast hb3
        linarith
      rw [div_eq_div_iff (Nat.cast_pos.mpr hs1).ne' hb1_posQ.ne']
      exact_mod_cast (by linarith : (h : ℤ) * ((b : ℤ) - 1) = ((a : ℤ) + 1) * (s : ℤ))
    have hinj :
        ∑ e ∈ Finset.Ico 1 ⌈μ * (w : ℝ)⌉₊,
            (primitiveProgFinset (h : ℤ) s e ((b : ℝ) * (e : ℝ) / (w : ℝ)) (n : ℝ)).card ≤
          ((Rat.fareyFinset n).filter fun q : ℚ ↦
            (a : ℚ) / (b : ℚ) < q ∧ q < (h : ℚ) / (s : ℚ) ∧
              q < ((a : ℚ) + 1) / ((b : ℚ) - 1)).card := by
      refine sum_card_primitiveProgFinset_le_filter_left hadm hs1 hbh_sub_as.1
        (fun e he ↦ (Finset.mem_Ico.mp he).1)
        (fun e _ ↦ by rw [hw_bh]) (fun _ _ ↦ le_rfl)
        (fun e he p q hAq _ hpq ↦ ?_)
      have he1 : 1 ≤ e := (Finset.mem_Ico.mp he).1
      have hw_posR : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr (by omega)
      have hA_pos : 0 < (b : ℝ) * (e : ℝ) / (w : ℝ) := by positivity
      have hq_posZ : 0 < q := by exact_mod_cast hA_pos.trans hAq
      have hsp_lt : (s : ℤ) * p < (h : ℤ) * q := by omega
      have hlt_hs : (p : ℚ) / (q : ℚ) < (h : ℚ) / (s : ℚ) := by
        rw [div_lt_div_iff₀ (Int.cast_pos.mpr hq_posZ) (Nat.cast_pos.mpr hs1)]
        exact_mod_cast (by linarith : p * (s : ℤ) < (h : ℤ) * q)
      rwa [hreq] at hlt_hs
    have hsum_ge := sum_card_primitiveProgFinset_ge_of_r_zero (hZ := (h : ℤ))
      hs1 hb1 hbn hw2 hsw (by simpa using hcop)
    have hdiv_le := mul_w_log_le_twelve (b := b) hμ1 (by omega : 1 ≤ w)
      (by have hnn : (0 : ℝ) ≤ (b : ℝ) ^ ((1 : ℝ) / 3) := by positivity
          linarith)
    have hinjR :
        ∑ e ∈ Finset.Ico 1 ⌈μ * (w : ℝ)⌉₊,
            ((primitiveProgFinset (h : ℤ) s e ((b : ℝ) * (e : ℝ) / (w : ℝ))
              (n : ℝ)).card : ℝ) ≤
          (elemIntervalCount n a b : ℝ) := by
      have hnat := hinj.trans hfilter_sub
      simpa only [Nat.cast_sum] using (Nat.cast_le (α := ℝ)).mpr hnat
    have hsq_nn : 0 ≤ μ ^ 2 * (12 * (b : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 := by positivity
    dsimp [μ] at hsum_ge hdiv_le hsq_nn ⊢
    linarith
  · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
    have hw1 : 1 ≤ w := by omega
    let A : ℕ → ℝ := fun e ↦ (b : ℝ) * (e : ℝ) / ((r : ℝ) + (w : ℝ))
    let B : ℕ → ℝ := fun e ↦ min (n : ℝ) (((b : ℝ) - 1) * (e : ℝ) / (r : ℝ))
    let E : Finset ℕ := (Finset.Ico 1 ⌈μ * ((r : ℝ) + (w : ℝ))⌉₊).filter fun e ↦ A e < B e
    have hBA_eq : ∀ e : ℕ,
        B e - A e =
          (b : ℝ) *
            (min μ ((1 - 1 / (b : ℝ)) * ((e : ℝ) / (r : ℝ))) - (e : ℝ) / ((r : ℝ) + (w : ℝ))) := by
      intro e
      dsimp [A, B]
      rw [mul_sub, mul_min_of_nonneg _ _ hb_pos.le]
      have hn_eq : (b : ℝ) * μ = (n : ℝ) := by
        dsimp [μ]
        field_simp
      have hbr_eq : (b : ℝ) * ((1 - 1 / (b : ℝ)) * ((e : ℝ) / (r : ℝ))) =
          ((b : ℝ) - 1) * (e : ℝ) / (r : ℝ) := by
        field_simp
      have hbw_eq : (b : ℝ) * ((e : ℝ) / ((r : ℝ) + (w : ℝ))) =
          (b : ℝ) * (e : ℝ) / ((r : ℝ) + (w : ℝ)) := by
        ring
      rw [hn_eq, hbr_eq, hbw_eq]
    have hinj :
        ∑ e ∈ E, (primitiveProgFinset (h : ℤ) s e (A e) (B e)).card ≤
          ((Rat.fareyFinset n).filter fun q : ℚ ↦
            (a : ℚ) / (b : ℚ) < q ∧ q < (h : ℚ) / (s : ℚ) ∧
              q < ((a : ℚ) + 1) / ((b : ℚ) - 1)).card := by
      refine sum_card_primitiveProgFinset_le_filter_left hadm hs1 hbh_sub_as.1
        (fun e he ↦ (Finset.mem_Ico.mp (Finset.mem_filter.mp he).1).1)
        (fun e _ ↦ by
          dsimp [A]
          rw [hbh_sub_as.2]
          push_cast
          exact le_rfl)
        (fun e _ ↦ min_le_left _ _)
        (fun e he p q hAq hqB hpq ↦ ?_)
      have he1 : 1 ≤ e := (Finset.mem_Ico.mp (Finset.mem_filter.mp he).1).1
      have hA_pos : 0 < A e := by dsimp [A]; positivity
      have hq_posZ : 0 < q := by exact_mod_cast hA_pos.trans hAq
      have hq_lt_R : (q : ℝ) < ((b : ℝ) - 1) * (e : ℝ) / (r : ℝ) :=
        hqB.trans_le (min_le_right _ _)
      have hr_posR : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
      have hmulR : (r : ℝ) * (q : ℝ) < ((b : ℝ) - 1) * (e : ℝ) := by
        linarith [(lt_div_iff₀ hr_posR).mp hq_lt_R]
      have hmulZ : (r : ℤ) * q < ((b : ℤ) - 1) * (e : ℤ) := by exact_mod_cast hmulR
      rw [hrw_eqZ, ← hpq] at hmulZ
      have hs_mul : (s : ℤ) * (((b : ℤ) - 1) * p) < (s : ℤ) * (((a : ℤ) + 1) * q) := by
        linarith
      have hs_posZ : (0 : ℤ) < (s : ℤ) := Int.natCast_pos.mpr hs1
      have hcrossZ : ((b : ℤ) - 1) * p < ((a : ℤ) + 1) * q :=
        lt_of_mul_lt_mul_left hs_mul hs_posZ.le
      have hq_posQ : (0 : ℚ) < (q : ℚ) := Int.cast_pos.mpr hq_posZ
      have hb1_posQ : (0 : ℚ) < (b : ℚ) - 1 := by
        have : (3 : ℚ) ≤ (b : ℚ) := by exact_mod_cast hb3
        linarith
      rw [div_lt_div_iff₀ hq_posQ hb1_posQ]
      exact_mod_cast (by linarith : p * ((b : ℤ) - 1) < ((a : ℤ) + 1) * q)
    have hshift_eq :
        ((b : ℝ) / (s : ℝ)) * weightedShiftedTruncatedSum μ b r w =
          ∑ e ∈ E, ((e.totient : ℝ) / (e : ℝ)) * ((B e - A e) / (s : ℝ)) := by
      rw [weightedShiftedTruncatedSum_def, Finset.mul_sum]
      have hsplit : Finset.Ico 1 ⌈μ * ((r : ℝ) + (w : ℝ))⌉₊ =
          E ∪ (Finset.Ico 1 ⌈μ * ((r : ℝ) + (w : ℝ))⌉₊).filter fun e ↦ ¬ A e < B e := by
        ext e
        simp only [E, Finset.mem_union, Finset.mem_filter]
        tauto
      have hdisj : Disjoint E
          ((Finset.Ico 1 ⌈μ * ((r : ℝ) + (w : ℝ))⌉₊).filter fun e ↦ ¬ A e < B e) := by
        rw [Finset.disjoint_left]
        intro e he1 he2
        simp only [E, Finset.mem_filter] at he1 he2
        exact he2.2 he1.2
      rw [hsplit, Finset.sum_union hdisj]
      have hzero :
          ∑ e ∈ (Finset.Ico 1 ⌈μ * ((r : ℝ) + (w : ℝ))⌉₊).filter fun e ↦ ¬ A e < B e,
              ((b : ℝ) / (s : ℝ)) *
                (max (min μ ((1 - 1 / (b : ℝ)) * ((e : ℝ) / (r : ℝ))) -
                    (e : ℝ) / ((r : ℝ) + (w : ℝ))) 0 *
                  ((e.totient : ℝ) / (e : ℝ))) = 0 := by
        refine Finset.sum_eq_zero fun e he ↦ ?_
        have hnot : B e ≤ A e := le_of_not_gt (Finset.mem_filter.mp he).2
        have hdiff_le0 :
            min μ ((1 - 1 / (b : ℝ)) * ((e : ℝ) / (r : ℝ))) -
              (e : ℝ) / ((r : ℝ) + (w : ℝ)) ≤ 0 := by
          have hbe : B e - A e ≤ 0 := sub_nonpos.mpr hnot
          rw [hBA_eq e] at hbe
          exact nonpos_of_mul_nonpos_right hbe hb_pos
        rw [max_eq_right hdiff_le0]
        ring
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      have hAB : A e < B e := (Finset.mem_filter.mp he).2
      have hdiff_pos : 0 < min μ ((1 - 1 / (b : ℝ)) * ((e : ℝ) / (r : ℝ))) -
          (e : ℝ) / ((r : ℝ) + (w : ℝ)) := by
        have hbe : 0 < B e - A e := sub_pos.mpr hAB
        rw [hBA_eq e] at hbe
        exact pos_of_mul_pos_right hbe hb_pos.le
      rw [max_eq_left hdiff_pos.le]
      have hid : ((b : ℝ) / (s : ℝ)) *
            ((min μ ((1 - 1 / (b : ℝ)) * ((e : ℝ) / (r : ℝ))) -
                (e : ℝ) / ((r : ℝ) + (w : ℝ))) *
              ((e.totient : ℝ) / (e : ℝ))) =
          ((e.totient : ℝ) / (e : ℝ)) *
            (((b : ℝ) *
              (min μ ((1 - 1 / (b : ℝ)) * ((e : ℝ) / (r : ℝ))) -
                (e : ℝ) / ((r : ℝ) + (w : ℝ)))) / (s : ℝ)) := by
        ring
      rw [hid, ← hBA_eq e]
    have hprog_ge :
        ((b : ℝ) / (s : ℝ)) * weightedShiftedTruncatedSum μ b r w -
            ∑ e ∈ E, (e.divisors.card : ℝ) ≤
          ∑ e ∈ E, ((primitiveProgFinset (h : ℤ) s e (A e) (B e)).card : ℝ) := by
      rw [hshift_eq, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun e he ↦ ?_
      have he1 : 0 < e := (Finset.mem_Ico.mp (Finset.mem_filter.mp he).1).1
      have hAB : A e < B e := (Finset.mem_filter.mp he).2
      have herr := abs_card_primitiveProgFinset_sub_le (h := (h : ℤ)) hs1 he1
        (by simpa using hcop) hAB
      linarith [(abs_le.mp herr).1]
    have hE_sub : E ⊆ Finset.Ico 1 ⌈μ * ((r : ℝ) + (w : ℝ))⌉₊ := Finset.filter_subset _ _
    have hdiv_sum :
        ∑ e ∈ E, (e.divisors.card : ℝ) ≤
          12 * μ * (b : ℝ) ^ ((1 : ℝ) / 3) *
            (Real.log (12 * μ * (b : ℝ) ^ ((1 : ℝ) / 3)) + 1) := by
      have hsub : ∑ e ∈ E, (e.divisors.card : ℝ) ≤
          ∑ e ∈ Finset.Ico 1 ⌈μ * ((r : ℝ) + (w : ℝ))⌉₊, (e.divisors.card : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hE_sub fun _ _ _ ↦ by positivity
      have hrw_cast : ((r : ℝ) + (w : ℝ)) = ((r + w : ℕ) : ℝ) := by push_cast; ring
      have hmul := sum_card_divisors_Ico_mul_le (m := r + w) (b := b) hμ1 hrw_pos
        (hrw_cast ▸ hrw_le)
      rw [← hrw_cast] at hmul
      exact hsub.trans hmul
    have hW_ge : μ ^ 2 * (w : ℝ) / 4 ≤ weightedTruncatedSum μ r w :=
      weightedTruncatedSum_ge hμ1 hr1 hw1
    have hW_diff : weightedTruncatedSum μ r w - weightedShiftedTruncatedSum μ b r w ≤
        μ ^ 2 * ((r : ℝ) + (w : ℝ)) ^ 2 / ((b : ℝ) * (r : ℝ)) :=
      weightedTruncatedSum_sub_shifted_le hμ1 hb1 hr1 hw1
    have hS_ge :
        ((b : ℝ) / (s : ℝ)) * (μ ^ 2 * (w : ℝ) / 4) -
            μ ^ 2 * ((r : ℝ) + (w : ℝ)) ^ 2 / ((s : ℝ) * (r : ℝ)) ≤
          ((b : ℝ) / (s : ℝ)) * weightedShiftedTruncatedSum μ b r w := by
      have h1 : μ ^ 2 * (w : ℝ) / 4 - μ ^ 2 * ((r : ℝ) + (w : ℝ)) ^ 2 / ((b : ℝ) * (r : ℝ)) ≤
          weightedShiftedTruncatedSum μ b r w := by linarith
      have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (b : ℝ) / (s : ℝ))
      have hid : (b : ℝ) / (s : ℝ) *
            (μ ^ 2 * (w : ℝ) / 4 - μ ^ 2 * ((r : ℝ) + (w : ℝ)) ^ 2 / ((b : ℝ) * (r : ℝ))) =
          (b : ℝ) / (s : ℝ) * (μ ^ 2 * (w : ℝ) / 4) -
            μ ^ 2 * ((r : ℝ) + (w : ℝ)) ^ 2 / ((s : ℝ) * (r : ℝ)) := by
        field_simp
      linarith
    have hmain_ge : (n : ℝ) / 4 ≤ (b : ℝ) / (s : ℝ) * (μ ^ 2 * (w : ℝ) / 4) :=
      div_mul_sq_mul_div_four_ge hb1 hs1 hbn hsw
    have herr1_le : μ ^ 2 * ((r : ℝ) + (w : ℝ)) ^ 2 / ((s : ℝ) * (r : ℝ)) ≤
        μ ^ 2 * (12 * (b : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 := by
      have hsr1 : (1 : ℝ) ≤ (s : ℝ) * (r : ℝ) := by exact_mod_cast (Nat.mul_pos hs1 hr1)
      have hnum : μ ^ 2 * ((r : ℝ) + (w : ℝ)) ^ 2 ≤ μ ^ 2 * (12 * (b : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 := by
        have hrw_nn : 0 ≤ (r : ℝ) + (w : ℝ) := by positivity
        gcongr
      exact (div_le_self (by positivity) hsr1).trans hnum
    have hinjR :
        ∑ e ∈ E, ((primitiveProgFinset (h : ℤ) s e (A e) (B e)).card : ℝ) ≤
          (elemIntervalCount n a b : ℝ) := by
      have hnat := hinj.trans hfilter_sub
      simpa only [Nat.cast_sum] using (Nat.cast_le (α := ℝ)).mpr hnat
    dsimp [μ] at hS_ge hdiv_sum hmain_ge herr1_le ⊢
    linarith

/-! ### Subsection 4.2.2: Small Endpoint on the Left -/

/-- Lower bound on `elemIntervalCount n a b` when the small-denominator endpoint $r_0$ of the
enclosing Farey gap lies on the left of $I_{a, b}$. -/
theorem elemIntervalCount_ge_of_no_small_rational_left {n a b Q s₁ : ℕ}
    (hadm : IsAdmissibleElemParams n a b) {r₀ : ℚ} (hr₀ : r₀ ∈ Rat.fareyFinset Q)
    (hleft : r₀ ≤ (a : ℚ) / (b : ℚ))
    (hden : (r₀.den : ℝ) < 4 * (b : ℝ) ^ ((1 : ℝ) / 3))
    (hs₁ : (b : ℝ) ^ ((2 : ℝ) / 3) / 4 < (s₁ : ℝ))
    (hgap : (a : ℝ) / (b : ℝ) - (r₀ : ℝ) ≤ 1 / ((r₀.den : ℝ) * (s₁ : ℝ))) :
    (n : ℝ) / 4 - ((n : ℝ) / (b : ℝ)) ^ 2 * (12 * (b : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 -
        12 * ((n : ℝ) / (b : ℝ)) * (b : ℝ) ^ ((1 : ℝ) / 3) *
          (Real.log (12 * ((n : ℝ) / (b : ℝ)) * (b : ℝ) ^ ((1 : ℝ) / 3)) + 1) ≤
      (elemIntervalCount n a b : ℝ) := by
  rcases admissible_params_bounds hadm with ⟨ha1, hab2, hbn, hb3, hb1, hb_pos⟩
  set h : ℕ := r₀.num.natAbs
  set s : ℕ := r₀.den
  have hs1 : 1 ≤ s := r₀.den_pos
  have hcop : Nat.Coprime h s := r₀.reduced
  rcases fareyFinset_rat_repr hr₀ with ⟨_, hr₀_eq, hr₀_eqR, h_le_s, _⟩
  change (h : ℚ) / (s : ℚ) = r₀ at hr₀_eq
  change (h : ℝ) / (s : ℝ) = (r₀ : ℝ) at hr₀_eqR
  change h ≤ s at h_le_s
  have hbh_le_as : b * h ≤ a * s := by
    have hq := hleft
    rw [← hr₀_eq, div_le_div_iff₀ (by exact_mod_cast hs1) (by exact_mod_cast hb1)] at hq
    exact_mod_cast (by linarith : (b : ℚ) * (h : ℚ) ≤ (a : ℚ) * (s : ℚ))
  set r : ℕ := a * s - b * h
  set w : ℕ := s + h
  have hw1 : 1 ≤ w := by omega
  have hsw : s ≤ w := by omega
  have hrw_pos : 1 ≤ r + w := by omega
  have hr_eqZ : (r : ℤ) = (a : ℤ) * (s : ℤ) - (b : ℤ) * (h : ℤ) := Int.ofNat_sub hbh_le_as
  have hlt_R : h * (b - 1) < (a + 1) * s ∧ (a + 1) * s - (b - 1) * h = r + w := by
    have hidZ : ((a : ℤ) + 1) * (s : ℤ) - ((b : ℤ) - 1) * (h : ℤ) = (r : ℤ) + (w : ℤ) := by
      rw [hr_eqZ]
      push_cast [w]
      ring
    have hZ_b1 : ((b - 1 : ℕ) : ℤ) = (b : ℤ) - 1 := Int.ofNat_sub hb1
    have hltZ : (h : ℤ) * ((b - 1 : ℕ) : ℤ) < ((a + 1 : ℕ) : ℤ) * (s : ℤ) := by
      rw [hZ_b1]
      push_cast
      linarith
    have hlt : h * (b - 1) < (a + 1) * s := by exact_mod_cast hltZ
    have hle : (b - 1) * h ≤ (a + 1) * s := by rw [mul_comm]; exact hlt.le
    have hsubZ : (((a + 1) * s - (b - 1) * h : ℕ) : ℤ) =
        ((a : ℤ) + 1) * (s : ℤ) - ((b : ℤ) - 1) * (h : ℤ) := by
      rw [Int.ofNat_sub hle, Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one, hZ_b1]
    have hsub : (a + 1) * s - (b - 1) * h = r + w := by
      exact_mod_cast (by linarith : (((a + 1) * s - (b - 1) * h : ℕ) : ℤ) = (r : ℤ) + (w : ℤ))
    exact ⟨hlt, hsub⟩
  have hs_lt : (s : ℝ) < 4 * (b : ℝ) ^ ((1 : ℝ) / 3) := hden
  have hw_le : (w : ℝ) ≤ 8 * (b : ℝ) ^ ((1 : ℝ) / 3) := by
    have hw_le_2s : (w : ℝ) ≤ 2 * (s : ℝ) := by exact_mod_cast (by omega : w ≤ 2 * s)
    linarith
  have hr_lt : (r : ℝ) < 4 * (b : ℝ) ^ ((1 : ℝ) / 3) := by
    have hs₁_pos : (0 : ℝ) < (s₁ : ℝ) := lt_trans (by positivity) hs₁
    have hr_diff : (r : ℝ) / ((b : ℝ) * (s : ℝ)) = (a : ℝ) / (b : ℝ) - (r₀ : ℝ) := by
      rw [← hr₀_eqR]
      have hr_cast : (r : ℝ) = (a : ℝ) * (s : ℝ) - (b : ℝ) * (h : ℝ) := by exact_mod_cast hr_eqZ
      rw [hr_cast]
      field_simp
    have hdiv_le : (r : ℝ) / ((b : ℝ) * (s : ℝ)) ≤ 1 / ((s : ℝ) * (s₁ : ℝ)) := by
      rw [hr_diff]
      exact hgap
    have hr_le_b : (r : ℝ) ≤ (b : ℝ) / (s₁ : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hdiv_le (by positivity : 0 ≤ (b : ℝ) * (s : ℝ))
      have hL : (r : ℝ) / ((b : ℝ) * (s : ℝ)) * ((b : ℝ) * (s : ℝ)) = (r : ℝ) := by field_simp
      have hR : 1 / ((s : ℝ) * (s₁ : ℝ)) * ((b : ℝ) * (s : ℝ)) = (b : ℝ) / (s₁ : ℝ) := by field_simp
      linarith
    have hb_div_lt : (b : ℝ) / (s₁ : ℝ) < (b : ℝ) / ((b : ℝ) ^ ((2 : ℝ) / 3) / 4) :=
      div_lt_div_of_pos_left hb_pos (by positivity) hs₁
    have hpow_eq : (b : ℝ) / ((b : ℝ) ^ ((2 : ℝ) / 3) / 4) = 4 * (b : ℝ) ^ ((1 : ℝ) / 3) := by
      have hmul := rpow_one_third_mul_two_thirds hb_pos
      have hpow_pos : 0 < (b : ℝ) ^ ((2 : ℝ) / 3) := by positivity
      field_simp
      linarith
    linarith
  have hrw_le : (r : ℝ) + (w : ℝ) ≤ 12 * (b : ℝ) ^ ((1 : ℝ) / 3) := by linarith
  set μ : ℝ := (n : ℝ) / (b : ℝ)
  have hμ1 : 1 ≤ μ := (one_le_div hb_pos).mpr (by exact_mod_cast hbn)
  have hfilter_sub :
      ((Rat.fareyFinset n).filter fun q : ℚ ↦
          (a : ℚ) / (b : ℚ) < q ∧ (h : ℚ) / (s : ℚ) < q ∧
            q < ((a : ℚ) + 1) / ((b : ℚ) - 1)).card ≤
        elemIntervalCount n a b := by
    rw [elemIntervalCount_def]
    refine Finset.card_le_card fun q hq ↦ ?_
    simp only [Finset.mem_filter] at hq ⊢
    exact ⟨hq.1, hq.2.1, hq.2.2.2⟩
  by_cases hr0 : r = 0
  · have has_eq_bh : a * s = b * h := by
      have : (r : ℤ) = 0 := by rw [hr0]; simp
      omega
    have hh1 : 1 ≤ h := by
      have hpos : 1 ≤ a * s := Nat.mul_pos ha1 hs1
      rw [has_eq_bh] at hpos
      exact Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hpos
    have hw2 : 2 ≤ w := by omega
    have hw_sub : (a + 1) * s - (b - 1) * h = w := by rw [hlt_R.2, hr0, zero_add]
    have hreq : (a : ℚ) / (b : ℚ) = (h : ℚ) / (s : ℚ) := by
      rw [div_eq_div_iff (Nat.cast_pos.mpr hb1).ne' (Nat.cast_pos.mpr hs1).ne']
      have hq : (a : ℚ) * (s : ℚ) = (b : ℚ) * (h : ℚ) := by exact_mod_cast has_eq_bh
      linarith
    have hinj :
        ∑ e ∈ Finset.Ico 1 ⌈μ * (w : ℝ)⌉₊,
            (primitiveProgFinset (-(h : ℤ)) s e ((b : ℝ) * (e : ℝ) / (w : ℝ)) (n : ℝ)).card ≤
          ((Rat.fareyFinset n).filter fun q : ℚ ↦
            (a : ℚ) / (b : ℚ) < q ∧ (h : ℚ) / (s : ℚ) < q ∧
              q < ((a : ℚ) + 1) / ((b : ℚ) - 1)).card := by
      refine sum_card_primitiveProgFinset_neg_le_filter_right hadm hs1 hlt_R.1
        (fun e he ↦ (Finset.mem_Ico.mp he).1)
        (fun e _ ↦ by rw [hw_sub]) (fun _ _ ↦ le_rfl)
        (fun e he p q hAq _ hpq ↦ ?_)
      have he1 : 1 ≤ e := (Finset.mem_Ico.mp he).1
      have hw_posR : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr (by omega)
      have hA_pos : 0 < (b : ℝ) * (e : ℝ) / (w : ℝ) := by positivity
      have hq_posZ : 0 < q := by exact_mod_cast hA_pos.trans hAq
      have hhq_lt : (h : ℤ) * q < (s : ℤ) * p := by omega
      have hlt_hs : (h : ℚ) / (s : ℚ) < (p : ℚ) / (q : ℚ) := by
        rw [div_lt_div_iff₀ (Nat.cast_pos.mpr hs1) (Int.cast_pos.mpr hq_posZ)]
        exact_mod_cast (by linarith : (h : ℤ) * q < p * (s : ℤ))
      rwa [← hreq] at hlt_hs
    have hsum_ge := sum_card_primitiveProgFinset_ge_of_r_zero (hZ := -(h : ℤ))
      hs1 hb1 hbn hw2 hsw (by simpa [Int.natAbs_neg] using hcop)
    have hdiv_le := mul_w_log_le_twelve (b := b) hμ1 hw1
      (by have hnn : (0 : ℝ) ≤ (b : ℝ) ^ ((1 : ℝ) / 3) := by positivity
          linarith)
    have hinjR :
        ∑ e ∈ Finset.Ico 1 ⌈μ * (w : ℝ)⌉₊,
            ((primitiveProgFinset (-(h : ℤ)) s e ((b : ℝ) * (e : ℝ) / (w : ℝ))
              (n : ℝ)).card : ℝ) ≤
          (elemIntervalCount n a b : ℝ) := by
      have hnat := hinj.trans hfilter_sub
      simpa only [Nat.cast_sum] using (Nat.cast_le (α := ℝ)).mpr hnat
    have hsq_nn : 0 ≤ μ ^ 2 * (12 * (b : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 := by positivity
    dsimp [μ] at hsum_ge hdiv_le hsq_nn ⊢
    linarith
  · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
    let A : ℕ → ℝ := fun e ↦ (b : ℝ) * (e : ℝ) / ((r : ℝ) + (w : ℝ))
    let B : ℕ → ℝ := fun e ↦ min (n : ℝ) ((b : ℝ) * (e : ℝ) / (r : ℝ))
    let E : Finset ℕ := (Finset.Ico 1 ⌈μ * ((r : ℝ) + (w : ℝ))⌉₊).filter fun e ↦ A e < B e
    have hBA_eq : ∀ e : ℕ,
        B e - A e =
          (b : ℝ) * (min μ ((e : ℝ) / (r : ℝ)) - (e : ℝ) / ((r : ℝ) + (w : ℝ))) := by
      intro e
      dsimp [A, B]
      rw [mul_sub, mul_min_of_nonneg _ _ hb_pos.le]
      have hn_eq : (b : ℝ) * μ = (n : ℝ) := by
        dsimp [μ]
        field_simp
      have hbr_eq : (b : ℝ) * ((e : ℝ) / (r : ℝ)) = (b : ℝ) * (e : ℝ) / (r : ℝ) := by ring
      have hbw_eq : (b : ℝ) * ((e : ℝ) / ((r : ℝ) + (w : ℝ))) =
          (b : ℝ) * (e : ℝ) / ((r : ℝ) + (w : ℝ)) := by
        ring
      rw [hn_eq, hbr_eq, hbw_eq]
    have hinj :
        ∑ e ∈ E, (primitiveProgFinset (-(h : ℤ)) s e (A e) (B e)).card ≤
          ((Rat.fareyFinset n).filter fun q : ℚ ↦
            (a : ℚ) / (b : ℚ) < q ∧ (h : ℚ) / (s : ℚ) < q ∧
              q < ((a : ℚ) + 1) / ((b : ℚ) - 1)).card := by
      refine sum_card_primitiveProgFinset_neg_le_filter_right hadm hs1 hlt_R.1
        (fun e he ↦ (Finset.mem_Ico.mp (Finset.mem_filter.mp he).1).1)
        (fun e _ ↦ by
          dsimp [A]
          rw [hlt_R.2]
          push_cast
          exact le_rfl)
        (fun e _ ↦ min_le_left _ _)
        (fun e he p q hAq hqB hpq ↦ ?_)
      have he1 : 1 ≤ e := (Finset.mem_Ico.mp (Finset.mem_filter.mp he).1).1
      have hA_pos : 0 < A e := by dsimp [A]; positivity
      have hq_posZ : 0 < q := by exact_mod_cast hA_pos.trans hAq
      have hq_lt_R : (q : ℝ) < (b : ℝ) * (e : ℝ) / (r : ℝ) := hqB.trans_le (min_le_right _ _)
      have hr_posR : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
      have hmulR : (r : ℝ) * (q : ℝ) < (b : ℝ) * (e : ℝ) := by
        linarith [(lt_div_iff₀ hr_posR).mp hq_lt_R]
      have hmulZ : (r : ℤ) * q < (b : ℤ) * (e : ℤ) := by exact_mod_cast hmulR
      rw [hr_eqZ, ← hpq] at hmulZ
      have hs_mul : (s : ℤ) * ((a : ℤ) * q) < (s : ℤ) * ((b : ℤ) * p) := by linarith
      have hs_posZ : (0 : ℤ) < (s : ℤ) := Int.natCast_pos.mpr hs1
      have hcrossZ : (a : ℤ) * q < (b : ℤ) * p := lt_of_mul_lt_mul_left hs_mul hs_posZ.le
      have hb_posQ : (0 : ℚ) < (b : ℚ) := by exact_mod_cast hb1
      have hq_posQ : (0 : ℚ) < (q : ℚ) := Int.cast_pos.mpr hq_posZ
      rw [div_lt_div_iff₀ hb_posQ hq_posQ]
      exact_mod_cast (by linarith : (a : ℤ) * q < p * (b : ℤ))
    have htrunc_eq :
        ((b : ℝ) / (s : ℝ)) * weightedTruncatedSum μ r w =
          ∑ e ∈ E, ((e.totient : ℝ) / (e : ℝ)) * ((B e - A e) / (s : ℝ)) := by
      rw [weightedTruncatedSum_def, Finset.mul_sum]
      have hsplit : Finset.Ico 1 ⌈μ * ((r : ℝ) + (w : ℝ))⌉₊ =
          E ∪ (Finset.Ico 1 ⌈μ * ((r : ℝ) + (w : ℝ))⌉₊).filter fun e ↦ ¬ A e < B e := by
        ext e
        simp only [E, Finset.mem_union, Finset.mem_filter]
        tauto
      have hdisj : Disjoint E
          ((Finset.Ico 1 ⌈μ * ((r : ℝ) + (w : ℝ))⌉₊).filter fun e ↦ ¬ A e < B e) := by
        rw [Finset.disjoint_left]
        intro e he1 he2
        simp only [E, Finset.mem_filter] at he1 he2
        exact he2.2 he1.2
      rw [hsplit, Finset.sum_union hdisj]
      have hzero :
          ∑ e ∈ (Finset.Ico 1 ⌈μ * ((r : ℝ) + (w : ℝ))⌉₊).filter fun e ↦ ¬ A e < B e,
              ((b : ℝ) / (s : ℝ)) *
                (max (min μ ((e : ℝ) / (r : ℝ)) - (e : ℝ) / ((r : ℝ) + (w : ℝ))) 0 *
                  ((e.totient : ℝ) / (e : ℝ))) = 0 := by
        refine Finset.sum_eq_zero fun e he ↦ ?_
        have hnot : B e ≤ A e := le_of_not_gt (Finset.mem_filter.mp he).2
        have hdiff_le0 : min μ ((e : ℝ) / (r : ℝ)) - (e : ℝ) / ((r : ℝ) + (w : ℝ)) ≤ 0 := by
          have hbe : B e - A e ≤ 0 := sub_nonpos.mpr hnot
          rw [hBA_eq e] at hbe
          exact nonpos_of_mul_nonpos_right hbe hb_pos
        rw [max_eq_right hdiff_le0]
        ring
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      have hAB : A e < B e := (Finset.mem_filter.mp he).2
      have hdiff_pos : 0 < min μ ((e : ℝ) / (r : ℝ)) - (e : ℝ) / ((r : ℝ) + (w : ℝ)) := by
        have hbe : 0 < B e - A e := sub_pos.mpr hAB
        rw [hBA_eq e] at hbe
        exact pos_of_mul_pos_right hbe hb_pos.le
      rw [max_eq_left hdiff_pos.le]
      have hid : ((b : ℝ) / (s : ℝ)) *
            ((min μ ((e : ℝ) / (r : ℝ)) - (e : ℝ) / ((r : ℝ) + (w : ℝ))) *
              ((e.totient : ℝ) / (e : ℝ))) =
          ((e.totient : ℝ) / (e : ℝ)) *
            (((b : ℝ) * (min μ ((e : ℝ) / (r : ℝ)) - (e : ℝ) / ((r : ℝ) + (w : ℝ)))) /
              (s : ℝ)) := by
        ring
      rw [hid, ← hBA_eq e]
    have hprog_ge :
        ((b : ℝ) / (s : ℝ)) * weightedTruncatedSum μ r w - ∑ e ∈ E, (e.divisors.card : ℝ) ≤
          ∑ e ∈ E, ((primitiveProgFinset (-(h : ℤ)) s e (A e) (B e)).card : ℝ) := by
      rw [htrunc_eq, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun e he ↦ ?_
      have he1 : 0 < e := (Finset.mem_Ico.mp (Finset.mem_filter.mp he).1).1
      have hAB : A e < B e := (Finset.mem_filter.mp he).2
      have herr := abs_card_primitiveProgFinset_neg_sub_le (h := (h : ℤ)) hs1 he1
        (by simpa using hcop) hAB
      linarith [(abs_le.mp herr).1]
    have hE_sub : E ⊆ Finset.Ico 1 ⌈μ * ((r : ℝ) + (w : ℝ))⌉₊ := Finset.filter_subset _ _
    have hdiv_sum :
        ∑ e ∈ E, (e.divisors.card : ℝ) ≤
          12 * μ * (b : ℝ) ^ ((1 : ℝ) / 3) *
            (Real.log (12 * μ * (b : ℝ) ^ ((1 : ℝ) / 3)) + 1) := by
      have hsub : ∑ e ∈ E, (e.divisors.card : ℝ) ≤
          ∑ e ∈ Finset.Ico 1 ⌈μ * ((r : ℝ) + (w : ℝ))⌉₊, (e.divisors.card : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hE_sub fun _ _ _ ↦ by positivity
      have hrw_cast : ((r : ℝ) + (w : ℝ)) = ((r + w : ℕ) : ℝ) := by push_cast; ring
      have hmul := sum_card_divisors_Ico_mul_le (m := r + w) (b := b) hμ1 hrw_pos
        (hrw_cast ▸ hrw_le)
      rw [← hrw_cast] at hmul
      exact hsub.trans hmul
    have hW_ge : μ ^ 2 * (w : ℝ) / 4 ≤ weightedTruncatedSum μ r w :=
      weightedTruncatedSum_ge hμ1 hr1 hw1
    have hS_ge :
        ((b : ℝ) / (s : ℝ)) * (μ ^ 2 * (w : ℝ) / 4) ≤
          ((b : ℝ) / (s : ℝ)) * weightedTruncatedSum μ r w :=
      mul_le_mul_of_nonneg_left hW_ge (by positivity)
    have hmain_ge : (n : ℝ) / 4 ≤ (b : ℝ) / (s : ℝ) * (μ ^ 2 * (w : ℝ) / 4) :=
      div_mul_sq_mul_div_four_ge hb1 hs1 hbn hsw
    have hinjR :
        ∑ e ∈ E, ((primitiveProgFinset (-(h : ℤ)) s e (A e) (B e)).card : ℝ) ≤
          (elemIntervalCount n a b : ℝ) := by
      have hnat := hinj.trans hfilter_sub
      simpa only [Nat.cast_sum] using (Nat.cast_le (α := ℝ)).mpr hnat
    have hsq_nn : 0 ≤ μ ^ 2 * (12 * (b : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 := by positivity
    dsimp [μ] at hS_ge hdiv_sum hmain_ge hsq_nn ⊢
    linarith

/-! ### Enclosing-Gap Assembly for Large Denominators -/

private lemma no_small_rational_err_bound {n b : ℕ} (hb1 : 1 ≤ b) (hbn : b ≤ n)
    (hnb : (n : ℝ) / (b : ℝ) < (Real.log (n : ℝ)) ^ 2) :
    ((n : ℝ) / (b : ℝ)) ^ 2 * (12 * (b : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 +
        12 * ((n : ℝ) / (b : ℝ)) * (b : ℝ) ^ ((1 : ℝ) / 3) *
          (Real.log (12 * ((n : ℝ) / (b : ℝ)) * (b : ℝ) ^ ((1 : ℝ) / 3)) + 1) ≤
      144 * (Real.log (n : ℝ)) ^ 4 * (n : ℝ) ^ ((2 : ℝ) / 3) +
        12 * (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ ((2 : ℝ) / 3) * (Real.log (12 * (n : ℝ)) + 1) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb1
  have hb1R : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb1
  have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (hb1.trans hbn)
  have hbnR : (b : ℝ) ≤ (n : ℝ) := by exact_mod_cast hbn
  have hμ1 : 1 ≤ (n : ℝ) / (b : ℝ) := (one_le_div hb_pos).mpr hbnR
  have hμ_nn : 0 ≤ (n : ℝ) / (b : ℝ) := by positivity
  have hb13_le_n23 : (b : ℝ) ^ ((1 : ℝ) / 3) ≤ (n : ℝ) ^ ((2 : ℝ) / 3) :=
    (Real.rpow_le_rpow_of_exponent_le hb1R (by norm_num)).trans
      (Real.rpow_le_rpow hb_pos.le hbnR (by norm_num))
  have hb23_le_n23 : (b : ℝ) ^ ((2 : ℝ) / 3) ≤ (n : ℝ) ^ ((2 : ℝ) / 3) :=
    Real.rpow_le_rpow (by positivity) hbnR (by norm_num)
  have hb13_le_b : (b : ℝ) ^ ((1 : ℝ) / 3) ≤ (b : ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hb1R (by norm_num : (1 : ℝ) / 3 ≤ 1)
  have hterm1 :
      ((n : ℝ) / (b : ℝ)) ^ 2 * (12 * (b : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 ≤
        144 * (Real.log (n : ℝ)) ^ 4 * (n : ℝ) ^ ((2 : ℝ) / 3) := by
    have hsq_eq : (12 * (b : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 = 144 * (b : ℝ) ^ ((2 : ℝ) / 3) := by
      have hp : ((b : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 = (b : ℝ) ^ ((2 : ℝ) / 3) := by
        calc
          ((b : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 = ((b : ℝ) ^ ((1 : ℝ) / 3)) ^ ((2 : ℕ) : ℝ) :=
            (Real.rpow_natCast _ 2).symm
          _ = (b : ℝ) ^ (((1 : ℝ) / 3) * (2 : ℕ)) := (Real.rpow_mul hb_pos.le _ _).symm
          _ = (b : ℝ) ^ ((2 : ℝ) / 3) := by norm_num
      calc
        (12 * (b : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 = 144 * ((b : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 := by ring
        _ = 144 * (b : ℝ) ^ ((2 : ℝ) / 3) := by rw [hp]
    rw [hsq_eq]
    have hμ_sq : ((n : ℝ) / (b : ℝ)) ^ 2 ≤ (Real.log (n : ℝ)) ^ 4 := by
      have h1 : ((n : ℝ) / (b : ℝ)) ^ 2 ≤ ((Real.log (n : ℝ)) ^ 2) ^ 2 := by gcongr
      exact h1.trans_eq (by ring)
    calc
      ((n : ℝ) / (b : ℝ)) ^ 2 * (144 * (b : ℝ) ^ ((2 : ℝ) / 3))
        ≤ (Real.log (n : ℝ)) ^ 4 * (144 * (n : ℝ) ^ ((2 : ℝ) / 3)) := by gcongr
      _ = 144 * (Real.log (n : ℝ)) ^ 4 * (n : ℝ) ^ ((2 : ℝ) / 3) := by ring
  have hterm2 :
      12 * ((n : ℝ) / (b : ℝ)) * (b : ℝ) ^ ((1 : ℝ) / 3) *
          (Real.log (12 * ((n : ℝ) / (b : ℝ)) * (b : ℝ) ^ ((1 : ℝ) / 3)) + 1) ≤
        12 * (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ ((2 : ℝ) / 3) *
          (Real.log (12 * (n : ℝ)) + 1) := by
    have hge1 : 1 ≤ 12 * ((n : ℝ) / (b : ℝ)) * (b : ℝ) ^ ((1 : ℝ) / 3) := by
      have hb13_ge1 : 1 ≤ (b : ℝ) ^ ((1 : ℝ) / 3) := Real.one_le_rpow hb1R (by norm_num)
      nlinarith
    have hle12n : 12 * ((n : ℝ) / (b : ℝ)) * (b : ℝ) ^ ((1 : ℝ) / 3) ≤ 12 * (n : ℝ) := by
      calc
        12 * ((n : ℝ) / (b : ℝ)) * (b : ℝ) ^ ((1 : ℝ) / 3)
          ≤ 12 * ((n : ℝ) / (b : ℝ)) * (b : ℝ) := by gcongr
        _ = 12 * (n : ℝ) := by field_simp
    have hlog_le :
        Real.log (12 * ((n : ℝ) / (b : ℝ)) * (b : ℝ) ^ ((1 : ℝ) / 3)) + 1 ≤
          Real.log (12 * (n : ℝ)) + 1 := by
      gcongr
    have hlog_nn :
        0 ≤ Real.log (12 * ((n : ℝ) / (b : ℝ)) * (b : ℝ) ^ ((1 : ℝ) / 3)) + 1 := by
      linarith [Real.log_nonneg hge1]
    have hpref : 12 * ((n : ℝ) / (b : ℝ)) * (b : ℝ) ^ ((1 : ℝ) / 3) ≤
        12 * (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ ((2 : ℝ) / 3) := by
      gcongr
    gcongr
  exact add_le_add hterm1 hterm2

/-- Uniform elementary interval lower bound in the large-denominator regime
$b > n / \log^2 n$. -/
theorem elemIntervalCount_ge_of_b_gt {n a b : ℕ} (hadm : IsAdmissibleElemParams n a b)
    (hb : (n : ℝ) / (Real.log (n : ℝ)) ^ 2 < (b : ℝ)) :
    (n : ℝ) / 4 - 144 * (Real.log (n : ℝ)) ^ 4 * (n : ℝ) ^ ((2 : ℝ) / 3) -
        12 * (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ ((2 : ℝ) / 3) *
          (Real.log (12 * (n : ℝ)) + 1) ≤
      (elemIntervalCount n a b : ℝ) := by
  rcases admissible_params_bounds hadm with ⟨ha1, hab2, hbn, hb3, hb1, hb_pos⟩
  have hn3 : 3 ≤ n := by omega
  have hb1R : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb1
  have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hbnR : (b : ℝ) ≤ (n : ℝ) := by exact_mod_cast hbn
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
  have hnb : (n : ℝ) / (b : ℝ) < (Real.log (n : ℝ)) ^ 2 := by
    have h1 : (n : ℝ) < (b : ℝ) * (Real.log (n : ℝ)) ^ 2 :=
      (div_lt_iff₀ (sq_pos_of_pos hlog_pos)).mp hb
    exact (div_lt_iff₀ hb_pos).mpr (by linarith)
  set Q : ℕ := ⌊(b : ℝ) ^ ((2 : ℝ) / 3)⌋₊
  by_cases hmid : ∃ r_mid ∈ Rat.fareyFinset Q,
      (a : ℚ) / (b : ℚ) < r_mid ∧ r_mid < ((a : ℚ) + 1) / ((b : ℚ) - 1)
  · rcases hmid with ⟨r_mid, hr_mem, hr_left, hr_right⟩
    have hsm := elemIntervalCount_ge_of_small_rational hadm hr_mem hr_left hr_right
    set s : ℕ := r_mid.den
    have hs1 : 1 ≤ s := r_mid.den_pos
    have hs_le_Q : s ≤ Q := (Rat.mem_fareyFinset.mp hr_mem).2
    have hQ_le_b23 : (Q : ℝ) ≤ (b : ℝ) ^ ((2 : ℝ) / 3) := Nat.floor_le (by positivity)
    have hs_le_b23 : (s : ℝ) ≤ (b : ℝ) ^ ((2 : ℝ) / 3) :=
      (by exact_mod_cast hs_le_Q : (s : ℝ) ≤ (Q : ℝ)).trans hQ_le_b23
    have hb23_le_n23 : (b : ℝ) ^ ((2 : ℝ) / 3) ≤ (n : ℝ) ^ ((2 : ℝ) / 3) :=
      Real.rpow_le_rpow hb_pos.le hbnR (by norm_num)
    have hb23_le_b : (b : ℝ) ^ ((2 : ℝ) / 3) ≤ (b : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hb1R (by norm_num : (2 : ℝ) / 3 ≤ 1)
    have hs_le_b : (s : ℝ) ≤ (b : ℝ) := hs_le_b23.trans hb23_le_b
    have hμ1 : 1 ≤ (n : ℝ) / (b : ℝ) := (one_le_div hb_pos).mpr hbnR
    have hs1R : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
    have hge1 : 1 ≤ 2 * ((n : ℝ) / (b : ℝ)) * (s : ℝ) := by nlinarith
    have hle12n : 2 * ((n : ℝ) / (b : ℝ)) * (s : ℝ) ≤ 12 * (n : ℝ) := by
      calc
        2 * ((n : ℝ) / (b : ℝ)) * (s : ℝ) ≤ 2 * ((n : ℝ) / (b : ℝ)) * (b : ℝ) := by
          gcongr
        _ = 2 * (n : ℝ) := by field_simp
        _ ≤ 12 * (n : ℝ) := by linarith
    have hlog_le : Real.log (2 * ((n : ℝ) / (b : ℝ)) * (s : ℝ)) + 1 ≤
        Real.log (12 * (n : ℝ)) + 1 := by
      gcongr
    have hlog_nn : 0 ≤ Real.log (2 * ((n : ℝ) / (b : ℝ)) * (s : ℝ)) + 1 := by
      linarith [Real.log_nonneg hge1]
    have hpref : 2 * ((n : ℝ) / (b : ℝ)) * (s : ℝ) ≤
        12 * (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ ((2 : ℝ) / 3) := by
      have hs_le_n23 : (s : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 3) := hs_le_b23.trans hb23_le_n23
      calc
        2 * ((n : ℝ) / (b : ℝ)) * (s : ℝ)
          ≤ 12 * ((n : ℝ) / (b : ℝ)) * (s : ℝ) := by
            have : 0 ≤ ((n : ℝ) / (b : ℝ)) * (s : ℝ) := by positivity
            linarith
        _ ≤ 12 * (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ ((2 : ℝ) / 3) := by gcongr
    have herr_le :
        2 * ((n : ℝ) / (b : ℝ)) * (s : ℝ) *
            (Real.log (2 * ((n : ℝ) / (b : ℝ)) * (s : ℝ)) + 1) ≤
          12 * (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ ((2 : ℝ) / 3) *
            (Real.log (12 * (n : ℝ)) + 1) := by
      gcongr
    have h4_nn : 0 ≤ 144 * (Real.log (n : ℝ)) ^ 4 * (n : ℝ) ^ ((2 : ℝ) / 3) := by positivity
    linarith
  · have hQ2 : 2 ≤ Q := by
      have hcube : (2 : ℝ) ^ 3 < ((b : ℝ) ^ ((2 : ℝ) / 3)) ^ 3 := by
        rw [rpow_two_thirds_cube hb_pos.le]
        have hb3R : (3 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb3
        nlinarith
      have h2_lt : (2 : ℝ) < (b : ℝ) ^ ((2 : ℝ) / 3) := by
        have hnn : 0 ≤ (b : ℝ) ^ ((2 : ℝ) / 3) := by positivity
        nlinarith [sq_nonneg ((b : ℝ) ^ ((2 : ℝ) / 3) - 2)]
      exact Nat.le_floor (by norm_num; exact h2_lt.le)
    have hQ1 : 1 ≤ Q := by omega
    have hQ_gt : (b : ℝ) ^ ((2 : ℝ) / 3) / 4 < (Q : ℝ) / 2 := by
      have hlt : (b : ℝ) ^ ((2 : ℝ) / 3) < (Q : ℝ) + 1 := Nat.lt_floor_add_one _
      have hQ2R : (2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ2
      linarith
    set α : ℝ := (a : ℝ) / (b : ℝ)
    set β : ℝ := ((a : ℝ) + 1) / ((b : ℝ) - 1)
    have hα0 : 0 < α := by
      have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha1
      dsimp [α]
      positivity
    have hlen := elemInterval_length_gt_inv hadm
    have hαβ : α < β := by
      dsimp [α, β]
      linarith [show (0 : ℝ) < 1 / (b : ℝ) by positivity]
    have hβ1 : β ≤ 1 := by
      have hb1_pos : (0 : ℝ) < (b : ℝ) - 1 := by
        have : (3 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb3
        linarith
      have hnum : (a : ℝ) + 1 ≤ (b : ℝ) - 1 := by
        have : (a : ℝ) + 2 ≤ (b : ℝ) := by exact_mod_cast hab2
        linarith
      exact (div_le_one hb1_pos).mpr hnum
    have hnone : ∀ r ∈ Rat.fareyFinset Q, ¬ (α < (r : ℝ) ∧ (r : ℝ) < β) := by
      intro r hr ⟨hαr, hrβ⟩
      have hrL : (a : ℚ) / (b : ℚ) < r := by
        rw [← Rat.cast_lt (K := ℝ)]
        simpa [α, Rat.cast_div, Rat.cast_natCast] using hαr
      have hrR : r < ((a : ℚ) + 1) / ((b : ℚ) - 1) := by
        rw [← Rat.cast_lt (K := ℝ)]
        simpa [β, Rat.cast_div, Rat.cast_add, Rat.cast_sub, Rat.cast_natCast, Rat.cast_one]
          using hrβ
      exact hmid ⟨r, hr, hrL, hrR⟩
    rcases exists_isConsecutiveFarey_enclosing hQ1 hα0 hαβ hβ1 hnone with
      ⟨r₀, r₁, hcons, hr₀_le, hr₁_ge⟩
    rcases farey_gap_identities hcons with ⟨_, hsum_Q, hgapQ⟩
    have hgapR : (r₁ : ℝ) - (r₀ : ℝ) = 1 / ((r₀.den : ℝ) * (r₁.den : ℝ)) := by
      have h := congrArg (Rat.cast : ℚ → ℝ) hgapQ
      simpa [Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_mul, Rat.cast_natCast] using h
    have hd₀_pos : (0 : ℝ) < (r₀.den : ℝ) := Nat.cast_pos.mpr r₀.den_pos
    have hd₁_pos : (0 : ℝ) < (r₁.den : ℝ) := Nat.cast_pos.mpr r₁.den_pos
    have hprod_lt : (r₀.den : ℝ) * (r₁.den : ℝ) < (b : ℝ) := by
      have hinv : 1 / (b : ℝ) < 1 / ((r₀.den : ℝ) * (r₁.den : ℝ)) := by
        rw [← hgapR]
        have hlen' : 1 / (b : ℝ) < β - α := hlen
        linarith
      have hmul := mul_lt_mul_of_pos_right hinv (mul_pos hb_pos (mul_pos hd₀_pos hd₁_pos))
      field_simp at hmul
      linarith
    have herr_bnd := no_small_rational_err_bound hb1 hbn hnb
    by_cases hcmp : r₁.den ≤ r₀.den
    · have hd₀_gt : (b : ℝ) ^ ((2 : ℝ) / 3) / 4 < (r₀.den : ℝ) := by
        have h1 : (Q : ℝ) < (r₀.den : ℝ) + (r₁.den : ℝ) := by exact_mod_cast hsum_Q
        have h2 : (r₁.den : ℝ) ≤ (r₀.den : ℝ) := by exact_mod_cast hcmp
        linarith
      have hd₁_lt : (r₁.den : ℝ) < 4 * (b : ℝ) ^ ((1 : ℝ) / 3) := by
        have hlt1 : (r₁.den : ℝ) < (b : ℝ) / (r₀.den : ℝ) := (lt_div_iff₀ hd₀_pos).mpr (by linarith)
        have hlt2 : (b : ℝ) / (r₀.den : ℝ) < (b : ℝ) / ((b : ℝ) ^ ((2 : ℝ) / 3) / 4) :=
          div_lt_div_of_pos_left hb_pos (by positivity) hd₀_gt
        have hpow_eq : (b : ℝ) / ((b : ℝ) ^ ((2 : ℝ) / 3) / 4) =
            4 * (b : ℝ) ^ ((1 : ℝ) / 3) := by
          have hmul := rpow_one_third_mul_two_thirds hb_pos
          have hpow_pos : 0 < (b : ℝ) ^ ((2 : ℝ) / 3) := by positivity
          field_simp
          linarith
        linarith
      have hrightQ : ((a : ℚ) + 1) / ((b : ℚ) - 1) ≤ r₁ := by
        rw [← Rat.cast_le (K := ℝ)]
        simpa [β, Rat.cast_div, Rat.cast_add, Rat.cast_sub, Rat.cast_natCast, Rat.cast_one]
          using hr₁_ge
      have hgap₁ : (r₁ : ℝ) - ((a : ℝ) + 1) / ((b : ℝ) - 1) ≤
          1 / ((r₁.den : ℝ) * (r₀.den : ℝ)) := by
        have h1 : (r₁ : ℝ) - β ≤ (r₁ : ℝ) - (r₀ : ℝ) := by linarith
        simpa [β, hgapR, mul_comm] using h1
      have hlow := elemIntervalCount_ge_of_no_small_rational_right hadm hcons.right_mem
        hrightQ hd₁_lt hd₀_gt hgap₁
      linarith
    · have hlt_den : r₀.den < r₁.den := Nat.lt_of_not_ge hcmp
      have hd₁_gt : (b : ℝ) ^ ((2 : ℝ) / 3) / 4 < (r₁.den : ℝ) := by
        have h1 : (Q : ℝ) < (r₀.den : ℝ) + (r₁.den : ℝ) := by exact_mod_cast hsum_Q
        have h2 : (r₀.den : ℝ) < (r₁.den : ℝ) := by exact_mod_cast hlt_den
        linarith
      have hd₀_lt : (r₀.den : ℝ) < 4 * (b : ℝ) ^ ((1 : ℝ) / 3) := by
        have hlt1 : (r₀.den : ℝ) < (b : ℝ) / (r₁.den : ℝ) := (lt_div_iff₀ hd₁_pos).mpr hprod_lt
        have hlt2 : (b : ℝ) / (r₁.den : ℝ) < (b : ℝ) / ((b : ℝ) ^ ((2 : ℝ) / 3) / 4) :=
          div_lt_div_of_pos_left hb_pos (by positivity) hd₁_gt
        have hpow_eq : (b : ℝ) / ((b : ℝ) ^ ((2 : ℝ) / 3) / 4) =
            4 * (b : ℝ) ^ ((1 : ℝ) / 3) := by
          have hmul := rpow_one_third_mul_two_thirds hb_pos
          have hpow_pos : 0 < (b : ℝ) ^ ((2 : ℝ) / 3) := by positivity
          field_simp
          linarith
        linarith
      have hleftQ : r₀ ≤ (a : ℚ) / (b : ℚ) := by
        rw [← Rat.cast_le (K := ℝ)]
        simpa [α, Rat.cast_div, Rat.cast_natCast] using hr₀_le
      have hgap₀ : (a : ℝ) / (b : ℝ) - (r₀ : ℝ) ≤ 1 / ((r₀.den : ℝ) * (r₁.den : ℝ)) := by
        have h1 : α - (r₀ : ℝ) ≤ (r₁ : ℝ) - (r₀ : ℝ) := by linarith
        simpa [α, hgapR] using h1
      have hlow := elemIntervalCount_ge_of_no_small_rational_left hadm hcons.left_mem
        hleftQ hd₀_lt hd₁_gt hgap₀
      linarith

/-! ### Uniform Asymptotic Lower Bounds -/

private lemma large_b_error_rpow_bound {n : ℕ} (hn : 3 ≤ n) :
    144 * (Real.log (n : ℝ)) ^ 4 * (n : ℝ) ^ ((2 : ℝ) / 3) +
        12 * (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ ((2 : ℝ) / 3) * (Real.log (12 * (n : ℝ)) + 1) ≤
      (144 * 24 ^ 4 + 12 * 24 ^ 2 * 97) * (n : ℝ) ^ ((5 : ℝ) / 6) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
  have hlog_bnd : Real.log (n : ℝ) ≤ 24 * (n : ℝ) ^ ((1 : ℝ) / 24) := by
    have h := Real.log_le_rpow_div hn_pos.le (by norm_num : (0 : ℝ) < 1 / 24)
    linarith
  have hpow4 : (Real.log (n : ℝ)) ^ 4 ≤ 24 ^ 4 * (n : ℝ) ^ ((1 : ℝ) / 6) := by
    have hrpow : ((n : ℝ) ^ ((1 : ℝ) / 24)) ^ 4 = (n : ℝ) ^ ((1 : ℝ) / 6) := by
      calc
        ((n : ℝ) ^ ((1 : ℝ) / 24)) ^ 4 = ((n : ℝ) ^ ((1 : ℝ) / 24)) ^ ((4 : ℕ) : ℝ) :=
          (Real.rpow_natCast _ 4).symm
        _ = (n : ℝ) ^ (((1 : ℝ) / 24) * (4 : ℕ)) := (Real.rpow_mul hn_pos.le _ _).symm
        _ = (n : ℝ) ^ ((1 : ℝ) / 6) := by norm_num
    calc
      (Real.log (n : ℝ)) ^ 4 ≤ (24 * (n : ℝ) ^ ((1 : ℝ) / 24)) ^ 4 := by gcongr
      _ = 24 ^ 4 * ((n : ℝ) ^ ((1 : ℝ) / 24)) ^ 4 := by ring
      _ = 24 ^ 4 * (n : ℝ) ^ ((1 : ℝ) / 6) := by rw [hrpow]
  have hpow2 : (Real.log (n : ℝ)) ^ 2 ≤ 24 ^ 2 * (n : ℝ) ^ ((1 : ℝ) / 12) := by
    have hrpow : ((n : ℝ) ^ ((1 : ℝ) / 24)) ^ 2 = (n : ℝ) ^ ((1 : ℝ) / 12) := by
      calc
        ((n : ℝ) ^ ((1 : ℝ) / 24)) ^ 2 = ((n : ℝ) ^ ((1 : ℝ) / 24)) ^ ((2 : ℕ) : ℝ) :=
          (Real.rpow_natCast _ 2).symm
        _ = (n : ℝ) ^ (((1 : ℝ) / 24) * (2 : ℕ)) := (Real.rpow_mul hn_pos.le _ _).symm
        _ = (n : ℝ) ^ ((1 : ℝ) / 12) := by norm_num
    calc
      (Real.log (n : ℝ)) ^ 2 ≤ (24 * (n : ℝ) ^ ((1 : ℝ) / 24)) ^ 2 := by gcongr
      _ = 24 ^ 2 * ((n : ℝ) ^ ((1 : ℝ) / 24)) ^ 2 := by ring
      _ = 24 ^ 2 * (n : ℝ) ^ ((1 : ℝ) / 12) := by rw [hrpow]
  have h12n : 12 * (n : ℝ) ≤ (n : ℝ) ^ 4 := by
    have hn3R : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h9 : (9 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have h12 : (12 : ℝ) ≤ (n : ℝ) ^ 3 := by nlinarith
    calc
      12 * (n : ℝ) ≤ (n : ℝ) ^ 3 * (n : ℝ) := by gcongr
      _ = (n : ℝ) ^ 4 := by ring
  have hlog12n : Real.log (12 * (n : ℝ)) + 1 ≤ 97 * (n : ℝ) ^ ((1 : ℝ) / 24) := by
    have h1 : Real.log (12 * (n : ℝ)) ≤ Real.log ((n : ℝ) ^ 4) :=
      Real.log_le_log (by positivity) h12n
    have h2 : Real.log ((n : ℝ) ^ 4) = 4 * Real.log (n : ℝ) := Real.log_pow (n : ℝ) 4
    have h3 : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 24) := Real.one_le_rpow hn1 (by norm_num)
    linarith
  have hmul1 :
      144 * (Real.log (n : ℝ)) ^ 4 * (n : ℝ) ^ ((2 : ℝ) / 3) ≤
        144 * 24 ^ 4 * (n : ℝ) ^ ((5 : ℝ) / 6) := by
    have hrpow : (n : ℝ) ^ ((1 : ℝ) / 6) * (n : ℝ) ^ ((2 : ℝ) / 3) = (n : ℝ) ^ ((5 : ℝ) / 6) := by
      rw [← Real.rpow_add hn_pos]
      norm_num
    calc
      144 * (Real.log (n : ℝ)) ^ 4 * (n : ℝ) ^ ((2 : ℝ) / 3)
        ≤ 144 * (24 ^ 4 * (n : ℝ) ^ ((1 : ℝ) / 6)) * (n : ℝ) ^ ((2 : ℝ) / 3) := by gcongr
      _ = 144 * 24 ^ 4 * ((n : ℝ) ^ ((1 : ℝ) / 6) * (n : ℝ) ^ ((2 : ℝ) / 3)) := by ring
      _ = 144 * 24 ^ 4 * (n : ℝ) ^ ((5 : ℝ) / 6) := by rw [hrpow]
  have hmul2 :
      12 * (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ ((2 : ℝ) / 3) * (Real.log (12 * (n : ℝ)) + 1) ≤
        12 * 24 ^ 2 * 97 * (n : ℝ) ^ ((5 : ℝ) / 6) := by
    have hrpow1 : (n : ℝ) ^ ((1 : ℝ) / 12) * (n : ℝ) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 24) =
        (n : ℝ) ^ ((19 : ℝ) / 24) := by
      rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
      norm_num
    have hrpow2 : (n : ℝ) ^ ((19 : ℝ) / 24) ≤ (n : ℝ) ^ ((5 : ℝ) / 6) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
    have hlog12n_nn : 0 ≤ Real.log (12 * (n : ℝ)) + 1 := by
      have hge1 : (1 : ℝ) ≤ 12 * (n : ℝ) := by linarith
      linarith [Real.log_nonneg hge1]
    calc
      12 * (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ ((2 : ℝ) / 3) * (Real.log (12 * (n : ℝ)) + 1)
        ≤ 12 * (24 ^ 2 * (n : ℝ) ^ ((1 : ℝ) / 12)) * (n : ℝ) ^ ((2 : ℝ) / 3) *
            (97 * (n : ℝ) ^ ((1 : ℝ) / 24)) := by gcongr
      _ = 12 * 24 ^ 2 * 97 *
            ((n : ℝ) ^ ((1 : ℝ) / 12) * (n : ℝ) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 24)) := by
          ring
      _ = 12 * 24 ^ 2 * 97 * (n : ℝ) ^ ((19 : ℝ) / 24) := by rw [hrpow1]
      _ ≤ 12 * 24 ^ 2 * 97 * (n : ℝ) ^ ((5 : ℝ) / 6) := by gcongr
  linarith

/-- Uniform lower bound on elementary intervals: for every $\varepsilon > 0$, there exists $N$
such that for all $n \ge N$ and all admissible $(a, b)$,
$N_n(a, b) \ge (1 / 4 - \varepsilon) n$. -/
theorem elemIntervalCount_uniform_lower_bound :
    ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ a b : ℕ, IsAdmissibleElemParams n a b →
      (1 / 4 - ε) * (n : ℝ) ≤ (elemIntervalCount n a b : ℝ) := by
  intro ε hε
  have hlog_ev : ∀ᶠ n : ℕ in Filter.atTop, (36 : ℝ) ≤ Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (Filter.eventually_ge_atTop (36 : ℝ))
  rcases Filter.eventually_atTop.mp hlog_ev with ⟨N₁, hN₁⟩
  set C : ℝ := 144 * 24 ^ 4 + 12 * 24 ^ 2 * 97
  have hC_pos : 0 < C := by norm_num [C]
  have hrpow_tend : Filter.Tendsto (fun n : ℕ ↦ C * (n : ℝ) ^ (-(1 / 6 : ℝ)))
      Filter.atTop (nhds (C * 0)) :=
    ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 6)).comp
      tendsto_natCast_atTop_atTop).const_mul C
  rw [mul_zero] at hrpow_tend
  have hrpow_ev : ∀ᶠ n : ℕ in Filter.atTop, C * (n : ℝ) ^ (-(1 / 6 : ℝ)) < ε :=
    hrpow_tend.eventually (Iio_mem_nhds hε)
  rcases Filter.eventually_atTop.mp hrpow_ev with ⟨N₂, hN₂⟩
  refine ⟨max (max N₁ N₂) 3, fun n hn a b hadm ↦ ?_⟩
  have hn3 : 3 ≤ n := le_trans (le_max_right _ _) hn
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  by_cases hb : (b : ℝ) ≤ (n : ℝ) / (Real.log (n : ℝ)) ^ 2
  · have hsm := elemIntervalCount_ge_of_b_le hadm hb
    have hlog36 : 36 ≤ Real.log (n : ℝ) :=
      hN₁ n (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn))
    have hpi : 3 / (16 : ℝ) ≤ 3 / Real.pi ^ 2 := by
      have hpi2 : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_pos, Real.pi_lt_four]
      exact div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos Real.pi_pos) hpi2
    have hlog_poly : (1 : ℝ) / 4 ≤
        3 / 16 * (Real.log (n : ℝ)) ^ 2 - 6 * Real.log (n : ℝ) - 13 := by
      nlinarith [sq_nonneg (Real.log (n : ℝ) - 36)]
    have h3_le_3n : (3 : ℝ) ≤ 3 * (n : ℝ) := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      linarith
    have hmain : (n : ℝ) / 4 ≤
        3 / Real.pi ^ 2 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 -
          (6 * (n : ℝ) * (Real.log (n : ℝ) + 1) + 4 * (n : ℝ) + 3) := by
      have h1 : 3 / (16 : ℝ) * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤
          3 / Real.pi ^ 2 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
        have : 0 ≤ (n : ℝ) * (Real.log (n : ℝ)) ^ 2 := by positivity
        nlinarith
      have h2 : (n : ℝ) / 4 ≤
          (n : ℝ) * (3 / 16 * (Real.log (n : ℝ)) ^ 2 - 6 * Real.log (n : ℝ) - 13) := by
        nlinarith
      linarith
    have hεn : (1 / 4 - ε) * (n : ℝ) ≤ (n : ℝ) / 4 := by nlinarith
    linarith
  · have hb_gt : (n : ℝ) / (Real.log (n : ℝ)) ^ 2 < (b : ℝ) := lt_of_not_ge hb
    have hlg := elemIntervalCount_ge_of_b_gt hadm hb_gt
    have herr := large_b_error_rpow_bound hn3
    have hrpow_lt : C * (n : ℝ) ^ (-(1 / 6 : ℝ)) < ε :=
      hN₂ n (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn))
    have hpow_eq : (n : ℝ) ^ ((5 : ℝ) / 6) = (n : ℝ) ^ (-(1 / 6 : ℝ)) * (n : ℝ) := by
      conv_rhs => arg 2; rw [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hn_pos]
      norm_num
    have herr_ε : C * (n : ℝ) ^ ((5 : ℝ) / 6) ≤ ε * (n : ℝ) := by
      rw [hpow_eq]
      nlinarith [mul_lt_mul_of_pos_right hrpow_lt hn_pos]
    have herr_fin :
        144 * (Real.log (n : ℝ)) ^ 4 * (n : ℝ) ^ ((2 : ℝ) / 3) +
            12 * (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ ((2 : ℝ) / 3) *
              (Real.log (12 * (n : ℝ)) + 1) ≤
          ε * (n : ℝ) := herr.trans herr_ε
    linarith

/-- Uniform asymptotic lower bound for the Mayer–Erdős Farey problem: for every $\varepsilon > 0$,
there exists $N$ such that $f(n) \ge (1 / 4 - \varepsilon) n$ for all $n \ge N$. -/
theorem minBadlyOrderedCount_lower_bound :
    ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, (1 / 4 - ε) * (n : ℝ) ≤ (minBadlyOrderedCount n : ℝ) := by
  intro ε hε
  rcases elemIntervalCount_uniform_lower_bound ε hε with ⟨N, hN⟩
  refine ⟨max N 4, fun n hn ↦ ?_⟩
  rcases exists_elemIntervalCount_le_minBadlyOrderedCount (by omega : 4 ≤ n) with
    ⟨a, b, hadm, hle⟩
  have h1 := hN n (by omega) a b hadm
  have h2 : (elemIntervalCount n a b : ℝ) ≤ (minBadlyOrderedCount n : ℝ) := by exact_mod_cast hle
  exact h1.trans h2

end Papers.arxiv_2607_23302
