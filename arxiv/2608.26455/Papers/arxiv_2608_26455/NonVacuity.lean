module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Marques, "A Neighboring-Denominator
   Variant of the Erdős--Mahler Conjecture", arXiv:2608.26455,
   https://arxiv.org/abs/2608.26455. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.NumberTheory.DiophantineApproximation.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.NumberTheory.SmoothNumbers
public import Mathlib.NumberTheory.Transcendental.Liouville.Basic

import Mathlib.Data.ZMod.Units
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2608_26455.MainTheorem

/-!
# Non-Vacuity of the Smooth-Convergent Hypothesis

This module formalizes the non-vacuity construction from Section 1 of Diego Marques,
*"A Neighboring-Denominator Variant of the Erdős--Mahler Conjecture"* (`arXiv:2608.26455`), proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Specifically, it establishes:
1. Irrationality of $\log 3 / \log 2$ and density of $\{2^u / 3^v : u, v \ge 1\}$ in $(0, \infty)$.
2. The primitive-root property of $2$ modulo $3^v$ for all $v \ge 1$, yielding arbitrarily large
   $w$ with $2^w \equiv a \pmod{3^v}$ whenever $\gcd(a, 3) = 1$.
3. Recursive construction of an irrational real number $\xi \in (0, 1)$ whose continued-fraction
   convergents $p_n / q_n$ satisfy $p_n q_n q_{n+1} = 2^{u+w} 3^v$, hence $3$-smooth, for
   infinitely many $n$.

## Main declarations

- `Papers.arxiv_2608_26455.irrational_log_three_div_log_two`: irrationality of
  $\log 3 / \log 2$.
- `Papers.arxiv_2608_26455.dense_two_pow_div_three_pow`: density of
  $\{2^u / 3^v : u, v \ge 1\}$ in $(0, \infty)$.
- `Papers.arxiv_2608_26455.orderOf_two_zmod_three_pow`: $2$ has multiplicative order
  $\varphi(3^v)$ modulo $3^v$ for $v \ge 1$.
- `Papers.arxiv_2608_26455.exists_two_pow_modEq_three_pow`: arbitrarily large $w$ with
  $2^w \equiv a \pmod{3^v}$ for $\gcd(a, 3) = 1$.
- `Papers.arxiv_2608_26455.smoothNumbers_four_eq_factoredNumbers`: equivalence of $3$-smooth
  (`Nat.smoothNumbers 4`) and `{2, 3}`-factored numbers.
- `Papers.arxiv_2608_26455.exists_irrational_infinite_smooth_convergents`: existence of an
  irrational $\xi$ with $|p_n| q_n q_{n+1} \in \mathrm{Nat.factoredNumbers}\ \{2, 3\}$ for
  infinitely many $n$.
- `Papers.arxiv_2608_26455.exists_irrational_infinite_three_smooth_convergents`: companion
  statement in terms of `Nat.smoothNumbers 4`.
- `Papers.arxiv_2608_26455.main_theorem_nonvacuous`: end-to-end verification that the
  hypotheses and quantitative Liouville conclusions of `main_theorem` are jointly inhabited on the
  constructed $3$-smooth irrational number $\xi$.

## Source correspondence

- `05SET.tex` (Section 1, lines 109--120):
  `Papers.arxiv_2608_26455.exists_irrational_infinite_smooth_convergents`,
  `Papers.arxiv_2608_26455.exists_irrational_infinite_three_smooth_convergents`, and
  `Papers.arxiv_2608_26455.main_theorem_nonvacuous`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_26455

open Filter Topology

/-! ### Density of `{2^u / 3^v : u, v ≥ 1}` in `(0, ∞)` -/

section Density

/-- Irrationality of $\log 3 / \log 2$: if $\log 3 / \log 2 = a / b$, then $3^b = 2^a$,
contradicting parity. -/
theorem irrational_log_three_div_log_two : Irrational (Real.log 3 / Real.log 2) := by
  rintro ⟨r, hr⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hr_pos : 0 < r := by
    have : (0 : ℝ) < (r : ℝ) := hr.symm ▸ div_pos hlog3 hlog2
    exact_mod_cast this
  have hnum_pos : 0 < r.num := Rat.num_pos.mpr hr_pos
  set a : ℕ := r.num.natAbs
  set b : ℕ := r.den
  have ha : 1 ≤ a := Int.natAbs_pos.mpr hnum_pos.ne'
  have hb : 1 ≤ b := r.pos
  have hr_eq : (r : ℝ) = (a : ℝ) / (b : ℝ) := by
    have hnum : (a : ℤ) = r.num := Int.natAbs_of_nonneg hnum_pos.le
    calc (r : ℝ) = ((r.num : ℚ) / (r.den : ℚ) : ℚ) := by rw [Rat.num_div_den]
      _ = ((r.num : ℤ) : ℝ) / (b : ℝ) := by push_cast; rfl
      _ = (a : ℝ) / (b : ℝ) := by rw [← hnum]; push_cast; rfl
  have hmul : (b : ℝ) * Real.log 3 = (a : ℝ) * Real.log 2 := by
    have h1 : Real.log 3 / Real.log 2 = (a : ℝ) / (b : ℝ) := hr.symm.trans hr_eq
    have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hlog2.ne', hb0] at h1
    linarith
  have hexp : (3 : ℝ) ^ b = (2 : ℝ) ^ a := by
    have hlog_eq : Real.log ((3 : ℝ) ^ b) = Real.log ((2 : ℝ) ^ a) := by
      rw [Real.log_pow, Real.log_pow, hmul]
    have hpos3 : (0 : ℝ) < (3 : ℝ) ^ b := by positivity
    have hpos2 : (0 : ℝ) < (2 : ℝ) ^ a := by positivity
    exact Real.log_injOn_pos hpos3 hpos2 hlog_eq
  have hnat : 3 ^ b = 2 ^ a := by exact_mod_cast hexp
  have hmod : (3 ^ b) % 2 = (2 ^ a) % 2 := congrArg (· % 2) hnat
  have h3 : (3 ^ b) % 2 = 1 := by rw [Nat.pow_mod]; norm_num
  have h2 : (2 ^ a) % 2 = 0 := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' ha
    rw [hk, pow_succ]; omega
  omega

/-- Density of $\{2^u / 3^v : u, v \ge 1\}$ in $(0, \infty)$: every nonempty open interval
$(x, y) \subseteq (0, \infty)$ contains $2^u / 3^v$ for some $u, v \ge 1$. -/
theorem dense_two_pow_div_three_pow {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    ∃ u v : ℕ, 1 ≤ u ∧ 1 ≤ v ∧ x < (2 : ℝ) ^ u / (3 : ℝ) ^ v ∧ (2 : ℝ) ^ u / (3 : ℝ) ^ v < y := by
  have hy : 0 < y := hx.trans hxy
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 : Real.log 2 < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
  set α : ℝ := Real.log 3 / Real.log 2
  have hα_gt : 1 < α := (one_lt_div hlog2).mpr hlog3
  set A : ℝ := Real.log x / Real.log 2
  set B : ℝ := Real.log y / Real.log 2
  have hAB : A < B := div_lt_div_of_pos_right (Real.log_lt_log hx hxy) hlog2
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / (B - A))
  set N : ℕ := max N₀ 2
  have hN_ge : 2 ≤ N := le_max_right N₀ 2
  have hN_pos : 0 < N := by omega
  have hN_lt : 1 / ((N : ℝ) + 1) < B - A := by
    have h1 : 1 / (B - A) < (N : ℝ) + 1 := by
      have hle : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_left N₀ 2
      linarith
    exact (one_div_lt (sub_pos.mpr hAB) (by positivity)).mp h1
  have hN_half : 1 / ((N : ℝ) + 1) < 1 / 2 := by
    have : (2 : ℝ) < (N : ℝ) + 1 := by exact_mod_cast (by omega : 2 < N + 1)
    exact one_div_lt_one_div_of_lt (by norm_num) this
  obtain ⟨j, k, hk_pos, _, hdir⟩ := Real.exists_int_int_abs_mul_sub_le α hN_pos
  set d : ℝ := (j : ℝ) - (k : ℝ) * α
  have hd_ne : d ≠ 0 := by
    intro hd0
    have hk0 : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk_pos.ne'
    apply irrational_log_three_div_log_two.ne_rat (j / k : ℚ)
    push_cast
    exact eq_div_of_mul_eq hk0 (by linarith)
  have hd_abs : |d| < B - A := by
    have : |d| = |(k : ℝ) * α - (j : ℝ)| := abs_sub_comm _ _
    linarith
  have hd_half : |d| < 1 / 2 := by
    have : |d| = |(k : ℝ) * α - (j : ℝ)| := abs_sub_comm _ _
    linarith
  have hk_ge : (1 : ℝ) ≤ k := by exact_mod_cast hk_pos
  have hj_pos : 1 ≤ j := by
    have h1 : 1 / 2 < (j : ℝ) := by
      have h2 := (abs_lt.mp hd_half).1
      have h3 : (1 : ℝ) < (k : ℝ) * α := by nlinarith
      linarith
    have h4 : (0 : ℝ) < (j : ℝ) := by linarith
    have h5 : (0 : ℤ) < j := Int.cast_pos.mp h4
    omega
  have hj_nat : (j : ℝ) = (j.natAbs : ℝ) := by
    simpa using congrArg (Int.cast : ℤ → ℝ) (Int.natAbs_of_nonneg (by omega : 0 ≤ j)).symm
  have hk_nat : (k : ℝ) = (k.natAbs : ℝ) := by
    simpa using congrArg (Int.cast : ℤ → ℝ) (Int.natAbs_of_nonneg (by omega : 0 ≤ k)).symm
  have hj_one : 1 ≤ j.natAbs := Int.natAbs_pos.mpr (by omega)
  have hk_one : 1 ≤ k.natAbs := Int.natAbs_pos.mpr (by omega)
  have hAB_uv : ∃ u v : ℕ, 1 ≤ u ∧ 1 ≤ v ∧ A < (u : ℝ) - (v : ℝ) * α ∧
      (u : ℝ) - (v : ℝ) * α < B := by
    rcases lt_or_gt_of_ne hd_ne with hd_neg | hd_pos
    · set e : ℝ := -d
      have he_pos : 0 < e := neg_pos.mpr hd_neg
      have he_lt : e < B - A := by simpa [e, abs_of_neg hd_neg] using hd_abs
      obtain ⟨u₀', hu₀'⟩ := exists_nat_gt (B + α)
      set u₀ : ℕ := max u₀' 1
      have hu₀_ge : 1 ≤ u₀ := le_max_right u₀' 1
      have hu₀_gt : B + α < (u₀ : ℝ) := by
        have hle : (u₀' : ℝ) ≤ (u₀ : ℝ) := by exact_mod_cast le_max_left u₀' 1
        linarith
      set s₀ : ℝ := (u₀ : ℝ) - 1 * α
      have hs₀_gt : B < s₀ := by dsimp [s₀]; linarith
      set m : ℕ := Nat.floor ((s₀ - B) / e) + 1
      have hm_le : ((m : ℝ) - 1) * e ≤ s₀ - B := by
        have hfl := Nat.floor_le (div_nonneg (sub_nonneg.mpr hs₀_gt.le) he_pos.le)
        have hm1 : (m : ℝ) - 1 = (Nat.floor ((s₀ - B) / e) : ℝ) := by
          dsimp [m]; push_cast; ring
        rw [hm1]; exact (le_div_iff₀ he_pos).mp hfl
      have hm_gt : s₀ - B < (m : ℝ) * e := by
        have hlt := Nat.lt_floor_add_one ((s₀ - B) / e)
        have hm' : (m : ℝ) = (Nat.floor ((s₀ - B) / e) : ℝ) + 1 := by dsimp [m]; push_cast; rfl
        rw [← hm'] at hlt; exact (div_lt_iff₀ he_pos).mp hlt
      have hlin : ((u₀ + m * j.natAbs : ℕ) : ℝ) - ((1 + m * k.natAbs : ℕ) : ℝ) * α =
          s₀ - (m : ℝ) * e := by
        push_cast; rw [← hj_nat, ← hk_nat]; simp [s₀, e, d]; ring
      exact ⟨u₀ + m * j.natAbs, 1 + m * k.natAbs, by omega, by omega,
        by rw [hlin]; linarith, by rw [hlin]; linarith⟩
    · have hd_lt : d < B - A := by simpa [abs_of_pos hd_pos] using hd_abs
      obtain ⟨v₀', hv₀'⟩ := exists_nat_gt ((1 - A) / α)
      set v₀ : ℕ := max v₀' 1
      have hv₀_ge : 1 ≤ v₀ := le_max_right v₀' 1
      have hv₀_gt : (1 - A) / α < (v₀ : ℝ) := by
        have hle : (v₀' : ℝ) ≤ (v₀ : ℝ) := by exact_mod_cast le_max_left v₀' 1
        linarith
      set s₀ : ℝ := (1 : ℝ) - (v₀ : ℝ) * α
      have hs₀_lt : s₀ < A := by
        have := (div_lt_iff₀ (by linarith : 0 < α)).mp hv₀_gt
        dsimp [s₀]; linarith
      set m : ℕ := Nat.floor ((A - s₀) / d) + 1
      have hm_le : ((m : ℝ) - 1) * d ≤ A - s₀ := by
        have hfl := Nat.floor_le (div_nonneg (sub_nonneg.mpr hs₀_lt.le) hd_pos.le)
        have hm1 : (m : ℝ) - 1 = (Nat.floor ((A - s₀) / d) : ℝ) := by
          dsimp [m]; push_cast; ring
        rw [hm1]; exact (le_div_iff₀ hd_pos).mp hfl
      have hm_gt : A - s₀ < (m : ℝ) * d := by
        have hlt := Nat.lt_floor_add_one ((A - s₀) / d)
        have hm' : (m : ℝ) = (Nat.floor ((A - s₀) / d) : ℝ) + 1 := by dsimp [m]; push_cast; rfl
        rw [← hm'] at hlt; exact (div_lt_iff₀ hd_pos).mp hlt
      have hlin : ((1 + m * j.natAbs : ℕ) : ℝ) - ((v₀ + m * k.natAbs : ℕ) : ℝ) * α =
          s₀ + (m : ℝ) * d := by
        push_cast; rw [← hj_nat, ← hk_nat]; simp [s₀, d]; ring
      exact ⟨1 + m * j.natAbs, v₀ + m * k.natAbs, by omega, by omega,
        by rw [hlin]; linarith, by rw [hlin]; linarith⟩
  obtain ⟨u, v, hu, hv, hlo, hhi⟩ := hAB_uv
  have hlog_pow : Real.log ((2 : ℝ) ^ u / (3 : ℝ) ^ v) =
      (u : ℝ) * Real.log 2 - (v : ℝ) * Real.log 3 := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  refine ⟨u, v, hu, hv, ?_, ?_⟩
  · have hmul_lo : Real.log x < (u : ℝ) * Real.log 2 - (v : ℝ) * Real.log 3 := by
      have h1 := mul_lt_mul_of_pos_right hlo hlog2
      dsimp [A, α] at h1
      field_simp [hlog2.ne'] at h1
      linarith
    rw [← hlog_pow] at hmul_lo
    exact (Real.log_lt_log_iff hx (by positivity)).mp hmul_lo
  · have hmul_hi : (u : ℝ) * Real.log 2 - (v : ℝ) * Real.log 3 < Real.log y := by
      have h1 := mul_lt_mul_of_pos_right hhi hlog2
      dsimp [B, α] at h1
      field_simp [hlog2.ne'] at h1
      linarith
    rw [← hlog_pow] at hmul_hi
    exact (Real.log_lt_log_iff (by positivity) hy).mp hmul_hi

end Density

/-! ### Primitive Root Property of `2` Modulo `3^v` -/

section PrimitiveRoot

private lemma two_pow_two_mul_three_pow_eq (k : ℕ) :
    ∃ c : ℕ, 2 ^ (2 * 3 ^ k) = 1 + 3 ^ (k + 1) * c ∧ ¬ 3 ∣ c := by
  induction k with
  | zero => exact ⟨1, by norm_num, by decide⟩
  | succ k ih =>
    obtain ⟨c, hc_eq, hc_ndvd⟩ := ih
    refine ⟨c + 3 ^ (k + 1) * c ^ 2 + 3 ^ (2 * k + 1) * c ^ 3, ?_, ?_⟩
    · have hpow : 2 ^ (2 * 3 ^ (k + 1)) = (2 ^ (2 * 3 ^ k)) ^ 3 := by
        rw [← pow_mul, pow_succ]; ring_nf
      rw [hpow, hc_eq]
      have h31 : 3 ^ (k + 2) * (3 ^ (k + 1) * c ^ 2) = 3 * (3 ^ (k + 1) * c) ^ 2 := by
        rw [pow_succ', pow_succ]; ring
      have h32 : 3 ^ (k + 2) * (3 ^ (2 * k + 1) * c ^ 3) = (3 ^ (k + 1) * c) ^ 3 := by
        have h1 : 3 ^ (k + 2 + (2 * k + 1)) = 3 ^ (3 * (k + 1)) := by congr 1; omega
        calc 3 ^ (k + 2) * (3 ^ (2 * k + 1) * c ^ 3)
            = 3 ^ (k + 2 + (2 * k + 1)) * c ^ 3 := by rw [pow_add]; ring
          _ = (3 ^ (k + 1)) ^ 3 * c ^ 3 := by rw [h1, ← pow_mul, mul_comm 3 (k + 1)]
          _ = (3 ^ (k + 1) * c) ^ 3 := by ring
      calc (1 + 3 ^ (k + 1) * c) ^ 3
          = 1 + 3 * (3 ^ (k + 1) * c) + 3 * (3 ^ (k + 1) * c) ^ 2 + (3 ^ (k + 1) * c) ^ 3 := by
            ring
        _ = 1 + (3 ^ (k + 2) * c + 3 ^ (k + 2) * (3 ^ (k + 1) * c ^ 2) +
              3 ^ (k + 2) * (3 ^ (2 * k + 1) * c ^ 3)) := by
            rw [← h31, ← h32, pow_succ']; ring
        _ = 1 + 3 ^ (k + 2) * (c + 3 ^ (k + 1) * c ^ 2 + 3 ^ (2 * k + 1) * c ^ 3) := by ring
    · intro hdvd
      have hd1 : 3 ∣ 3 ^ (k + 1) * c ^ 2 :=
        dvd_mul_of_dvd_left (dvd_pow_self 3 (Nat.succ_ne_zero k)) _
      have hd2 : 3 ∣ 3 ^ (2 * k + 1) * c ^ 3 :=
        dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _
      have hc3 : 3 ∣ c := (Nat.dvd_add_left (dvd_add hd1 hd2)).mp (by
        simpa [add_assoc] using hdvd)
      exact hc_ndvd hc3

/-- $2$ is a primitive root modulo $3^v$ for every $v \ge 1$: its multiplicative order in
$\mathbb{Z}/3^v\mathbb{Z}$ equals $\varphi(3^v)$. -/
theorem orderOf_two_zmod_three_pow {v : ℕ} (hv : 1 ≤ v) :
    orderOf (2 : ZMod (3 ^ v)) = Nat.totient (3 ^ v) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hv
  have htot : Nat.totient (3 ^ (k + 1)) = 2 * 3 ^ k := by
    rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 3) k]
    norm_num; ring
  rw [htot]
  obtain ⟨c, hc_eq, _⟩ := two_pow_two_mul_three_pow_eq k
  have hpow1 : (2 : ZMod (3 ^ (k + 1))) ^ (2 * 3 ^ k) = 1 := by
    have hcast : ((2 ^ (2 * 3 ^ k) : ℕ) : ZMod (3 ^ (k + 1))) =
        ((1 + 3 ^ (k + 1) * c : ℕ) : ZMod (3 ^ (k + 1))) := congrArg Nat.cast hc_eq
    simpa [ZMod.natCast_self] using hcast
  have hdvd : orderOf (2 : ZMod (3 ^ (k + 1))) ∣ 2 * 3 ^ k :=
    orderOf_dvd_iff_pow_eq_one.mpr hpow1
  refine Nat.dvd_antisymm hdvd ?_
  by_contra hnot
  have hlt : orderOf (2 : ZMod (3 ^ (k + 1))) < 2 * 3 ^ k :=
    lt_of_le_of_ne (Nat.le_of_dvd (by positivity) hdvd) fun heq => hnot (heq ▸ dvd_rfl)
  set g := orderOf (2 : ZMod (3 ^ (k + 1)))
  obtain ⟨r, hr⟩ := hdvd
  have hr2 : 2 ≤ r := by
    by_contra hr1
    have hr_le : r ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr_le with rfl | rfl
    · simp at hr
    · omega
  set p := r.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpr : p ∣ r := Nat.minFac_dvd r
  have hp_dvd : p ∣ 2 * 3 ^ k := hr ▸ dvd_mul_of_dvd_right hpr g
  rcases hp.dvd_mul.mp hp_dvd with hp2 | hp3
  · have hp_eq : p = 2 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)).mp hp2
    rw [hp_eq] at hpr
    obtain ⟨m, rfl⟩ := hpr
    have hg_dvd : g ∣ 3 ^ k := by
      have : 2 * 3 ^ k = 2 * (g * m) := by linarith
      exact ⟨m, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) this⟩
    have hpow_odd : (2 : ZMod (3 ^ (k + 1))) ^ (3 ^ k) = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp hg_dvd
    have hmod : 3 ^ (k + 1) ∣ 2 ^ (3 ^ k) - 1 := by
      have h1 : ((2 ^ (3 ^ k) : ℕ) : ZMod (3 ^ (k + 1))) = ((1 : ℕ) : ZMod (3 ^ (k + 1))) := by
        push_cast; exact hpow_odd
      have h2 := (ZMod.natCast_eq_natCast_iff (2 ^ (3 ^ k)) 1 (3 ^ (k + 1))).mp h1
      exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide))).mp h2.symm
    have h3_dvd : 3 ∣ 2 ^ (3 ^ k) - 1 := dvd_trans (dvd_pow_self 3 (Nat.succ_ne_zero k)) hmod
    have h3_mod : 2 ^ (3 ^ k) % 3 = 1 := by
      have hge1 : 1 ≤ 2 ^ (3 ^ k) := Nat.one_le_pow _ _ (by decide)
      omega
    have h3_odd : 3 ^ k % 2 = 1 := by rw [Nat.pow_mod]; norm_num
    have hpow_mod : 2 ^ (3 ^ k) % 3 = 2 := by
      obtain ⟨t, ht⟩ : ∃ t, 3 ^ k = 2 * t + 1 := ⟨(3 ^ k) / 2, by omega⟩
      rw [ht, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
      norm_num
    omega
  · have hp_eq : p = 3 :=
      (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp (hp.dvd_of_dvd_pow hp3)
    have hk1 : 1 ≤ k := by
      by_contra hk0
      have hk_zero : k = 0 := by omega
      subst hk_zero
      rw [hp_eq] at hpr
      have : 3 ∣ 2 := dvd_trans hpr ⟨g, by linarith⟩
      omega
    obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk1
    rw [hp_eq] at hpr
    obtain ⟨m, rfl⟩ := hpr
    have hg_dvd : g ∣ 2 * 3 ^ k' := by
      have h1 : 3 * (2 * 3 ^ k') = 3 * (g * m) := by
        calc 3 * (2 * 3 ^ k') = 2 * 3 ^ (k' + 1) := by rw [pow_succ']; ring
          _ = g * (3 * m) := hr
          _ = 3 * (g * m) := by ring
      exact ⟨m, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) h1⟩
    have hpow_prev : (2 : ZMod (3 ^ (k' + 2))) ^ (2 * 3 ^ k') = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp hg_dvd
    obtain ⟨c', hc'_eq, hc'_ndvd⟩ := two_pow_two_mul_three_pow_eq k'
    have hmod : 3 ^ (k' + 2) ∣ 2 ^ (2 * 3 ^ k') - 1 := by
      have h1 : ((2 ^ (2 * 3 ^ k') : ℕ) : ZMod (3 ^ (k' + 2))) =
          ((1 : ℕ) : ZMod (3 ^ (k' + 2))) := by
        push_cast; exact hpow_prev
      have h2 := (ZMod.natCast_eq_natCast_iff (2 ^ (2 * 3 ^ k')) 1 (3 ^ (k' + 2))).mp h1
      exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide))).mp h2.symm
    rw [hc'_eq, Nat.add_sub_cancel_left] at hmod
    have h3_dvd : 3 ∣ c' := by
      obtain ⟨t, ht⟩ := hmod
      refine ⟨t, ?_⟩
      have hmul : 3 ^ (k' + 1) * c' = 3 ^ (k' + 1) * (3 * t) := by
        calc 3 ^ (k' + 1) * c' = 3 ^ (k' + 2) * t := ht
          _ = 3 ^ (k' + 1) * (3 * t) := by rw [pow_succ]; ring
      exact Nat.eq_of_mul_eq_mul_left (by positivity) hmul
    exact hc'_ndvd h3_dvd

/-- For every $v \ge 1$, every $a$ coprime to $3$, and every lower bound $M$, there exists
$w \ge M$ such that $2^w \equiv a \pmod{3^v}$. -/
theorem exists_two_pow_modEq_three_pow {v a : ℕ} (hv : 1 ≤ v) (ha : Nat.Coprime a 3) (M : ℕ) :
    ∃ w : ℕ, M ≤ w ∧ 2 ^ w ≡ a [MOD 3 ^ v] := by
  have : NeZero (3 ^ v) := ⟨pow_ne_zero v (by decide)⟩
  set N : ℕ := Nat.totient (3 ^ v)
  have h2_cop : Nat.Coprime 2 (3 ^ v) := Nat.Coprime.pow_right v (by decide : Nat.Coprime 2 3)
  have ha_cop : Nat.Coprime a (3 ^ v) := ha.pow_right v
  set u₂ : (ZMod (3 ^ v))ˣ := ZMod.unitOfCoprime 2 h2_cop
  set uₐ : (ZMod (3 ^ v))ˣ := ZMod.unitOfCoprime a ha_cop
  have hord_u₂ : orderOf u₂ = N := by
    have hval : (u₂ : ZMod (3 ^ v)) = 2 := ZMod.coe_unitOfCoprime 2 h2_cop
    have hord2 : orderOf (2 : ZMod (3 ^ v)) = N := orderOf_two_zmod_three_pow hv
    have hiff : ∀ m : ℕ, u₂ ^ m = 1 ↔ (2 : ZMod (3 ^ v)) ^ m = 1 := fun m => by
      rw [Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one, hval]
    rw [← hord2]
    exact Nat.dvd_antisymm
      (orderOf_dvd_iff_pow_eq_one.mpr ((hiff _).mpr (pow_orderOf_eq_one (2 : ZMod (3 ^ v)))))
      (orderOf_dvd_iff_pow_eq_one.mpr ((hiff _).mp (pow_orderOf_eq_one u₂)))
  let f : Fin N → (ZMod (3 ^ v))ˣ := fun i => u₂ ^ (i : ℕ)
  have hinj : Function.Injective f := by
    intro i j hij
    wlog hle : (i : ℕ) ≤ (j : ℕ) generalizing i j
    · exact (this hij.symm (le_of_not_ge hle)).symm
    have hpow : u₂ ^ ((j : ℕ) - (i : ℕ)) = 1 := by
      have h1 : f i * u₂ ^ ((j : ℕ) - (i : ℕ)) = f j := by
        dsimp [f]
        rw [← pow_add, Nat.add_sub_of_le hle]
      rw [← hij, mul_eq_left] at h1
      exact h1
    have hdvd : N ∣ (j : ℕ) - (i : ℕ) := by
      have hord_dvd := orderOf_dvd_iff_pow_eq_one.mpr hpow
      rwa [hord_u₂] at hord_dvd
    have hdiff : (j : ℕ) - (i : ℕ) = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
    exact Fin.ext (by omega)
  have hbij : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hinj, ?_⟩
    rw [Fintype.card_fin, ZMod.card_units_eq_totient]
  obtain ⟨i, hi⟩ := hbij.2 uₐ
  have hmod_i : 2 ^ (i : ℕ) ≡ a [MOD 3 ^ v] := by
    have hcast : ((2 ^ (i : ℕ) : ℕ) : ZMod (3 ^ v)) = (a : ZMod (3 ^ v)) := by
      have h1 := congrArg Units.val hi
      simpa [f, u₂, uₐ, ZMod.coe_unitOfCoprime] using h1
    exact (ZMod.natCast_eq_natCast_iff (2 ^ (i : ℕ)) a (3 ^ v)).mp hcast
  have hpow_N : 2 ^ N ≡ 1 [MOD 3 ^ v] := by
    have h1 : u₂ ^ N = 1 := by rw [← hord_u₂, pow_orderOf_eq_one]
    have h2 : ((2 ^ N : ℕ) : ZMod (3 ^ v)) = ((1 : ℕ) : ZMod (3 ^ v)) := by
      have h3 := congrArg Units.val h1
      simpa [u₂, ZMod.coe_unitOfCoprime] using h3
    exact (ZMod.natCast_eq_natCast_iff (2 ^ N) 1 (3 ^ v)).mp h2
  have hN_pos : 1 ≤ N := Nat.totient_pos.mpr (pow_pos (by decide : 0 < 3) v)
  refine ⟨(i : ℕ) + M * N, ?_, ?_⟩
  · have : M ≤ M * N := Nat.le_mul_of_pos_right M hN_pos
    omega
  · calc 2 ^ ((i : ℕ) + M * N) = 2 ^ (i : ℕ) * (2 ^ N) ^ M := by
          rw [pow_add, mul_comm M N, pow_mul]
      _ ≡ a * 1 ^ M [MOD 3 ^ v] := hmod_i.mul (hpow_N.pow M)
      _ = a := by simp

end PrimitiveRoot

/-! ### Recursive Continued-Fraction Construction -/

section ContinuedFractionConstruction

private def cfNum (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => a (n + 2) * cfNum a (n + 1) + cfNum a n

private def cfDen (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => a 1
  | n + 2 => a (n + 2) * cfDen a (n + 1) + cfDen a n

private def cfNumPrev (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => cfNum a n

private def cfDenPrev (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => cfDen a n

private lemma cfNum_congr {a b : ℕ → ℕ} {n : ℕ} (h : ∀ j, 1 ≤ j → j ≤ n → a j = b j) :
    cfNum a n = cfNum b n := by
  induction n using Nat.strong_induction_on with | ind n ih =>
    rcases n with _ | _ | k
    · rfl
    · rfl
    · simp only [cfNum]
      rw [h (k + 2) (by omega) le_rfl,
        ih (k + 1) (by omega) (fun j h1 h2 => h j h1 (by omega)),
        ih k (by omega) (fun j h1 h2 => h j h1 (by omega))]

private lemma cfDen_congr {a b : ℕ → ℕ} {n : ℕ} (h : ∀ j, 1 ≤ j → j ≤ n → a j = b j) :
    cfDen a n = cfDen b n := by
  induction n using Nat.strong_induction_on with | ind n ih =>
    rcases n with _ | _ | k
    · rfl
    · exact h 1 le_rfl le_rfl
    · simp only [cfDen]
      rw [h (k + 2) (by omega) le_rfl,
        ih (k + 1) (by omega) (fun j h1 h2 => h j h1 (by omega)),
        ih k (by omega) (fun j h1 h2 => h j h1 (by omega))]

private lemma one_le_cfDen {a : ℕ → ℕ} {n : ℕ} (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) :
    1 ≤ cfDen a n := by
  induction n using Nat.strong_induction_on with | ind n ih =>
    rcases n with _ | _ | k
    · simp [cfDen]
    · exact ha 1 le_rfl le_rfl
    · simp only [cfDen]
      have h1 := ih (k + 1) (by omega) (fun j h1 h2 => ha j h1 (by omega))
      have ha2 := ha (k + 2) (by omega) le_rfl
      nlinarith

private lemma le_cfDen {a : ℕ → ℕ} {n : ℕ} (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) :
    n ≤ cfDen a n := by
  induction n using Nat.strong_induction_on with | ind n ih =>
    rcases n with _ | _ | k
    · simp [cfDen]
    · exact ha 1 le_rfl le_rfl
    · simp only [cfDen]
      have h1 := ih (k + 1) (by omega) (fun j h1 h2 => ha j h1 (by omega))
      have h0 := one_le_cfDen (a := a) (n := k) (fun j h1 h2 => ha j h1 (by omega))
      have ha2 := ha (k + 2) (by omega) le_rfl
      nlinarith

private lemma cfNum_mul_cfDen_sub (a : ℕ → ℕ) (n : ℕ) :
    (cfNum a (n + 1) : ℤ) * (cfDen a n : ℤ) - (cfNum a n : ℤ) * (cfDen a (n + 1) : ℤ) =
      (-1 : ℤ) ^ n := by
  induction n with
  | zero => simp [cfNum, cfDen]
  | succ k ih =>
    simp only [cfNum, cfDen]
    push_cast
    rw [pow_succ]
    linear_combination -ih

private lemma cfNum_mul_cfDenPrev_sub (a : ℕ → ℕ) (n : ℕ) :
    (cfNum a n : ℤ) * (cfDenPrev a n : ℤ) - (cfNumPrev a n : ℤ) * (cfDen a n : ℤ) =
      -((-1 : ℤ) ^ n) := by
  cases n with
  | zero => simp [cfNum, cfDen, cfNumPrev, cfDenPrev]
  | succ k => simpa [cfNumPrev, cfDenPrev, pow_succ] using cfNum_mul_cfDen_sub a k

private lemma coprime_cfNum_cfDen (a : ℕ → ℕ) (n : ℕ) : Nat.Coprime (cfNum a n) (cfDen a n) := by
  suffices IsCoprime (cfNum a n : ℤ) (cfDen a n : ℤ) by
    simpa using Int.isCoprime_iff_nat_coprime.mp this
  have h := cfNum_mul_cfDenPrev_sub a n
  set u : ℤ := -((-1 : ℤ) ^ n)
  have hu : u * u = 1 := by
    simp only [u]; rw [neg_mul_neg, ← mul_pow]; simp
  refine ⟨(cfDenPrev a n : ℤ) * u, -(cfNumPrev a n : ℤ) * u, ?_⟩
  linear_combination u * h + hu

private lemma coprime_cfDen_succ (a : ℕ → ℕ) (n : ℕ) :
    Nat.Coprime (cfDen a n) (cfDen a (n + 1)) := by
  suffices IsCoprime (cfDen a n : ℤ) (cfDen a (n + 1) : ℤ) by
    simpa using Int.isCoprime_iff_nat_coprime.mp this
  have h := cfNum_mul_cfDen_sub a n
  set u : ℤ := (-1 : ℤ) ^ n
  have hu : u * u = 1 := by rw [← mul_pow]; simp
  refine ⟨(cfNum a (n + 1) : ℤ) * u, -(cfNum a n : ℤ) * u, ?_⟩
  linear_combination u * h + hu

private lemma cfNum_add_two_mul_cfDen_sub (a : ℕ → ℕ) (n : ℕ) :
    (cfNum a (n + 2) : ℤ) * (cfDen a n : ℤ) - (cfNum a n : ℤ) * (cfDen a (n + 2) : ℤ) =
      (-1 : ℤ) ^ n * (a (n + 2) : ℤ) := by
  simp only [cfNum, cfDen]
  push_cast
  linear_combination (a (n + 2) : ℤ) * cfNum_mul_cfDen_sub a n

private lemma cfNum_succ_shift (a : ℕ → ℕ) (n : ℕ) :
    cfNum a (n + 1) = cfDen (fun i => a (i + 1)) n := by
  induction n using Nat.strong_induction_on with | ind n ih =>
    rcases n with _ | _ | k
    · rfl
    · simp [cfNum, cfDen]
    · conv_lhs => rw [cfNum]
      conv_rhs => rw [cfDen]
      rw [ih (k + 1) (by omega), ih k (by omega)]

private lemma cfDen_succ_shift (a : ℕ → ℕ) (n : ℕ) :
    cfDen a (n + 1) = a 1 * cfDen (fun i => a (i + 1)) n + cfNum (fun i => a (i + 1)) n := by
  induction n using Nat.strong_induction_on with | ind n ih =>
    rcases n with _ | _ | k
    · simp [cfNum, cfDen]
    · simp [cfNum, cfDen]; ring
    · conv_lhs => rw [cfDen]
      rw [ih (k + 1) (by omega), ih k (by omega)]
      conv_rhs => rw [cfDen, cfNum]
      ring

private lemma cfNumPrev_succ_shift (a : ℕ → ℕ) (n : ℕ) :
    cfNumPrev a (n + 1) = cfDenPrev (fun i => a (i + 1)) n := by
  cases n with
  | zero => simp [cfNumPrev, cfDenPrev, cfNum]
  | succ k => simp only [cfNumPrev, cfDenPrev, cfNum_succ_shift]

private lemma cfDenPrev_succ_shift (a : ℕ → ℕ) (n : ℕ) :
    cfDenPrev a (n + 1) =
      a 1 * cfDenPrev (fun i => a (i + 1)) n + cfNumPrev (fun i => a (i + 1)) n := by
  cases n with
  | zero => simp [cfNumPrev, cfDenPrev, cfDen]
  | succ k => simp only [cfNumPrev, cfDenPrev, cfDen_succ_shift]

private def foldCFList (L : List ℕ) (t : ℚ) : ℚ :=
  L.foldr (fun (d : ℕ) (x : ℚ) => ((d : ℚ) + x)⁻¹) t

private def prefixList (a : ℕ → ℕ) (n : ℕ) : List ℕ :=
  (List.range n).map fun i => a (i + 1)

private lemma foldCFList_prefixList (a : ℕ → ℕ) (n : ℕ) (t : ℚ)
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) (ht : 0 ≤ t) :
    foldCFList (prefixList a n) t =
      ((cfNum a n : ℚ) + t * (cfNumPrev a n : ℚ)) /
        ((cfDen a n : ℚ) + t * (cfDenPrev a n : ℚ)) := by
  induction n generalizing a with
  | zero => simp [foldCFList, prefixList, cfNum, cfDen, cfNumPrev, cfDenPrev]
  | succ k ih =>
    set a' : ℕ → ℕ := fun i => a (i + 1)
    have ha' : ∀ j, 1 ≤ j → j ≤ k → 1 ≤ a' j := fun j h1 h2 => ha (j + 1) (by omega) (by omega)
    have hpre : prefixList a (k + 1) = a 1 :: prefixList a' k := by
      simp only [prefixList, List.range_succ_eq_map, List.map_cons, List.map_map]; rfl
    have hden' : (0 : ℚ) < (cfDen a' k : ℚ) + t * (cfDenPrev a' k : ℚ) := by
      have h1 : (1 : ℚ) ≤ cfDen a' k := by exact_mod_cast one_le_cfDen ha'
      have h2 : (0 : ℚ) ≤ t * (cfDenPrev a' k : ℚ) := mul_nonneg ht (Nat.cast_nonneg _)
      linarith
    have hfold : foldCFList (prefixList a (k + 1)) t =
        ((a 1 : ℚ) + foldCFList (prefixList a' k) t)⁻¹ := by
      dsimp only [foldCFList]
      rw [hpre, List.foldr_cons]
    rw [hfold, ih a' ha']
    have hs1 : cfNum a (k + 1) = cfDen a' k := cfNum_succ_shift a k
    have hs2 : cfNumPrev a (k + 1) = cfDenPrev a' k := cfNumPrev_succ_shift a k
    have hs3 : cfDen a (k + 1) = a 1 * cfDen a' k + cfNum a' k := cfDen_succ_shift a k
    have hs4 : cfDenPrev a (k + 1) = a 1 * cfDenPrev a' k + cfNumPrev a' k :=
      cfDenPrev_succ_shift a k
    rw [hs1, hs2, hs3, hs4]
    push_cast
    have hsum : (a 1 : ℚ) + ((cfNum a' k : ℚ) + t * (cfNumPrev a' k : ℚ)) /
        ((cfDen a' k : ℚ) + t * (cfDenPrev a' k : ℚ)) =
        ((a 1 : ℚ) * (cfDen a' k : ℚ) + (cfNum a' k : ℚ) +
          t * ((a 1 : ℚ) * (cfDenPrev a' k : ℚ) + (cfNumPrev a' k : ℚ))) /
          ((cfDen a' k : ℚ) + t * (cfDenPrev a' k : ℚ)) := by
      rw [add_div' _ _ _ hden'.ne']; congr 1; ring
    rw [hsum, inv_div]

private lemma exists_cfList_of_rat_Ioo (t : ℚ) (ht0 : 0 < t) (ht1 : t < 1) :
    ∃ L : List ℕ, L ≠ [] ∧ (∀ d ∈ L, 1 ≤ d) ∧ foldCFList L 0 = t := by
  induction hden : t.den using Nat.strong_induction_on generalizing t with
  | ind b ih =>
    set a : ℕ := t.num.toNat
    have ht_num_pos : 0 < t.num := Rat.num_pos.mpr ht0
    have ha_eq : (a : ℤ) = t.num := Int.toNat_of_nonneg ht_num_pos.le
    have ha_pos : 0 < a := by omega
    have hb_eq : b = t.den := hden.symm
    have hab : a < b := by
      have hlt : (t.num : ℚ) < (t.den : ℚ) := by
        have : (t.num : ℚ) / (t.den : ℚ) < 1 := by simpa [Rat.num_div_den] using ht1
        exact (div_lt_one (by exact_mod_cast t.pos : (0 : ℚ) < t.den)).mp this
      have : (a : ℤ) < (b : ℤ) := by rw [ha_eq, hb_eq]; exact_mod_cast hlt
      omega
    have ht_eq : t = (a : ℚ) / (b : ℚ) := by
      calc t = (t.num : ℚ) / (t.den : ℚ) := (Rat.num_div_den t).symm
        _ = (a : ℚ) / (b : ℚ) := by rw [← ha_eq, hb_eq]; push_cast; rfl
    set d : ℕ := b / a
    set r : ℕ := b % a
    have hd_ge : 1 ≤ d := Nat.div_pos hab.le ha_pos
    have hdiv : b = d * a + r := by
      have hmod := Nat.div_add_mod b a
      rw [Nat.mul_comm] at hmod
      exact hmod.symm
    have hr_lt : r < a := Nat.mod_lt b ha_pos
    by_cases hr0 : r = 0
    · refine ⟨[d], by simp, by simp [hd_ge], ?_⟩
      change ((d : ℚ) + 0)⁻¹ = t
      rw [hr0, add_zero] at hdiv
      rw [ht_eq, hdiv, add_zero]
      have ha_ne : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha_pos.ne'
      have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast
      field_simp [ha_ne, hd_ne]
    · set t' : ℚ := (r : ℚ) / (a : ℚ)
      have ht'0 : 0 < t' := div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr0))
        (Nat.cast_pos.mpr ha_pos)
      have ht'1 : t' < 1 := by
        rw [div_lt_one (Nat.cast_pos.mpr ha_pos)]
        exact_mod_cast hr_lt
      have ht'_den : t'.den < b := by
        have h1 : t' = Rat.divInt (r : ℤ) (a : ℤ) := by
          dsimp [t']
          rw [← Rat.intCast_div_eq_divInt]
          push_cast; rfl
        have hdvd : (t'.den : ℤ) ∣ (a : ℤ) := h1 ▸ Rat.den_dvd (r : ℤ) (a : ℤ)
        have hle : t'.den ≤ a := Int.ofNat_le.mp (Int.le_of_dvd (by exact_mod_cast ha_pos) hdvd)
        omega
      obtain ⟨L', -, hL'_pos, hL'_eq⟩ := ih t'.den ht'_den t' ht'0 ht'1 rfl
      refine ⟨d :: L', by simp, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hd_ge
        · exact hL'_pos x hx'
      · change ((d : ℚ) + foldCFList L' 0)⁻¹ = t
        rw [hL'_eq, ht_eq, hdiv]
        have ha_ne : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha_pos.ne'
        have hb_ne : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        dsimp [t']
        push_cast
        field_simp [ha_ne, hb_ne]

private def listToSeq (L : List ℕ) : ℕ → ℕ :=
  fun i => if i = 0 then 0 else L.getD (i - 1) 1

private lemma prefixList_listToSeq (L : List ℕ) : prefixList (listToSeq L) L.length = L := by
  refine List.ext_getElem (by simp [prefixList]) fun i hi _ => ?_
  have hi' : i < L.length := by simpa [prefixList] using hi
  simp [prefixList, listToSeq, List.getD_eq_getElem?_getD, hi']

private lemma listToSeq_pos {L : List ℕ} (hL : ∀ d ∈ L, 1 ≤ d) :
    ∀ j, 1 ≤ j → j ≤ L.length → 1 ≤ listToSeq L j := by
  intro j hj _
  simp only [listToSeq, Nat.ne_of_gt hj, ↓reduceIte, List.getD_eq_getElem?_getD]
  cases hget : L[j - 1]? with
  | none => simp
  | some d => simp only [Option.getD_some]; exact hL d (List.mem_of_getElem? hget)

private lemma nat_coprime_eq_of_mul_eq {a b c d : ℕ} (hab : Nat.Coprime a b)
    (hcd : Nat.Coprime c d) (hb : b ≠ 0) (hd : d ≠ 0) (heq : a * d = c * b) :
    a = c ∧ b = d := by
  have h1 : b ∣ d := hab.symm.dvd_of_dvd_mul_left ⟨c, by linarith⟩
  have h2 : d ∣ b := hcd.symm.dvd_of_dvd_mul_left ⟨a, by linarith⟩
  have hbd : b = d := Nat.dvd_antisymm h1 h2
  subst hbd
  exact ⟨Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hb) heq, rfl⟩

/-! ### Infinite Evaluation and Convergence to `Real.convergent` -/

private noncomputable def cfConv (a : ℕ → ℕ) (n : ℕ) : ℝ :=
  (cfNum a n : ℝ) / (cfDen a n : ℝ)

private lemma cfConv_even_strictMono {a : ℕ → ℕ} (ha : ∀ i, 1 ≤ i → 1 ≤ a i) :
    StrictMono (fun k => cfConv a (2 * k)) := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  have hq0 : (0 : ℝ) < cfDen a (2 * k) := by
    exact_mod_cast one_le_cfDen (a := a) (n := 2 * k) fun j hj _ => ha j hj
  have hq2 : (0 : ℝ) < cfDen a (2 * k + 2) := by
    exact_mod_cast one_le_cfDen (a := a) (n := 2 * k + 2) fun j hj _ => ha j hj
  have ha2 : (0 : ℝ) < a (2 * k + 2) := by exact_mod_cast ha (2 * k + 2) (by omega)
  have hdet : (cfNum a (2 * k + 2) : ℝ) * cfDen a (2 * k) -
      (cfNum a (2 * k) : ℝ) * cfDen a (2 * k + 2) = a (2 * k + 2) := by
    have h0 := cfNum_add_two_mul_cfDen_sub a (2 * k)
    have hpow : (-1 : ℤ) ^ (2 * k) = 1 := by simp [pow_mul]
    rw [hpow, one_mul] at h0; exact_mod_cast h0
  have hsub : cfConv a (2 * (k + 1)) - cfConv a (2 * k) =
      (a (2 * k + 2) : ℝ) / ((cfDen a (2 * k + 2) : ℝ) * cfDen a (2 * k)) := by
    rw [show 2 * (k + 1) = 2 * k + 2 by omega]
    dsimp [cfConv]
    rw [div_sub_div _ _ hq2.ne' hq0.ne']
    congr 1; linear_combination hdet
  have hpos : 0 < (a (2 * k + 2) : ℝ) / ((cfDen a (2 * k + 2) : ℝ) * cfDen a (2 * k)) :=
    div_pos ha2 (mul_pos hq2 hq0)
  linarith

private lemma cfConv_odd_strictAnti {a : ℕ → ℕ} (ha : ∀ i, 1 ≤ i → 1 ≤ a i) :
    StrictAnti (fun k => cfConv a (2 * k + 1)) := by
  refine strictAnti_nat_of_succ_lt fun k => ?_
  have hq1 : (0 : ℝ) < cfDen a (2 * k + 1) := by
    exact_mod_cast one_le_cfDen (a := a) (n := 2 * k + 1) fun j hj _ => ha j hj
  have hq3 : (0 : ℝ) < cfDen a (2 * k + 3) := by
    exact_mod_cast one_le_cfDen (a := a) (n := 2 * k + 3) fun j hj _ => ha j hj
  have ha3 : (0 : ℝ) < a (2 * k + 3) := by exact_mod_cast ha (2 * k + 3) (by omega)
  have hdet : (cfNum a (2 * k + 3) : ℝ) * cfDen a (2 * k + 1) -
      (cfNum a (2 * k + 1) : ℝ) * cfDen a (2 * k + 3) = -(a (2 * k + 3) : ℝ) := by
    have h0 := cfNum_add_two_mul_cfDen_sub a (2 * k + 1)
    have hpow : (-1 : ℤ) ^ (2 * k + 1) = -1 := by simp [pow_add, pow_mul]
    rw [hpow, neg_one_mul] at h0; exact_mod_cast h0
  have hsub : cfConv a (2 * k + 1) - cfConv a (2 * (k + 1) + 1) =
      (a (2 * k + 3) : ℝ) / ((cfDen a (2 * k + 3) : ℝ) * cfDen a (2 * k + 1)) := by
    rw [show 2 * (k + 1) + 1 = 2 * k + 3 by omega]
    dsimp [cfConv]
    rw [div_sub_div _ _ hq1.ne' hq3.ne',
      mul_comm (cfDen a (2 * k + 1) : ℝ) (cfDen a (2 * k + 3) : ℝ)]
    congr 1; linear_combination -hdet
  have hpos : 0 < (a (2 * k + 3) : ℝ) / ((cfDen a (2 * k + 3) : ℝ) * cfDen a (2 * k + 1)) :=
    div_pos ha3 (mul_pos hq3 hq1)
  linarith

private lemma cfConv_even_lt_odd {a : ℕ → ℕ} (ha : ∀ i, 1 ≤ i → 1 ≤ a i) (j k : ℕ) :
    cfConv a (2 * j) < cfConv a (2 * k + 1) := by
  set m := max j k
  have hq0 : (0 : ℝ) < cfDen a (2 * m) := by
    exact_mod_cast one_le_cfDen (a := a) (n := 2 * m) fun i hi _ => ha i hi
  have hq1 : (0 : ℝ) < cfDen a (2 * m + 1) := by
    exact_mod_cast one_le_cfDen (a := a) (n := 2 * m + 1) fun i hi _ => ha i hi
  have hdet : (cfNum a (2 * m + 1) : ℝ) * cfDen a (2 * m) -
      (cfNum a (2 * m) : ℝ) * cfDen a (2 * m + 1) = 1 := by
    have h0 := cfNum_mul_cfDen_sub a (2 * m)
    have hpow : (-1 : ℤ) ^ (2 * m) = 1 := by simp [pow_mul]
    rw [hpow] at h0; exact_mod_cast h0
  have hgap : cfConv a (2 * m + 1) - cfConv a (2 * m) =
      1 / ((cfDen a (2 * m + 1) : ℝ) * cfDen a (2 * m)) := by
    dsimp [cfConv]
    rw [div_sub_div _ _ hq1.ne' hq0.ne']
    congr 1; linear_combination hdet
  have hpos : 0 < 1 / ((cfDen a (2 * m + 1) : ℝ) * cfDen a (2 * m)) := by positivity
  have h1 := (cfConv_even_strictMono ha).monotone (le_max_left j k)
  have h2 := (cfConv_odd_strictAnti ha).antitone (le_max_right j k)
  linarith

private noncomputable def infVal (a : ℕ → ℕ) : ℝ :=
  ⨆ k : ℕ, cfConv a (2 * k)

private lemma cfConv_bounds_and_tendsto {a : ℕ → ℕ} (ha : ∀ i, 1 ≤ i → 1 ≤ a i) :
    Tendsto (cfConv a) atTop (𝓝 (infVal a)) ∧
      (∀ k, cfConv a (2 * k) < infVal a) ∧
      (∀ k, infVal a < cfConv a (2 * k + 1)) := by
  have he := cfConv_even_strictMono ha
  have ho := cfConv_odd_strictAnti ha
  have he_bdd : BddAbove (Set.range fun k => cfConv a (2 * k)) :=
    ⟨cfConv a 1, by rintro _ ⟨k, rfl⟩; exact (cfConv_even_lt_odd ha k 0).le⟩
  have hte : Tendsto (fun k => cfConv a (2 * k)) atTop (𝓝 (infVal a)) :=
    tendsto_atTop_ciSup he.monotone he_bdd
  have hgap_tendsto : Tendsto (fun k => cfConv a (2 * k + 1) - cfConv a (2 * k)) atTop (𝓝 0) := by
    refine squeeze_zero (fun k => sub_nonneg.mpr (cfConv_even_lt_odd ha k k).le) (fun k => ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hq0 : (0 : ℝ) < cfDen a (2 * k) := by
      exact_mod_cast one_le_cfDen (a := a) (n := 2 * k) fun i hi _ => ha i hi
    have hq1 : (0 : ℝ) < cfDen a (2 * k + 1) := by
      exact_mod_cast one_le_cfDen (a := a) (n := 2 * k + 1) fun i hi _ => ha i hi
    have hdet : (cfNum a (2 * k + 1) : ℝ) * cfDen a (2 * k) -
        (cfNum a (2 * k) : ℝ) * cfDen a (2 * k + 1) = 1 := by
      have h0 := cfNum_mul_cfDen_sub a (2 * k)
      have hpow : (-1 : ℤ) ^ (2 * k) = 1 := by simp [pow_mul]
      rw [hpow] at h0; exact_mod_cast h0
    have hsub : cfConv a (2 * k + 1) - cfConv a (2 * k) =
        1 / ((cfDen a (2 * k + 1) : ℝ) * cfDen a (2 * k)) := by
      dsimp [cfConv]
      rw [div_sub_div _ _ hq1.ne' hq0.ne']
      congr 1; linear_combination hdet
    rw [hsub]
    have h1 : (1 : ℝ) ≤ cfDen a (2 * k) := by
      exact_mod_cast one_le_cfDen (a := a) (n := 2 * k) fun i hi _ => ha i hi
    have h2 : (k : ℝ) + 1 ≤ cfDen a (2 * k + 1) := by
      have := le_cfDen (a := a) (n := 2 * k + 1) fun i hi _ => ha i hi
      exact_mod_cast (by omega : k + 1 ≤ cfDen a (2 * k + 1))
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have hto : Tendsto (fun k => cfConv a (2 * k + 1)) atTop (𝓝 (infVal a)) := by
    simpa [add_zero] using hte.add hgap_tendsto
  have h_even_lt : ∀ k, cfConv a (2 * k) < infVal a := fun k =>
    lt_of_lt_of_le (he (Nat.lt_succ_self k)) (le_ciSup he_bdd (k + 1))
  have h_lt_odd : ∀ k, infVal a < cfConv a (2 * k + 1) := fun k => by
    have hle : infVal a ≤ cfConv a (2 * (k + 1) + 1) :=
      le_of_tendsto hto (eventually_atTop.mpr ⟨k + 1, fun j hj => ho.antitone hj⟩)
    exact lt_of_le_of_lt hle (ho (Nat.lt_succ_self k))
  refine ⟨Metric.tendsto_atTop.mpr fun ε hε => ?_, h_even_lt, h_lt_odd⟩
  obtain ⟨Ne, hNe⟩ := Metric.tendsto_atTop.mp hte ε hε
  obtain ⟨No, hNo⟩ := Metric.tendsto_atTop.mp hto ε hε
  refine ⟨2 * max Ne No + 1, fun n hn => ?_⟩
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · exact hNe k (by omega)
  · exact hNo k (by omega)

private lemma infVal_pos_lt_one {a : ℕ → ℕ} (ha : ∀ i, 1 ≤ i → 1 ≤ a i) :
    0 < infVal a ∧ infVal a < 1 := by
  obtain ⟨_, h_even, h_odd⟩ := cfConv_bounds_and_tendsto ha
  have h0 : cfConv a 0 = 0 := by simp [cfConv, cfNum]
  have h1 : cfConv a 1 ≤ 1 := by
    simp only [cfConv, cfNum, cfDen, Nat.cast_one]
    have ha1 : (1 : ℝ) ≤ a 1 := by exact_mod_cast ha 1 le_rfl
    exact div_le_one_of_le₀ ha1 (by positivity)
  exact ⟨h0 ▸ h_even 0, (h_odd 0).trans_le h1⟩

private lemma abs_infVal_sub_cfConv_lt {a : ℕ → ℕ} (ha : ∀ i, 1 ≤ i → 1 ≤ a i) (n : ℕ) :
    |infVal a - cfConv a n| < 1 / ((cfDen a n : ℝ) * cfDen a (n + 1)) := by
  obtain ⟨_, h_even, h_odd⟩ := cfConv_bounds_and_tendsto ha
  have hqn : (0 : ℝ) < cfDen a n := by
    exact_mod_cast one_le_cfDen (a := a) (n := n) fun i hi _ => ha i hi
  have hqn1 : (0 : ℝ) < cfDen a (n + 1) := by
    exact_mod_cast one_le_cfDen (a := a) (n := n + 1) fun i hi _ => ha i hi
  have hdet : (cfNum a (n + 1) : ℝ) * cfDen a n -
      (cfNum a n : ℝ) * cfDen a (n + 1) = (-1 : ℝ) ^ n := by
    exact_mod_cast cfNum_mul_cfDen_sub a n
  have hgap : |cfConv a (n + 1) - cfConv a n| =
      1 / ((cfDen a n : ℝ) * cfDen a (n + 1)) := by
    dsimp [cfConv]
    rw [div_sub_div _ _ hqn1.ne' hqn.ne', show (cfNum a (n + 1) : ℝ) * cfDen a n -
        (cfDen a (n + 1) : ℝ) * cfNum a n = (-1 : ℝ) ^ n by linear_combination hdet,
      abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (mul_pos hqn1 hqn), mul_comm]
  rw [← hgap]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have h1 := h_even k
    have h2 := h_odd k
    rw [abs_of_pos (sub_pos.mpr h1), abs_of_pos (sub_pos.mpr (h1.trans h2))]; linarith
  · have h1 := h_odd k
    have h2 := h_even (k + 1)
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega,
      abs_of_neg (sub_neg.mpr h1), abs_of_neg (sub_neg.mpr (h2.trans h1))]; linarith

private lemma irrational_infVal {a : ℕ → ℕ} (ha : ∀ i, 1 ≤ i → 1 ≤ a i) :
    Irrational (infVal a) := by
  rintro ⟨r, hr⟩
  set n := r.den
  have hden : (0 : ℝ) < r.den := Nat.cast_pos.mpr r.pos
  have hqn : (0 : ℝ) < cfDen a n := by
    exact_mod_cast one_le_cfDen (a := a) (n := n) fun i hi _ => ha i hi
  have hqn1 : (0 : ℝ) < cfDen a (n + 1) := by
    exact_mod_cast one_le_cfDen (a := a) (n := n + 1) fun i hi _ => ha i hi
  obtain ⟨_, h_even, h_odd⟩ := cfConv_bounds_and_tendsto ha
  have hne : infVal a ≠ cfConv a n := by
    rcases Nat.even_or_odd' n with ⟨k, hk | hk⟩
    · rw [hk]; exact (h_even k).ne'
    · rw [hk]; exact (h_odd k).ne
  set m : ℤ := r.num * (cfDen a n : ℤ) - (cfNum a n : ℤ) * (r.den : ℤ)
  have hm_real : (m : ℝ) = ((r.den : ℝ) * cfDen a n) * (infVal a - cfConv a n) := by
    rw [← hr, show (r : ℝ) = (r.num : ℝ) / r.den by exact_mod_cast (Rat.num_div_den r).symm]
    dsimp [cfConv]; push_cast [m]; field_simp [hden.ne', hqn.ne']
  have hm_ge : (1 : ℝ) ≤ |(m : ℝ)| := by
    refine mod_cast Int.one_le_abs fun hm0 => ?_
    have h0 : (m : ℝ) = 0 := by exact_mod_cast hm0
    rw [hm_real, mul_eq_zero] at h0
    exact h0.elim (fun h => (mul_pos hden hqn).ne' h) (sub_ne_zero.mpr hne)
  have hlt : |(m : ℝ)| < (r.den : ℝ) / cfDen a (n + 1) := by
    rw [hm_real, abs_mul, abs_of_pos (mul_pos hden hqn)]
    calc ((r.den : ℝ) * cfDen a n) * |infVal a - cfConv a n|
        < ((r.den : ℝ) * cfDen a n) * (1 / ((cfDen a n : ℝ) * cfDen a (n + 1))) :=
          mul_lt_mul_of_pos_left (abs_infVal_sub_cfConv_lt ha n) (mul_pos hden hqn)
      _ = (r.den : ℝ) / cfDen a (n + 1) := by field_simp [hqn.ne', hqn1.ne']
  have hle : (r.den : ℝ) < cfDen a (n + 1) := by
    have := le_cfDen (a := a) (n := n + 1) fun j hj _ => ha j hj
    exact_mod_cast (by omega : r.den < cfDen a (n + 1))
  linarith [(div_lt_one hqn1).mpr hle]

private lemma infVal_inv_eq_add_shift {a : ℕ → ℕ} (ha : ∀ i, 1 ≤ i → 1 ≤ a i) :
    (infVal a)⁻¹ = (a 1 : ℝ) + infVal (fun i => a (i + 1)) := by
  set a' : ℕ → ℕ := fun i => a (i + 1)
  have ha' : ∀ i, 1 ≤ i → 1 ≤ a' i := fun i hi => ha (i + 1) (by omega)
  have hpos' := (infVal_pos_lt_one ha').1
  have ha1 : (1 : ℝ) ≤ a 1 := by exact_mod_cast ha 1 le_rfl
  have hsum_pos : 0 < (a 1 : ℝ) + infVal a' := by linarith
  have h_tend_lhs : Tendsto (fun n => cfConv a (n + 1)) atTop (𝓝 (infVal a)) :=
    (cfConv_bounds_and_tendsto ha).1.comp (tendsto_add_atTop_nat 1)
  have h_tend_rhs : Tendsto (fun n => ((a 1 : ℝ) + cfConv a' n)⁻¹) atTop
      (𝓝 (((a 1 : ℝ) + infVal a')⁻¹)) :=
    ((tendsto_const_nhds.add (cfConv_bounds_and_tendsto ha').1)).inv₀ hsum_pos.ne'
  have heq : (fun n => cfConv a (n + 1)) = (fun n => ((a 1 : ℝ) + cfConv a' n)⁻¹) := by
    ext n
    have hq' : (0 : ℝ) < cfDen a' n := by
      exact_mod_cast one_le_cfDen (a := a') (n := n) fun j hj _ => ha' j hj
    have hp' : (0 : ℝ) ≤ cfNum a' n := Nat.cast_nonneg _
    have hden_pos : 0 < (a 1 : ℝ) * cfDen a' n + cfNum a' n := by nlinarith
    have hs1 : cfNum a (n + 1) = cfDen a' n := cfNum_succ_shift a n
    have hs2 : cfDen a (n + 1) = a 1 * cfDen a' n + cfNum a' n := cfDen_succ_shift a n
    dsimp only [cfConv]
    rw [hs1, hs2]
    push_cast
    field_simp [hq'.ne', hden_pos.ne']
  rw [heq] at h_tend_lhs
  have hlim := tendsto_nhds_unique h_tend_lhs h_tend_rhs
  rw [hlim, inv_inv]

private lemma convergent_infVal_succ {a : ℕ → ℕ} (ha : ∀ i, 1 ≤ i → 1 ≤ a i) (n : ℕ) :
    (infVal a).convergent (n + 1) =
      ((a 1 : ℚ) + (infVal (fun i => a (i + 1))).convergent n)⁻¹ := by
  set a' : ℕ → ℕ := fun i => a (i + 1)
  have ha' : ∀ i, 1 ≤ i → 1 ≤ a' i := fun i hi => ha (i + 1) (by omega)
  have h01 := infVal_pos_lt_one ha
  have h01' := infVal_pos_lt_one ha'
  have hfl : ⌊infVal a⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨h01.1.le, h01.2⟩
  have hfr : Int.fract (infVal a) = infVal a := Int.fract_eq_self.mpr ⟨h01.1.le, h01.2⟩
  have hfl' : ⌊(a 1 : ℝ) + infVal a'⌋ = (a 1 : ℤ) := by
    rw [Int.floor_eq_iff]; push_cast; exact ⟨by linarith [h01'.1], by linarith [h01'.2]⟩
  have hfr' : Int.fract ((a 1 : ℝ) + infVal a') = infVal a' := by
    rw [Int.fract, hfl']; push_cast; ring
  rw [Real.convergent_succ, hfl, Int.cast_zero, zero_add, hfr, infVal_inv_eq_add_shift ha]
  cases n with
  | zero =>
    rw [Real.convergent_zero, Real.convergent_zero, hfl',
      Int.floor_eq_zero_iff.mpr ⟨h01'.1.le, h01'.2⟩, Int.cast_zero, add_zero]
    simp
  | succ m =>
    have hfl'' : ⌊infVal a'⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨h01'.1.le, h01'.2⟩
    have hfr'' : Int.fract (infVal a') = infVal a' := Int.fract_eq_self.mpr ⟨h01'.1.le, h01'.2⟩
    rw [Real.convergent_succ, Real.convergent_succ, hfl', hfr', hfl'', Int.cast_zero, zero_add,
      hfr'']
    push_cast; rfl

private lemma convergent_infVal (n : ℕ) :
    ∀ a : ℕ → ℕ, (∀ i, 1 ≤ i → 1 ≤ a i) →
      (infVal a).convergent n = (cfNum a n : ℚ) / (cfDen a n : ℚ) := by
  induction n with
  | zero =>
    intro a ha
    have h01 := infVal_pos_lt_one ha
    have hfl : ⌊infVal a⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨h01.1.le, h01.2⟩
    rw [Real.convergent_zero, hfl]; simp [cfNum, cfDen]
  | succ n ih =>
    intro a ha
    set a' : ℕ → ℕ := fun i => a (i + 1)
    have ha' : ∀ i, 1 ≤ i → 1 ≤ a' i := fun i hi => ha (i + 1) (by omega)
    have hs1 : cfNum a (n + 1) = cfDen a' n := cfNum_succ_shift a n
    have hs2 : cfDen a (n + 1) = a 1 * cfDen a' n + cfNum a' n := cfDen_succ_shift a n
    rw [convergent_infVal_succ ha n, ih a' ha', hs1, hs2]
    have hq' : (0 : ℚ) < cfDen a' n := by
      exact_mod_cast one_le_cfDen (a := a') (n := n) fun j hj _ => ha' j hj
    have hden_pos : 0 < (a 1 : ℚ) * cfDen a' n + cfNum a' n := by
      have ha1 : (1 : ℚ) ≤ a 1 := by exact_mod_cast ha 1 le_rfl
      have hp' : (0 : ℚ) ≤ cfNum a' n := Nat.cast_nonneg _
      nlinarith
    push_cast
    field_simp [hq'.ne', hden_pos.ne']

private lemma convergent_infVal_num {a : ℕ → ℕ} (ha : ∀ i, 1 ≤ i → 1 ≤ a i) (n : ℕ) :
    ((infVal a).convergent n).num = (cfNum a n : ℤ) := by
  rw [convergent_infVal n a ha]
  have hq : (0 : ℤ) < cfDen a n := by
    exact_mod_cast one_le_cfDen (a := a) (n := n) fun j hj _ => ha j hj
  have hcop : Nat.Coprime (cfNum a n : ℤ).natAbs (cfDen a n : ℤ).natAbs := by
    simpa using coprime_cfNum_cfDen a n
  have hdiv : (cfNum a n : ℚ) / (cfDen a n : ℚ) =
      ((cfNum a n : ℤ) : ℚ) / ((cfDen a n : ℤ) : ℚ) := by push_cast; rfl
  rw [hdiv]
  exact Rat.num_div_eq_of_coprime hq hcop

private lemma convergent_infVal_den {a : ℕ → ℕ} (ha : ∀ i, 1 ≤ i → 1 ≤ a i) (n : ℕ) :
    ((infVal a).convergent n).den = cfDen a n := by
  rw [convergent_infVal n a ha]
  have hq : (0 : ℤ) < cfDen a n := by
    exact_mod_cast one_le_cfDen (a := a) (n := n) fun j hj _ => ha j hj
  have hcop : Nat.Coprime (cfNum a n : ℤ).natAbs (cfDen a n : ℤ).natAbs := by
    simpa using coprime_cfNum_cfDen a n
  have hdiv : (cfNum a n : ℚ) / (cfDen a n : ℚ) =
      ((cfNum a n : ℤ) : ℚ) / ((cfDen a n : ℤ) : ℚ) := by push_cast; rfl
  rw [hdiv]
  simpa using Rat.den_div_eq_of_coprime hq hcop

/-! ### Recursive Prefix Extension and Existence Theorem -/

private lemma foldCFList_pos {L : List ℕ} (hL : ∀ d ∈ L, 1 ≤ d) {t : ℚ} (ht : 0 < t) :
    0 < foldCFList L t := by
  induction L with
  | nil => simpa [foldCFList] using ht
  | cons d rest ih =>
    have hd : (1 : ℚ) ≤ d := by exact_mod_cast hL d List.mem_cons_self
    have hrest := ih fun x hx => hL x (List.mem_cons_of_mem d hx)
    change 0 < ((d : ℚ) + foldCFList rest t)⁻¹
    positivity

private lemma exists_smooth_extension (L : List ℕ) (hL : ∀ d ∈ L, 1 ≤ d) :
    ∃ E : List ℕ, E ≠ [] ∧ (∀ d ∈ E, 1 ≤ d) ∧
      ∃ n : ℕ, L.length < n ∧ n + 1 = (L ++ E).length ∧
        cfNum (listToSeq (L ++ E)) n * cfDen (listToSeq (L ++ E)) n *
          cfDen (listToSeq (L ++ E)) (n + 1) ∈ Nat.factoredNumbers ({2, 3} : Finset ℕ) := by
  set m : ℕ := L.length
  set a₁ : ℕ → ℕ := listToSeq L
  have ha₁ : ∀ j, 1 ≤ j → j ≤ m → 1 ≤ a₁ j := listToSeq_pos hL
  have hL_pre : L = prefixList a₁ m := (prefixList_listToSeq L).symm
  set y₀ : ℚ := foldCFList L (1 / 3)
  set y₁ : ℚ := foldCFList L (2 / 3)
  have hy₀_eq : y₀ = ((cfNum a₁ m : ℚ) + (1 / 3 : ℚ) * (cfNumPrev a₁ m : ℚ)) /
      ((cfDen a₁ m : ℚ) + (1 / 3 : ℚ) * (cfDenPrev a₁ m : ℚ)) := by
    dsimp [y₀]; rw [hL_pre]; exact foldCFList_prefixList a₁ m (1 / 3) ha₁ (by norm_num)
  have hy₁_eq : y₁ = ((cfNum a₁ m : ℚ) + (2 / 3 : ℚ) * (cfNumPrev a₁ m : ℚ)) /
      ((cfDen a₁ m : ℚ) + (2 / 3 : ℚ) * (cfDenPrev a₁ m : ℚ)) := by
    dsimp [y₁]; rw [hL_pre]; exact foldCFList_prefixList a₁ m (2 / 3) ha₁ (by norm_num)
  have hy₀_pos : 0 < y₀ := foldCFList_pos hL (by norm_num)
  have hy₁_pos : 0 < y₁ := foldCFList_pos hL (by norm_num)
  have hy_ne : y₀ ≠ y₁ := by
    have hd0 : (cfDen a₁ m : ℚ) + (1 / 3 : ℚ) * (cfDenPrev a₁ m : ℚ) ≠ 0 := by
      have : (0 : ℚ) < cfDen a₁ m := by exact_mod_cast one_le_cfDen ha₁
      positivity
    have hd1 : (cfDen a₁ m : ℚ) + (2 / 3 : ℚ) * (cfDenPrev a₁ m : ℚ) ≠ 0 := by
      have : (0 : ℚ) < cfDen a₁ m := by exact_mod_cast one_le_cfDen ha₁
      positivity
    have hcas : (cfNum a₁ m : ℚ) * (cfDenPrev a₁ m : ℚ) -
        (cfNumPrev a₁ m : ℚ) * (cfDen a₁ m : ℚ) = -((-1 : ℚ) ^ m) := by
      exact_mod_cast cfNum_mul_cfDenPrev_sub a₁ m
    intro heq
    rw [hy₀_eq, hy₁_eq, div_eq_div_iff hd0 hd1] at heq
    have hdiff : ((-1 : ℚ) ^ m) * (1 / 3 : ℚ) = 0 := by
      linear_combination -heq + (1 / 3 : ℚ) * hcas
    have hpow_ne : ((-1 : ℚ) ^ m) ≠ 0 := pow_ne_zero m (by norm_num)
    exact hpow_ne (by linarith)
  set lo : ℚ := min y₀ y₁
  set hi : ℚ := max y₀ y₁
  have hlo_pos : (0 : ℝ) < (lo : ℝ) := by exact_mod_cast lt_min hy₀_pos hy₁_pos
  have hlo_lt_hi : (lo : ℝ) < (hi : ℝ) := by exact_mod_cast (min_lt_max.mpr hy_ne)
  obtain ⟨u, v, hu, hv, hr_lo, hr_hi⟩ := dense_two_pow_div_three_pow hlo_pos hlo_lt_hi
  set r : ℚ := (2 : ℚ) ^ u / (3 : ℚ) ^ v
  have hr_cast : (r : ℝ) = (2 : ℝ) ^ u / (3 : ℝ) ^ v := by push_cast [r]; rfl
  have hr_between : lo < r ∧ r < hi := by
    rw [← hr_cast] at hr_lo hr_hi
    exact ⟨by exact_mod_cast hr_lo, by exact_mod_cast hr_hi⟩
  set p : ℚ := (cfNum a₁ m : ℚ)
  set p' : ℚ := (cfNumPrev a₁ m : ℚ)
  set q : ℚ := (cfDen a₁ m : ℚ)
  set q' : ℚ := (cfDenPrev a₁ m : ℚ)
  set t : ℚ := (r * q - p) / (p' - r * q')
  have ht_bounds : p' - r * q' ≠ 0 ∧ (1 / 3 : ℚ) < t ∧ t < (2 / 3 : ℚ) := by
    have hq_pos : 0 < q := by dsimp [q]; exact_mod_cast one_le_cfDen ha₁
    have hqp_nn : 0 ≤ q' := Nat.cast_nonneg _
    have hd0 : 0 < q + (1 / 3 : ℚ) * q' := by positivity
    have hd1 : 0 < q + (2 / 3 : ℚ) * q' := by positivity
    rcases lt_or_gt_of_ne hy_ne with hlt | hgt
    · have h0 : y₀ < r := by simpa [lo, min_eq_left hlt.le] using hr_between.1
      have h1 : r < y₁ := by simpa [hi, max_eq_right hlt.le] using hr_between.2
      rw [hy₀_eq, div_lt_iff₀ hd0] at h0
      rw [hy₁_eq, lt_div_iff₀ hd1] at h1
      have hden_pos : 0 < p' - r * q' := by dsimp [p, p', q, q'] at *; linarith
      refine ⟨hden_pos.ne', ?_, ?_⟩
      · rw [lt_div_iff₀ hden_pos]; dsimp [p, p', q, q'] at *; linarith
      · rw [div_lt_iff₀ hden_pos]; dsimp [p, p', q, q'] at *; linarith
    · have h0 : y₁ < r := by simpa [lo, min_eq_right hgt.le] using hr_between.1
      have h1 : r < y₀ := by simpa [hi, max_eq_left hgt.le] using hr_between.2
      rw [hy₁_eq, div_lt_iff₀ hd1] at h0
      rw [hy₀_eq, lt_div_iff₀ hd0] at h1
      have hden_neg : p' - r * q' < 0 := by dsimp [p, p', q, q'] at *; linarith
      refine ⟨hden_neg.ne, ?_, ?_⟩
      · rw [lt_div_iff_of_neg hden_neg]; dsimp [p, p', q, q'] at *; linarith
      · rw [div_lt_iff_of_neg hden_neg]; dsimp [p, p', q, q'] at *; linarith
  have ht0 : 0 < t := lt_trans (by norm_num) ht_bounds.2.1
  have ht1 : t < 1 := lt_trans ht_bounds.2.2 (by norm_num)
  have hfold_t : foldCFList L t = r := by
    rw [hL_pre, foldCFList_prefixList a₁ m t ha₁ ht0.le]
    have hq_pos : 0 < q := by dsimp [q]; exact_mod_cast one_le_cfDen ha₁
    have hqt_pos : 0 < q + t * q' := by dsimp [q, q']; positivity
    rw [div_eq_iff hqt_pos.ne']
    have ht_mul : t * (p' - r * q') = r * q - p := div_mul_cancel₀ _ ht_bounds.1
    dsimp [p, p', q, q'] at *; linarith
  obtain ⟨L₂, hL₂_ne, hL₂_pos, hL₂_eq⟩ := exists_cfList_of_rat_Ioo t ht0 ht1
  set L₁₂ : List ℕ := L ++ L₂
  set n : ℕ := L₁₂.length
  have hn_gt : m < n := by
    have hlen2 : 0 < L₂.length := List.length_pos_of_ne_nil hL₂_ne
    simp only [n, L₁₂, List.length_append, m]; omega
  have hL₁₂_pos : ∀ d ∈ L₁₂, 1 ≤ d := fun d hd =>
    (List.mem_append.mp hd).elim (hL d) (hL₂_pos d)
  set a₁₂ : ℕ → ℕ := listToSeq L₁₂
  have ha₁₂ : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a₁₂ j := listToSeq_pos hL₁₂_pos
  have hfold_L₁₂ : foldCFList L₁₂ 0 = r := by
    dsimp only [foldCFList]
    dsimp only [L₁₂]
    rw [List.foldr_append]
    exact (congrArg (foldCFList L) hL₂_eq).trans hfold_t
  have hconv_L₁₂ : (cfNum a₁₂ n : ℚ) / (cfDen a₁₂ n : ℚ) = r := by
    have h1 := foldCFList_prefixList a₁₂ n 0 ha₁₂ le_rfl
    rw [prefixList_listToSeq L₁₂] at h1
    simpa [hfold_L₁₂] using h1.symm
  have hcop_23 : Nat.Coprime (2 ^ u) (3 ^ v) := (by decide : Nat.Coprime 2 3).pow u v
  have hden_a₁₂ : cfDen a₁₂ n ≠ 0 := by have := one_le_cfDen ha₁₂; omega
  have hden_3v : 3 ^ v ≠ 0 := pow_ne_zero v (by decide)
  have hmul_eq : cfNum a₁₂ n * 3 ^ v = 2 ^ u * cfDen a₁₂ n := by
    have hq_eq : (cfNum a₁₂ n : ℚ) / (cfDen a₁₂ n : ℚ) =
        ((2 ^ u : ℕ) : ℚ) / ((3 ^ v : ℕ) : ℚ) := by simpa [r] using hconv_L₁₂
    have hd1 : (cfDen a₁₂ n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hden_a₁₂
    have hd2 : ((3 ^ v : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hden_3v
    rw [div_eq_div_iff hd1 hd2] at hq_eq
    exact_mod_cast hq_eq
  obtain ⟨hp_eq, hq_eq⟩ := nat_coprime_eq_of_mul_eq (coprime_cfNum_cfDen a₁₂ n) hcop_23
    hden_a₁₂ hden_3v hmul_eq
  have hn1 : 1 ≤ n := by omega
  have hcop_prev : Nat.Coprime (cfDen a₁₂ (n - 1)) 3 := by
    have h1 : Nat.Coprime (cfDen a₁₂ (n - 1)) (cfDen a₁₂ n) := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hn1
      rw [hk, Nat.add_sub_cancel]
      exact coprime_cfDen_succ a₁₂ k
    rw [hq_eq] at h1
    exact h1.coprime_dvd_right (dvd_pow_self 3 (by omega))
  obtain ⟨w, hw_ge, hw_mod⟩ :=
    exists_two_pow_modEq_three_pow hv hcop_prev (cfDen a₁₂ (n - 1) + 3 ^ v)
  have hlt_pow : cfDen a₁₂ (n - 1) + 3 ^ v < 2 ^ w :=
    lt_of_le_of_lt hw_ge (Nat.lt_pow_self (by decide : 1 < 2))
  have hdvd_diff : 3 ^ v ∣ 2 ^ w - cfDen a₁₂ (n - 1) :=
    (Nat.modEq_iff_dvd' (by omega)).mp hw_mod.symm
  set d_next : ℕ := (2 ^ w - cfDen a₁₂ (n - 1)) / 3 ^ v
  have hd_next_ge : 1 ≤ d_next := by
    rw [Nat.le_div_iff_mul_le (by positivity), one_mul]; omega
  have hd_next_mul : d_next * 3 ^ v + cfDen a₁₂ (n - 1) = 2 ^ w := by
    rw [Nat.div_mul_cancel hdvd_diff]; omega
  refine ⟨L₂ ++ [d_next], by simp, fun d hd => ?_, n, hn_gt, ?_, ?_⟩
  · rcases List.mem_append.mp hd with h1 | h2
    · exact hL₂_pos d h1
    · simp only [List.mem_singleton] at h2; subst h2; exact hd_next_ge
  · simp [n, L₁₂, List.length_append, Nat.add_assoc]
  · set L' := L ++ (L₂ ++ [d_next])
    set a' : ℕ → ℕ := listToSeq L'
    have hL'_eq : L' = L₁₂ ++ [d_next] := by simp [L', L₁₂, List.append_assoc]
    have hag : ∀ j, 1 ≤ j → j ≤ n → a' j = a₁₂ j := fun j hj1 hj2 => by
      simp only [a', a₁₂, listToSeq, Nat.ne_of_gt hj1, ↓reduceIte, hL'_eq,
        List.getD_eq_getElem?_getD]
      have hidx : j - 1 < L₁₂.length := by omega
      rw [List.getElem?_append_left hidx]
    have ha'_next : a' (n + 1) = d_next := by
      simp only [a', listToSeq, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hL'_eq,
        List.getD_eq_getElem?_getD, show n = L₁₂.length from rfl]
      rw [List.getElem?_append_right le_rfl, Nat.sub_self]; simp
    have hp'_eq : cfNum a' n = 2 ^ u := by rw [cfNum_congr hag, hp_eq]
    have hq'_eq : cfDen a' n = 3 ^ v := by rw [cfDen_congr hag, hq_eq]
    have hq'_succ : cfDen a' (n + 1) = 2 ^ w := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hn1
      have hrec : cfDen a' (n + 1) = a' (n + 1) * cfDen a' n + cfDen a' (n - 1) := by
        rw [hk, Nat.add_sub_cancel]; rfl
      rw [hrec, ha'_next, hq'_eq, cfDen_congr (fun j h1 h2 => hag j h1 (by omega)), hd_next_mul]
    rw [hp'_eq, hq'_eq, hq'_succ, show 2 ^ u * 3 ^ v * 2 ^ w = 2 ^ (u + w) * 3 ^ v by
      rw [pow_add]; ring]
    refine ⟨mul_ne_zero (pow_ne_zero _ (by decide)) (pow_ne_zero _ (by decide)), fun p hp => ?_⟩
    rcases (Nat.mem_primeFactorsList (mul_ne_zero (pow_ne_zero _ (by decide))
        (pow_ne_zero _ (by decide)))).mp hp with ⟨hp_prime, hp_dvd⟩
    rcases hp_prime.dvd_mul.mp hp_dvd with hp2 | hp3
    · have : p = 2 := (Nat.prime_dvd_prime_iff_eq hp_prime (by decide : Nat.Prime 2)).mp
        (hp_prime.dvd_of_dvd_pow hp2)
      simp [this]
    · have : p = 3 := (Nat.prime_dvd_prime_iff_eq hp_prime (by decide : Nat.Prime 3)).mp
        (hp_prime.dvd_of_dvd_pow hp3)
      simp [this]

private noncomputable def smoothExtensionStep (P : { L : List ℕ // ∀ d ∈ L, 1 ≤ d }) :
    { Q : { L : List ℕ // ∀ d ∈ L, 1 ≤ d } //
      P.1 <+: Q.1 ∧
      ∃ n : ℕ, P.1.length < n ∧ n + 1 = Q.1.length ∧
        cfNum (listToSeq Q.1) n * cfDen (listToSeq Q.1) n * cfDen (listToSeq Q.1) (n + 1) ∈
          Nat.factoredNumbers ({2, 3} : Finset ℕ) } := by
  classical
  have hex := exists_smooth_extension P.1 P.2
  set E := Classical.choose hex
  have hE := Classical.choose_spec hex
  have hL'_pos : ∀ d ∈ P.1 ++ E, 1 ≤ d := fun d hd =>
    (List.mem_append.mp hd).elim (P.2 d) (hE.2.1 d)
  exact ⟨⟨P.1 ++ E, hL'_pos⟩, List.prefix_append P.1 E, hE.2.2⟩

private noncomputable def smoothStage : ℕ → { L : List ℕ // ∀ d ∈ L, 1 ≤ d }
  | 0 => ⟨[], fun _ h => by cases h⟩
  | k + 1 => (smoothExtensionStep (smoothStage k)).1

private lemma smoothStage_prefix_step (k : ℕ) : (smoothStage k).1 <+: (smoothStage (k + 1)).1 :=
  (smoothExtensionStep (smoothStage k)).2.1

private lemma smoothStage_prefix_mono {j k : ℕ} (hjk : j ≤ k) :
    (smoothStage j).1 <+: (smoothStage k).1 := by
  induction hjk with
  | refl => exact List.prefix_rfl
  | step _ ih => exact ih.trans (smoothStage_prefix_step _)

private lemma length_le_smoothStage (k : ℕ) : k ≤ (smoothStage k).1.length := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨n, hn_lt, hn_eq, _⟩ := (smoothExtensionStep (smoothStage k)).2.2
    rw [smoothStage]
    omega

private noncomputable def smoothInfSeq : ℕ → ℕ :=
  fun i => if i = 0 then 0 else (smoothStage i).1.getD (i - 1) 1

private lemma one_le_smoothInfSeq (i : ℕ) (hi : 1 ≤ i) : 1 ≤ smoothInfSeq i := by
  simp only [smoothInfSeq, Nat.ne_of_gt hi, ↓reduceIte, List.getD_eq_getElem?_getD]
  cases hget : (smoothStage i).1[i - 1]? with
  | none => simp
  | some d => simp only [Option.getD_some]; exact (smoothStage i).2 d (List.mem_of_getElem? hget)

private lemma smoothInfSeq_eq_listToSeq (k j : ℕ) (hj1 : 1 ≤ j)
    (hjk : j ≤ (smoothStage k).1.length) :
    smoothInfSeq j = listToSeq (smoothStage k).1 j := by
  simp only [smoothInfSeq, listToSeq, Nat.ne_of_gt hj1, ↓reduceIte, List.getD_eq_getElem?_getD]
  have hlen_j : j - 1 < (smoothStage j).1.length := by
    have := length_le_smoothStage j; omega
  have hlen_k : j - 1 < (smoothStage k).1.length := by omega
  rcases le_or_gt j k with hle | hgt
  · obtain ⟨t, ht⟩ := smoothStage_prefix_mono hle
    rw [← ht, List.getElem?_append_left hlen_j]
  · obtain ⟨t, ht⟩ := smoothStage_prefix_mono hgt.le
    rw [← ht, List.getElem?_append_left hlen_k]

/-- Equivalence between `3`-smooth numbers (`Nat.smoothNumbers 4`, i.e., prime factors strictly
less than `4`) and `{2, 3}`-factored numbers (`Nat.factoredNumbers {2, 3}`). -/
theorem smoothNumbers_four_eq_factoredNumbers :
    Nat.smoothNumbers 4 = Nat.factoredNumbers ({2, 3} : Finset ℕ) := by
  rw [Nat.smoothNumbers_eq_factoredNumbers]
  have hr4 : Finset.range 4 = insert 0 (insert 1 ({2, 3} : Finset ℕ)) := by decide
  rw [hr4, Nat.factoredNumbers_insert _ Nat.not_prime_zero,
    Nat.factoredNumbers_insert _ Nat.not_prime_one]

/-- **Non-vacuity of the smooth-convergent hypothesis**: there exists an irrational real number
$\xi$ such that $|p_n| q_n q_{n+1}$ is $\{2, 3\}$-smooth for infinitely many $n$, where
$p_n / q_n$ denotes the $n$-th convergent of $\xi$. -/
theorem exists_irrational_infinite_smooth_convergents :
    ∃ ξ : ℝ, Irrational ξ ∧
      {n : ℕ | ((ξ.convergent n).num * ((ξ.convergent n).den : ℤ) *
        ((ξ.convergent (n + 1)).den : ℤ)).natAbs ∈
          Nat.factoredNumbers ({2, 3} : Finset ℕ)}.Infinite := by
  refine ⟨infVal smoothInfSeq, irrational_infVal one_le_smoothInfSeq, ?_⟩
  refine Set.infinite_of_forall_exists_gt fun N => ?_
  obtain ⟨n, hn_lt, hn_eq, hn_smooth⟩ := (smoothExtensionStep (smoothStage N)).2.2
  have hN_le : N ≤ (smoothStage N).1.length := length_le_smoothStage N
  have hn_gt : N < n := lt_of_le_of_lt hN_le hn_lt
  have hlen : n + 1 = (smoothStage (N + 1)).1.length := hn_eq
  have hag : ∀ j, 1 ≤ j → j ≤ n + 1 →
      smoothInfSeq j = listToSeq (smoothStage (N + 1)).1 j := fun j hj1 hj2 =>
    smoothInfSeq_eq_listToSeq (N + 1) j hj1 (hlen ▸ hj2)
  have hp_eq : ((infVal smoothInfSeq).convergent n).num =
      (cfNum (listToSeq (smoothStage (N + 1)).1) n : ℤ) := by
    rw [convergent_infVal_num one_le_smoothInfSeq n,
      cfNum_congr fun j h1 h2 => hag j h1 (by omega)]
  have hq_eq : ((infVal smoothInfSeq).convergent n).den =
      cfDen (listToSeq (smoothStage (N + 1)).1) n := by
    rw [convergent_infVal_den one_le_smoothInfSeq n,
      cfDen_congr fun j h1 h2 => hag j h1 (by omega)]
  have hq1_eq : ((infVal smoothInfSeq).convergent (n + 1)).den =
      cfDen (listToSeq (smoothStage (N + 1)).1) (n + 1) := by
    rw [convergent_infVal_den one_le_smoothInfSeq (n + 1), cfDen_congr hag]
  refine ⟨n, ?_, hn_gt⟩
  change (((infVal smoothInfSeq).convergent n).num *
      (((infVal smoothInfSeq).convergent n).den : ℤ) *
      (((infVal smoothInfSeq).convergent (n + 1)).den : ℤ)).natAbs ∈
    Nat.factoredNumbers ({2, 3} : Finset ℕ)
  rw [hp_eq, hq_eq, hq1_eq]
  norm_cast

/-- Companion statement of non-vacuity expressed in terms of `Nat.smoothNumbers 4` ($3$-smooth
numbers, i.e., positive integers whose prime divisors are at most $3$). -/
theorem exists_irrational_infinite_three_smooth_convergents :
    ∃ ξ : ℝ, Irrational ξ ∧
      {n : ℕ | ((ξ.convergent n).num * ((ξ.convergent n).den : ℤ) *
        ((ξ.convergent (n + 1)).den : ℤ)).natAbs ∈ Nat.smoothNumbers 4}.Infinite := by
  simpa only [smoothNumbers_four_eq_factoredNumbers] using
    exists_irrational_infinite_smooth_convergents

/-- **Joint non-vacuity of the main theorem**: on $S = \{2, 3\}$, the constructed $3$-smooth
irrational number $\xi$ and its infinite smooth-convergent index set $\mathcal{N}$ simultaneously
satisfy every hypothesis and quantitative/Liouville conclusion of `main_theorem`. -/
theorem main_theorem_nonvacuous :
    ∃ c : ℝ, 0 < c ∧
      ∃ (ξ : ℝ), Irrational ξ ∧
      ∃ (𝒩 : Set ℕ), 𝒩.Infinite ∧
        (∀ n ∈ 𝒩, ((ξ.convergent n).num * ((ξ.convergent n).den : ℤ) *
          ((ξ.convergent (n + 1)).den : ℤ)).natAbs ∈
            Nat.factoredNumbers ({2, 3} : Finset ℕ)) ∧
        (∃ C : ℝ, 0 < C ∧ ∀ n ∈ 𝒩, 2 ≤ n →
          C * ((ξ.convergent n).den : ℝ) ^ c ≤
            Real.log ((ξ.convergent (n + 1)).den : ℝ) ∧
          |((ξ.convergent n).den : ℝ) * ξ - ((ξ.convergent n).num : ℝ)| <
            Real.exp (-C * ((ξ.convergent n).den : ℝ) ^ c)) ∧
        Liouville ξ := by
  have hS : ∀ p ∈ ({2, 3} : Finset ℕ), p.Prime := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> decide
  obtain ⟨c, hc_pos, hmain⟩ := main_theorem ({2, 3} : Finset ℕ) hS
  obtain ⟨ξ, hξ, hInf⟩ := exists_irrational_infinite_smooth_convergents
  set 𝒩 : Set ℕ :=
    {n : ℕ | ((ξ.convergent n).num * ((ξ.convergent n).den : ℤ) *
      ((ξ.convergent (n + 1)).den : ℤ)).natAbs ∈
        Nat.factoredNumbers ({2, 3} : Finset ℕ)}
  have hSmooth : ∀ n ∈ 𝒩, ((ξ.convergent n).num * ((ξ.convergent n).den : ℤ) *
      ((ξ.convergent (n + 1)).den : ℤ)).natAbs ∈
        Nat.factoredNumbers ({2, 3} : Finset ℕ) := fun _ hn => hn
  obtain ⟨hQuant, hLiou⟩ := hmain ξ hξ 𝒩 hInf hSmooth
  exact ⟨c, hc_pos, ξ, hξ, 𝒩, hInf, hSmooth, hQuant, hLiou⟩

end ContinuedFractionConstruction

end Papers.arxiv_2608_26455
