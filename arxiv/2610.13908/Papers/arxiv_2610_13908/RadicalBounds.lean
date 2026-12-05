module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benoit Cloitre, "Counting with Hiccup
   Sequences", arXiv:2610.13908, https://arxiv.org/abs/2610.13908v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13908.Basic

/-!
# Radical Formulas and Error Bounds for Hiccup Sequences

This module formalizes the radical closed formulas and explicit error bounds for standard
$(0, q + 2, 1, 2)$-hiccup sequences from Sections 2.2 and 2.3 of Benoît Cloitre,
*Counting with Hiccup Sequences* (`arXiv:2610.13908v1`).

For $1 \le q \le 7$ and $n \ge 1$, the residue dependence in the block decomposition of the
complement counting function $C_q(n)$ and sequence $a_q(n)$ disappears after rounding, yielding the
radical identities
$$C_q(n) = \left\lceil \sqrt{2 q n} - \frac{q}{2} \right\rceil
  = \left\lfloor \frac{2 - q + \sqrt{q^2 + 8 q (n - 1)}}{2} \right\rfloor, \qquad
  a_q(n) = \left\lceil \bigl(\sqrt{n} + \sqrt{q / 2}\bigr)^2 \right\rceil.$$
For every $q \ge 8$, both radical formulas for $C_q(n)$ fail for some $n \ge 1$: the ceiling
expression fails at $n = 1$, while the floor expression first fails at $n = 4$ when $q = 8$ and at
$n = 3$ when $q \ge 9$. At the threshold $q = 8$, the ceiling formula for $a_8(n)$ holds after
adding $1$ precisely when $n$ is an odd square. Specializing to $q = 1$ and $q = 2$ recovers the
OEIS closed forms for $a_1$ and $a_2$.

Writing $a_q(n) = n + \sqrt{2 q n} + q / 2 + \theta_q(n)$ for $q, n \ge 1$, we establish the sharp
two-sided bounds
$$0 \le \theta_q(n)
  \le 1 + \sqrt{2 q n + \frac{q (q - 8)}{4}} - \sqrt{2 q n}
  \le 1 + \frac{\max\{0, q (q - 8)\}}{8 \sqrt{2 q n}},$$
giving $0 \le \theta_q(n) < 1$ for $1 \le q \le 7$ and $0 \le \theta_8(n) \le 1$, with $\theta_8$
attaining $0$ at every positive even square and $1$ at every odd square.

## Main declarations

* `HiccupSequence.intCast_hiccupComplCount_eq_ceil_sqrt`,
  `HiccupSequence.intCast_hiccupComplCount_eq_floor_sqrt`,
  `HiccupSequence.intCast_stdHiccupSeq_eq_ceil_add_sqrt_sq`: radical closed formulas for $C_q(n)$
  and $a_q(n)$ when $1 \le q \le 7$ and $n \ge 1$.
* `HiccupSequence.intCast_hiccupComplCount_one_ne_ceil_sqrt`,
  `HiccupSequence.exists_hiccupComplCount_ne_ceil_sqrt`,
  `HiccupSequence.exists_stdHiccupSeq_ne_ceil_add_sqrt_sq`,
  `HiccupSequence.intCast_hiccupComplCount_eight_eq_floor_sqrt_of_lt_four`,
  `HiccupSequence.intCast_hiccupComplCount_eight_four_ne_floor_sqrt`,
  `HiccupSequence.intCast_hiccupComplCount_eq_floor_sqrt_of_lt_three`,
  `HiccupSequence.intCast_hiccupComplCount_three_ne_floor_sqrt`,
  `HiccupSequence.exists_hiccupComplCount_ne_floor_sqrt`: sharpness of $q \le 7$ and first failure
  indices for every $q \ge 8$.
* `HiccupSequence.intCast_hiccupComplCount_eight_eq`,
  `HiccupSequence.intCast_stdHiccupSeq_eight_eq`: odd-square corrected ceiling formulas for
  $C_8(n)$ and $a_8(n)$.
* `HiccupSequence.intCast_stdHiccupSeq_one_eq_round`,
  `HiccupSequence.intCast_stdHiccupSeq_two_eq_ceil_one_add_sqrt_sq`,
  `HiccupSequence.intCast_stdHiccupSeq_two_eq_add_ceil_two_mul_sqrt`,
  `HiccupSequence.intCast_stdHiccupSeq_two_eq_add_floor_sqrt`: closed-form specializations for
  $a_1$ and $a_2$.
* `HiccupSequence.hiccupError`, `HiccupSequence.cast_stdHiccupSeq_eq_add_hiccupError`,
  `HiccupSequence.hiccupError_eq_complCount_sub`: the radical remainder term $\theta_q(n)$ and its
  identifications with $a_q(n)$ and $C_q(n)$.
* `HiccupSequence.hiccupError_nonneg`, `HiccupSequence.hiccupError_le_one_add_sqrt_sub_sqrt`,
  `HiccupSequence.one_add_sqrt_sub_sqrt_le_one_add_max_div`,
  `HiccupSequence.hiccupError_le_one_add_max_div`, `HiccupSequence.hiccupError_lt_one`,
  `HiccupSequence.hiccupError_eight_le_one`,
  `HiccupSequence.abs_stdHiccupSeq_sub_add_sqrt_le`: explicit lower, upper, and uniform $O_q(1)$
  bounds on $\theta_q(n)$ and $a_q(n) - (n + \sqrt{2 q n})$.
* `HiccupSequence.hiccupError_eight_even_sq`, `HiccupSequence.hiccupError_eight_odd_sq`,
  `HiccupSequence.infinite_hiccupError_eight_eq_zero`,
  `HiccupSequence.infinite_hiccupError_eight_eq_one`: attainment of the endpoints $0$ and $1$ by
  $\theta_8(n)$ infinitely often.

## Source correspondence

* Section 2.2:
  `HiccupSequence.intCast_hiccupComplCount_eq_ceil_sqrt`,
  `HiccupSequence.intCast_hiccupComplCount_eq_floor_sqrt`,
  `HiccupSequence.intCast_stdHiccupSeq_eq_ceil_add_sqrt_sq`,
  `HiccupSequence.intCast_hiccupComplCount_one_ne_ceil_sqrt`,
  `HiccupSequence.exists_hiccupComplCount_ne_ceil_sqrt`,
  `HiccupSequence.exists_stdHiccupSeq_ne_ceil_add_sqrt_sq`,
  `HiccupSequence.intCast_hiccupComplCount_eight_eq_floor_sqrt_of_lt_four`,
  `HiccupSequence.intCast_hiccupComplCount_eight_four_ne_floor_sqrt`,
  `HiccupSequence.intCast_hiccupComplCount_eq_floor_sqrt_of_lt_three`,
  `HiccupSequence.intCast_hiccupComplCount_three_ne_floor_sqrt`,
  `HiccupSequence.exists_hiccupComplCount_ne_floor_sqrt`.
* Section 2.2:
  `HiccupSequence.intCast_hiccupComplCount_eight_eq`,
  `HiccupSequence.intCast_stdHiccupSeq_eight_eq`.
* Section 2.2 (OEIS specializations for $q = 1, 2$):
  `HiccupSequence.intCast_stdHiccupSeq_one_eq_round`,
  `HiccupSequence.intCast_stdHiccupSeq_two_eq_ceil_one_add_sqrt_sq`,
  `HiccupSequence.intCast_stdHiccupSeq_two_eq_add_ceil_two_mul_sqrt`,
  `HiccupSequence.intCast_stdHiccupSeq_two_eq_add_floor_sqrt`.
* Section 2.3 (error term $\theta_q(n)$ and error bounds):
  `HiccupSequence.hiccupError`, `HiccupSequence.cast_stdHiccupSeq_eq_add_hiccupError`,
  `HiccupSequence.hiccupError_eq_complCount_sub`, `HiccupSequence.hiccupError_nonneg`,
  `HiccupSequence.hiccupError_le_one_add_sqrt_sub_sqrt`,
  `HiccupSequence.one_add_sqrt_sub_sqrt_le_one_add_max_div`,
  `HiccupSequence.hiccupError_le_one_add_max_div`, `HiccupSequence.hiccupError_lt_one`,
  `HiccupSequence.hiccupError_eight_le_one`, `HiccupSequence.hiccupError_eight_even_sq`,
  `HiccupSequence.hiccupError_eight_odd_sq`, `HiccupSequence.infinite_hiccupError_eight_eq_zero`,
  `HiccupSequence.infinite_hiccupError_eight_eq_one`,
  `HiccupSequence.abs_stdHiccupSeq_sub_add_sqrt_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace HiccupSequence

/-! ### Private algebraic and rounding helpers -/

private lemma two_mul_choose_two_succ (m : ℕ) : 2 * (m * (m + 1) / 2) = m * (m + 1) := by
  rcases Nat.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · rw [show (t + t) * (t + t + 1) = 2 * (t * (2 * t + 1)) by ring,
      Nat.mul_div_right _ (by decide)]
  · rw [show (2 * t + 1) * (2 * t + 1 + 1) = 2 * ((2 * t + 1) * (t + 1)) by ring,
      Nat.mul_div_right _ (by decide)]

private lemma cast_choose_two_succ (m : ℕ) :
    ((m * (m + 1) / 2 : ℕ) : ℝ) = (m : ℝ) * ((m : ℝ) + 1) / 2 := by
  have h : (2 : ℝ) * ((m * (m + 1) / 2 : ℕ) : ℝ) = (m : ℝ) * ((m : ℝ) + 1) := by
    exact_mod_cast two_mul_choose_two_succ m
  linarith

private lemma cast_hiccupCompl_eq_closed {q j m r : ℕ} (hq : 1 ≤ q) (hj : 1 ≤ j)
    (hdiv : j - 1 = q * m + r) (hr : r < q) :
    (hiccupCompl q j : ℝ) =
      1 + (q : ℝ) * ((m : ℝ) * ((m : ℝ) + 1) / 2) + (r : ℝ) * ((m : ℝ) + 1) := by
  rw [hiccupCompl_eq_closed hq hj hdiv hr]
  push_cast
  rw [cast_choose_two_succ]

private noncomputable def tauAux (q j : ℕ) : ℝ :=
  1 + ((j : ℝ) - 1) * ((j : ℝ) + (q : ℝ) - 1) / (2 * (q : ℝ))

private noncomputable def yAux (q j : ℕ) : ℝ :=
  (2 * (j : ℝ) - 2 + (q : ℝ)) ^ 2 / (8 * (q : ℝ))

private lemma hiccupCompl_sub_tauAux {q j m r : ℕ} (hq : 1 ≤ q) (hj : 1 ≤ j)
    (hdiv : j - 1 = q * m + r) (hr : r < q) :
    (hiccupCompl q j : ℝ) - tauAux q j =
      (r : ℝ) * ((q : ℝ) - (r : ℝ)) / (2 * (q : ℝ)) := by
  have hq_ne : (q : ℝ) ≠ 0 := by positivity
  rw [cast_hiccupCompl_eq_closed hq hj hdiv hr]
  have hj_eq : j = q * m + r + 1 := by omega
  subst hj_eq
  dsimp only [tauAux]
  push_cast
  field_simp
  ring

private lemma yAux_add_one_sub_hiccupCompl {q j m r : ℕ} (hq : 1 ≤ q) (hj : 1 ≤ j)
    (hdiv : j - 1 = q * m + r) (hr : r < q) :
    yAux q j + 1 - (hiccupCompl q j : ℝ) =
      ((q : ℝ) - 2 * (r : ℝ)) ^ 2 / (8 * (q : ℝ)) := by
  have hq_ne : (q : ℝ) ≠ 0 := by positivity
  rw [cast_hiccupCompl_eq_closed hq hj hdiv hr]
  have hj_eq : j = q * m + r + 1 := by omega
  subst hj_eq
  dsimp only [yAux]
  push_cast
  field_simp
  ring

private lemma tauAux_le_hiccupCompl {q j : ℕ} (hq : 1 ≤ q) (hj : 1 ≤ j) :
    tauAux q j ≤ (hiccupCompl q j : ℝ) := by
  have hr : (j - 1) % q < q := Nat.mod_lt _ hq
  have hid := hiccupCompl_sub_tauAux hq hj (Nat.div_add_mod (j - 1) q).symm hr
  have hq_pos : (0 : ℝ) < 2 * (q : ℝ) := by positivity
  have hr_lt : (((j - 1) % q : ℕ) : ℝ) < (q : ℝ) := by exact_mod_cast hr
  have hr_nonneg : (0 : ℝ) ≤ ((j - 1) % q : ℕ) := Nat.cast_nonneg _
  have hquot : 0 ≤ (((j - 1) % q : ℕ) : ℝ) * ((q : ℝ) - ((j - 1) % q : ℕ)) / (2 * (q : ℝ)) :=
    div_nonneg (mul_nonneg hr_nonneg (by linarith)) hq_pos.le
  linarith

private lemma hiccupCompl_sub_one_le_yAux {q j : ℕ} (hq : 1 ≤ q) (hj : 1 ≤ j) :
    (hiccupCompl q j : ℝ) - 1 ≤ yAux q j := by
  have hr : (j - 1) % q < q := Nat.mod_lt _ hq
  have hid := yAux_add_one_sub_hiccupCompl hq hj (Nat.div_add_mod (j - 1) q).symm hr
  have hnonneg : 0 ≤ ((q : ℝ) - 2 * (((j - 1) % q : ℕ) : ℝ)) ^ 2 / (8 * (q : ℝ)) := by positivity
  linarith

private lemma hiccupCompl_sub_one_lt_tauAux_of_le_seven {q j : ℕ}
    (hq₁ : 1 ≤ q) (hq₇ : q ≤ 7) (hj : 1 ≤ j) :
    (hiccupCompl q j : ℝ) - 1 < tauAux q j := by
  set r := (j - 1) % q
  have hr : r < q := Nat.mod_lt _ hq₁
  have hid := hiccupCompl_sub_tauAux hq₁ hj (Nat.div_add_mod (j - 1) q).symm hr
  have hq_pos : (0 : ℝ) < 2 * (q : ℝ) := by positivity
  have hq_ge : (1 : ℝ) ≤ q := by exact_mod_cast hq₁
  have hq_le : (q : ℝ) ≤ 7 := by exact_mod_cast hq₇
  have hnum : (r : ℝ) * ((q : ℝ) - (r : ℝ)) < 2 * (q : ℝ) := by
    have hsq : 0 ≤ ((q : ℝ) - 2 * (r : ℝ)) ^ 2 := sq_nonneg _
    nlinarith
  have hdiv_lt : (r : ℝ) * ((q : ℝ) - (r : ℝ)) / (2 * (q : ℝ)) < 1 :=
    (div_lt_one hq_pos).mpr hnum
  linarith

private lemma yAux_lt_hiccupCompl_of_le_seven {q j : ℕ}
    (hq₁ : 1 ≤ q) (hq₇ : q ≤ 7) (hj : 1 ≤ j) :
    yAux q j < (hiccupCompl q j : ℝ) := by
  set r := (j - 1) % q
  have hr : r < q := Nat.mod_lt _ hq₁
  have hid := yAux_add_one_sub_hiccupCompl hq₁ hj (Nat.div_add_mod (j - 1) q).symm hr
  have hq_pos : (0 : ℝ) < 8 * (q : ℝ) := by positivity
  have hq_ge : (1 : ℝ) ≤ q := by exact_mod_cast hq₁
  have hq_le : (q : ℝ) ≤ 7 := by exact_mod_cast hq₇
  have hr_nonneg : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hr_lt : (r : ℝ) < q := by exact_mod_cast hr
  have hnum : ((q : ℝ) - 2 * (r : ℝ)) ^ 2 < 8 * (q : ℝ) := by nlinarith
  have hdiv_lt : ((q : ℝ) - 2 * (r : ℝ)) ^ 2 / (8 * (q : ℝ)) < 1 :=
    (div_lt_one hq_pos).mpr hnum
  linarith

private lemma compl_le_and_lt_succ {q n : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n) :
    hiccupCompl q (hiccupComplCount q n) ≤ n ∧ n < hiccupCompl q (hiccupComplCount q n + 1) := by
  have hk : 1 ≤ hiccupComplCount q n := one_le_hiccupComplCount hq hn
  exact ⟨(le_hiccupComplCount_iff hq hk).mp le_rfl,
    (hiccupComplCount_lt_iff hq (by omega)).mp (Nat.lt_succ_self _)⟩

private lemma sqrt_two_mul_le_complCount_add_half {q n : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n) :
    Real.sqrt (2 * (q : ℝ) * n) ≤ (hiccupComplCount q n : ℝ) + (q : ℝ) / 2 := by
  set k := hiccupComplCount q n
  obtain ⟨_, hn_lt⟩ := compl_le_and_lt_succ hq hn
  have hn_le : (n : ℝ) ≤ (hiccupCompl q (k + 1) : ℝ) - 1 := by
    have : n + 1 ≤ hiccupCompl q (k + 1) := hn_lt
    have hcast : ((n + 1 : ℕ) : ℝ) ≤ (hiccupCompl q (k + 1) : ℝ) := by exact_mod_cast this
    push_cast at hcast
    linarith
  have hy : (n : ℝ) ≤ yAux q (k + 1) := hn_le.trans (hiccupCompl_sub_one_le_yAux hq (by omega))
  have hq_pos : (0 : ℝ) < 8 * (q : ℝ) := by positivity
  rw [yAux, le_div_iff₀ hq_pos] at hy
  push_cast at hy
  have hsq : 2 * (q : ℝ) * (n : ℝ) ≤ ((k : ℝ) + (q : ℝ) / 2) ^ 2 := by linarith
  exact (Real.sqrt_le_iff).mpr ⟨by positivity, hsq⟩

private lemma two_mul_complCount_sub_two_add_le_sqrt {q n : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n) :
    2 * (hiccupComplCount q n : ℝ) - 2 + (q : ℝ) ≤
      Real.sqrt ((q : ℝ) ^ 2 + 8 * (q : ℝ) * ((n : ℝ) - 1)) := by
  set k := hiccupComplCount q n
  have hk : 1 ≤ k := one_le_hiccupComplCount hq hn
  obtain ⟨hc_le, _⟩ := compl_le_and_lt_succ hq hn
  have hn_ge : tauAux q k ≤ (n : ℝ) :=
    (tauAux_le_hiccupCompl hq hk).trans (by exact_mod_cast hc_le)
  have h2q_pos : (0 : ℝ) < 2 * (q : ℝ) := by positivity
  dsimp only [tauAux] at hn_ge
  have hmul : ((k : ℝ) - 1) * ((k : ℝ) + (q : ℝ) - 1) ≤ 2 * (q : ℝ) * ((n : ℝ) - 1) := by
    have hsub : ((k : ℝ) - 1) * ((k : ℝ) + (q : ℝ) - 1) / (2 * (q : ℝ)) ≤ (n : ℝ) - 1 := by
      linarith
    rw [div_le_iff₀ h2q_pos] at hsub
    linarith
  have hk_real : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hq_real : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hn_real : (1 : ℝ) ≤ n := by exact_mod_cast hn
  refine Real.le_sqrt_of_sq_le ?_
  nlinarith

private lemma ceil_intCast_add (m : ℤ) (x : ℝ) : ⌈(m : ℝ) + x⌉ = m + ⌈x⌉ := by
  obtain ⟨hlo, hhi⟩ := Int.ceil_eq_iff.mp (rfl : ⌈x⌉ = ⌈x⌉)
  rw [Int.ceil_eq_iff]
  push_cast
  exact ⟨by linarith, by linarith⟩

/-! ### Section 2.2: Radical Formulas -/

/-- For $1 \le q \le 7$ and $n \ge 1$, the complement counting function $C_q(n)$ equals the integer
ceiling $\lceil \sqrt{2 q n} - q / 2 \rceil$. -/
theorem intCast_hiccupComplCount_eq_ceil_sqrt {q n : ℕ}
    (hq₁ : 1 ≤ q) (hq₇ : q ≤ 7) (hn : 1 ≤ n) :
    (hiccupComplCount q n : ℤ) = ⌈Real.sqrt (2 * (q : ℝ) * n) - (q : ℝ) / 2⌉ := by
  symm
  rw [Int.ceil_eq_iff]
  push_cast
  refine ⟨?_, ?_⟩
  · set k := hiccupComplCount q n
    have hk : 1 ≤ k := one_le_hiccupComplCount hq₁ hn
    obtain ⟨hc_le, _⟩ := compl_le_and_lt_succ hq₁ hn
    have hy : yAux q k < (n : ℝ) :=
      (yAux_lt_hiccupCompl_of_le_seven hq₁ hq₇ hk).trans_le (by exact_mod_cast hc_le)
    have h8q_pos : (0 : ℝ) < 8 * (q : ℝ) := by positivity
    rw [yAux, div_lt_iff₀ h8q_pos] at hy
    have hk_real : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hq_real : (1 : ℝ) ≤ q := by exact_mod_cast hq₁
    have hlt_sq : ((k : ℝ) - 1 + (q : ℝ) / 2) ^ 2 < 2 * (q : ℝ) * (n : ℝ) := by linarith
    have hlt_sqrt : (k : ℝ) - 1 + (q : ℝ) / 2 < Real.sqrt (2 * (q : ℝ) * n) :=
      (Real.lt_sqrt (by linarith)).mpr hlt_sq
    linarith
  · linarith [sqrt_two_mul_le_complCount_add_half hq₁ hn]

/-- For $1 \le q \le 7$ and $n \ge 1$, the complement counting function $C_q(n)$ equals the integer
floor $\lfloor (2 - q + \sqrt{q^2 + 8 q (n - 1)}) / 2 \rfloor$. -/
theorem intCast_hiccupComplCount_eq_floor_sqrt {q n : ℕ}
    (hq₁ : 1 ≤ q) (hq₇ : q ≤ 7) (hn : 1 ≤ n) :
    (hiccupComplCount q n : ℤ) =
      ⌊(2 - (q : ℝ) + Real.sqrt ((q : ℝ) ^ 2 + 8 * (q : ℝ) * ((n : ℝ) - 1))) / 2⌋ := by
  symm
  rw [Int.floor_eq_iff]
  push_cast
  refine ⟨?_, ?_⟩
  · linarith [two_mul_complCount_sub_two_add_le_sqrt hq₁ hn]
  · set k := hiccupComplCount q n
    obtain ⟨_, hn_lt⟩ := compl_le_and_lt_succ hq₁ hn
    have hn_le : (n : ℝ) ≤ (hiccupCompl q (k + 1) : ℝ) - 1 := by
      have : n + 1 ≤ hiccupCompl q (k + 1) := hn_lt
      have hcast : ((n + 1 : ℕ) : ℝ) ≤ (hiccupCompl q (k + 1) : ℝ) := by exact_mod_cast this
      push_cast at hcast
      linarith
    have htau : (n : ℝ) < tauAux q (k + 1) :=
      hn_le.trans_lt (hiccupCompl_sub_one_lt_tauAux_of_le_seven hq₁ hq₇ (by omega))
    have h2q_pos : (0 : ℝ) < 2 * (q : ℝ) := by positivity
    dsimp only [tauAux] at htau
    push_cast at htau
    have hmul : 2 * (q : ℝ) * ((n : ℝ) - 1) < (k : ℝ) * ((k : ℝ) + (q : ℝ)) := by
      have hsub : (n : ℝ) - 1 < ((k : ℝ) + 1 - 1) * ((k : ℝ) + 1 + (q : ℝ) - 1) / (2 * (q : ℝ)) :=
        by linarith
      rw [lt_div_iff₀ h2q_pos] at hsub
      linarith
    have hn_real : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hq_real : (1 : ℝ) ≤ q := by exact_mod_cast hq₁
    have hsq_lt : (q : ℝ) ^ 2 + 8 * (q : ℝ) * ((n : ℝ) - 1) < (2 * (k : ℝ) + (q : ℝ)) ^ 2 := by
      nlinarith
    have hsqrt_lt : Real.sqrt ((q : ℝ) ^ 2 + 8 * (q : ℝ) * ((n : ℝ) - 1)) < 2 * (k : ℝ) + (q : ℝ) :=
      (Real.sqrt_lt' (by positivity)).mpr hsq_lt
    linarith

/-- For $1 \le q \le 7$ and $n \ge 1$, the standard $(0, q + 2, 1, 2)$-hiccup sequence satisfies
$a_q(n) = \lceil (\sqrt{n} + \sqrt{q / 2})^2 \rceil$. -/
theorem intCast_stdHiccupSeq_eq_ceil_add_sqrt_sq {q n : ℕ}
    (hq₁ : 1 ≤ q) (hq₇ : q ≤ 7) (hn : 1 ≤ n) :
    (stdHiccupSeq q n : ℤ) = ⌈(Real.sqrt n + Real.sqrt ((q : ℝ) / 2)) ^ 2⌉ := by
  have haC : (stdHiccupSeq q n : ℤ) = (n : ℤ) + (q : ℤ) + (hiccupComplCount q n : ℤ) := by
    exact_mod_cast stdHiccupSeq_eq_add_hiccupComplCount hq₁ hn
  rw [haC, intCast_hiccupComplCount_eq_ceil_sqrt hq₁ hq₇ hn]
  have hprod : 2 * Real.sqrt n * Real.sqrt ((q : ℝ) / 2) = Real.sqrt (2 * (q : ℝ) * n) := by
    have heq : 2 * (q : ℝ) * (n : ℝ) = (2 : ℝ) ^ 2 * ((n : ℝ) * ((q : ℝ) / 2)) := by ring
    rw [heq, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity),
      Real.sqrt_mul (Nat.cast_nonneg n)]
    ring
  have hexp :
      (Real.sqrt n + Real.sqrt ((q : ℝ) / 2)) ^ 2 =
        (((n : ℤ) + (q : ℤ) : ℤ) : ℝ) + (Real.sqrt (2 * (q : ℝ) * n) - (q : ℝ) / 2) := by
    calc
      (Real.sqrt n + Real.sqrt ((q : ℝ) / 2)) ^ 2 =
          Real.sqrt n ^ 2 + 2 * Real.sqrt n * Real.sqrt ((q : ℝ) / 2) +
            Real.sqrt ((q : ℝ) / 2) ^ 2 := by ring
      _ = (n : ℝ) + Real.sqrt (2 * (q : ℝ) * n) + (q : ℝ) / 2 := by
        rw [Real.sq_sqrt (Nat.cast_nonneg n), hprod, Real.sq_sqrt (by positivity)]
      _ = (((n : ℤ) + (q : ℤ) : ℤ) : ℝ) + (Real.sqrt (2 * (q : ℝ) * n) - (q : ℝ) / 2) := by
        push_cast
        ring
  rw [hexp, ceil_intCast_add]

/-! #### Sharpness of `q ≤ 7` and explicit first failure indices for `q ≥ 8` -/

private lemma ceil_sqrt_two_mul_one_sub_half_nonpos {q : ℕ} (hq : 8 ≤ q) :
    ⌈Real.sqrt (2 * (q : ℝ) * (1 : ℕ)) - (q : ℝ) / 2⌉ ≤ 0 := by
  have hq_real : (8 : ℝ) ≤ q := by exact_mod_cast hq
  have hle_zero : Real.sqrt (2 * (q : ℝ) * ((1 : ℕ) : ℝ)) - (q : ℝ) / 2 ≤ 0 := by
    have hsq : 2 * (q : ℝ) * ((1 : ℕ) : ℝ) ≤ ((q : ℝ) / 2) ^ 2 := by
      push_cast
      nlinarith
    have hsqrt : Real.sqrt (2 * (q : ℝ) * ((1 : ℕ) : ℝ)) ≤ (q : ℝ) / 2 :=
      (Real.sqrt_le_iff).mpr ⟨by positivity, hsq⟩
    linarith
  exact Int.ceil_le.mpr (by simpa using hle_zero)

/-- For every $q \ge 8$, the ceiling expression $\lceil \sqrt{2 q n} - q / 2 \rceil$ fails to equal
$C_q(n)$ at $n = 1$ (since $C_q(1) = 1$ while $\sqrt{2 q} - q / 2 \le 0$). -/
theorem intCast_hiccupComplCount_one_ne_ceil_sqrt {q : ℕ} (hq : 8 ≤ q) :
    (hiccupComplCount q 1 : ℤ) ≠ ⌈Real.sqrt (2 * (q : ℝ) * (1 : ℕ)) - (q : ℝ) / 2⌉ := by
  rw [hiccupComplCount_of_le (by omega) (by omega)]
  have hceil := ceil_sqrt_two_mul_one_sub_half_nonpos hq
  omega

/-- For every $q \ge 8$, there exists $n \ge 1$ for which the ceiling formula
$\lceil \sqrt{2 q n} - q / 2 \rceil$ fails to equal $C_q(n)$. -/
theorem exists_hiccupComplCount_ne_ceil_sqrt {q : ℕ} (hq : 8 ≤ q) :
    ∃ n : ℕ, 1 ≤ n ∧
      (hiccupComplCount q n : ℤ) ≠ ⌈Real.sqrt (2 * (q : ℝ) * n) - (q : ℝ) / 2⌉ :=
  ⟨1, le_rfl, intCast_hiccupComplCount_one_ne_ceil_sqrt hq⟩

/-- For every $q \ge 8$, there exists $n \ge 1$ for which
$\lceil (\sqrt{n} + \sqrt{q / 2})^2 \rceil$ fails to equal $a_q(n)$ (namely $n = 1$). -/
theorem exists_stdHiccupSeq_ne_ceil_add_sqrt_sq {q : ℕ} (hq : 8 ≤ q) :
    ∃ n : ℕ, 1 ≤ n ∧
      (stdHiccupSeq q n : ℤ) ≠ ⌈(Real.sqrt n + Real.sqrt ((q : ℝ) / 2)) ^ 2⌉ := by
  refine ⟨1, le_rfl, ?_⟩
  rw [stdHiccupSeq_one]
  have hprod : 2 * Real.sqrt ((1 : ℕ) : ℝ) * Real.sqrt ((q : ℝ) / 2) =
      Real.sqrt (2 * (q : ℝ) * ((1 : ℕ) : ℝ)) := by
    push_cast
    rw [Real.sqrt_one, mul_one, mul_one]
    have heq : 2 * (q : ℝ) = (2 : ℝ) ^ 2 * ((q : ℝ) / 2) := by ring
    rw [heq, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hexp :
      (Real.sqrt ((1 : ℕ) : ℝ) + Real.sqrt ((q : ℝ) / 2)) ^ 2 =
        (((1 + q : ℕ) : ℤ) : ℝ) +
          (Real.sqrt (2 * (q : ℝ) * ((1 : ℕ) : ℝ)) - (q : ℝ) / 2) := by
    calc
      (Real.sqrt ((1 : ℕ) : ℝ) + Real.sqrt ((q : ℝ) / 2)) ^ 2 =
          Real.sqrt ((1 : ℕ) : ℝ) ^ 2 +
            2 * Real.sqrt ((1 : ℕ) : ℝ) * Real.sqrt ((q : ℝ) / 2) +
            Real.sqrt ((q : ℝ) / 2) ^ 2 := by ring
      _ = 1 + Real.sqrt (2 * (q : ℝ) * ((1 : ℕ) : ℝ)) + (q : ℝ) / 2 := by
        rw [Real.sq_sqrt (by positivity), hprod, Real.sq_sqrt (by positivity)]
        push_cast
        rfl
      _ = (((1 + q : ℕ) : ℤ) : ℝ) +
            (Real.sqrt (2 * (q : ℝ) * ((1 : ℕ) : ℝ)) - (q : ℝ) / 2) := by
        push_cast
        ring
  rw [hexp, ceil_intCast_add]
  have hceil := ceil_sqrt_two_mul_one_sub_half_nonpos hq
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_one]
  omega

/-- For $q = 8$ and $1 \le n < 4$, the floor expression
$\lfloor (2 - 8 + \sqrt{8^2 + 64 (n - 1)}) / 2 \rfloor$ still agrees with $C_8(n)$. -/
theorem intCast_hiccupComplCount_eight_eq_floor_sqrt_of_lt_four {n : ℕ}
    (hn₁ : 1 ≤ n) (hn₄ : n < 4) :
    (hiccupComplCount 8 n : ℤ) =
      ⌊(2 - (8 : ℝ) + Real.sqrt ((8 : ℝ) ^ 2 + 8 * (8 : ℝ) * ((n : ℝ) - 1))) / 2⌋ := by
  rw [hiccupComplCount_of_le (by decide) (by omega)]
  symm
  rw [Int.floor_eq_iff]
  have hn_cases : n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases hn_cases with rfl | rfl | rfl
  · push_cast
    rw [show (8 : ℝ) ^ 2 + 8 * (8 : ℝ) * (1 - 1) = (8 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num
  · push_cast
    set S := Real.sqrt ((8 : ℝ) ^ 2 + 8 * (8 : ℝ) * (2 - 1))
    have h1 : (10 : ℝ) ≤ S := Real.le_sqrt_of_sq_le (by norm_num)
    have h2 : S < 12 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    exact ⟨by linarith, by linarith⟩
  · push_cast
    set S := Real.sqrt ((8 : ℝ) ^ 2 + 8 * (8 : ℝ) * (3 - 1))
    have h1 : (12 : ℝ) ≤ S := Real.le_sqrt_of_sq_le (by norm_num)
    have h2 : S < 14 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    exact ⟨by linarith, by linarith⟩

/-- For $q = 8$, the floor expression $\lfloor (2 - 8 + \sqrt{8^2 + 64 (n - 1)}) / 2 \rfloor$ first
fails at $n = 4$ (giving $5$ whereas $C_8(4) = 4$). -/
theorem intCast_hiccupComplCount_eight_four_ne_floor_sqrt :
    (hiccupComplCount 8 4 : ℤ) ≠
      ⌊(2 - (8 : ℝ) + Real.sqrt ((8 : ℝ) ^ 2 + 8 * (8 : ℝ) * ((4 : ℝ) - 1))) / 2⌋ := by
  rw [hiccupComplCount_of_le (by decide) (by decide)]
  have hrad : (2 - (8 : ℝ) + Real.sqrt ((8 : ℝ) ^ 2 + 8 * (8 : ℝ) * ((4 : ℝ) - 1))) / 2 =
      ((5 : ℤ) : ℝ) := by
    have hsqrt : Real.sqrt ((8 : ℝ) ^ 2 + 8 * (8 : ℝ) * ((4 : ℝ) - 1)) = 16 := by
      rw [show (8 : ℝ) ^ 2 + 8 * (8 : ℝ) * ((4 : ℝ) - 1) = (16 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [hsqrt]
    norm_num
  rw [hrad, Int.floor_intCast]
  decide

/-- For $q \ge 9$ and $1 \le n < 3$, the floor expression
$\lfloor (2 - q + \sqrt{q^2 + 8 q (n - 1)}) / 2 \rfloor$ still agrees with $C_q(n)$. -/
theorem intCast_hiccupComplCount_eq_floor_sqrt_of_lt_three {q n : ℕ}
    (hq : 9 ≤ q) (hn₁ : 1 ≤ n) (hn₃ : n < 3) :
    (hiccupComplCount q n : ℤ) =
      ⌊(2 - (q : ℝ) + Real.sqrt ((q : ℝ) ^ 2 + 8 * (q : ℝ) * ((n : ℝ) - 1))) / 2⌋ := by
  rw [hiccupComplCount_of_le (by omega) (by omega)]
  symm
  rw [Int.floor_eq_iff]
  have hq_real : (9 : ℝ) ≤ q := by exact_mod_cast hq
  have hn_cases : n = 1 ∨ n = 2 := by omega
  rcases hn_cases with rfl | rfl
  · push_cast
    rw [sub_self, mul_zero, add_zero, Real.sqrt_sq (by positivity)]
    exact ⟨by linarith, by linarith⟩
  · push_cast
    set S := Real.sqrt ((q : ℝ) ^ 2 + 8 * (q : ℝ) * (2 - 1))
    have h1 : (q : ℝ) + 2 ≤ S := Real.le_sqrt_of_sq_le (by nlinarith)
    have h2 : S < (q : ℝ) + 4 := (Real.sqrt_lt' (by linarith)).mpr (by nlinarith)
    exact ⟨by linarith, by linarith⟩

/-- For every $q \ge 9$, the floor expression
$\lfloor (2 - q + \sqrt{q^2 + 8 q (n - 1)}) / 2 \rfloor$ fails at $n = 3$ (since $C_q(3) = 3$
whereas the floor expression is at least $4$). -/
theorem intCast_hiccupComplCount_three_ne_floor_sqrt {q : ℕ} (hq : 9 ≤ q) :
    (hiccupComplCount q 3 : ℤ) ≠
      ⌊(2 - (q : ℝ) + Real.sqrt ((q : ℝ) ^ 2 + 8 * (q : ℝ) * ((3 : ℝ) - 1))) / 2⌋ := by
  rw [hiccupComplCount_of_le (by omega) (by omega)]
  have hq_real : (9 : ℝ) ≤ q := by exact_mod_cast hq
  set S := Real.sqrt ((q : ℝ) ^ 2 + 8 * (q : ℝ) * ((3 : ℝ) - 1))
  have hsqrt_ge : (q : ℝ) + 6 ≤ S := Real.le_sqrt_of_sq_le (by nlinarith)
  have hge_four : ((4 : ℤ) : ℝ) ≤ (2 - (q : ℝ) + S) / 2 := by
    push_cast
    linarith
  have hfloor : 4 ≤ ⌊(2 - (q : ℝ) + S) / 2⌋ := Int.le_floor.mpr hge_four
  omega

/-- For every $q \ge 8$, there exists $n \ge 1$ for which the floor formula
$\lfloor (2 - q + \sqrt{q^2 + 8 q (n - 1)}) / 2 \rfloor$ fails to equal $C_q(n)$. -/
theorem exists_hiccupComplCount_ne_floor_sqrt {q : ℕ} (hq : 8 ≤ q) :
    ∃ n : ℕ, 1 ≤ n ∧
      (hiccupComplCount q n : ℤ) ≠
        ⌊(2 - (q : ℝ) + Real.sqrt ((q : ℝ) ^ 2 + 8 * (q : ℝ) * ((n : ℝ) - 1))) / 2⌋ := by
  rcases eq_or_lt_of_le hq with rfl | hq₉
  · exact ⟨4, by decide, by simpa using intCast_hiccupComplCount_eight_four_ne_floor_sqrt⟩
  · exact ⟨3, by decide, by simpa using intCast_hiccupComplCount_three_ne_floor_sqrt hq₉⟩

/-! #### Threshold case `q = 8` -/

private lemma hiccupCompl_eight_mul_add_one (m : ℕ) :
    hiccupCompl 8 (8 * m + 1) = (2 * m + 1) ^ 2 := by
  have heq := hiccupCompl_eq_closed (q := 8) (j := 8 * m + 1) (m := m) (r := 0)
    (by decide) (by omega) (by omega) (by decide)
  rw [heq]
  have hchoose := two_mul_choose_two_succ m
  have h8 : 8 * (m * (m + 1) / 2) = 4 * (m * (m + 1)) := by
    rw [show 8 * (m * (m + 1) / 2) = 4 * (2 * (m * (m + 1) / 2)) by ring, hchoose]
  rw [h8]
  ring

private lemma exists_odd_sq_of_isSquare_and_odd {n : ℕ} (h : IsSquare n ∧ Odd n) :
    ∃ m : ℕ, n = (2 * m + 1) ^ 2 := by
  obtain ⟨⟨s, rfl⟩, hodd⟩ := h
  rcases Nat.even_or_odd s with ⟨t, rfl⟩ | ⟨m, rfl⟩
  · obtain ⟨u, hu⟩ := hodd
    have h4 : (t + t) * (t + t) = 4 * (t * t) := by ring
    omega
  · exact ⟨m, (sq (2 * m + 1)).symm⟩

/-- For every $n \ge 1$, the complement counting function at $q = 8$ satisfies
$C_8(n) = \lceil 4 \sqrt{n} - 4 \rceil + \mathbf{1}_{\{n\text{ is an odd square}\}}$. -/
theorem intCast_hiccupComplCount_eight_eq {n : ℕ} (hn : 1 ≤ n) :
    (hiccupComplCount 8 n : ℤ) =
      ⌈4 * Real.sqrt n - 4⌉ + if IsSquare n ∧ Odd n then 1 else 0 := by
  split_ifs with hodd_sq
  · obtain ⟨m, rfl⟩ := exists_odd_sq_of_isSquare_and_odd hodd_sq
    have hcnt : hiccupComplCount 8 ((2 * m + 1) ^ 2) = 8 * m + 1 := by
      rw [← hiccupCompl_eight_mul_add_one m]
      exact hiccupComplCount_hiccupCompl (by decide) (by omega)
    rw [hcnt]
    have hsqrt : Real.sqrt (((2 * m + 1) ^ 2 : ℕ) : ℝ) = 2 * (m : ℝ) + 1 := by
      rw [Nat.cast_pow, Real.sqrt_sq (by positivity)]
      push_cast
      ring
    have hval : 4 * Real.sqrt (((2 * m + 1) ^ 2 : ℕ) : ℝ) - 4 = ((8 * (m : ℤ) : ℤ) : ℝ) := by
      rw [hsqrt]
      push_cast
      ring
    rw [hval, Int.ceil_intCast]
    push_cast
    ring
  · rw [add_zero]
    symm
    rw [Int.ceil_eq_iff]
    push_cast
    have hsqrt16 : Real.sqrt (2 * ((8 : ℕ) : ℝ) * n) = 4 * Real.sqrt n := by
      rw [show 2 * ((8 : ℕ) : ℝ) * (n : ℝ) = (4 : ℝ) ^ 2 * (n : ℝ) by norm_num,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    refine ⟨?_, ?_⟩
    · set k := hiccupComplCount 8 n
      have hk : 1 ≤ k := one_le_hiccupComplCount (by decide) hn
      obtain ⟨hc_le, _⟩ := compl_le_and_lt_succ (q := 8) (by decide) hn
      set m := (k - 1) / 8
      set r := (k - 1) % 8
      have hr : r < 8 := Nat.mod_lt _ (by decide)
      have hdiv : k - 1 = 8 * m + r := (Nat.div_add_mod (k - 1) 8).symm
      have hy_lt : yAux 8 k < (n : ℝ) := by
        rcases eq_or_ne r 0 with hr0 | hr0
        · have hk_eq : k = 8 * m + 1 := by omega
          have hc_eq : hiccupCompl 8 k = (2 * m + 1) ^ 2 := by
            rw [hk_eq, hiccupCompl_eight_mul_add_one]
          have hne : hiccupCompl 8 k ≠ n := by
            intro heq
            rw [hc_eq] at heq
            exact hodd_sq ⟨⟨2 * m + 1, by rw [← heq, sq]⟩, ⟨2 * m ^ 2 + 2 * m, by rw [← heq]; ring⟩⟩
          have hc_lt : hiccupCompl 8 k < n := lt_of_le_of_ne hc_le hne
          have hid := yAux_add_one_sub_hiccupCompl (q := 8) (by decide) hk hdiv hr
          rw [hr0] at hid
          push_cast at hid
          have hy_eq : yAux 8 k = (hiccupCompl 8 k : ℝ) := by linarith
          rw [hy_eq]
          exact_mod_cast hc_lt
        · have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
          have hr7 : (r : ℝ) ≤ 7 := by exact_mod_cast (show r ≤ 7 by omega)
          have hid := yAux_add_one_sub_hiccupCompl (q := 8) (by decide) hk hdiv hr
          push_cast at hid
          have hsq36 : (8 - 2 * (r : ℝ)) ^ 2 ≤ 36 := by nlinarith
          have hy_lt_c : yAux 8 k < (hiccupCompl 8 k : ℝ) := by linarith
          exact hy_lt_c.trans_le (by exact_mod_cast hc_le)
      rw [yAux] at hy_lt
      push_cast at hy_lt
      have hk_real : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have hsq_lt : ((k : ℝ) + 3) ^ 2 < 16 * (n : ℝ) := by linarith
      have hlt_sqrt : (k : ℝ) + 3 < 4 * Real.sqrt n := by
        have h1 : (k : ℝ) + 3 < Real.sqrt (16 * (n : ℝ)) :=
          (Real.lt_sqrt (by linarith)).mpr hsq_lt
        rw [show (16 : ℝ) * (n : ℝ) = (4 : ℝ) ^ 2 * (n : ℝ) by ring,
          Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)] at h1
        exact h1
      linarith
    · have hup := sqrt_two_mul_le_complCount_add_half (q := 8) (by decide) hn
      rw [hsqrt16] at hup
      push_cast at hup
      linarith

/-- For every $n \ge 1$, the standard $(0, 10, 1, 2)$-hiccup sequence $a_8$ satisfies
$a_8(n) = \lceil (\sqrt{n} + 2)^2 \rceil + \mathbf{1}_{\{n\text{ is an odd square}\}}$. -/
theorem intCast_stdHiccupSeq_eight_eq {n : ℕ} (hn : 1 ≤ n) :
    (stdHiccupSeq 8 n : ℤ) = ⌈(Real.sqrt n + 2) ^ 2⌉ + if IsSquare n ∧ Odd n then 1 else 0 := by
  have haC : (stdHiccupSeq 8 n : ℤ) = (n : ℤ) + 8 + (hiccupComplCount 8 n : ℤ) := by
    exact_mod_cast stdHiccupSeq_eq_add_hiccupComplCount (q := 8) (by decide) hn
  rw [haC, intCast_hiccupComplCount_eight_eq hn]
  have hexp :
      (Real.sqrt n + 2) ^ 2 = (((n : ℤ) + 8 : ℤ) : ℝ) + (4 * Real.sqrt n - 4) := by
    calc
      (Real.sqrt n + 2) ^ 2 = Real.sqrt n ^ 2 + 4 * Real.sqrt n + 4 := by ring
      _ = (n : ℝ) + 4 * Real.sqrt n + 4 := by rw [Real.sq_sqrt (Nat.cast_nonneg n)]
      _ = (((n : ℤ) + 8 : ℤ) : ℝ) + (4 * Real.sqrt n - 4) := by push_cast; ring
  rw [hexp, ceil_intCast_add]
  ring

/-! #### OEIS specializations for `q = 1` and `q = 2` -/

/-- Closed formula for the $(0, 3, 1, 2)$-hiccup sequence $a_1$ (`A080036`): for $n \ge 1$,
$a_1(n) = n + 1 + \mathrm{round}(\sqrt{2 n}) = n + 1 + \lfloor \sqrt{2 n} + 1 / 2 \rfloor$. -/
theorem intCast_stdHiccupSeq_one_eq_round {n : ℕ} (hn : 1 ≤ n) :
    (stdHiccupSeq 1 n : ℤ) = (n : ℤ) + 1 + ⌊Real.sqrt (2 * (n : ℝ)) + 1 / 2⌋ := by
  have haC : (stdHiccupSeq 1 n : ℤ) = (n : ℤ) + 1 + (hiccupComplCount 1 n : ℤ) := by
    exact_mod_cast stdHiccupSeq_eq_add_hiccupComplCount (q := 1) le_rfl hn
  rw [haC]
  congr 1
  have hceil := intCast_hiccupComplCount_eq_ceil_sqrt (q := 1) le_rfl (by decide) hn
  push_cast at hceil
  rw [mul_one] at hceil
  rw [hceil]
  set k : ℤ := ⌈Real.sqrt (2 * (n : ℝ)) - 1 / 2⌉
  obtain ⟨hlo, hhi⟩ := Int.ceil_eq_iff.mp (rfl : k = ⌈Real.sqrt (2 * (n : ℝ)) - 1 / 2⌉)
  symm
  rw [Int.floor_eq_iff]
  refine ⟨by linarith, lt_of_le_of_ne (by linarith) ?_⟩
  intro heq
  have hsq : (2 * Real.sqrt (2 * (n : ℝ))) ^ 2 = (2 * (k : ℝ) + 1) ^ 2 := by
    congr 1
    linarith
  have hlhs : (2 * Real.sqrt (2 * (n : ℝ))) ^ 2 = ((8 * (n : ℤ) : ℤ) : ℝ) := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    push_cast
    ring
  have hrhs : (2 * (k : ℝ) + 1) ^ 2 = ((4 * (k * (k + 1)) + 1 : ℤ) : ℝ) := by
    push_cast
    ring
  rw [hlhs, hrhs] at hsq
  have hint : 8 * (n : ℤ) = 4 * (k * (k + 1)) + 1 := Int.cast_injective hsq
  omega

/-- Radical square formula for the $(0, 4, 1, 2)$-hiccup sequence $a_2$ (`A080037`): for $n \ge 1$,
$a_2(n) = \lceil (1 + \sqrt{n})^2 \rceil$. -/
theorem intCast_stdHiccupSeq_two_eq_ceil_one_add_sqrt_sq {n : ℕ} (hn : 1 ≤ n) :
    (stdHiccupSeq 2 n : ℤ) = ⌈(1 + Real.sqrt n) ^ 2⌉ := by
  rw [intCast_stdHiccupSeq_eq_ceil_add_sqrt_sq (q := 2) (by decide) (by decide) hn]
  congr 1
  push_cast
  rw [div_self two_ne_zero, Real.sqrt_one, add_comm]

/-- Ceiling-square-root formula for the $(0, 4, 1, 2)$-hiccup sequence $a_2$ (`A080037`): for
$n \ge 1$, $a_2(n) = n + 1 + \lceil 2 \sqrt{n} \rceil$. -/
theorem intCast_stdHiccupSeq_two_eq_add_ceil_two_mul_sqrt {n : ℕ} (hn : 1 ≤ n) :
    (stdHiccupSeq 2 n : ℤ) = (n : ℤ) + 1 + ⌈2 * Real.sqrt n⌉ := by
  rw [intCast_stdHiccupSeq_two_eq_ceil_one_add_sqrt_sq hn]
  have hexp : (1 + Real.sqrt n) ^ 2 = (((n : ℤ) + 1 : ℤ) : ℝ) + 2 * Real.sqrt n := by
    calc
      (1 + Real.sqrt n) ^ 2 = 1 + 2 * Real.sqrt n + Real.sqrt n ^ 2 := by ring
      _ = 1 + 2 * Real.sqrt n + (n : ℝ) := by rw [Real.sq_sqrt (Nat.cast_nonneg n)]
      _ = (((n : ℤ) + 1 : ℤ) : ℝ) + 2 * Real.sqrt n := by push_cast; ring
  rw [hexp, ceil_intCast_add]

/-- Floor-square-root formula for the $(0, 4, 1, 2)$-hiccup sequence $a_2$ (`A080037`): for
$n \ge 1$, $a_2(n) = n + 2 + \lfloor \sqrt{4 n - 3} \rfloor$. -/
theorem intCast_stdHiccupSeq_two_eq_add_floor_sqrt {n : ℕ} (hn : 1 ≤ n) :
    (stdHiccupSeq 2 n : ℤ) = (n : ℤ) + 2 + ⌊Real.sqrt (4 * (n : ℝ) - 3)⌋ := by
  have haC : (stdHiccupSeq 2 n : ℤ) = (n : ℤ) + 2 + (hiccupComplCount 2 n : ℤ) := by
    exact_mod_cast stdHiccupSeq_eq_add_hiccupComplCount (q := 2) (by decide) hn
  rw [haC, intCast_hiccupComplCount_eq_floor_sqrt (q := 2) (by decide) (by decide) hn]
  congr 2
  push_cast
  have hrad : (2 : ℝ) ^ 2 + 8 * 2 * ((n : ℝ) - 1) = (2 : ℝ) ^ 2 * (4 * (n : ℝ) - 3) := by ring
  rw [hrad, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  ring

/-! ### Section 2.3: Error Bounds -/

/-- The error term $\theta_q(n) = a_q(n) - n - \sqrt{2 q n} - q / 2$ in the radical asymptotic
expansion $a_q(n) = n + \sqrt{2 q n} + q / 2 + \theta_q(n)$. -/
noncomputable def hiccupError (q n : ℕ) : ℝ :=
  (stdHiccupSeq q n : ℝ) - n - Real.sqrt (2 * (q : ℝ) * n) - (q : ℝ) / 2

theorem hiccupError_def (q n : ℕ) :
    hiccupError q n =
      (stdHiccupSeq q n : ℝ) - n - Real.sqrt (2 * (q : ℝ) * n) - (q : ℝ) / 2 := rfl

@[simp, grind =]
theorem hiccupError_zero (q : ℕ) : hiccupError q 0 = -(q : ℝ) / 2 := by
  rw [hiccupError_def, stdHiccupSeq_zero, Nat.cast_zero, mul_zero, Real.sqrt_zero]
  ring

/-- Decomposition $a_q(n) = n + \sqrt{2 q n} + q / 2 + \theta_q(n)$ expressing the standard hiccup
sequence in terms of its leading radical expansion and error term `hiccupError`. -/
theorem cast_stdHiccupSeq_eq_add_hiccupError (q n : ℕ) :
    (stdHiccupSeq q n : ℝ) = n + Real.sqrt (2 * (q : ℝ) * n) + (q : ℝ) / 2 + hiccupError q n := by
  rw [hiccupError_def]
  ring

/-- For $q, n \ge 1$, the error term $\theta_q(n)$ equals $C_q(n) + q / 2 - \sqrt{2 q n}$. -/
theorem hiccupError_eq_complCount_sub {q n : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n) :
    hiccupError q n = (hiccupComplCount q n : ℝ) + (q : ℝ) / 2 - Real.sqrt (2 * (q : ℝ) * n) := by
  have haC : (stdHiccupSeq q n : ℝ) = (n : ℝ) + (q : ℝ) + (hiccupComplCount q n : ℝ) := by
    exact_mod_cast stdHiccupSeq_eq_add_hiccupComplCount hq hn
  rw [hiccupError_def, haC]
  ring

/-- For every $q, n \ge 1$, the error term $\theta_q(n)$ is nonnegative. -/
theorem hiccupError_nonneg {q n : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n) :
    0 ≤ hiccupError q n := by
  rw [hiccupError_eq_complCount_sub hq hn]
  linarith [sqrt_two_mul_le_complCount_add_half hq hn]

/-- Sharp radical upper bound on $\theta_q(n)$: for $q, n \ge 1$,
$\theta_q(n) \le 1 + \sqrt{2 q n + q (q - 8) / 4} - \sqrt{2 q n}$. -/
theorem hiccupError_le_one_add_sqrt_sub_sqrt {q n : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n) :
    hiccupError q n ≤
      1 + Real.sqrt (2 * (q : ℝ) * n + (q : ℝ) * ((q : ℝ) - 8) / 4) -
        Real.sqrt (2 * (q : ℝ) * n) := by
  rw [hiccupError_eq_complCount_sub hq hn]
  have h1 := two_mul_complCount_sub_two_add_le_sqrt hq hn
  have hrad :
      (q : ℝ) ^ 2 + 8 * (q : ℝ) * ((n : ℝ) - 1) =
        (2 : ℝ) ^ 2 * (2 * (q : ℝ) * (n : ℝ) + (q : ℝ) * ((q : ℝ) - 8) / 4) := by
    ring
  rw [hrad, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)] at h1
  linarith

/-- Rationalized upper bound on the radical difference: for $q, n \ge 1$,
$1 + \sqrt{2 q n + q (q - 8) / 4} - \sqrt{2 q n} \le
1 + \max\{0, q (q - 8)\} / (8 \sqrt{2 q n})$. -/
theorem one_add_sqrt_sub_sqrt_le_one_add_max_div {q n : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n) :
    1 + Real.sqrt (2 * (q : ℝ) * n + (q : ℝ) * ((q : ℝ) - 8) / 4) -
        Real.sqrt (2 * (q : ℝ) * n) ≤
      1 + max 0 ((q : ℝ) * ((q : ℝ) - 8)) / (8 * Real.sqrt (2 * (q : ℝ) * n)) := by
  set A : ℝ := 2 * (q : ℝ) * (n : ℝ)
  set B : ℝ := (q : ℝ) * ((q : ℝ) - 8)
  have hA_pos : 0 < A := by dsimp [A]; positivity
  have hsqrtA_pos : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA_pos
  rcases le_or_gt B 0 with hB | hB
  · rw [max_eq_left hB, zero_div, add_zero]
    have hle : Real.sqrt (A + B / 4) ≤ Real.sqrt A := Real.sqrt_le_sqrt (by linarith)
    linarith
  · rw [max_eq_right hB.le]
    have hsqrt_ne : Real.sqrt A ≠ 0 := hsqrtA_pos.ne'
    have hsq : A + B / 4 ≤ (Real.sqrt A + B / (8 * Real.sqrt A)) ^ 2 := by
      have hexp :
          (Real.sqrt A + B / (8 * Real.sqrt A)) ^ 2 =
            Real.sqrt A ^ 2 + B / 4 + (B / (8 * Real.sqrt A)) ^ 2 := by
        field_simp
        ring
      rw [hexp, Real.sq_sqrt hA_pos.le]
      have hnonneg : 0 ≤ (B / (8 * Real.sqrt A)) ^ 2 := sq_nonneg _
      linarith
    have hle : Real.sqrt (A + B / 4) ≤ Real.sqrt A + B / (8 * Real.sqrt A) :=
      (Real.sqrt_le_iff).mpr ⟨by positivity, hsq⟩
    linarith

/-- Explicit asymptotic upper bound on $\theta_q(n)$: for $q, n \ge 1$,
$\theta_q(n) \le 1 + \max\{0, q (q - 8)\} / (8 \sqrt{2 q n})$. -/
theorem hiccupError_le_one_add_max_div {q n : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n) :
    hiccupError q n ≤
      1 + max 0 ((q : ℝ) * ((q : ℝ) - 8)) / (8 * Real.sqrt (2 * (q : ℝ) * n)) :=
  (hiccupError_le_one_add_sqrt_sub_sqrt hq hn).trans
    (one_add_sqrt_sub_sqrt_le_one_add_max_div hq hn)

/-- For $1 \le q \le 7$ and $n \ge 1$, the error term satisfies $\theta_q(n) < 1$. -/
theorem hiccupError_lt_one {q n : ℕ} (hq₁ : 1 ≤ q) (hq₇ : q ≤ 7) (hn : 1 ≤ n) :
    hiccupError q n < 1 := by
  have hmid := hiccupError_le_one_add_sqrt_sub_sqrt hq₁ hn
  have hq_ge : (1 : ℝ) ≤ q := by exact_mod_cast hq₁
  have hq_le : (q : ℝ) ≤ 7 := by exact_mod_cast hq₇
  have hn_ge : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hrad_nonneg : 0 ≤ 2 * (q : ℝ) * (n : ℝ) + (q : ℝ) * ((q : ℝ) - 8) / 4 := by
    have heq :
        2 * (q : ℝ) * (n : ℝ) + (q : ℝ) * ((q : ℝ) - 8) / 4 =
          ((q : ℝ) ^ 2 + 8 * (q : ℝ) * ((n : ℝ) - 1)) / 4 := by ring
    rw [heq]
    nlinarith
  have hlt :
      Real.sqrt (2 * (q : ℝ) * (n : ℝ) + (q : ℝ) * ((q : ℝ) - 8) / 4) <
        Real.sqrt (2 * (q : ℝ) * (n : ℝ)) :=
    Real.sqrt_lt_sqrt hrad_nonneg (by nlinarith)
  linarith

/-- For $q = 8$ and $n \ge 1$, the error term satisfies $\theta_8(n) \le 1$. -/
theorem hiccupError_eight_le_one {n : ℕ} (hn : 1 ≤ n) :
    hiccupError 8 n ≤ 1 := by
  have h := hiccupError_le_one_add_max_div (q := 8) (by decide) hn
  push_cast at h
  norm_num at h
  exact h

/-- At every positive even square $(2 m)^2$ ($m \ge 1$), $\theta_8((2 m)^2) = 0$. -/
theorem hiccupError_eight_even_sq {m : ℕ} (hm : 1 ≤ m) :
    hiccupError 8 ((2 * m) ^ 2) = 0 := by
  have hn : 1 ≤ (2 * m) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hnot_odd : ¬ (IsSquare ((2 * m) ^ 2) ∧ Odd ((2 * m) ^ 2)) := by
    rintro ⟨_, k, hk⟩
    have h4 : (2 * m) ^ 2 = 4 * (m * m) := by ring
    omega
  have hseq := intCast_stdHiccupSeq_eight_eq hn
  simp only [hnot_odd, ↓reduceIte, add_zero] at hseq
  have hsqrt1 : Real.sqrt (((2 * m) ^ 2 : ℕ) : ℝ) = 2 * (m : ℝ) := by
    rw [Nat.cast_pow, Real.sqrt_sq (by positivity)]
    push_cast
    ring
  have hsq_int :
      (Real.sqrt (((2 * m) ^ 2 : ℕ) : ℝ) + 2) ^ 2 = (((2 * (m : ℤ) + 2) ^ 2 : ℤ) : ℝ) := by
    rw [hsqrt1]
    push_cast
    ring
  rw [hsq_int, Int.ceil_intCast] at hseq
  have hseq_real : (stdHiccupSeq 8 ((2 * m) ^ 2) : ℝ) = (2 * (m : ℝ) + 2) ^ 2 := by
    have hcast : ((stdHiccupSeq 8 ((2 * m) ^ 2) : ℤ) : ℝ) = (((2 * (m : ℤ) + 2) ^ 2 : ℤ) : ℝ) :=
      congrArg Int.cast hseq
    simpa using hcast
  have hsqrt16 : Real.sqrt (2 * ((8 : ℕ) : ℝ) * ((2 * m) ^ 2 : ℕ)) = 8 * (m : ℝ) := by
    have heq : 2 * ((8 : ℕ) : ℝ) * (((2 * m) ^ 2 : ℕ) : ℝ) = (8 * (m : ℝ)) ^ 2 := by
      push_cast
      ring
    rw [heq, Real.sqrt_sq (by positivity)]
  rw [hiccupError_def, hseq_real, hsqrt16]
  push_cast
  ring

/-- At every odd square $(2 m + 1)^2$ ($m \ge 0$), $\theta_8((2 m + 1)^2) = 1$. -/
theorem hiccupError_eight_odd_sq (m : ℕ) :
    hiccupError 8 ((2 * m + 1) ^ 2) = 1 := by
  have hn : 1 ≤ (2 * m + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hodd_sq : IsSquare ((2 * m + 1) ^ 2) ∧ Odd ((2 * m + 1) ^ 2) :=
    ⟨⟨2 * m + 1, sq (2 * m + 1)⟩, ⟨2 * m ^ 2 + 2 * m, by ring⟩⟩
  have hseq := intCast_stdHiccupSeq_eight_eq hn
  simp only [hodd_sq, and_self, ↓reduceIte] at hseq
  have hsqrt1 : Real.sqrt (((2 * m + 1) ^ 2 : ℕ) : ℝ) = 2 * (m : ℝ) + 1 := by
    rw [Nat.cast_pow, Real.sqrt_sq (by positivity)]
    push_cast
    ring
  have hsq_int :
      (Real.sqrt (((2 * m + 1) ^ 2 : ℕ) : ℝ) + 2) ^ 2 = (((2 * (m : ℤ) + 3) ^ 2 : ℤ) : ℝ) := by
    rw [hsqrt1]
    push_cast
    ring
  rw [hsq_int, Int.ceil_intCast] at hseq
  have hseq_real : (stdHiccupSeq 8 ((2 * m + 1) ^ 2) : ℝ) = (2 * (m : ℝ) + 3) ^ 2 + 1 := by
    have hcast :
        ((stdHiccupSeq 8 ((2 * m + 1) ^ 2) : ℤ) : ℝ) =
          (((2 * (m : ℤ) + 3) ^ 2 + 1 : ℤ) : ℝ) :=
      congrArg Int.cast hseq
    simpa using hcast
  have hsqrt16 : Real.sqrt (2 * ((8 : ℕ) : ℝ) * ((2 * m + 1) ^ 2 : ℕ)) = 8 * (m : ℝ) + 4 := by
    have heq : 2 * ((8 : ℕ) : ℝ) * (((2 * m + 1) ^ 2 : ℕ) : ℝ) = (8 * (m : ℝ) + 4) ^ 2 := by
      push_cast
      ring
    rw [heq, Real.sqrt_sq (by positivity)]
  rw [hiccupError_def, hseq_real, hsqrt16]
  push_cast
  ring

/-- The lower endpoint $0$ of $0 \le \theta_8(n) \le 1$ is attained infinitely often for
$n \ge 1$. -/
theorem infinite_hiccupError_eight_eq_zero :
    {n : ℕ | 1 ≤ n ∧ hiccupError 8 n = 0}.Infinite := by
  refine Set.infinite_of_forall_exists_gt fun N ↦ ?_
  refine ⟨(2 * (N + 1)) ^ 2, ⟨Nat.one_le_pow _ _ (by omega), hiccupError_eight_even_sq (by omega)⟩,
    ?_⟩
  rw [sq]
  nlinarith

/-- The upper endpoint $1$ of $0 \le \theta_8(n) \le 1$ is attained infinitely often for
$n \ge 1$. -/
theorem infinite_hiccupError_eight_eq_one :
    {n : ℕ | 1 ≤ n ∧ hiccupError 8 n = 1}.Infinite := by
  refine Set.infinite_of_forall_exists_gt fun N ↦ ?_
  refine ⟨(2 * N + 1) ^ 2, ⟨Nat.one_le_pow _ _ (by omega), hiccupError_eight_odd_sq N⟩, ?_⟩
  rw [sq]
  nlinarith

/-- Uniform $O_q(1)$ bound on $a_q(n) - (n + \sqrt{2 q n})$: for every $q \ge 1$ and
$n \in \mathbb{N}$,
$|a_q(n) - (n + \sqrt{2 q n})| \le q / 2 + 1 + \max\{0, q (q - 8)\} / (8 \sqrt{2 q})$. -/
theorem abs_stdHiccupSeq_sub_add_sqrt_le {q n : ℕ} (hq : 1 ≤ q) :
    |(stdHiccupSeq q n : ℝ) - ((n : ℝ) + Real.sqrt (2 * (q : ℝ) * n))| ≤
      (q : ℝ) / 2 + 1 + max 0 ((q : ℝ) * ((q : ℝ) - 8)) / (8 * Real.sqrt (2 * (q : ℝ))) := by
  have hmax_nonneg : 0 ≤ max 0 ((q : ℝ) * ((q : ℝ) - 8)) := le_max_left _ _
  have hden_pos : 0 < 8 * Real.sqrt (2 * (q : ℝ)) := by
    have h2q : 0 < 2 * (q : ℝ) := by positivity
    positivity
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [stdHiccupSeq_zero]
    push_cast
    rw [mul_zero, Real.sqrt_zero, add_zero, sub_self, abs_zero]
    have hdiv : 0 ≤ max 0 ((q : ℝ) * ((q : ℝ) - 8)) / (8 * Real.sqrt (2 * (q : ℝ))) :=
      div_nonneg hmax_nonneg hden_pos.le
    have hq_nonneg : (0 : ℝ) ≤ (q : ℝ) / 2 := by positivity
    linarith
  · have hn : 1 ≤ n := by omega
    have hdecomp :
        (stdHiccupSeq q n : ℝ) - ((n : ℝ) + Real.sqrt (2 * (q : ℝ) * n)) =
          (q : ℝ) / 2 + hiccupError q n := by
      rw [cast_stdHiccupSeq_eq_add_hiccupError]
      ring
    have herr_lo : 0 ≤ hiccupError q n := hiccupError_nonneg hq hn
    have herr_hi := hiccupError_le_one_add_max_div hq hn
    have hq_nonneg : (0 : ℝ) ≤ (q : ℝ) / 2 := by positivity
    rw [hdecomp, abs_of_nonneg (by linarith)]
    have hn_real : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hsqrt_le : Real.sqrt (2 * (q : ℝ)) ≤ Real.sqrt (2 * (q : ℝ) * n) :=
      Real.sqrt_le_sqrt (by nlinarith [show (0 : ℝ) ≤ 2 * (q : ℝ) by positivity])
    have hdiv_le :
        max 0 ((q : ℝ) * ((q : ℝ) - 8)) / (8 * Real.sqrt (2 * (q : ℝ) * n)) ≤
          max 0 ((q : ℝ) * ((q : ℝ) - 8)) / (8 * Real.sqrt (2 * (q : ℝ))) :=
      div_le_div_of_nonneg_left hmax_nonneg hden_pos (by linarith)
    linarith

end HiccupSequence
