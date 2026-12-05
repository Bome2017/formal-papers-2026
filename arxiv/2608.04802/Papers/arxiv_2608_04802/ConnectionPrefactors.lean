module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iván Area, "Bernstein-type bases on
   $q$-quadratic lattices and Askey--Wilson / $q$-Racah connection coefficients",
   arXiv:2608.04802, https://arxiv.org/abs/2608.04802. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Standing Nonvanishing Hypotheses, Rational Witness, and Connection Prefactors

This module formalizes the standing nonvanishing hypotheses (`BasisHypotheses`, `HypothesesH`),
the exact rational witness `(3/10, 1/5, 3/20, 1/10; 3/5)` from Table 1, the unity-normalizing
prefactor `piPrefactor` and its pole-free continuation `piPrefactorContinued`, the Simeonov--Goldman
literal right-hand side `remSGLiteralRHS` (disproving the uninverted-$b$ identity and proving its
$b \mapsto b^{-1}$ repair), and the anchor prefactor `omegaPrefactor` under standard Lean axioms.

## Main declarations

* `BasisHypotheses`, `HypothesesH`: standing nonvanishing hypotheses for the generalized-power
  basis and the Askey--Wilson to $q$-Racah connection theorem.
* `table1_hypothesesH`, `table1_basisHypotheses`, `table1_norm_lt_one`,
  `table1_positivity_conditions`: exact rational witness satisfying all standing assumptions.
* `piPrefactor`, `piPrefactorContinued`: connection prefactor $\pi_{n,k}$ and its pole-free
  continuation across `BasisHypotheses`.
* `remSGLiteralRHS`, `rem_SG_literal_rhs_ne`,
  `HypothesesH.remSGLiteralRHS_inv_eq_choose_mul_piPrefactor`: counterexample and repaired
  $b \mapsto b^{-1}$ identity for the Simeonov--Goldman expression.
* `omegaPrefactor`, `HypothesesH.omegaPrefactor_ne_zero`: anchor prefactor $\omega_{n,m}$.

## Source correspondence

`Bernstein_qquadratic_v2.tex`:
* Standing hypotheses `(H1)`--`(H3)` and Table 1 witness
* Prefactors (Eqs. (33)--(34)) and Remark 3.2: the displayed right-hand side for
  $\binom{n}{k} \pi_{n,k}$ in Remark 3.2 omits the parameter inversion $b \mapsto b^{-1}$ between
  Simeonov--Goldman (2019, Eq. (6.19)) and Eq. (33). See `rem_SG_literal_rhs_ne`,
  `remSGLiteralRHS_inv_eq_choose_mul_piPrefactor`, and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2608_04802

/-! ### Standing Hypotheses and Table 1 Rational Witness -/

/-- Nonvanishing hypotheses ensuring that the degree-$n$ generalized-power family forms a basis. -/
structure BasisHypotheses (a b : ℂ) (q : ℝ) (n : ℕ) : Prop where
  /-- Positivity of $q$. -/
  hq_pos : 0 < q
  /-- Strict upper bound $q < 1$. -/
  hq_lt_one : q < 1
  /-- Nonvanishing of $a$. -/
  ha : a ≠ 0
  /-- Nonvanishing of $b$. -/
  hb : b ≠ 0
  /-- Exclusion of $a^2 = q^{-t}$ for $1 \le t \le 2n - 1$. -/
  ha_sq : ∀ t : ℕ, 1 ≤ t → t + 1 ≤ 2 * n → a ^ 2 ≠ (q : ℂ) ^ (-(t : ℤ))
  /-- Exclusion of $ab = q^{-t}$ for $0 \le t \le n - 1$. -/
  hab : ∀ t : ℕ, t < n → a * b ≠ (q : ℂ) ^ (-(t : ℤ))
  /-- Exclusion of $a / b = q^j$ for $-(n - 1) \le j \le n - 1$. -/
  ha_div_b : ∀ j : ℤ, -(n : ℤ) + 1 ≤ j → j ≤ (n : ℤ) - 1 → a / b ≠ (q : ℂ) ^ j

/-- Standing hypotheses `(H1)`--`(H3)` for Askey--Wilson to $q$-Racah connection at degree $n$. -/
structure HypothesesH (a b c d : ℂ) (q : ℝ) (n : ℕ) : Prop where
  /-- Positivity of $q$. -/
  hq_pos : 0 < q
  /-- Strict upper bound $q < 1$. -/
  hq_lt_one : q < 1
  /-- Nonvanishing of $a$. -/
  ha : a ≠ 0
  /-- Nonvanishing of $b$. -/
  hb : b ≠ 0
  /-- Nonvanishing of $c$. -/
  hc : c ≠ 0
  /-- Nonvanishing of $d$. -/
  hd : d ≠ 0
  /-- Exclusion of $a / b = q^j$ for $-(n + 1) \le j \le n + 1$. -/
  ha_div_b : ∀ j : ℤ, -(n : ℤ) - 1 ≤ j → j ≤ (n : ℤ) + 1 → a / b ≠ (q : ℂ) ^ j
  /-- Exclusion of $ab = q^{-j}$ for $0 \le j \le n - 1$. -/
  hab : ∀ j : ℕ, j < n → a * b ≠ (q : ℂ) ^ (-(j : ℤ))
  /-- Exclusion of $a^2 = q^{-j}$ for $1 \le j \le 2n - 1$. -/
  ha_sq : ∀ j : ℕ, 1 ≤ j → j + 1 ≤ 2 * n → a ^ 2 ≠ (q : ℂ) ^ (-(j : ℤ))
  /-- Exclusion of $b^2 = q^{-j}$ for $1 \le j \le 2n - 1$. -/
  hb_sq : ∀ j : ℕ, 1 ≤ j → j + 1 ≤ 2 * n → b ^ 2 ≠ (q : ℂ) ^ (-(j : ℤ))
  /-- Exclusion of $ac = q^{-j}$ for $0 \le j \le n - 1$. -/
  hac : ∀ j : ℕ, j < n → a * c ≠ (q : ℂ) ^ (-(j : ℤ))
  /-- Exclusion of $ad = q^{-j}$ for $0 \le j \le n - 1$. -/
  had : ∀ j : ℕ, j < n → a * d ≠ (q : ℂ) ^ (-(j : ℤ))
  /-- Exclusion of $bc = q^{-j}$ for $0 \le j \le n - 1$. -/
  hbc : ∀ j : ℕ, j < n → b * c ≠ (q : ℂ) ^ (-(j : ℤ))
  /-- Exclusion of $bd = q^{-j}$ for $0 \le j \le n - 1$. -/
  hbd : ∀ j : ℕ, j < n → b * d ≠ (q : ℂ) ^ (-(j : ℤ))
  /-- Exclusion of $abcd = q^{1 - j}$ for $1 \le j \le 2n - 1$. -/
  habcd : ∀ j : ℕ, 1 ≤ j → j + 1 ≤ 2 * n → a * b * c * d ≠ (q : ℂ) ^ (1 - (j : ℤ))

/-- Standing connection hypotheses imply `BasisHypotheses`. -/
theorem HypothesesH.toBasisHypotheses {a b c d : ℂ} {q : ℝ} {n : ℕ}
    (h : HypothesesH a b c d q n) : BasisHypotheses a b q n :=
  ⟨h.hq_pos, h.hq_lt_one, h.ha, h.hb, h.ha_sq, h.hab,
    fun j _ _ ↦ h.ha_div_b j (by omega) (by omega)⟩

/-- Under `BasisHypotheses`, `(q : ℂ) ≠ 0`. -/
theorem BasisHypotheses.q_ne_zero {a b : ℂ} {q : ℝ} {n : ℕ} (h : BasisHypotheses a b q n) :
    (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h.hq_pos.ne'

/-- Under `HypothesesH`, `(q : ℂ) ≠ 0`. -/
theorem HypothesesH.q_ne_zero {a b c d : ℂ} {q : ℝ} {n : ℕ} (h : HypothesesH a b c d q n) :
    (q : ℂ) ≠ 0 := h.toBasisHypotheses.q_ne_zero

/-- Under `BasisHypotheses`, `b / a ≠ q ^ j` for `-(n - 1) ≤ j ≤ n - 1`. -/
theorem BasisHypotheses.hb_div_a {a b : ℂ} {q : ℝ} {n : ℕ} (h : BasisHypotheses a b q n)
    (j : ℤ) (hj1 : -(n : ℤ) + 1 ≤ j) (hj2 : j ≤ (n : ℤ) - 1) : b / a ≠ (q : ℂ) ^ j := by
  intro heq; apply h.ha_div_b (-j) (by omega) (by omega); rw [zpow_neg, ← heq, inv_div]

/-- Under `HypothesesH`, `b / a ≠ q ^ j` for `-(n + 1) ≤ j ≤ n + 1`. -/
theorem HypothesesH.hb_div_a {a b c d : ℂ} {q : ℝ} {n : ℕ} (h : HypothesesH a b c d q n)
    (j : ℤ) (hj1 : -(n : ℤ) - 1 ≤ j) (hj2 : j ≤ (n : ℤ) + 1) : b / a ≠ (q : ℂ) ^ j := by
  intro heq; apply h.ha_div_b (-j) (by omega) (by omega); rw [zpow_neg, ← heq, inv_div]

/-- Symmetry of `HypothesesH` under swapping `a` and `b`. -/
theorem HypothesesH.symm_ab {a b c d : ℂ} {q : ℝ} {n : ℕ} (h : HypothesesH a b c d q n) :
    HypothesesH b a c d q n :=
  ⟨h.hq_pos, h.hq_lt_one, h.hb, h.ha, h.hc, h.hd, h.hb_div_a,
    fun j hj ↦ by rw [mul_comm]; exact h.hab j hj,
    h.hb_sq, h.ha_sq, h.hbc, h.hbd, h.hac, h.had,
    fun j hj1 hj2 ↦ by rw [show b * a * c * d = a * b * c * d by ring]; exact h.habcd j hj1 hj2⟩

private lemma real_lt_one_ne_zpow_nonpos {x q : ℝ} (hx : x < 1) (hq0 : 0 < q) (hq1 : q < 1)
    {m : ℤ} (hm : m ≤ 0) : (x : ℂ) ≠ (q : ℂ) ^ m := by
  intro h
  have hreal : x = q ^ m := by exact_mod_cast h
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = -(k : ℤ) := ⟨(-m).toNat, by omega⟩
  rw [zpow_neg, zpow_natCast] at hreal
  linarith [(one_le_inv₀ (pow_pos hq0 k)).mpr (pow_le_one₀ hq0.le hq1.le)]

/-- Table 1 rational witness `(3/10, 1/5, 3/20, 1/10; 3/5)` satisfies `HypothesesH` for all `n`. -/
theorem table1_hypothesesH (n : ℕ) :
    HypothesesH (3 / 10 : ℂ) (1 / 5 : ℂ) (3 / 20 : ℂ) (1 / 10 : ℂ) (3 / 5 : ℝ) n := by
  have hq0 : (0 : ℝ) < 3 / 5 := by norm_num
  have hq1 : (3 / 5 : ℝ) < 1 := by norm_num
  have hlt : ∀ {z : ℂ} {x : ℝ}, z = (x : ℂ) → x < 1 → ∀ {m : ℤ}, m ≤ 0 →
      z ≠ ((3 / 5 : ℝ) : ℂ) ^ m := fun hz hx _ hm ↦ hz ▸ real_lt_one_ne_zpow_nonpos hx hq0 hq1 hm
  refine ⟨hq0, hq1, by norm_num, by norm_num, by norm_num, by norm_num, fun j _ _ heq ↦ ?_,
    fun j _ ↦ hlt (x := 3 / 50) (by norm_num) (by norm_num) (by omega),
    fun j _ _ ↦ hlt (x := 9 / 100) (by norm_num) (by norm_num) (by omega),
    fun j _ _ ↦ hlt (x := 1 / 25) (by norm_num) (by norm_num) (by omega),
    fun j _ ↦ hlt (x := 9 / 200) (by norm_num) (by norm_num) (by omega),
    fun j _ ↦ hlt (x := 3 / 100) (by norm_num) (by norm_num) (by omega),
    fun j _ ↦ hlt (x := 3 / 100) (by norm_num) (by norm_num) (by omega),
    fun j _ ↦ hlt (x := 1 / 50) (by norm_num) (by norm_num) (by omega),
    fun j _ _ ↦ hlt (x := 9 / 10000) (by norm_num) (by norm_num) (by omega)⟩
  rw [show (3 / 10 : ℂ) / (1 / 5 : ℂ) = ((3 / 2 : ℝ) : ℂ) by norm_num] at heq
  have hreal : (3 / 2 : ℝ) = (3 / 5 : ℝ) ^ j := by exact_mod_cast heq
  rcases le_or_gt 0 j with hj | hj
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = (k : ℤ) := ⟨j.toNat, by omega⟩
    rw [zpow_natCast] at hreal; linarith [pow_le_one₀ hq0.le hq1.le (n := k)]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = -((k + 1 : ℕ) : ℤ) := ⟨(-j - 1).toNat, by omega⟩
    rw [zpow_neg, zpow_natCast, ← inv_pow, show (3 / 5 : ℝ)⁻¹ = 5 / 3 by norm_num,
      pow_succ'] at hreal
    have hge : (1 : ℝ) ≤ (5 / 3 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    nlinarith

/-- Specialization of the Table 1 witness to degree `n = 8`. -/
theorem table1_hypothesesH_eight :
    HypothesesH (3 / 10 : ℂ) (1 / 5 : ℂ) (3 / 20 : ℂ) (1 / 10 : ℂ) (3 / 5 : ℝ) 8 :=
  table1_hypothesesH 8

/-- Table 1 anchor pair `(3/10, 1/5)` with `q = 3/5` satisfies `BasisHypotheses` for all `n`. -/
theorem table1_basisHypotheses (n : ℕ) :
    BasisHypotheses (3 / 10 : ℂ) (1 / 5 : ℂ) (3 / 5 : ℝ) n :=
  (table1_hypothesesH n).toBasisHypotheses

/-- All four Table 1 parameters lie strictly inside the unit disk. -/
theorem table1_norm_lt_one :
    ‖(3 / 10 : ℂ)‖ < 1 ∧ ‖(1 / 5 : ℂ)‖ < 1 ∧ ‖(3 / 20 : ℂ)‖ < 1 ∧ ‖(1 / 10 : ℂ)‖ < 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

/-- Table 1 anchors satisfy the real positivity conditions `0 < a, b < 1`, `q < a/b < q⁻¹`,
and `a ≠ b`. -/
theorem table1_positivity_conditions :
    (0 : ℝ) < 3 / 10 ∧ (3 / 10 : ℝ) < 1 ∧ (0 : ℝ) < 1 / 5 ∧ (1 / 5 : ℝ) < 1 ∧
      (3 / 5 : ℝ) < (3 / 10) / (1 / 5) ∧ (3 / 10 : ℝ) / (1 / 5) < (3 / 5 : ℝ)⁻¹ ∧
      (3 / 10 : ℝ) ≠ 1 / 5 := by norm_num

/-! ### Shared $q$-Arithmetic Nonvanishing Helpers -/

/-- Nonvanishing of `1 - q ^ m` for `0 < q < 1` and `1 ≤ m`. -/
theorem one_sub_q_pow_ne_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {m : ℕ} (hm : 1 ≤ m) :
    1 - (q : ℂ) ^ m ≠ 0 := by
  intro heq; have hreal : 1 - q ^ m = 0 := by exact_mod_cast heq
  linarith [pow_lt_one₀ hq0.le hq1 (by omega : m ≠ 0)]

/-- Nonvanishing of `1 - q ^ m` for `0 < q < 1` and nonzero integer `m`. -/
theorem one_sub_q_zpow_ne_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {m : ℤ} (hm : m ≠ 0) :
    1 - (q : ℂ) ^ m ≠ 0 := by
  rcases lt_trichotomy m 0 with hneg | rfl | hpos
  · intro heq
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = -((k + 1 : ℕ) : ℤ) := ⟨(-m - 1).toNat, by omega⟩
    have hqk : (q : ℂ) ^ (k + 1) ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hq0.ne')
    apply one_sub_q_pow_ne_zero hq0 hq1 (Nat.succ_pos k)
    rw [zpow_neg, zpow_natCast] at heq
    have hmul : (1 - ((q : ℂ) ^ (k + 1))⁻¹) * (q : ℂ) ^ (k + 1) = 0 := by rw [heq, zero_mul]
    rw [sub_mul, one_mul, inv_mul_cancel₀ hqk] at hmul
    exact sub_eq_zero.mpr (sub_eq_zero.mp hmul).symm
  · exact absurd rfl hm
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = (k : ℤ) := ⟨m.toNat, by omega⟩
    rw [zpow_natCast]; exact one_sub_q_pow_ne_zero hq0 hq1 (by omega)

/-- Nonvanishing of `1 - u * q ^ m` from an interval exclusion `u ≠ q ^ j` at `j = -m`. -/
theorem one_sub_mul_zpow_ne_zero_of_ne {lo hi : ℤ} {u q : ℂ}
    (h : ∀ j : ℤ, lo ≤ j → j ≤ hi → u ≠ q ^ j)
    {m : ℤ} (h1 : lo ≤ -m) (h2 : -m ≤ hi) : 1 - u * q ^ m ≠ 0 := by
  intro heq; apply h (-m) h1 h2; rw [zpow_neg]
  exact eq_inv_of_mul_eq_one_left (sub_eq_zero.mp heq).symm

/-- Nonvanishing of `(x; q)_m` when `m ≤ n` and `x ≠ q ^ (-j)` for all `j < n`. -/
theorem qPochhammer_ne_zero_of_prod {x : ℂ} {q : ℝ} {n m : ℕ} (hm : m ≤ n)
    (hx : ∀ j < n, x ≠ (q : ℂ) ^ (-(j : ℤ))) : TauCeti.qPochhammer x (q : ℂ) m ≠ 0 := by
  rw [TauCeti.qPochhammer_ne_zero_iff]; intro j hj heq
  apply hx j (lt_of_lt_of_le hj hm); rw [zpow_neg, zpow_natCast]
  exact eq_inv_of_mul_eq_one_left heq

private lemma qBinom_succ_mul_one_sub {R : Type*} [CommRing R] (q : R) {n k : ℕ}
    (hk : k + 1 ≤ n) :
    QAnalogue.qBinom q n (k + 1) * (1 - q ^ (k + 1)) =
      QAnalogue.qBinom q n k * (1 - q ^ (n - k)) := by
  have hpoly : QAnalogue.polyQBinom ℤ n (k + 1) * QAnalogue.polyQInt ℤ (k + 1) =
      QAnalogue.polyQBinom ℤ n k * QAnalogue.polyQInt ℤ (n - k) := by
    have h1 := QAnalogue.qBinom_mul_qFactorial (Polynomial.X : Polynomial ℤ) hk
    have h2 := QAnalogue.qBinom_mul_qFactorial (Polynomial.X : Polynomial ℤ)
      (Nat.le_of_succ_le hk)
    have hsub : n - k = n - (k + 1) + 1 := by omega
    rw [← QAnalogue.polyQBinom_def, ← QAnalogue.polyQFactorial_def,
      ← QAnalogue.polyQFactorial_def, ← QAnalogue.polyQFactorial_def] at h1 h2
    have heq := h1.trans h2.symm
    rw [QAnalogue.polyQFactorial_succ, hsub, QAnalogue.polyQFactorial_succ] at heq; rw [hsub]
    apply (QAnalogue.isRegular_polyQFactorial ℤ (n - (k + 1))).right
    apply (QAnalogue.isRegular_polyQFactorial ℤ k).right
    linear_combination heq
  have hstep : QAnalogue.qBinom q n (k + 1) * QAnalogue.qInt q (k + 1) =
      QAnalogue.qBinom q n k * QAnalogue.qInt q (n - k) := by
    simpa only [map_mul, QAnalogue.aeval_polyQBinom, QAnalogue.aeval_polyQInt] using
      congr_arg (Polynomial.aeval q) hpoly
  linear_combination congr_arg ((1 - q) * ·) hstep -
    QAnalogue.qBinom q n (k + 1) * QAnalogue.one_sub_mul_qInt q (k + 1) +
    QAnalogue.qBinom q n k * QAnalogue.one_sub_mul_qInt q (n - k)

/-- Product formula for the Gaussian $q$-binomial coefficient over `ℂ`. -/
theorem prod_one_sub_div_eq_qBinom (q : ℂ) {n k : ℕ} (hk : k ≤ n)
    (hq : ∀ j < k, 1 - q ^ (j + 1) ≠ 0) :
    (∏ j ∈ Finset.range k, (1 - q ^ (n - j)) / (1 - q ^ (j + 1))) = QAnalogue.qBinom q n k := by
  induction k with
  | zero => simp [QAnalogue.qBinom_zero_right]
  | succ k ih =>
    rw [Finset.prod_range_succ, ih (Nat.le_of_succ_le hk) (fun j hj ↦ hq j (Nat.lt_succ_of_lt hj)),
      ← mul_div_assoc, div_eq_iff (hq k (Nat.lt_succ_self k))]
    exact (qBinom_succ_mul_one_sub q hk).symm

/-- Nonvanishing of `QAnalogue.qBinom (q : ℂ) n k` for `0 < q < 1` and `k ≤ n`. -/
theorem qBinom_ne_zero_of_lt_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {n k : ℕ}
    (hk : k ≤ n) : QAnalogue.qBinom (q : ℂ) n k ≠ 0 := by
  rw [← prod_one_sub_div_eq_qBinom (q : ℂ) hk
    (fun j _ ↦ one_sub_q_pow_ne_zero hq0 hq1 (Nat.succ_pos j)), Finset.prod_ne_zero_iff]
  intro j hj; rw [Finset.mem_range] at hj
  exact div_ne_zero (one_sub_q_pow_ne_zero hq0 hq1 (by omega))
    (one_sub_q_pow_ne_zero hq0 hq1 (Nat.succ_pos j))

/-! ### Prefactors and the Simeonov--Goldman Continuation -/

private lemma qPochhammer_inv_base {u q : ℂ} (hq : q ≠ 0) (k : ℕ) :
    TauCeti.qPochhammer u q⁻¹ k = TauCeti.qPochhammer (u * q ^ (1 - (k : ℤ))) q k := by
  rw [TauCeti.qPochhammer_def, TauCeti.qPochhammer_def, ← Finset.prod_range_reflect]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  have hexp : 1 - (k : ℤ) + (j : ℤ) = -((k - 1 - j : ℕ) : ℤ) := by omega
  rw [inv_pow, ← zpow_natCast, ← zpow_neg, ← hexp, zpow_add₀ hq, zpow_natCast, mul_assoc]

private lemma prod_range_zpow_neg {q : ℂ} (hq : q ≠ 0) (k : ℕ) :
    (∏ j ∈ Finset.range k, q ^ (-(j : ℤ))) = q ^ (-(k.choose 2 : ℤ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih, ← zpow_add₀ hq, Nat.choose_succ_succ, Nat.choose_one_right]
    congr 1; push_cast; ring

private lemma qPochhammer_inv_both {u q : ℂ} (hu : u ≠ 0) (hq : q ≠ 0) (k : ℕ) :
    TauCeti.qPochhammer u q⁻¹ k =
      (-1 : ℂ) ^ k * u ^ k * q ^ (-(k.choose 2 : ℤ)) * TauCeti.qPochhammer u⁻¹ q k := by
  rw [TauCeti.qPochhammer_def, TauCeti.qPochhammer_def]
  have hfac : ∀ j : ℕ, 1 - u * (q⁻¹) ^ j =
      ((-1 : ℂ) * u * q ^ (-(j : ℤ))) * (1 - u⁻¹ * q ^ j) := fun j ↦ by
    rw [inv_pow, zpow_neg, zpow_natCast]; field_simp [hu, pow_ne_zero j hq]; ring
  simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
    prod_range_zpow_neg hq]

private lemma prod_range_zpow_succ {q : ℂ} (hq : q ≠ 0) (k : ℕ) :
    (∏ j ∈ Finset.range k, q ^ ((j : ℤ) + 1)) = q ^ ((k.choose 2 : ℤ) + (k : ℤ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih, ← zpow_add₀ hq, Nat.choose_succ_succ, Nat.choose_one_right]
    congr 1; push_cast; ring

private lemma qPochhammer_mul_q_eq_inv {u q : ℂ} (hu : u ≠ 0) (hq : q ≠ 0) (k : ℕ) :
    TauCeti.qPochhammer (u * q) q k =
      (-1 : ℂ) ^ k * u ^ k * q ^ ((k.choose 2 : ℤ) + (k : ℤ)) *
        TauCeti.qPochhammer (u⁻¹ * q ^ (-(k : ℤ))) q k := by
  rw [TauCeti.qPochhammer_def, TauCeti.qPochhammer_def]
  have hfac : ∀ j : ℕ, 1 - u * q * q ^ j =
      ((-1 : ℂ) * u * q ^ ((j : ℤ) + 1)) * (1 - u⁻¹ * (q⁻¹) ^ (j + 1)) := fun j ↦ by
    rw [zpow_add_one₀ hq, zpow_natCast, inv_pow]; field_simp [hu, pow_ne_zero (j + 1) hq]; ring
  simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
    prod_range_zpow_succ hq]
  congr 1; rw [← Finset.prod_range_reflect]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  have hexp : -(k : ℤ) + (j : ℤ) = -((k - 1 - j + 1 : ℕ) : ℤ) := by omega
  rw [inv_pow, ← zpow_natCast, ← zpow_neg, ← hexp, zpow_add₀ hq, zpow_natCast, mul_assoc]

/-- Unity-normalizing prefactor $\pi_{n,k}$ of the Askey--Wilson to $q$-Racah connection. -/
noncomputable def piPrefactor (a b q : ℂ) (n k : ℕ) : ℂ :=
  (q ^ k / (n.choose k : ℂ)) * QAnalogue.qBinom q n k *
    (1 - (b / a) * q ^ ((n : ℤ) - 2 * (k : ℤ))) /
    (TauCeti.qPochhammer (a * b) q n * TauCeti.qPochhammer (b / a) q (n - k) *
      (1 - (b / a) * q ^ ((n : ℤ) - (k : ℤ))) * TauCeti.qPochhammer (a / b * q) q k)

/-- Explicit formula for `piPrefactor`. -/
theorem piPrefactor_def (a b q : ℂ) (n k : ℕ) :
    piPrefactor a b q n k =
      (q ^ k / (n.choose k : ℂ)) * QAnalogue.qBinom q n k *
        (1 - (b / a) * q ^ ((n : ℤ) - 2 * (k : ℤ))) /
        (TauCeti.qPochhammer (a * b) q n * TauCeti.qPochhammer (b / a) q (n - k) *
          (1 - (b / a) * q ^ ((n : ℤ) - (k : ℤ))) * TauCeti.qPochhammer (a / b * q) q k) := by
  rfl

/-- Pole-free rational continuation of $\pi_{n,k}$ valid across all of `BasisHypotheses`. -/
noncomputable def piPrefactorContinued (a b q : ℂ) (n k : ℕ) : ℂ :=
  ((-1 : ℂ) ^ k * q ^ (-(k.choose 2 : ℤ)) * (b / a) ^ k * QAnalogue.qBinom q n k) /
    ((n.choose k : ℂ) * TauCeti.qPochhammer (a * b) q n *
      TauCeti.qPochhammer (b / a * q ^ ((n : ℤ) - (k : ℤ))) q⁻¹ k *
      TauCeti.qPochhammer (b / a * q ^ (-(k : ℤ))) q (n - k))

/-- Explicit formula for `piPrefactorContinued`. -/
theorem piPrefactorContinued_def (a b q : ℂ) (n k : ℕ) :
    piPrefactorContinued a b q n k =
      ((-1 : ℂ) ^ k * q ^ (-(k.choose 2 : ℤ)) * (b / a) ^ k * QAnalogue.qBinom q n k) /
        ((n.choose k : ℂ) * TauCeti.qPochhammer (a * b) q n *
          TauCeti.qPochhammer (b / a * q ^ ((n : ℤ) - (k : ℤ))) q⁻¹ k *
          TauCeti.qPochhammer (b / a * q ^ (-(k : ℤ))) q (n - k)) := by
  rfl

/-- Under `BasisHypotheses` and `k ≤ n`, every denominator factor of `piPrefactorContinued` is
nonzero. -/
theorem BasisHypotheses.piPrefactorContinued_denom_factors_ne_zero {a b : ℂ} {q : ℝ} {n k : ℕ}
    (h : BasisHypotheses a b q n) (hk : k ≤ n) :
    (n.choose k : ℂ) ≠ 0 ∧ TauCeti.qPochhammer (a * b) (q : ℂ) n ≠ 0 ∧
      TauCeti.qPochhammer (b / a * (q : ℂ) ^ ((n : ℤ) - (k : ℤ))) (q : ℂ)⁻¹ k ≠ 0 ∧
      TauCeti.qPochhammer (b / a * (q : ℂ) ^ (-(k : ℤ))) (q : ℂ) (n - k) ≠ 0 := by
  have hqc := h.q_ne_zero
  refine ⟨Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne', qPochhammer_ne_zero_of_prod le_rfl h.hab,
    TauCeti.qPochhammer_ne_zero_iff.mpr fun j hj heq ↦ ?_,
    TauCeti.qPochhammer_ne_zero_iff.mpr fun j hj heq ↦ ?_⟩
  · rw [inv_pow, ← zpow_natCast, ← zpow_neg, mul_assoc, ← zpow_add₀ hqc] at heq
    exact h.hb_div_a (-(((n : ℤ) - (k : ℤ)) + -(j : ℤ))) (by omega) (by omega)
      (by rw [zpow_neg]; exact eq_inv_of_mul_eq_one_left heq)
  · rw [← zpow_natCast, mul_assoc, ← zpow_add₀ hqc] at heq
    exact h.hb_div_a (-(-(k : ℤ) + (j : ℤ))) (by omega) (by omega)
      (by rw [zpow_neg]; exact eq_inv_of_mul_eq_one_left heq)

/-- Under `BasisHypotheses` and `k ≤ n`, the denominator of `piPrefactorContinued` is nonzero. -/
theorem BasisHypotheses.piPrefactorContinued_denom_ne_zero {a b : ℂ} {q : ℝ} {n k : ℕ}
    (h : BasisHypotheses a b q n) (hk : k ≤ n) :
    (n.choose k : ℂ) * TauCeti.qPochhammer (a * b) (q : ℂ) n *
      TauCeti.qPochhammer (b / a * (q : ℂ) ^ ((n : ℤ) - (k : ℤ))) (q : ℂ)⁻¹ k *
      TauCeti.qPochhammer (b / a * (q : ℂ) ^ (-(k : ℤ))) (q : ℂ) (n - k) ≠ 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := h.piPrefactorContinued_denom_factors_ne_zero hk
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) h4

/-- Under `BasisHypotheses` and `k ≤ n`, `piPrefactorContinued` is nonzero. -/
theorem BasisHypotheses.piPrefactorContinued_ne_zero {a b : ℂ} {q : ℝ} {n k : ℕ}
    (h : BasisHypotheses a b q n) (hk : k ≤ n) :
    piPrefactorContinued a b (q : ℂ) n k ≠ 0 := by
  rw [piPrefactorContinued_def]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero k (by norm_num))
    (zpow_ne_zero _ h.q_ne_zero)) (pow_ne_zero k (div_ne_zero h.hb h.ha)))
    (qBinom_ne_zero_of_lt_one h.hq_pos h.hq_lt_one hk)) (h.piPrefactorContinued_denom_ne_zero hk)

/-- Endpoint value of `piPrefactorContinued` at `k = 0`. -/
@[simp] theorem piPrefactorContinued_zero (a b q : ℂ) (n : ℕ) :
    piPrefactorContinued a b q n 0 =
      1 / (TauCeti.qPochhammer (b / a) q n * TauCeti.qPochhammer (a * b) q n) := by
  simp [piPrefactorContinued_def, QAnalogue.qBinom_zero_right, TauCeti.qPochhammer_zero, mul_comm]

/-- Endpoint value of `piPrefactorContinued` at `k = n`. -/
theorem piPrefactorContinued_self {a b q : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hq : q ≠ 0) (n : ℕ) :
    piPrefactorContinued a b q n n =
      1 / (TauCeti.qPochhammer (a / b) q n * TauCeti.qPochhammer (a * b) q n) := by
  rw [piPrefactorContinued_def]
  simp only [Nat.choose_self, Nat.cast_one, one_mul, sub_self, zpow_zero, mul_one,
    Nat.sub_self, TauCeti.qPochhammer_zero, QAnalogue.qBinom_self]
  rw [qPochhammer_inv_both (div_ne_zero hb ha) hq n, inv_div]
  have hc : (-1 : ℂ) ^ n * (q ^ (-(n.choose 2 : ℤ)) * (b / a) ^ n) ≠ 0 :=
    mul_ne_zero (pow_ne_zero n (by norm_num))
      (mul_ne_zero (zpow_ne_zero _ hq) (pow_ne_zero n (div_ne_zero hb ha)))
  rw [show (-1 : ℂ) ^ n * q ^ (-(n.choose 2 : ℤ)) * (b / a) ^ n =
      (-1 : ℂ) ^ n * (q ^ (-(n.choose 2 : ℤ)) * (b / a) ^ n) * 1 by ring,
    show TauCeti.qPochhammer (a * b) q n *
      ((-1 : ℂ) ^ n * (b / a) ^ n * q ^ (-(n.choose 2 : ℤ)) * TauCeti.qPochhammer (a / b) q n) =
      (-1 : ℂ) ^ n * (q ^ (-(n.choose 2 : ℤ)) * (b / a) ^ n) *
        (TauCeti.qPochhammer (a / b) q n * TauCeti.qPochhammer (a * b) q n) by ring]
  exact mul_div_mul_left 1 _ hc

/-- Agreement of `piPrefactor` with `piPrefactorContinued` away from removable singularities. -/
theorem piPrefactor_eq_piPrefactorContinued {a b q : ℂ} {n k : ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hq : q ≠ 0) (hk : k ≤ n)
    (h1 : 1 - (b / a) * q ^ ((n : ℤ) - (k : ℤ)) ≠ 0)
    (h2 : TauCeti.qPochhammer (b / a) q (n - k) ≠ 0)
    (h3 : TauCeti.qPochhammer (a * b) q n ≠ 0)
    (h4 : TauCeti.qPochhammer (a / b * q) q k ≠ 0) :
    piPrefactor a b q n k = piPrefactorContinued a b q n k := by
  let u : ℂ := b / a * q ^ (-(k : ℤ))
  have hchoose : (n.choose k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'
  have hp1 : TauCeti.qPochhammer (a / b * q) q k =
      (-1 : ℂ) ^ k * (a / b) ^ k * q ^ ((k.choose 2 : ℤ) + (k : ℤ)) *
        TauCeti.qPochhammer u q k := by
    simpa only [u, inv_div] using qPochhammer_mul_q_eq_inv (div_ne_zero ha hb) hq k
  have hp_left : TauCeti.qPochhammer u q k * TauCeti.qPochhammer (b / a) q (n - k) *
      (1 - (b / a) * q ^ ((n : ℤ) - (k : ℤ))) = TauCeti.qPochhammer u q (n + 1) := by
    have hnk : k + (n - k) = n := Nat.add_sub_of_le hk
    have hs1 : u * q ^ k = b / a := by
      simp only [u, mul_assoc, ← zpow_natCast, ← zpow_add₀ hq, neg_add_cancel, zpow_zero,
        mul_one]
    have hs2 : u * q ^ n = (b / a) * q ^ ((n : ℤ) - (k : ℤ)) := by
      simp only [u, mul_assoc, ← zpow_natCast, ← zpow_add₀ hq]; congr 2; ring
    rw [TauCeti.qPochhammer_succ, ← hs2]
    conv_rhs => rw [← hnk, TauCeti.qPochhammer_add, hs1, hnk]
  have hp_right : (1 - (b / a) * q ^ ((n : ℤ) - 2 * (k : ℤ))) *
      (TauCeti.qPochhammer (b / a * q ^ ((n : ℤ) - (k : ℤ))) q⁻¹ k *
        TauCeti.qPochhammer u q (n - k)) = TauCeti.qPochhammer u q (n + 1) := by
    rw [qPochhammer_inv_base hq k]
    have hexp1 : b / a * q ^ ((n : ℤ) - (k : ℤ)) * q ^ (1 - (k : ℤ)) =
        b / a * q ^ ((n : ℤ) - 2 * (k : ℤ)) * q := by
      rw [mul_assoc, ← zpow_add₀ hq, mul_assoc, ← zpow_add_one₀ hq]; congr 2; ring
    have hexp2 : u * q ^ (n - k) = b / a * q ^ ((n : ℤ) - 2 * (k : ℤ)) := by
      simp only [u, mul_assoc, ← zpow_natCast, ← zpow_add₀ hq, Int.ofNat_sub hk]
      congr 2; ring
    rw [hexp1, ← mul_assoc, ← TauCeti.qPochhammer_succ_left,
      mul_comm _ (TauCeti.qPochhammer u _ _), ← hexp2, ← TauCeti.qPochhammer_add,
      show (n - k) + (k + 1) = n + 1 by omega]
  have hu_ne : TauCeti.qPochhammer u q k ≠ 0 :=
    fun hz ↦ h4 (by rw [hz, mul_zero] at hp1; exact hp1)
  have hP_ne : TauCeti.qPochhammer u q (n + 1) ≠ 0 := by
    rw [← hp_left]; exact mul_ne_zero (mul_ne_zero hu_ne h2) h1
  have hD2 : (n.choose k : ℂ) * TauCeti.qPochhammer (a * b) q n *
      TauCeti.qPochhammer (b / a * q ^ ((n : ℤ) - (k : ℤ))) q⁻¹ k *
      TauCeti.qPochhammer u q (n - k) ≠ 0 := by
    have hcn : TauCeti.qPochhammer (b / a * q ^ ((n : ℤ) - (k : ℤ))) q⁻¹ k *
        TauCeti.qPochhammer u q (n - k) ≠ 0 :=
      fun hz ↦ hP_ne (by rw [hz, mul_zero] at hp_right; exact hp_right.symm)
    simpa only [mul_assoc] using mul_ne_zero (mul_ne_zero hchoose h3) hcn
  rw [piPrefactor_def, piPrefactorContinued_def,
    div_eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero h3 h2) h1) h4) hD2]
  have hscalar : (-1 : ℂ) ^ k * q ^ (-(k.choose 2 : ℤ)) * (b / a) ^ k *
      ((-1 : ℂ) ^ k * (a / b) ^ k * q ^ ((k.choose 2 : ℤ) + (k : ℤ))) = q ^ k := by
    have hba_ab : (b / a) * (a / b) = 1 := by field_simp [ha, hb]
    calc (-1 : ℂ) ^ k * q ^ (-(k.choose 2 : ℤ)) * (b / a) ^ k *
          ((-1 : ℂ) ^ k * (a / b) ^ k * q ^ ((k.choose 2 : ℤ) + (k : ℤ)))
      _ = ((-1 : ℂ) * -1) ^ k * ((b / a) * (a / b)) ^ k *
          (q ^ (-(k.choose 2 : ℤ)) * q ^ ((k.choose 2 : ℤ) + (k : ℤ))) := by
          rw [mul_pow, mul_pow]; ring
      _ = q ^ k := by
          rw [show (-1 : ℂ) * -1 = 1 by ring, one_pow, hba_ab, one_pow, one_mul, one_mul,
            ← zpow_add₀ hq, neg_add_cancel_left, zpow_natCast]
  set P := QAnalogue.qBinom q n k * TauCeti.qPochhammer (a * b) q n
  set S := (-1 : ℂ) ^ k * q ^ (-(k.choose 2 : ℤ)) * (b / a) ^ k
  set F := (-1 : ℂ) ^ k * (a / b) ^ k * q ^ ((k.choose 2 : ℤ) + (k : ℤ))
  have hL : (q ^ k / (n.choose k : ℂ)) * QAnalogue.qBinom q n k *
      (1 - (b / a) * q ^ ((n : ℤ) - 2 * (k : ℤ))) *
      ((n.choose k : ℂ) * TauCeti.qPochhammer (a * b) q n *
        TauCeti.qPochhammer (b / a * q ^ ((n : ℤ) - (k : ℤ))) q⁻¹ k *
        TauCeti.qPochhammer u q (n - k)) =
      q ^ k * P * TauCeti.qPochhammer u q (n + 1) := by
    calc _ = (q ^ k / (n.choose k : ℂ) * (n.choose k : ℂ)) * P *
          ((1 - (b / a) * q ^ ((n : ℤ) - 2 * (k : ℤ))) *
            (TauCeti.qPochhammer (b / a * q ^ ((n : ℤ) - (k : ℤ))) q⁻¹ k *
              TauCeti.qPochhammer u q (n - k))) := by simp only [P]; ring
      _ = _ := by rw [div_mul_cancel₀ _ hchoose, hp_right]
  have hR : S * QAnalogue.qBinom q n k *
      (TauCeti.qPochhammer (a * b) q n * TauCeti.qPochhammer (b / a) q (n - k) *
        (1 - (b / a) * q ^ ((n : ℤ) - (k : ℤ))) * TauCeti.qPochhammer (a / b * q) q k) =
      q ^ k * P * TauCeti.qPochhammer u q (n + 1) := by
    calc _ = (S * F) * P *
          (TauCeti.qPochhammer u q k * TauCeti.qPochhammer (b / a) q (n - k) *
            (1 - (b / a) * q ^ ((n : ℤ) - (k : ℤ)))) := by
          rw [hp1]; simp only [P, S, F]; ring
      _ = _ := by rw [hscalar, hp_left]
  exact hL.trans hR.symm

/-- Under `HypothesesH`, all denominator factors of `piPrefactor` are nonzero for `k ≤ n`. -/
theorem HypothesesH.piPrefactor_denom_factors_ne_zero {a b c d : ℂ} {q : ℝ} {n k : ℕ}
    (h : HypothesesH a b c d q n) (hk : k ≤ n) :
    (n.choose k : ℂ) ≠ 0 ∧ TauCeti.qPochhammer (a * b) (q : ℂ) n ≠ 0 ∧
      TauCeti.qPochhammer (b / a) (q : ℂ) (n - k) ≠ 0 ∧
      1 - (b / a) * (q : ℂ) ^ ((n : ℤ) - (k : ℤ)) ≠ 0 ∧
      TauCeti.qPochhammer (a / b * (q : ℂ)) (q : ℂ) k ≠ 0 := by
  refine ⟨Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne', qPochhammer_ne_zero_of_prod le_rfl h.hab,
    TauCeti.qPochhammer_ne_zero_iff.mpr fun j hj heq ↦ ?_,
    one_sub_mul_zpow_ne_zero_of_ne h.hb_div_a (by omega) (by omega),
    TauCeti.qPochhammer_ne_zero_iff.mpr fun j hj heq ↦ ?_⟩
  · exact h.hb_div_a (-(j : ℤ)) (by omega) (by omega)
      (by rw [zpow_neg, zpow_natCast]; exact eq_inv_of_mul_eq_one_left heq)
  · rw [mul_assoc, ← pow_succ'] at heq
    exact h.ha_div_b (-((j + 1 : ℕ) : ℤ)) (by omega) (by omega)
      (by rw [zpow_neg, zpow_natCast]; exact eq_inv_of_mul_eq_one_left heq)

/-- Under `HypothesesH` and `k ≤ n`, `piPrefactor` agrees with `piPrefactorContinued`. -/
theorem HypothesesH.piPrefactor_eq_piPrefactorContinued {a b c d : ℂ} {q : ℝ} {n k : ℕ}
    (h : HypothesesH a b c d q n) (hk : k ≤ n) :
    piPrefactor a b (q : ℂ) n k = piPrefactorContinued a b (q : ℂ) n k := by
  obtain ⟨_, h3, h2, h1, h4⟩ := h.piPrefactor_denom_factors_ne_zero hk
  exact Papers.arxiv_2608_04802.piPrefactor_eq_piPrefactorContinued
    h.ha h.hb h.q_ne_zero hk h1 h2 h3 h4

/-- Endpoint value of `piPrefactor` at `k = 0` under `HypothesesH`. -/
theorem HypothesesH.piPrefactor_zero {a b c d : ℂ} {q : ℝ} {n : ℕ} (h : HypothesesH a b c d q n) :
    piPrefactor a b (q : ℂ) n 0 =
      1 / (TauCeti.qPochhammer (b / a) (q : ℂ) n * TauCeti.qPochhammer (a * b) (q : ℂ) n) := by
  rw [h.piPrefactor_eq_piPrefactorContinued (Nat.zero_le n), piPrefactorContinued_zero]

/-- Endpoint value of `piPrefactor` at `k = n` under `HypothesesH`. -/
theorem HypothesesH.piPrefactor_self {a b c d : ℂ} {q : ℝ} {n : ℕ} (h : HypothesesH a b c d q n) :
    piPrefactor a b (q : ℂ) n n =
      1 / (TauCeti.qPochhammer (a / b) (q : ℂ) n * TauCeti.qPochhammer (a * b) (q : ℂ) n) := by
  rw [h.piPrefactor_eq_piPrefactorContinued le_rfl,
    piPrefactorContinued_self h.ha h.hb h.q_ne_zero n]

/-- Literal right-hand side displayed for $\binom{n}{k} \pi_{n,k}$ prior to $b \mapsto b^{-1}$. -/
noncomputable def remSGLiteralRHS (a b q : ℂ) (n k : ℕ) : ℂ :=
  ((-1 : ℂ) ^ k * q ^ (-(k.choose 2 : ℤ)) / (a * b) ^ k * QAnalogue.qBinom q n k) /
    (TauCeti.qPochhammer (a / b) q n *
      TauCeti.qPochhammer (q ^ ((n : ℤ) - (k : ℤ)) / (a * b)) q⁻¹ k *
      TauCeti.qPochhammer (q ^ (-(k : ℤ)) / (a * b)) q (n - k))

/-- Explicit formula for `remSGLiteralRHS`. -/
theorem remSGLiteralRHS_def (a b q : ℂ) (n k : ℕ) :
    remSGLiteralRHS a b q n k =
      ((-1 : ℂ) ^ k * q ^ (-(k.choose 2 : ℤ)) / (a * b) ^ k * QAnalogue.qBinom q n k) /
        (TauCeti.qPochhammer (a / b) q n *
          TauCeti.qPochhammer (q ^ ((n : ℤ) - (k : ℤ)) / (a * b)) q⁻¹ k *
          TauCeti.qPochhammer (q ^ (-(k : ℤ)) / (a * b)) q (n - k)) := by
  rfl

/-- Counterexample showing `((1).choose 0) * piPrefactor ≠ remSGLiteralRHS` at Table 1 values. -/
theorem rem_SG_literal_rhs_ne :
    HypothesesH (3 / 10) (1 / 5) (3 / 20) (1 / 10) (3 / 5) 1 ∧
      ((1 : ℕ).choose 0 : ℂ) * piPrefactor (3 / 10) (1 / 5) (3 / 5) 1 0 = 150 / 47 ∧
      remSGLiteralRHS (3 / 10) (1 / 5) (3 / 5) 1 0 = 6 / 47 ∧
      ((1 : ℕ).choose 0 : ℂ) * piPrefactor (3 / 10) (1 / 5) (3 / 5) 1 0 ≠
        remSGLiteralRHS (3 / 10) (1 / 5) (3 / 5) 1 0 := by
  have hpi : ((1 : ℕ).choose 0 : ℂ) * piPrefactor (3 / 10) (1 / 5) (3 / 5) 1 0 = 150 / 47 := by
    have h := (table1_hypothesesH 1).piPrefactor_zero
    rw [show ((3 / 5 : ℝ) : ℂ) = (3 / 5 : ℂ) by norm_num] at h
    rw [h, TauCeti.qPochhammer_one, TauCeti.qPochhammer_one]; norm_num
  have hsg : remSGLiteralRHS (3 / 10) (1 / 5) (3 / 5) 1 0 = 6 / 47 := by
    simp only [remSGLiteralRHS_def, QAnalogue.qBinom_zero_right, TauCeti.qPochhammer_zero,
      TauCeti.qPochhammer_one]; norm_num
  refine ⟨table1_hypothesesH 1, hpi, hsg, ?_⟩
  rw [hpi, hsg]; norm_num

/-- Substituting `b ↦ b⁻¹` in `remSGLiteralRHS` gives `(n.choose k : ℂ) * piPrefactorContinued`.
-/
theorem remSGLiteralRHS_inv_eq_choose_mul_piPrefactorContinued (a b q : ℂ) {n k : ℕ}
    (hk : k ≤ n) :
    remSGLiteralRHS a b⁻¹ q n k = (n.choose k : ℂ) * piPrefactorContinued a b q n k := by
  have hchoose : (n.choose k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'
  rw [remSGLiteralRHS_def, piPrefactorContinued_def,
    show a * b⁻¹ = a / b from (div_eq_mul_inv a b).symm, div_inv_eq_mul,
    show q ^ ((n : ℤ) - (k : ℤ)) / (a / b) = b / a * q ^ ((n : ℤ) - (k : ℤ)) by
      rw [div_div_eq_mul_div]; ring,
    show q ^ (-(k : ℤ)) / (a / b) = b / a * q ^ (-(k : ℤ)) by rw [div_div_eq_mul_div]; ring,
    show (-1 : ℂ) ^ k * q ^ (-(k.choose 2 : ℤ)) / (a / b) ^ k =
      (-1 : ℂ) ^ k * q ^ (-(k.choose 2 : ℤ)) * (b / a) ^ k by
      rw [div_eq_mul_inv, ← inv_pow, inv_div]]
  set Y := TauCeti.qPochhammer (a * b) q n *
    TauCeti.qPochhammer (b / a * q ^ ((n : ℤ) - (k : ℤ))) q⁻¹ k *
    TauCeti.qPochhammer (b / a * q ^ (-(k : ℤ))) q (n - k)
  rw [show (n.choose k : ℂ) * TauCeti.qPochhammer (a * b) q n *
      TauCeti.qPochhammer (b / a * q ^ ((n : ℤ) - (k : ℤ))) q⁻¹ k *
      TauCeti.qPochhammer (b / a * q ^ (-(k : ℤ))) q (n - k) = (n.choose k : ℂ) * Y by
      simp only [Y, mul_assoc], ← mul_div_assoc, mul_div_mul_left _ _ hchoose]

/-- Under `HypothesesH`, `remSGLiteralRHS a b⁻¹ q n k = (n.choose k : ℂ) * piPrefactor a b q n k`.
-/
theorem HypothesesH.remSGLiteralRHS_inv_eq_choose_mul_piPrefactor {a b c d : ℂ} {q : ℝ}
    {n k : ℕ} (h : HypothesesH a b c d q n) (hk : k ≤ n) :
    remSGLiteralRHS a b⁻¹ (q : ℂ) n k = (n.choose k : ℂ) * piPrefactor a b (q : ℂ) n k := by
  rw [remSGLiteralRHS_inv_eq_choose_mul_piPrefactorContinued _ _ _ hk,
    h.piPrefactor_eq_piPrefactorContinued hk]

/-- Anchor prefactor $\omega_{n,m} = a^{-m} (ab; q)_m (ac; q)_m (ad; q)_m$. -/
noncomputable def omegaPrefactor (a b c d q : ℂ) (m : ℕ) : ℂ :=
  a ^ (-(m : ℤ)) * TauCeti.qPochhammer (a * b) q m *
    TauCeti.qPochhammer (a * c) q m * TauCeti.qPochhammer (a * d) q m

/-- Explicit formula for `omegaPrefactor`. -/
theorem omegaPrefactor_def (a b c d q : ℂ) (m : ℕ) :
    omegaPrefactor a b c d q m =
      a ^ (-(m : ℤ)) * TauCeti.qPochhammer (a * b) q m *
        TauCeti.qPochhammer (a * c) q m * TauCeti.qPochhammer (a * d) q m := by rfl

/-- Value of `omegaPrefactor` at `m = 0`. -/
@[simp] theorem omegaPrefactor_zero (a b c d q : ℂ) : omegaPrefactor a b c d q 0 = 1 := by
  simp [omegaPrefactor_def, TauCeti.qPochhammer_zero]

/-- Nonvanishing of `omegaPrefactor` for `m ≤ n` under `HypothesesH`. -/
theorem HypothesesH.omegaPrefactor_ne_zero {a b c d : ℂ} {q : ℝ} {n m : ℕ}
    (h : HypothesesH a b c d q n) (hm : m ≤ n) : omegaPrefactor a b c d (q : ℂ) m ≠ 0 := by
  rw [omegaPrefactor_def]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (zpow_ne_zero _ h.ha)
    (qPochhammer_ne_zero_of_prod hm h.hab)) (qPochhammer_ne_zero_of_prod hm h.hac))
    (qPochhammer_ne_zero_of_prod hm h.had)

end Papers.arxiv_2608_04802
