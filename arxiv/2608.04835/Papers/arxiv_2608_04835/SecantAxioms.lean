module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marek Dančo, Karel Chvalovský, Mikoláš
   Janota, "Revisiting Incremental Linearization for Nonlinear Integer Arithmetic",
   arXiv:2608.04835, https://arxiv.org/abs/2608.04835. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Group.Unbundled.Int
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Int.ModEq

import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Soundness of Linearization Axioms for Nonlinear Integer Arithmetic

This module formalizes the mathematical soundness of all linearization axiom schemas from
Section 4 and Section 3 (congruence, sign-aware power monotonicity, and
the frontier bounding-box tangent strategy) of Dančo, Chvalovský, and Janota,
*Revisiting Incremental Linearization for Nonlinear Integer Arithmetic* (`arXiv:2608.04835`),
under standard Lean axioms.

## Main definitions

* `SecantDir`: direction tag `down` (`↓`) or `up` (`↑`) for secant bounding conditions.
* `secantCond`: the domain conditions `C(x^k, v^k, ↓)` and `C(x^k, v^k, ↑)` of
  Table `\ref{tab:secant-conds}`.

## Main results

* Subsection 4.1 (`x^k`, Table `\ref{tab:pow-axioms}` and Figure `\ref{fig:secant}`):
  `pow_nonneg_of_even`, `pow_pos_iff_of_odd`, `pow_eq_zero_iff_eq_zero`,
  `pow_eq_pow_iff_of_odd`, `pow_eq_pow_iff_of_even`, `pow_gap_of_odd`, `pow_gap_of_even`,
  `pow_linLB_nonneg`, `pow_linLB_neg_even`, `pow_linLB_neg_odd`, `pow_linUB_nonneg`,
  `pow_linUB_neg_even`, `pow_linUB_neg_odd`, `pow_modEq_of_modEq`, `pow_modEq_two_iff`,
  `pow_secant_unitInterval`, `pow_secant_active_lower`, `pow_secant_active_upper`.
* Subsection 4.2 (`x^k y^l`, Tables `\ref{tab:mul-axioms}`–`\ref{tab:mul-tangent-axioms}`):
  `mulPow_nonneg_of_even_even`, `mulPow_pos_iff_of_even_odd`, `mulPow_pos_iff_of_odd_even`,
  `mulPow_pos_iff_of_odd_odd`, `mulPow_eq_zero_of_left`, `mulPow_eq_zero_of_right`,
  `mulPow_eq_of_left`, `mulPow_eq_of_right`, `mulPow_eq_of_both`, `mulPow_modEq_of_modEq`,
  `mulPow_modEq_two_not_converse`, `secantCond_down_chain`, `secantCond_up_chain`,
  `pow_nonneg_of_secantCond_of_pos`, `pow_nonpos_of_secantCond_of_neg`,
  `mulPow_linLB_pos_pos`, `mulPow_linLB_pos_neg`, `mulPow_linLB_neg_pos`,
  `mulPow_linLB_neg_neg`, `mulPow_linUB_pos_pos`, `mulPow_linUB_pos_neg`,
  `mulPow_linUB_neg_pos`, `mulPow_linUB_neg_neg`, `tangent_plane_sub_eq`,
  `mul_tangent_gt_lt`, `mul_tangent_lt_gt`, `mul_tangent_lt_lt`, `mul_tangent_gt_gt`,
  `mul_mccormick_box_bounds`, and `mulPow_congr`.
* Subsection 4.3 (`div`/`mod`): `ediv_fixDivisor`, `emod_fixDivisor`,
  `ediv_largeDivisor_nonneg`, `emod_largeDivisor_nonneg`, `ediv_largeDivisor_neg`,
  `emod_largeDivisor_neg`.
-/

public section

namespace Papers.arxiv_2608_04835

section PrivateHelpers

private lemma pow_le_pow_left_of_nonneg {a b : ℤ} {n : ℕ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a ^ n ≤ b ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, pow_succ]
      have hb : 0 ≤ b := le_trans ha hab
      exact mul_le_mul ih hab ha (pow_nonneg hb n)

private lemma pow_lt_pow_left_of_nonneg {a b : ℤ} {n : ℕ} (ha : 0 ≤ a) (hab : a < b)
    (hn : n ≠ 0) : a ^ n < b ^ n := by
  cases n with
  | zero => exact absurd rfl hn
  | succ n =>
      induction n with
      | zero => simpa using hab
      | succ n ih =>
          have hb : 0 < b := lt_of_le_of_lt ha hab
          have h1 : a ^ (n + 1) < b ^ (n + 1) := ih (Nat.succ_ne_zero n)
          calc
            a ^ (n + 2) = a ^ (n + 1) * a := pow_succ a (n + 1)
            _ ≤ a ^ (n + 1) * b :=
              mul_le_mul_of_nonneg_left (le_of_lt hab) (pow_nonneg ha (n + 1))
            _ < b ^ (n + 1) * b := mul_lt_mul_of_pos_right h1 hb
            _ = b ^ (n + 2) := (pow_succ b (n + 1)).symm

private lemma even_pow_abs (x : ℤ) {k : ℕ} (hk : Even k) : |x| ^ k = x ^ k := by
  obtain ⟨m, rfl⟩ := hk
  rw [← two_mul, pow_mul, pow_mul]
  have hsq : |x| ^ 2 = x ^ 2 := by
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, neg_sq]
  rw [hsq]

private lemma odd_pow_neg (x : ℤ) {k : ℕ} (hk : Odd k) : (-x) ^ k = -(x ^ k) :=
  hk.neg_pow x

private lemma even_sub_one_odd {k : ℕ} (hk1 : 1 ≤ k) (hk : Even k) : Odd (k - 1) := by
  obtain ⟨m, rfl⟩ := hk
  cases m with
  | zero => omega
  | succ m =>
      refine ⟨m, ?_⟩
      omega

private lemma odd_sub_one_even {k : ℕ} (hk : Odd k) : Even (k - 1) := by
  obtain ⟨m, rfl⟩ := hk
  refine ⟨m, ?_⟩
  omega

private lemma odd_pow_mono {a b : ℤ} {k : ℕ} (hk : Odd k) (hab : a ≤ b) :
    a ^ k ≤ b ^ k := by
  by_cases ha : 0 ≤ a
  · exact pow_le_pow_left_of_nonneg ha hab
  · push Not at ha
    by_cases hb : 0 ≤ b
    · have h1 : a ^ k < 0 := hk.pow_neg_iff.2 ha
      have h2 : 0 ≤ b ^ k := pow_nonneg hb k
      exact le_trans (le_of_lt h1) h2
    · push Not at hb
      have hneg : (-b) ^ k ≤ (-a) ^ k :=
        pow_le_pow_left_of_nonneg (by linarith) (by linarith)
      rw [odd_pow_neg b hk, odd_pow_neg a hk] at hneg
      linarith

private lemma odd_pow_strictMono {a b : ℤ} {k : ℕ} (hk : Odd k) (hab : a < b) :
    a ^ k < b ^ k := by
  have hk0 : k ≠ 0 := by
    obtain ⟨m, rfl⟩ := hk
    omega
  by_cases ha : 0 ≤ a
  · exact pow_lt_pow_left_of_nonneg ha hab hk0
  · push Not at ha
    by_cases hb : 0 ≤ b
    · have h1 : a ^ k < 0 := hk.pow_neg_iff.2 ha
      have h2 : 0 ≤ b ^ k := pow_nonneg hb k
      exact lt_of_lt_of_le h1 h2
    · push Not at hb
      have hneg : (-b) ^ k < (-a) ^ k :=
        pow_lt_pow_left_of_nonneg (by linarith) (by linarith) hk0
      rw [odd_pow_neg b hk, odd_pow_neg a hk] at hneg
      linarith

private lemma pow_pred_mul_self (a : ℤ) {k : ℕ} (hk : 1 ≤ k) :
    a ^ (k - 1) * a = a ^ k := by
  cases k with
  | zero => omega
  | succ k => simp [pow_succ]

end PrivateHelpers

section PowAxioms

/-! ### Subsection 4.1: Axioms for Terms of the Form `x ^ k` (Table `\ref{tab:pow-axioms}`) -/

/-- *Sign* axiom (Table `\ref{tab:pow-axioms}`, `k` even): `x ^ k ≥ 0`. -/
theorem pow_nonneg_of_even {k : ℕ} (hk : Even k) (x : ℤ) : 0 ≤ x ^ k :=
  hk.pow_nonneg x

/-- *Sign* axiom (Table `\ref{tab:pow-axioms}`, `k` odd): `x > 0 ↔ x ^ k > 0`. -/
theorem pow_pos_iff_of_odd {k : ℕ} (hk : Odd k) (x : ℤ) : 0 < x ↔ 0 < x ^ k :=
  hk.pow_pos_iff.symm

/-- *Eq-zero* axiom (Table `\ref{tab:pow-axioms}`, `v = 0`, `k ≥ 1`): `x ^ k = 0 ↔ x = 0`. -/
theorem pow_eq_zero_iff_eq_zero {k : ℕ} (hk : 1 ≤ k) (x : ℤ) : x ^ k = 0 ↔ x = 0 :=
  pow_eq_zero_iff (by omega)

/-- *Eq* axiom (Table `\ref{tab:pow-axioms}`, `k` odd): `x ^ k = v ^ k ↔ x = v`. -/
theorem pow_eq_pow_iff_of_odd {k : ℕ} (hk : Odd k) (x v : ℤ) : x ^ k = v ^ k ↔ x = v := by
  constructor
  · intro h
    rcases lt_trichotomy x v with hlt | heq | hgt
    · exact absurd h (ne_of_lt (odd_pow_strictMono hk hlt))
    · exact heq
    · exact absurd h (ne_of_gt (odd_pow_strictMono hk hgt))
  · intro h
    rw [h]

/-- *Eq* axiom (Table `\ref{tab:pow-axioms}`, `k ≥ 1` even):
`x ^ k = v ^ k ↔ x = v ∨ x = -v`. -/
theorem pow_eq_pow_iff_of_even {k : ℕ} (hk1 : 1 ≤ k) (hk : Even k) (x v : ℤ) :
    x ^ k = v ^ k ↔ x = v ∨ x = -v := by
  constructor
  · intro h
    have habs : |x| ^ k = |v| ^ k := by
      rw [even_pow_abs x hk, even_pow_abs v hk, h]
    have heq : |x| = |v| := by
      rcases lt_trichotomy |x| |v| with hlt | heq | hgt
      · exact absurd habs (ne_of_lt (pow_lt_pow_left_of_nonneg (abs_nonneg x) hlt (by omega)))
      · exact heq
      · exact absurd habs (ne_of_gt (pow_lt_pow_left_of_nonneg (abs_nonneg v) hgt (by omega)))
    exact abs_eq_abs.1 heq
  · rintro (rfl | rfl)
    · rfl
    · exact hk.neg_pow v

/-- *Gap* axiom (Table `\ref{tab:pow-axioms}`, `k` odd):
`x ^ k ≤ v ^ k ∨ x ^ k ≥ (v + 1) ^ k`. -/
theorem pow_gap_of_odd {k : ℕ} (hk : Odd k) (x v : ℤ) :
    x ^ k ≤ v ^ k ∨ (v + 1) ^ k ≤ x ^ k := by
  by_cases h : x ≤ v
  · exact Or.inl (odd_pow_mono hk h)
  · exact Or.inr (odd_pow_mono hk (by omega))

/-- *Gap* axiom (Table `\ref{tab:pow-axioms}`, `k` even):
`x ^ k ≤ v ^ k ∨ x ^ k ≥ (|v| + 1) ^ k`. -/
theorem pow_gap_of_even {k : ℕ} (hk : Even k) (x v : ℤ) :
    x ^ k ≤ v ^ k ∨ (|v| + 1) ^ k ≤ x ^ k := by
  rw [← even_pow_abs x hk, ← even_pow_abs v hk]
  by_cases h : |x| ≤ |v|
  · exact Or.inl (pow_le_pow_left_of_nonneg (abs_nonneg x) h)
  · exact Or.inr (pow_le_pow_left_of_nonneg (by positivity) (by omega))

/-- *Lin. LB* axiom (Table `\ref{tab:pow-axioms}`, `v ≥ 0`):
`x ≥ v → x ^ k ≥ v ^ (k - 1) * x`. -/
theorem pow_linLB_nonneg {k : ℕ} (hk : 1 ≤ k) {v x : ℤ} (hv : 0 ≤ v) (hvx : v ≤ x) :
    v ^ (k - 1) * x ≤ x ^ k := by
  have hx : 0 ≤ x := le_trans hv hvx
  have hpow : v ^ (k - 1) ≤ x ^ (k - 1) := pow_le_pow_left_of_nonneg hv hvx
  calc
    v ^ (k - 1) * x ≤ x ^ (k - 1) * x := mul_le_mul_of_nonneg_right hpow hx
    _ = x ^ k := pow_pred_mul_self x hk

/-- *Lin. LB* axiom (Table `\ref{tab:pow-axioms}`, `v < 0`, `k` even):
`x ≤ v → x ^ k ≥ v ^ (k - 1) * x`. -/
theorem pow_linLB_neg_even {k : ℕ} (hk1 : 1 ≤ k) (hk : Even k) {v x : ℤ}
    (hv : v < 0) (hxv : x ≤ v) : v ^ (k - 1) * x ≤ x ^ k := by
  have hx : x ≤ 0 := le_of_lt (lt_of_le_of_lt hxv hv)
  have hodd : Odd (k - 1) := even_sub_one_odd hk1 hk
  have hpow : x ^ (k - 1) ≤ v ^ (k - 1) := odd_pow_mono hodd hxv
  calc
    v ^ (k - 1) * x ≤ x ^ (k - 1) * x := mul_le_mul_of_nonpos_right hpow hx
    _ = x ^ k := pow_pred_mul_self x hk1

/-- *Lin. LB* axiom (Table `\ref{tab:pow-axioms}`, `v < 0`, `k` odd):
`v ≤ x ≤ 0 → x ^ k ≥ v ^ (k - 1) * x`. -/
theorem pow_linLB_neg_odd {k : ℕ} (hk : Odd k) {v x : ℤ}
    (hv : v < 0) (hvx : v ≤ x) (hx0 : x ≤ 0) : v ^ (k - 1) * x ≤ x ^ k := by
  have hk1 : 1 ≤ k := by
    obtain ⟨m, rfl⟩ := hk
    omega
  have heven : Even (k - 1) := odd_sub_one_even hk
  have habs : |x| ≤ |v| := by
    rw [abs_of_nonpos hx0, abs_of_neg hv]
    linarith
  have hpow : x ^ (k - 1) ≤ v ^ (k - 1) := by
    rw [← even_pow_abs x heven, ← even_pow_abs v heven]
    exact pow_le_pow_left_of_nonneg (abs_nonneg x) habs
  calc
    v ^ (k - 1) * x ≤ x ^ (k - 1) * x := mul_le_mul_of_nonpos_right hpow hx0
    _ = x ^ k := pow_pred_mul_self x hk1

/-- *Lin. UB* axiom (Table `\ref{tab:pow-axioms}`, `v ≥ 0`):
`0 ≤ x ≤ v → x ^ k ≤ v ^ (k - 1) * x`. -/
theorem pow_linUB_nonneg {k : ℕ} (hk : 1 ≤ k) {v x : ℤ}
    (hx0 : 0 ≤ x) (hxv : x ≤ v) : x ^ k ≤ v ^ (k - 1) * x := by
  have hpow : x ^ (k - 1) ≤ v ^ (k - 1) := pow_le_pow_left_of_nonneg hx0 hxv
  calc
    x ^ k = x ^ (k - 1) * x := (pow_pred_mul_self x hk).symm
    _ ≤ v ^ (k - 1) * x := mul_le_mul_of_nonneg_right hpow hx0

/-- *Lin. UB* axiom (Table `\ref{tab:pow-axioms}`, `v < 0`, `k` even):
`v ≤ x ≤ 0 → x ^ k ≤ v ^ (k - 1) * x`. -/
theorem pow_linUB_neg_even {k : ℕ} (hk1 : 1 ≤ k) (hk : Even k) {v x : ℤ}
    (hvx : v ≤ x) (hx0 : x ≤ 0) : x ^ k ≤ v ^ (k - 1) * x := by
  have hodd : Odd (k - 1) := even_sub_one_odd hk1 hk
  have hpow : v ^ (k - 1) ≤ x ^ (k - 1) := odd_pow_mono hodd hvx
  calc
    x ^ k = x ^ (k - 1) * x := (pow_pred_mul_self x hk1).symm
    _ ≤ v ^ (k - 1) * x := mul_le_mul_of_nonpos_right hpow hx0

/-- *Lin. UB* axiom (Table `\ref{tab:pow-axioms}`, `v < 0`, `k` odd):
`x ≤ v → x ^ k ≤ v ^ (k - 1) * x`. -/
theorem pow_linUB_neg_odd {k : ℕ} (hk : Odd k) {v x : ℤ}
    (hv : v < 0) (hxv : x ≤ v) : x ^ k ≤ v ^ (k - 1) * x := by
  have hk1 : 1 ≤ k := by
    obtain ⟨m, rfl⟩ := hk
    omega
  have hx : x ≤ 0 := le_of_lt (lt_of_le_of_lt hxv hv)
  have heven : Even (k - 1) := odd_sub_one_even hk
  have habs : |v| ≤ |x| := by
    rw [abs_of_neg hv, abs_of_nonpos hx]
    linarith
  have hpow : v ^ (k - 1) ≤ x ^ (k - 1) := by
    rw [← even_pow_abs v heven, ← even_pow_abs x heven]
    exact pow_le_pow_left_of_nonneg (abs_nonneg v) habs
  calc
    x ^ k = x ^ (k - 1) * x := (pow_pred_mul_self x hk1).symm
    _ ≤ v ^ (k - 1) * x := mul_le_mul_of_nonpos_right hpow hx

/-- *Mod* axiom (Table `\ref{tab:pow-axioms}`):
`x ≡ v [ZMOD m] → x ^ k ≡ v ^ k [ZMOD m]`. -/
theorem pow_modEq_of_modEq {k : ℕ} {m x v : ℤ} (h : x ≡ v [ZMOD m]) :
    x ^ k ≡ v ^ k [ZMOD m] :=
  h.pow k

/-- Converse of the *Mod* axiom for `m = 2` (Subsection 4.1, line 371 of `main.tex`):
for `k ≥ 1`, `x ^ k ≡ v ^ k [ZMOD 2] ↔ x ≡ v [ZMOD 2]`. -/
theorem pow_modEq_two_iff {k : ℕ} (hk : 1 ≤ k) (x v : ℤ) :
    x ^ k ≡ v ^ k [ZMOD 2] ↔ x ≡ v [ZMOD 2] := by
  have hpow : ∀ (n : ℕ) (a : ℤ), 1 ≤ n → a ^ n % 2 = a % 2 := by
    intro n a hn
    induction n with
    | zero => omega
    | succ n ih =>
        cases n with
        | zero => simp
        | succ n =>
            rw [pow_succ, Int.mul_emod, ih (by omega)]
            rcases Int.emod_two_eq_zero_or_one a with ha | ha <;> simp [ha]
  constructor
  · intro h
    change x ^ k % 2 = v ^ k % 2 at h
    change x % 2 = v % 2
    rw [hpow k x hk, hpow k v hk] at h
    exact h
  · exact pow_modEq_of_modEq

/-- Unit-interval secant enclosure for `t ↦ t ^ k` on `[v, v + 1]` (Section 1 &
Figure `\ref{fig:secant}`): for `k ≥ 1` and `0 ≤ v ≤ x ≤ v + 1`,
`v ^ (k - 1) * x ≤ x ^ k ≤ (v + 1) ^ (k - 1) * x`. -/
theorem pow_secant_unitInterval {k : ℕ} (hk : 1 ≤ k) {v x : ℤ}
    (hv : 0 ≤ v) (hlo : v ≤ x) (hhi : x ≤ v + 1) :
    v ^ (k - 1) * x ≤ x ^ k ∧ x ^ k ≤ (v + 1) ^ (k - 1) * x :=
  ⟨pow_linLB_nonneg hk hv hlo, pow_linUB_nonneg hk (le_trans hv hlo) hhi⟩

/-- Active lower-bound ordering (Figure `\ref{fig:secant}`): among lower secants `v ^ (k - 1) * x`
with `0 ≤ v₁ ≤ v₂ ≤ x`, larger `v` gives the tighter lower bound on `x ^ k`. -/
theorem pow_secant_active_lower {k : ℕ} (hk : 1 ≤ k) {v₁ v₂ x : ℤ}
    (hv₁ : 0 ≤ v₁) (h₁₂ : v₁ ≤ v₂) (h₂x : v₂ ≤ x) :
    v₁ ^ (k - 1) * x ≤ v₂ ^ (k - 1) * x ∧ v₂ ^ (k - 1) * x ≤ x ^ k := by
  have hv₂ : 0 ≤ v₂ := le_trans hv₁ h₁₂
  have hx : 0 ≤ x := le_trans hv₂ h₂x
  exact ⟨mul_le_mul_of_nonneg_right (pow_le_pow_left_of_nonneg hv₁ h₁₂) hx,
    pow_linLB_nonneg hk hv₂ h₂x⟩

/-- Active upper-bound ordering (Figure `\ref{fig:secant}`): among upper secants `w ^ (k - 1) * x`
with `0 ≤ x ≤ w₁ ≤ w₂`, smaller `w` gives the tighter upper bound on `x ^ k`. -/
theorem pow_secant_active_upper {k : ℕ} (hk : 1 ≤ k) {x w₁ w₂ : ℤ}
    (hx : 0 ≤ x) (hx₁ : x ≤ w₁) (h₁₂ : w₁ ≤ w₂) :
    x ^ k ≤ w₁ ^ (k - 1) * x ∧ w₁ ^ (k - 1) * x ≤ w₂ ^ (k - 1) * x := by
  have hw₁ : 0 ≤ w₁ := le_trans hx hx₁
  exact ⟨pow_linUB_nonneg hk hx hx₁,
    mul_le_mul_of_nonneg_right (pow_le_pow_left_of_nonneg hw₁ h₁₂) hx⟩

end PowAxioms

section MulPowAxioms

/-! ### Subsection 4.2: Axioms for Mixed Products `x ^ k * y ^ l` -/

/-- *Sign* axiom (Table `\ref{tab:mul-axioms}`, `k, l` both even): `x ^ k * y ^ l ≥ 0`. -/
theorem mulPow_nonneg_of_even_even {k l : ℕ} (hk : Even k) (hl : Even l) (x y : ℤ) :
    0 ≤ x ^ k * y ^ l :=
  mul_nonneg (hk.pow_nonneg x) (hl.pow_nonneg y)

/-- *Sign* axiom (Table `\ref{tab:mul-axioms}`, `k ≥ 1` even, `l` odd):
`(x ≠ 0 ∧ y > 0) ↔ x ^ k * y ^ l > 0`. -/
theorem mulPow_pos_iff_of_even_odd {k l : ℕ} (hk1 : 1 ≤ k) (hk : Even k) (hl : Odd l)
    (x y : ℤ) : (x ≠ 0 ∧ 0 < y) ↔ 0 < x ^ k * y ^ l := by
  have hx0 : 0 ≤ x ^ k := hk.pow_nonneg x
  have hxk_pos : 0 < x ^ k ↔ x ≠ 0 := by
    constructor
    · intro h h0
      rw [h0, zero_pow (by omega)] at h
      exact lt_irrefl 0 h
    · intro hne
      exact lt_of_le_of_ne hx0 (Ne.symm (pow_ne_zero k hne))
  constructor
  · rintro ⟨hx, hy⟩
    exact mul_pos (hxk_pos.2 hx) (hl.pow_pos_iff.2 hy)
  · intro h
    have h1 : 0 < x ^ k := by
      rcases eq_or_lt_of_le hx0 with h0 | hpos
      · rw [← h0, zero_mul] at h
        exact absurd h (lt_irrefl 0)
      · exact hpos
    have h2 : 0 < y ^ l := pos_of_mul_pos_right h hx0
    exact ⟨hxk_pos.1 h1, hl.pow_pos_iff.1 h2⟩

/-- *Sign* axiom (Table `\ref{tab:mul-axioms}`, `k` odd, `l ≥ 1` even):
`(x > 0 ∧ y ≠ 0) ↔ x ^ k * y ^ l > 0`. -/
theorem mulPow_pos_iff_of_odd_even {k l : ℕ} (hk : Odd k) (hl1 : 1 ≤ l) (hl : Even l)
    (x y : ℤ) : (0 < x ∧ y ≠ 0) ↔ 0 < x ^ k * y ^ l := by
  rw [mul_comm, ← mulPow_pos_iff_of_even_odd hl1 hl hk y x, and_comm]

/-- *Sign* axiom (Table `\ref{tab:mul-axioms}`, `k, l` both odd):
`((x > 0 ∧ y > 0) ∨ (x < 0 ∧ y < 0)) ↔ x ^ k * y ^ l > 0`. -/
theorem mulPow_pos_iff_of_odd_odd {k l : ℕ} (hk : Odd k) (hl : Odd l) (x y : ℤ) :
    ((0 < x ∧ 0 < y) ∨ (x < 0 ∧ y < 0)) ↔ 0 < x ^ k * y ^ l := by
  rw [mul_pos_iff, hk.pow_pos_iff, hl.pow_pos_iff, hk.pow_neg_iff, hl.pow_neg_iff]

/-- *Eq-zero* axiom (Table `\ref{tab:mul-axioms}`, `v = 0`): `x = 0 → x ^ k * y ^ l = 0`. -/
theorem mulPow_eq_zero_of_left {k l : ℕ} (hk : 1 ≤ k) {x y : ℤ} (hx : x = 0) :
    x ^ k * y ^ l = 0 := by
  rw [hx, zero_pow (by omega), zero_mul]

/-- *Eq-zero* axiom (Table `\ref{tab:mul-axioms}`, `w = 0`): `y = 0 → x ^ k * y ^ l = 0`. -/
theorem mulPow_eq_zero_of_right {k l : ℕ} (hl : 1 ≤ l) {x y : ℤ} (hy : y = 0) :
    x ^ k * y ^ l = 0 := by
  rw [hy, zero_pow (by omega), mul_zero]

/-- *Eq* axiom (Table `\ref{tab:mul-axioms}`, `x = v` fixing `x`):
`x = v → x ^ k * y ^ l = v ^ k * y ^ l`. -/
theorem mulPow_eq_of_left {k l : ℕ} {x y v : ℤ} (hx : x = v) :
    x ^ k * y ^ l = v ^ k * y ^ l := by
  rw [hx]

/-- *Eq* axiom (Table `\ref{tab:mul-axioms}`, `y = w` fixing `y`):
`y = w → x ^ k * y ^ l = w ^ l * x ^ k`. -/
theorem mulPow_eq_of_right {k l : ℕ} {x y w : ℤ} (hy : y = w) :
    x ^ k * y ^ l = w ^ l * x ^ k := by
  rw [hy, mul_comm]

/-- *Eq* axiom (Table `\ref{tab:mul-axioms}`, pointwise fallback):
`x = v ∧ y = w → x ^ k * y ^ l = v ^ k * w ^ l`. -/
theorem mulPow_eq_of_both {k l : ℕ} {x y v w : ℤ} (hx : x = v) (hy : y = w) :
    x ^ k * y ^ l = v ^ k * w ^ l := by
  rw [hx, hy]

/-- *Mod* axiom (Table `\ref{tab:mul-axioms}`):
`x ≡ v [ZMOD m] ∧ y ≡ w [ZMOD m] → x ^ k * y ^ l ≡ v ^ k * w ^ l [ZMOD m]`. -/
theorem mulPow_modEq_of_modEq {k l : ℕ} {m x y v w : ℤ}
    (hx : x ≡ v [ZMOD m]) (hy : y ≡ w [ZMOD m]) :
    x ^ k * y ^ l ≡ v ^ k * w ^ l [ZMOD m] :=
  (hx.pow k).mul (hy.pow l)

/-- Non-converse of the mixed-product *Mod* axiom for `m = 2`
(Subsection 4.2, lines 563–564 of `main.tex`). -/
theorem mulPow_modEq_two_not_converse {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    ∃ x y v w : ℤ,
      x ^ k * y ^ l ≡ v ^ k * w ^ l [ZMOD 2] ∧
      ¬ (x ≡ v [ZMOD 2] ∧ y ≡ w [ZMOD 2]) := by
  refine ⟨0, 1, 1, 0, ?_, ?_⟩
  · rw [zero_pow (by omega), zero_pow (by omega), zero_mul, mul_zero]
  · rintro ⟨h, _⟩
    change (0 : ℤ) % 2 = 1 % 2 at h
    omega

/-- Direction of a secant bounding condition (`↓` for lower bound, `↑` for upper bound),
corresponding to Table `\ref{tab:secant-conds}`. -/
inductive SecantDir where
  /-- Lower-bound direction `↓`. -/
  | down
  /-- Upper-bound direction `↑`. -/
  | up
  deriving DecidableEq

/-- Secant domain conditions `C(x ^ k, v ^ k, ↓)` and `C(x ^ k, v ^ k, ↑)` of
Table `\ref{tab:secant-conds}` in `arXiv:2608.04835`. -/
def secantCond (dir : SecantDir) (k : ℕ) (v x : ℤ) : Prop :=
  match dir with
  | .down =>
      if 0 ≤ v then v ≤ x
      else if Even k then x ≤ v
      else v ≤ x ∧ x ≤ 0
  | .up =>
      if 0 ≤ v then 0 ≤ x ∧ x ≤ v
      else if Even k then v ≤ x ∧ x ≤ 0
      else x ≤ v

/-- Characterization of `secantCond .down` (Table `\ref{tab:secant-conds}`). -/
theorem secantCond_down_iff (k : ℕ) (v x : ℤ) :
    secantCond .down k v x ↔
      if 0 ≤ v then v ≤ x else if Even k then x ≤ v else v ≤ x ∧ x ≤ 0 := by
  rfl

/-- Characterization of `secantCond .up` (Table `\ref{tab:secant-conds}`). -/
theorem secantCond_up_iff (k : ℕ) (v x : ℤ) :
    secantCond .up k v x ↔
      if 0 ≤ v then 0 ≤ x ∧ x ≤ v else if Even k then v ≤ x ∧ x ≤ 0 else x ≤ v := by
  rfl

/-- Secant inequality chain for `↓` (Subsection 4.2, display at line 585 of `main.tex`):
`C(x ^ k, v ^ k, ↓) → v ^ k ≤ v ^ (k - 1) * x ≤ x ^ k`. -/
theorem secantCond_down_chain {k : ℕ} (hk : 1 ≤ k) {v x : ℤ}
    (hc : secantCond .down k v x) :
    v ^ k ≤ v ^ (k - 1) * x ∧ v ^ (k - 1) * x ≤ x ^ k := by
  unfold secantCond at hc
  split_ifs at hc with hv heven
  · refine ⟨?_, pow_linLB_nonneg hk hv hc⟩
    calc
      v ^ k = v ^ (k - 1) * v := (pow_pred_mul_self v hk).symm
      _ ≤ v ^ (k - 1) * x := mul_le_mul_of_nonneg_left hc (pow_nonneg hv (k - 1))
  · have hv' : v < 0 := lt_of_not_ge hv
    have hodd : Odd (k - 1) := even_sub_one_odd hk heven
    have hvp : v ^ (k - 1) ≤ 0 := le_of_lt (hodd.pow_neg_iff.2 hv')
    refine ⟨?_, pow_linLB_neg_even hk heven hv' hc⟩
    calc
      v ^ k = v ^ (k - 1) * v := (pow_pred_mul_self v hk).symm
      _ ≤ v ^ (k - 1) * x := mul_le_mul_of_nonpos_left hc hvp
  · have hv' : v < 0 := lt_of_not_ge hv
    have hodd : Odd k := Nat.not_even_iff_odd.1 heven
    have hev : Even (k - 1) := odd_sub_one_even hodd
    refine ⟨?_, pow_linLB_neg_odd hodd hv' hc.1 hc.2⟩
    calc
      v ^ k = v ^ (k - 1) * v := (pow_pred_mul_self v hk).symm
      _ ≤ v ^ (k - 1) * x := mul_le_mul_of_nonneg_left hc.1 (hev.pow_nonneg v)

/-- Secant inequality chain for `↑` (Subsection 4.2, display at line 587 of `main.tex`):
`C(x ^ k, v ^ k, ↑) → x ^ k ≤ v ^ (k - 1) * x ≤ v ^ k`. -/
theorem secantCond_up_chain {k : ℕ} (hk : 1 ≤ k) {v x : ℤ}
    (hc : secantCond .up k v x) :
    x ^ k ≤ v ^ (k - 1) * x ∧ v ^ (k - 1) * x ≤ v ^ k := by
  unfold secantCond at hc
  split_ifs at hc with hv heven
  · refine ⟨pow_linUB_nonneg hk hc.1 hc.2, ?_⟩
    calc
      v ^ (k - 1) * x ≤ v ^ (k - 1) * v := mul_le_mul_of_nonneg_left hc.2 (pow_nonneg hv (k - 1))
      _ = v ^ k := pow_pred_mul_self v hk
  · have hv' : v < 0 := lt_of_not_ge hv
    have hodd : Odd (k - 1) := even_sub_one_odd hk heven
    have hvp : v ^ (k - 1) ≤ 0 := le_of_lt (hodd.pow_neg_iff.2 hv')
    refine ⟨pow_linUB_neg_even hk heven hc.1 hc.2, ?_⟩
    calc
      v ^ (k - 1) * x ≤ v ^ (k - 1) * v := mul_le_mul_of_nonpos_left hc.1 hvp
      _ = v ^ k := pow_pred_mul_self v hk
  · have hv' : v < 0 := lt_of_not_ge hv
    have hodd : Odd k := Nat.not_even_iff_odd.1 heven
    have hev : Even (k - 1) := odd_sub_one_even hodd
    refine ⟨pow_linUB_neg_odd hodd hv' hc, ?_⟩
    calc
      v ^ (k - 1) * x ≤ v ^ (k - 1) * v := mul_le_mul_of_nonneg_left hc (hev.pow_nonneg v)
      _ = v ^ k := pow_pred_mul_self v hk

/-- Sign preservation under `secantCond` (Subsection 4.2, Step 2 at lines 608–610):
if `v ^ k > 0`, then `C(x ^ k, v ^ k, dir)` implies `x ^ k ≥ 0`. -/
theorem pow_nonneg_of_secantCond_of_pos {dir : SecantDir} {k : ℕ} {v x : ℤ}
    (hv : 0 < v ^ k) (hc : secantCond dir k v x) : 0 ≤ x ^ k := by
  by_cases heven : Even k
  · exact heven.pow_nonneg x
  · have hodd : Odd k := Nat.not_even_iff_odd.1 heven
    have hvpos : 0 < v := hodd.pow_pos_iff.1 hv
    have hv0 : 0 ≤ v := le_of_lt hvpos
    cases dir with
    | down =>
        simp only [secantCond, hv0, ↓reduceIte] at hc
        exact pow_nonneg (le_trans hv0 hc) k
    | up =>
        simp only [secantCond, hv0, ↓reduceIte] at hc
        exact pow_nonneg hc.1 k

/-- Sign preservation under `secantCond` (Subsection 4.2, Step 2 at lines 608–610):
if `v ^ k < 0`, then `C(x ^ k, v ^ k, dir)` implies `x ^ k ≤ 0`. -/
theorem pow_nonpos_of_secantCond_of_neg {dir : SecantDir} {k : ℕ} {v x : ℤ}
    (hv : v ^ k < 0) (hc : secantCond dir k v x) : x ^ k ≤ 0 := by
  have hodd : Odd k := by
    by_contra h
    exact not_lt_of_ge ((Nat.not_odd_iff_even.1 h).pow_nonneg v) hv
  have hvneg : v < 0 := hodd.pow_neg_iff.1 hv
  have hnot : ¬ 0 ≤ v := not_le_of_gt hvneg
  have hneven : ¬ Even k := Nat.not_even_iff_odd.2 hodd
  cases dir with
  | down =>
      simp only [secantCond, hnot, hneven, ↓reduceIte] at hc
      rcases eq_or_lt_of_le hc.2 with rfl | hxneg
      · obtain ⟨m, rfl⟩ := hodd
        simp
      · exact le_of_lt (hodd.pow_neg_iff.2 hxneg)
  | up =>
      simp only [secantCond, hnot, hneven, ↓reduceIte] at hc
      exact le_of_lt (hodd.pow_neg_iff.2 (lt_of_le_of_lt hc hvneg))

/-- *Lin. LB* for `x ^ k * y ^ l`, Row 1 (Table `\ref{tab:mul-axioms-lb}`, `v^k > 0, w^l > 0`). -/
theorem mulPow_linLB_pos_pos {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) {v w x y : ℤ}
    (hv : 0 < v ^ k) (hw : 0 < w ^ l)
    (hcx : secantCond .down k v x) (hcy : secantCond .down l w y) :
    v ^ (k - 1) * x * w ^ l ≤ x ^ k * y ^ l := by
  have hx := (secantCond_down_chain hk hcx).2
  have hy := le_trans (secantCond_down_chain hl hcy).1 (secantCond_down_chain hl hcy).2
  have hxk := pow_nonneg_of_secantCond_of_pos hv hcx
  calc
    v ^ (k - 1) * x * w ^ l ≤ x ^ k * w ^ l := mul_le_mul_of_nonneg_right hx (le_of_lt hw)
    _ ≤ x ^ k * y ^ l := mul_le_mul_of_nonneg_left hy hxk

/-- *Lin. LB* for `x ^ k * y ^ l`, Row 2 (Table `\ref{tab:mul-axioms-lb}`, `v^k > 0, w^l < 0`). -/
theorem mulPow_linLB_pos_neg {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) {v w x y : ℤ}
    (hv : 0 < v ^ k) (hw : w ^ l < 0)
    (hcx : secantCond .up k v x) (hcy : secantCond .down l w y) :
    v ^ (k - 1) * x * w ^ l ≤ x ^ k * y ^ l := by
  have hx := (secantCond_up_chain hk hcx).1
  have hy := le_trans (secantCond_down_chain hl hcy).1 (secantCond_down_chain hl hcy).2
  have hxk := pow_nonneg_of_secantCond_of_pos hv hcx
  calc
    v ^ (k - 1) * x * w ^ l ≤ x ^ k * w ^ l := mul_le_mul_of_nonpos_right hx (le_of_lt hw)
    _ ≤ x ^ k * y ^ l := mul_le_mul_of_nonneg_left hy hxk

/-- *Lin. LB* for `x ^ k * y ^ l`, Row 3 (Table `\ref{tab:mul-axioms-lb}`, `v^k < 0, w^l > 0`). -/
theorem mulPow_linLB_neg_pos {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) {v w x y : ℤ}
    (hv : v ^ k < 0) (hw : 0 < w ^ l)
    (hcx : secantCond .down k v x) (hcy : secantCond .up l w y) :
    v ^ (k - 1) * x * w ^ l ≤ x ^ k * y ^ l := by
  have hx := (secantCond_down_chain hk hcx).2
  have hy := le_trans (secantCond_up_chain hl hcy).1 (secantCond_up_chain hl hcy).2
  have hxk := pow_nonpos_of_secantCond_of_neg hv hcx
  calc
    v ^ (k - 1) * x * w ^ l ≤ x ^ k * w ^ l := mul_le_mul_of_nonneg_right hx (le_of_lt hw)
    _ ≤ x ^ k * y ^ l := mul_le_mul_of_nonpos_left hy hxk

/-- *Lin. LB* for `x ^ k * y ^ l`, Row 4 (Table `\ref{tab:mul-axioms-lb}`, `v^k < 0, w^l < 0`). -/
theorem mulPow_linLB_neg_neg {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) {v w x y : ℤ}
    (hv : v ^ k < 0) (hw : w ^ l < 0)
    (hcx : secantCond .up k v x) (hcy : secantCond .up l w y) :
    v ^ (k - 1) * x * w ^ l ≤ x ^ k * y ^ l := by
  have hx := (secantCond_up_chain hk hcx).1
  have hy := le_trans (secantCond_up_chain hl hcy).1 (secantCond_up_chain hl hcy).2
  have hxk := pow_nonpos_of_secantCond_of_neg hv hcx
  calc
    v ^ (k - 1) * x * w ^ l ≤ x ^ k * w ^ l := mul_le_mul_of_nonpos_right hx (le_of_lt hw)
    _ ≤ x ^ k * y ^ l := mul_le_mul_of_nonpos_left hy hxk

/-- *Lin. UB* for `x ^ k * y ^ l`, Row 1 (Table `\ref{tab:mul-axioms-ub}`, `v^k > 0, w^l > 0`). -/
theorem mulPow_linUB_pos_pos {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) {v w x y : ℤ}
    (hv : 0 < v ^ k) (hw : 0 < w ^ l)
    (hcx : secantCond .up k v x) (hcy : secantCond .up l w y) :
    x ^ k * y ^ l ≤ v ^ (k - 1) * x * w ^ l := by
  have hx := (secantCond_up_chain hk hcx).1
  have hy := le_trans (secantCond_up_chain hl hcy).1 (secantCond_up_chain hl hcy).2
  have hxk := pow_nonneg_of_secantCond_of_pos hv hcx
  calc
    x ^ k * y ^ l ≤ x ^ k * w ^ l := mul_le_mul_of_nonneg_left hy hxk
    _ ≤ v ^ (k - 1) * x * w ^ l := mul_le_mul_of_nonneg_right hx (le_of_lt hw)

/-- *Lin. UB* for `x ^ k * y ^ l`, Row 2 (Table `\ref{tab:mul-axioms-ub}`, `v^k > 0, w^l < 0`). -/
theorem mulPow_linUB_pos_neg {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) {v w x y : ℤ}
    (hv : 0 < v ^ k) (hw : w ^ l < 0)
    (hcx : secantCond .down k v x) (hcy : secantCond .up l w y) :
    x ^ k * y ^ l ≤ v ^ (k - 1) * x * w ^ l := by
  have hx := (secantCond_down_chain hk hcx).2
  have hy := le_trans (secantCond_up_chain hl hcy).1 (secantCond_up_chain hl hcy).2
  have hxk := pow_nonneg_of_secantCond_of_pos hv hcx
  calc
    x ^ k * y ^ l ≤ x ^ k * w ^ l := mul_le_mul_of_nonneg_left hy hxk
    _ ≤ v ^ (k - 1) * x * w ^ l := mul_le_mul_of_nonpos_right hx (le_of_lt hw)

/-- *Lin. UB* for `x ^ k * y ^ l`, Row 3 (Table `\ref{tab:mul-axioms-ub}`, `v^k < 0, w^l > 0`). -/
theorem mulPow_linUB_neg_pos {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) {v w x y : ℤ}
    (hv : v ^ k < 0) (hw : 0 < w ^ l)
    (hcx : secantCond .up k v x) (hcy : secantCond .down l w y) :
    x ^ k * y ^ l ≤ v ^ (k - 1) * x * w ^ l := by
  have hx := (secantCond_up_chain hk hcx).1
  have hy := le_trans (secantCond_down_chain hl hcy).1 (secantCond_down_chain hl hcy).2
  have hxk := pow_nonpos_of_secantCond_of_neg hv hcx
  calc
    x ^ k * y ^ l ≤ x ^ k * w ^ l := mul_le_mul_of_nonpos_left hy hxk
    _ ≤ v ^ (k - 1) * x * w ^ l := mul_le_mul_of_nonneg_right hx (le_of_lt hw)

/-- *Lin. UB* for `x ^ k * y ^ l`, Row 4 (Table `\ref{tab:mul-axioms-ub}`, `v^k < 0, w^l < 0`). -/
theorem mulPow_linUB_neg_neg {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) {v w x y : ℤ}
    (hv : v ^ k < 0) (hw : w ^ l < 0)
    (hcx : secantCond .down k v x) (hcy : secantCond .down l w y) :
    x ^ k * y ^ l ≤ v ^ (k - 1) * x * w ^ l := by
  have hx := (secantCond_down_chain hk hcx).2
  have hy := le_trans (secantCond_down_chain hl hcy).1 (secantCond_down_chain hl hcy).2
  have hxk := pow_nonpos_of_secantCond_of_neg hv hcx
  calc
    x ^ k * y ^ l ≤ x ^ k * w ^ l := mul_le_mul_of_nonpos_left hy hxk
    _ ≤ v ^ (k - 1) * x * w ^ l := mul_le_mul_of_nonpos_right hx (le_of_lt hw)

/-- Symmetric *Lin. LB* for `x ^ k * y ^ l` linearizing `y` while keeping `x` fixed
(Subsection 4.2, lines 617–618 of `main.tex`), `v^k > 0, w^l > 0`. -/
theorem mulPow_linLB_symm_pos_pos {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) {v w x y : ℤ}
    (hv : 0 < v ^ k) (hw : 0 < w ^ l)
    (hcx : secantCond .down k v x) (hcy : secantCond .down l w y) :
    v ^ k * (w ^ (l - 1) * y) ≤ x ^ k * y ^ l := by
  rw [mul_comm (x ^ k) (y ^ l), mul_comm (v ^ k)]
  exact mulPow_linLB_pos_pos hl hk hw hv hcy hcx

/-- Symmetric *Lin. LB* for `x ^ k * y ^ l` linearizing `y`, `v^k > 0, w^l < 0`. -/
theorem mulPow_linLB_symm_pos_neg {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) {v w x y : ℤ}
    (hv : 0 < v ^ k) (hw : w ^ l < 0)
    (hcx : secantCond .up k v x) (hcy : secantCond .down l w y) :
    v ^ k * (w ^ (l - 1) * y) ≤ x ^ k * y ^ l := by
  rw [mul_comm (x ^ k) (y ^ l), mul_comm (v ^ k)]
  exact mulPow_linLB_neg_pos hl hk hw hv hcy hcx

/-- Symmetric *Lin. LB* for `x ^ k * y ^ l` linearizing `y`, `v^k < 0, w^l > 0`. -/
theorem mulPow_linLB_symm_neg_pos {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) {v w x y : ℤ}
    (hv : v ^ k < 0) (hw : 0 < w ^ l)
    (hcx : secantCond .down k v x) (hcy : secantCond .up l w y) :
    v ^ k * (w ^ (l - 1) * y) ≤ x ^ k * y ^ l := by
  rw [mul_comm (x ^ k) (y ^ l), mul_comm (v ^ k)]
  exact mulPow_linLB_pos_neg hl hk hw hv hcy hcx

/-- Symmetric *Lin. LB* for `x ^ k * y ^ l` linearizing `y`, `v^k < 0, w^l < 0`. -/
theorem mulPow_linLB_symm_neg_neg {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) {v w x y : ℤ}
    (hv : v ^ k < 0) (hw : w ^ l < 0)
    (hcx : secantCond .up k v x) (hcy : secantCond .up l w y) :
    v ^ k * (w ^ (l - 1) * y) ≤ x ^ k * y ^ l := by
  rw [mul_comm (x ^ k) (y ^ l), mul_comm (v ^ k)]
  exact mulPow_linLB_neg_neg hl hk hw hv hcy hcx

/-- Symmetric *Lin. UB* for `x ^ k * y ^ l` linearizing `y` while keeping `x` fixed
(Subsection 4.2, lines 617–618 of `main.tex`), `v^k > 0, w^l > 0`. -/
theorem mulPow_linUB_symm_pos_pos {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) {v w x y : ℤ}
    (hv : 0 < v ^ k) (hw : 0 < w ^ l)
    (hcx : secantCond .up k v x) (hcy : secantCond .up l w y) :
    x ^ k * y ^ l ≤ v ^ k * (w ^ (l - 1) * y) := by
  rw [mul_comm (x ^ k) (y ^ l), mul_comm (v ^ k)]
  exact mulPow_linUB_pos_pos hl hk hw hv hcy hcx

/-- Symmetric *Lin. UB* for `x ^ k * y ^ l` linearizing `y`, `v^k > 0, w^l < 0`. -/
theorem mulPow_linUB_symm_pos_neg {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) {v w x y : ℤ}
    (hv : 0 < v ^ k) (hw : w ^ l < 0)
    (hcx : secantCond .down k v x) (hcy : secantCond .up l w y) :
    x ^ k * y ^ l ≤ v ^ k * (w ^ (l - 1) * y) := by
  rw [mul_comm (x ^ k) (y ^ l), mul_comm (v ^ k)]
  exact mulPow_linUB_neg_pos hl hk hw hv hcy hcx

/-- Symmetric *Lin. UB* for `x ^ k * y ^ l` linearizing `y`, `v^k < 0, w^l > 0`. -/
theorem mulPow_linUB_symm_neg_pos {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) {v w x y : ℤ}
    (hv : v ^ k < 0) (hw : 0 < w ^ l)
    (hcx : secantCond .up k v x) (hcy : secantCond .down l w y) :
    x ^ k * y ^ l ≤ v ^ k * (w ^ (l - 1) * y) := by
  rw [mul_comm (x ^ k) (y ^ l), mul_comm (v ^ k)]
  exact mulPow_linUB_pos_neg hl hk hw hv hcy hcx

/-- Symmetric *Lin. UB* for `x ^ k * y ^ l` linearizing `y`, `v^k < 0, w^l < 0`. -/
theorem mulPow_linUB_symm_neg_neg {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) {v w x y : ℤ}
    (hv : v ^ k < 0) (hw : w ^ l < 0)
    (hcx : secantCond .down k v x) (hcy : secantCond .down l w y) :
    x ^ k * y ^ l ≤ v ^ k * (w ^ (l - 1) * y) := by
  rw [mul_comm (x ^ k) (y ^ l), mul_comm (v ^ k)]
  exact mulPow_linUB_neg_neg hl hk hw hv hcy hcx

/-! ### Tangent-Plane Axioms (Table `\ref{tab:mul-tangent-axioms}`) & Frontier Envelopes -/

/-- Bilinear tangent-plane identity (Subsection 4.2, line 577 of `main.tex`):
`x * y - (w * x + v * y - v * w) = (x - v) * (y - w)`. -/
theorem tangent_plane_sub_eq (x y v w : ℤ) :
    x * y - (w * x + v * y - v * w) = (x - v) * (y - w) := by
  ring

/-- *Tangent* axiom, Row 1 (Table `\ref{tab:mul-tangent-axioms}`):
`x > v ∧ y < w → x * y < w * x + v * y - v * w`. -/
theorem mul_tangent_gt_lt {x y v w : ℤ} (hx : v < x) (hy : y < w) :
    x * y < w * x + v * y - v * w := by
  have h : (x - v) * (y - w) < 0 :=
    mul_neg_of_pos_of_neg (sub_pos.2 hx) (sub_neg.2 hy)
  linarith [tangent_plane_sub_eq x y v w]

/-- *Tangent* axiom, Row 2 (Table `\ref{tab:mul-tangent-axioms}`):
`x < v ∧ y > w → x * y < w * x + v * y - v * w`. -/
theorem mul_tangent_lt_gt {x y v w : ℤ} (hx : x < v) (hy : w < y) :
    x * y < w * x + v * y - v * w := by
  have h : (x - v) * (y - w) < 0 :=
    mul_neg_of_neg_of_pos (sub_neg.2 hx) (sub_pos.2 hy)
  linarith [tangent_plane_sub_eq x y v w]

/-- *Tangent* axiom, Row 3 (Table `\ref{tab:mul-tangent-axioms}`):
`x < v ∧ y < w → x * y > w * x + v * y - v * w`. -/
theorem mul_tangent_lt_lt {x y v w : ℤ} (hx : x < v) (hy : y < w) :
    w * x + v * y - v * w < x * y := by
  have h : 0 < (x - v) * (y - w) :=
    mul_pos_of_neg_of_neg (sub_neg.2 hx) (sub_neg.2 hy)
  linarith [tangent_plane_sub_eq x y v w]

/-- *Tangent* axiom, Row 4 (Table `\ref{tab:mul-tangent-axioms}`):
`x > v ∧ y > w → x * y > w * x + v * y - v * w`. -/
theorem mul_tangent_gt_gt {x y v w : ℤ} (hx : v < x) (hy : w < y) :
    w * x + v * y - v * w < x * y := by
  have h : 0 < (x - v) * (y - w) :=
    mul_pos (sub_pos.2 hx) (sub_pos.2 hy)
  linarith [tangent_plane_sub_eq x y v w]

/-- Frontier bounding-box / McCormick envelope theorem (Section 3, lines 317–321 &
Subsection 4.2, line 579): tangent planes instantiated at the four corners of a bounding box
`[xMin, xMax] × [yMin, yMax]` provide two-sided linear upper and lower bounds on `x * y`. -/
theorem mul_mccormick_box_bounds {xMin xMax yMin yMax x y : ℤ}
    (hxMin : xMin ≤ x) (hxMax : x ≤ xMax) (hyMin : yMin ≤ y) (hyMax : y ≤ yMax) :
    yMin * x + xMin * y - xMin * yMin ≤ x * y ∧
    yMax * x + xMax * y - xMax * yMax ≤ x * y ∧
    x * y ≤ yMax * x + xMin * y - xMin * yMax ∧
    x * y ≤ yMin * x + xMax * y - xMax * yMin := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h : 0 ≤ (x - xMin) * (y - yMin) :=
      mul_nonneg (sub_nonneg.2 hxMin) (sub_nonneg.2 hyMin)
    linarith [tangent_plane_sub_eq x y xMin yMin]
  · have h : 0 ≤ (x - xMax) * (y - yMax) :=
      mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 hxMax) (sub_nonpos.2 hyMax)
    linarith [tangent_plane_sub_eq x y xMax yMax]
  · have h : (x - xMin) * (y - yMax) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hxMin) (sub_nonpos.2 hyMax)
    linarith [tangent_plane_sub_eq x y xMin yMax]
  · have h : (x - xMax) * (y - yMin) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hxMax) (sub_nonneg.2 hyMin)
    linarith [tangent_plane_sub_eq x y xMax yMin]

/-! ### Congruence & Sign-Aware Monotonicity Axioms (Section 3, lines 311–316) -/

/-- Lazy congruence for mixed products `x ^ k * y ^ l`. -/
theorem mulPow_congr {k l : ℕ} {x₁ x₂ y₁ y₂ : ℤ} (hx : x₁ = x₂) (hy : y₁ = y₂) :
    x₁ ^ k * y₁ ^ l = x₂ ^ k * y₂ ^ l := by
  rw [hx, hy]

/-- Sign-aware monotonicity for odd powers (Section 3, lines 314–316). -/
theorem pow_mono_of_odd {k : ℕ} (hk : Odd k) {x y : ℤ} (hxy : x ≤ y) :
    x ^ k ≤ y ^ k :=
  odd_pow_mono hk hxy

/-- Strict monotonicity for odd powers (Section 3, lines 314–316). -/
theorem pow_strictMono_of_odd {k : ℕ} (hk : Odd k) {x y : ℤ} (hxy : x < y) :
    x ^ k < y ^ k :=
  odd_pow_strictMono hk hxy

/-- Sign-aware monotonicity for even powers on `[0, ∞)` (Section 3, lines 314–316). -/
theorem pow_mono_nonneg_of_even {k : ℕ} {x y : ℤ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    x ^ k ≤ y ^ k :=
  pow_le_pow_left_of_nonneg hx hxy

/-- Sign-aware antitonicity for even powers on `(-∞, 0]` (Section 3, lines 314–316). -/
theorem pow_antitone_nonpos_of_even {k : ℕ} (hk : Even k) {x y : ℤ}
    (hxy : x ≤ y) (hy : y ≤ 0) : y ^ k ≤ x ^ k := by
  rw [← even_pow_abs y hk, ← even_pow_abs x hk]
  have habs : |y| ≤ |x| := by
    rw [abs_of_nonpos hy, abs_of_nonpos (le_trans hxy hy)]
    linarith
  exact pow_le_pow_left_of_nonneg (abs_nonneg y) habs

end MulPowAxioms

section DivModAxioms

/-! ### Subsection 4.3: Integer Division and Modulo Axioms (SMT-LIB Euclidean Semantics) -/

/-- *Fix-divisor* axiom for `div` (Subsection 4.3, line 629 of `main.tex`). -/
theorem ediv_fixDivisor {x y w : ℤ} (hy : y = w) : x / y = x / w := by
  rw [hy]

/-- *Fix-divisor* axiom for `mod` (Subsection 4.3, line 631 of `main.tex`). -/
theorem emod_fixDivisor {x y w : ℤ} (hy : y = w) : x % y = x % w := by
  rw [hy]

/-- *Large-divisor* axiom for `div` when `v ≥ 0` (Subsection 4.3, line 640 of `main.tex`):
`x = v ∧ |y| > v → x / y = 0`. -/
theorem ediv_largeDivisor_nonneg {x y v : ℤ} (hv : 0 ≤ v) (hx : x = v) (hy : v < |y|) :
    x / y = 0 := by
  rw [hx]
  exact Int.ediv_eq_zero_of_lt_abs hv hy

/-- *Large-divisor* axiom for `mod` when `v ≥ 0` (Subsection 4.3, line 642 of `main.tex`):
`x = v ∧ |y| > v → x % y = v`. -/
theorem emod_largeDivisor_nonneg {x y v : ℤ} (hv : 0 ≤ v) (hx : x = v) (hy : v < |y|) :
    x % y = v := by
  rw [hx]
  have hdiv : v / y = 0 := Int.ediv_eq_zero_of_lt_abs hv hy
  have h := Int.emod_add_mul_ediv v y
  rw [hdiv, mul_zero, add_zero] at h
  exact h

/-- *Large-divisor* axiom for `div` when `v < 0` and `y > 0`
(Subsection 4.3, line 647 of `main.tex`): `x = v ∧ |y| ≥ |v| ∧ y > 0 → x / y = -1`. -/
theorem ediv_largeDivisor_neg_pos {x y v : ℤ} (hv : v < 0) (hx : x = v)
    (hyabs : |v| ≤ |y|) (hypos : 0 < y) : x / y = -1 := by
  rw [hx]
  rw [abs_of_neg hv, abs_of_pos hypos] at hyabs
  have hrem_nn : 0 ≤ y + v := by omega
  have hrem_lt : y + v < y := by omega
  have h0 : (y + v) / y = 0 := Int.ediv_eq_zero_of_lt_abs hrem_nn (by rwa [abs_of_pos hypos])
  have h1 : (y + v) / y = 1 + v / y := by
    rw [add_comm, Int.add_ediv_of_dvd_right (dvd_refl y), Int.ediv_self (ne_of_gt hypos), add_comm]
  omega

/-- *Large-divisor* axiom for `div` when `v < 0` and `y < 0`
(Subsection 4.3, line 647 of `main.tex`): `x = v ∧ |y| ≥ |v| ∧ y < 0 → x / y = 1`. -/
theorem ediv_largeDivisor_neg_neg {x y v : ℤ} (hv : v < 0) (hx : x = v)
    (hyabs : |v| ≤ |y|) (hyneg : y < 0) : x / y = 1 := by
  have hpos : 0 < -y := by omega
  have hneg_div : x / (-y) = -1 :=
    ediv_largeDivisor_neg_pos hv hx (by rwa [abs_neg]) hpos
  rw [Int.ediv_neg] at hneg_div
  omega

/-- *Large-divisor* axiom for `div` when `v < 0` (Subsection 4.3, line 647 of `main.tex`):
`x = v ∧ |y| ≥ |v| → x / y = if 0 < y then -1 else 1`. -/
theorem ediv_largeDivisor_neg {x y v : ℤ} (hv : v < 0) (hx : x = v) (hyabs : |v| ≤ |y|) :
    x / y = if 0 < y then -1 else 1 := by
  have hyne : y ≠ 0 := by
    intro h0
    rw [h0, abs_zero, abs_of_neg hv] at hyabs
    omega
  split_ifs with hpos
  · exact ediv_largeDivisor_neg_pos hv hx hyabs hpos
  · exact ediv_largeDivisor_neg_neg hv hx hyabs (lt_of_le_of_ne (le_of_not_gt hpos) hyne)

/-- Strengthened *Large-divisor* axiom for `mod` when `v < 0` and `|y| ≥ |v|`:
`x = v ∧ |y| ≥ |v| → x % y = |y| - |v|`. -/
theorem emod_largeDivisor_neg_le {x y v : ℤ} (hv : v < 0) (hx : x = v) (hyabs : |v| ≤ |y|) :
    x % y = |y| - |v| := by
  have hdiv := ediv_largeDivisor_neg hv hx hyabs
  have hrel := Int.emod_add_mul_ediv x y
  rw [hdiv, hx] at hrel
  rw [hx]
  have hyne : y ≠ 0 := by
    intro h0
    rw [h0, abs_zero, abs_of_neg hv] at hyabs
    omega
  rw [abs_of_neg hv]
  by_cases hpos : 0 < y
  · simp only [hpos, ↓reduceIte] at hrel
    rw [abs_of_pos hpos]
    linarith
  · simp only [hpos, ↓reduceIte] at hrel
    rw [abs_of_neg (lt_of_le_of_ne (le_of_not_gt hpos) hyne)]
    linarith

/-- *Large-divisor* axiom for `mod` when `v < 0` (Subsection 4.3, line 648 of `main.tex`):
`x = v ∧ |y| > |v| → x % y = |y| - |v|`. -/
theorem emod_largeDivisor_neg {x y v : ℤ} (hv : v < 0) (hx : x = v) (hyabs : |v| < |y|) :
    x % y = |y| - |v| :=
  emod_largeDivisor_neg_le hv hx (le_of_lt hyabs)

end DivModAxioms

end Papers.arxiv_2608_04835

end
