module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chen Wang, He-Xia Ni, "A supercongruence
   related to Whipple's ${}_5F_4$ formula and Dwork's dash operation", arXiv:2602.13001,
   https://arxiv.org/abs/2602.13001. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Padics.MoritaGamma
public import PaperLib.NumberTheory.Padics.MoritaProduct
public import PaperLib.NumberTheory.Supercongruence.PadicCongruence
public import Mathlib.GroupTheory.OrderOfElement

import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.NumberTheory.Padics.RingHoms

/-!
# Dwork's Dash Operation and Modular Residue Periodicity

Formalization of Section 1 definitions and Section 2 residue/periodicity results from Chen Wang and
He-Xia Ni, *A supercongruence related to Whipple's ${}_5F_4$ formula and Dwork's dash operation*
(`arXiv:2602.13001`).

## Main declarations

* `Papers.arxiv_2602_13001.leastNonnegRes`: least nonnegative residue $\langle x \rangle_n \in
  \{0, \dots, n - 1\}$ of an integer $x$ modulo $n \ge 1$.
* `Papers.arxiv_2602_13001.dworkDash`, `Papers.arxiv_2602_13001.dworkDashIter`: Dwork's dash
  operation $x^* = (x + \langle -x \rangle_p) / p$ on $\mathbb{Z}_p$ and its $n$-fold iterate
  $x^{*_n}$.
* `Papers.arxiv_2602_13001.dworkDashRat`, `Papers.arxiv_2602_13001.dworkDashRatIter`: rational
  lift of Dwork's dash operation on $\mathbb{Q}$, compatible with `PadicInt.ofRat p`.
* `Papers.arxiv_2602_13001.dworkDashRat_div_eq`,
  `Papers.arxiv_2602_13001.dworkDashRatIter_div_eq`,
  `Papers.arxiv_2602_13001.minimalPeriod_dworkDashRat`,
  `Papers.arxiv_2602_13001.dworkDashRatIter_eq_add_appr_div_pow`: closed forms
  $\alpha^* = \langle s^{-1} c \rangle_d / d$, $\alpha^{*_r} = \langle s^{-r} c \rangle_d / d =
  (\alpha + \langle -\alpha \rangle_{p^r}) / p^r$, and exact minimal period $\mathrm{ind}_d s$.
* `Papers.arxiv_2602_13001.not_max_filter_dvd_sub_dworkDashRatIter`,
  `Papers.arxiv_2602_13001.isGreatest_filter_dvd_sub_dworkDashRatIter`,
  `Papers.arxiv_2602_13001.sub_dworkDashRatIter_div_prime`: counterexample and sharp repair for
  the multiple-of-$p$ maximum identity in Section 2.
* `Papers.arxiv_2602_13001.table_one_examples`: verification of all parameter families in
  Table 1.

## Source correspondence

- `WangNi-dashcon.tex` (`arXiv:2602.13001`):
  - Section 1 (`lines 166–170`): `leastNonnegRes`, `dworkDash`, `dworkDashIter`, `dworkDashRat`,
    `dworkDashRatIter`.
  - Section 2, Lemma 2.1: `dworkDashRat_div_eq`.
  - Section 2, Corollary 2.1: `dworkDashRatIter_div_eq`.
  - Section 2, Corollary 2.2: `minimalPeriod_dworkDashRat`.
  - Section 2, Lemma 2.2: `dworkDashRatIter_eq_add_appr_div_pow`.
  - Section 2, Lemma 2.3:
    `not_max_filter_dvd_sub_dworkDashRatIter`, `isGreatest_filter_dvd_sub_dworkDashRatIter`,
    `sub_dworkDashRatIter_div_prime`.
  - Section 1, Table 1: `table_one_examples`.

## Formalization Notes

- Lemma 2.3 (`\label{dashreduce}`, `\eqref{dashreduceeq}`) asserts that under the hypotheses of
  Theorem 1.1 with $r > 1$ and $0 \le j \le r - 2$,
  $\max\{l \in \{1, \dots, \alpha^{*_r} p^{r-j} - \alpha^{*_j}\} : p \mid l\} =
  \alpha^{*_r} p^{r-j} - \alpha^{*_{j+1}} p$. When $p = s < d$ and
  $\alpha^{*_r} p^{r-j-1} = \alpha^{*_{j+1}}$ (e.g. $(c, d, s, p, r, j) = (4, 21, 5, 5, 2, 0)$),
  $\alpha^{*_r} p^{r-j} - \alpha^{*_j} = 1 < p$, so the set is empty. The formula holds whenever
  $p \le \alpha^{*_r} p^{r-j} - \alpha^{*_j}$, and the Euclidean quotient identity
  $(\alpha^{*_r} p^{r-j} - \alpha^{*_j}) / p = \alpha^{*_r} p^{r-j-1} - \alpha^{*_{j+1}}$ holds
  unconditionally.
-/

public section

namespace Papers.arxiv_2602_13001

/-! ### Least Nonnegative Residues -/

/-- The least nonnegative residue $\langle x \rangle_n \in \{0, 1, \dots, n - 1\}$ of an integer
$x$ modulo a positive integer $n$. -/
@[expose] def leastNonnegRes (n : ℕ) (x : ℤ) : ℕ :=
  x.natMod n

/-- Definitional unfolding of `leastNonnegRes`. -/
theorem leastNonnegRes_def (n : ℕ) (x : ℤ) : leastNonnegRes n x = x.natMod n :=
  rfl

/-- For `0 < n`, `leastNonnegRes n x < n`. -/
theorem leastNonnegRes_lt {n : ℕ} (hn : 0 < n) (x : ℤ) : leastNonnegRes n x < n := by
  rw [leastNonnegRes_def, Int.natMod]
  have hmod : x % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos x (Int.natCast_pos.mpr hn)
  have hnonneg : 0 ≤ x % (n : ℤ) := Int.emod_nonneg x (Int.natCast_ne_zero.mpr (by omega))
  omega

/-- For `0 < n`, `(leastNonnegRes n x : ℤ)` is congruent to `x` modulo `n`. -/
theorem intCast_leastNonnegRes_modEq {n : ℕ} (hn : 0 < n) (x : ℤ) :
    (leastNonnegRes n x : ℤ) ≡ x [ZMOD (n : ℤ)] := by
  rw [leastNonnegRes_def, Int.natMod,
    Int.toNat_of_nonneg (Int.emod_nonneg x (Int.natCast_ne_zero.mpr (by omega)))]
  exact Int.mod_modEq x n

/-- Coercing `leastNonnegRes n x` to `ZMod n` equals `(x : ZMod n)` when `0 < n`. -/
@[simp, grind =]
theorem natCast_leastNonnegRes_zmod {n : ℕ} [NeZero n] (x : ℤ) :
    (leastNonnegRes n x : ZMod n) = (x : ZMod n) := by
  rw [← Int.cast_natCast, ZMod.intCast_eq_intCast_iff]
  exact intCast_leastNonnegRes_modEq (Nat.pos_of_ne_zero (NeZero.ne n)) x

/-- Two integers have the same least nonnegative residue modulo `n` (`0 < n`) if and only if they
are congruent modulo `n`. -/
theorem leastNonnegRes_eq_iff_modEq {n : ℕ} (hn : 0 < n) (x y : ℤ) :
    leastNonnegRes n x = leastNonnegRes n y ↔ x ≡ y [ZMOD (n : ℤ)] := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hx := intCast_leastNonnegRes_modEq hn x
    have hy := intCast_leastNonnegRes_modEq hn y
    rw [h] at hx
    exact hx.symm.trans hy
  · have hmod : (leastNonnegRes n x : ℤ) ≡ (leastNonnegRes n y : ℤ) [ZMOD (n : ℤ)] :=
      (intCast_leastNonnegRes_modEq hn x).trans (h.trans (intCast_leastNonnegRes_modEq hn y).symm)
    have hnat : leastNonnegRes n x ≡ leastNonnegRes n y [MOD n] := Int.natCast_modEq_iff.mp hmod
    rw [Nat.ModEq, Nat.mod_eq_of_lt (leastNonnegRes_lt hn x),
      Nat.mod_eq_of_lt (leastNonnegRes_lt hn y)] at hnat
    exact hnat

/-- For `k < n`, `leastNonnegRes n (k : ℤ) = k`. -/
@[simp, grind =]
theorem leastNonnegRes_natCast_of_lt {n k : ℕ} (hk : k < n) :
    leastNonnegRes n (k : ℤ) = k := by
  rw [leastNonnegRes_def, Int.natMod, Int.ofNat_mod_ofNat, Int.toNat_natCast,
    Nat.mod_eq_of_lt hk]

/-- Multiplicative reduction
`leastNonnegRes n (x * leastNonnegRes n y) = leastNonnegRes n (x * y)`. -/
theorem leastNonnegRes_mul_right {n : ℕ} (hn : 0 < n) (x y : ℤ) :
    leastNonnegRes n (x * (leastNonnegRes n y : ℤ)) = leastNonnegRes n (x * y) := by
  rw [leastNonnegRes_eq_iff_modEq hn]
  exact Int.ModEq.mul_left x (intCast_leastNonnegRes_modEq hn y)

/-! ### Dwork's Dash Operation on `ℤ_[p]` and `ℚ` -/

private lemma appr_eq_of_dvd_sub {p n m : ℕ} [hp : Fact p.Prime] {x : ℤ_[p]}
    (hm : m < p ^ n) (hdvd : (p : ℤ_[p]) ^ n ∣ x - (m : ℤ_[p])) :
    x.appr n = m := by
  have hspec : (p : ℤ_[p]) ^ n ∣ x - (x.appr n : ℤ_[p]) :=
    Ideal.mem_span_singleton.mp (PadicInt.appr_spec n x)
  have hsub : (p : ℤ_[p]) ^ n ∣ (((x.appr n : ℤ) - (m : ℤ) : ℤ) : ℤ_[p]) := by
    have heq : (((x.appr n : ℤ) - (m : ℤ) : ℤ) : ℤ_[p]) =
        (x - (m : ℤ_[p])) - (x - (x.appr n : ℤ_[p])) := by
      push_cast; ring
    rw [heq]
    exact dvd_sub hdvd hspec
  have hzdvd : ((p ^ n : ℕ) : ℤ) ∣ (x.appr n : ℤ) - (m : ℤ) :=
    (PadicInt.pow_p_dvd_int_iff n _).mp hsub
  have hlt1 : (x.appr n : ℤ) < (p ^ n : ℕ) := Int.ofNat_lt.mpr (x.appr_lt n)
  have hlt2 : (m : ℤ) < (p ^ n : ℕ) := Int.ofNat_lt.mpr hm
  have hp_pos : (1 : ℤ) ≤ ((p ^ n : ℕ) : ℤ) := Int.ofNat_le.mpr (Nat.one_le_pow n p hp.out.pos)
  obtain ⟨k, hk⟩ := hzdvd
  have hk0 : k = 0 := by
    rcases lt_trichotomy k 0 with hklt | rfl | hkgt
    · have h1 : ((p ^ n : ℕ) : ℤ) * (k + 1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
      have h2 : ((p ^ n : ℕ) : ℤ) * (k + 1) = ((p ^ n : ℕ) : ℤ) * k + ((p ^ n : ℕ) : ℤ) := by
        ring
      linarith
    · rfl
    · have h1 : 0 ≤ ((p ^ n : ℕ) : ℤ) * (k - 1) :=
        mul_nonneg (by omega) (by omega)
      have h2 : ((p ^ n : ℕ) : ℤ) * (k - 1) = ((p ^ n : ℕ) : ℤ) * k - ((p ^ n : ℕ) : ℤ) := by
        ring
      linarith
  rw [hk0, mul_zero] at hk
  omega

private lemma exists_dworkDash (p : ℕ) [Fact p.Prime] (x : ℤ_[p]) :
    ∃ y : ℤ_[p], (p : ℤ_[p]) * y = x + ((-x).appr 1 : ℤ_[p]) := by
  have hdvd : (p : ℤ_[p]) ∣ (-x) - ((-x).appr 1 : ℤ_[p]) := by
    simpa using Ideal.mem_span_singleton.mp (PadicInt.appr_spec 1 (-x))
  obtain ⟨c, hc⟩ := hdvd
  refine ⟨-c, ?_⟩
  have hneg : x + ((-x).appr 1 : ℤ_[p]) = -((-x) - ((-x).appr 1 : ℤ_[p])) := by ring
  rw [hneg, hc]
  ring

/-- **Dwork's dash operation** $x^* = (x + \langle -x \rangle_p) / p \in \mathbb{Z}_p$ for a
$p$-adic integer $x \in \mathbb{Z}_p$. -/
noncomputable def dworkDash (p : ℕ) [Fact p.Prime] (x : ℤ_[p]) : ℤ_[p] :=
  (exists_dworkDash p x).choose

/-- Defining multiplication law `p * dworkDash p x = x + ((-x).appr 1 : ℤ_[p])`. -/
theorem prime_mul_dworkDash (p : ℕ) [Fact p.Prime] (x : ℤ_[p]) :
    (p : ℤ_[p]) * dworkDash p x = x + ((-x).appr 1 : ℤ_[p]) :=
  (exists_dworkDash p x).choose_spec

/-- Uniqueness characterization of `dworkDash p x`. -/
theorem dworkDash_eq_of_prime_mul_eq {p : ℕ} [hp : Fact p.Prime] {x y : ℤ_[p]}
    (h : (p : ℤ_[p]) * y = x + ((-x).appr 1 : ℤ_[p])) :
    dworkDash p x = y := by
  have hp0 : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  exact mul_left_cancel₀ hp0 ((prime_mul_dworkDash p x).trans h.symm)

/-- Coercion of `dworkDash p x` to `ℚ_[p]` equals `((x : ℚ_[p]) + ((-x).appr 1 : ℚ_[p])) / p`. -/
theorem coe_dworkDash (p : ℕ) [hp : Fact p.Prime] (x : ℤ_[p]) :
    ((dworkDash p x : ℤ_[p]) : ℚ_[p]) = ((x : ℚ_[p]) + ((-x).appr 1 : ℚ_[p])) / (p : ℚ_[p]) := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  apply mul_left_cancel₀ hp0
  rw [mul_div_cancel₀ _ hp0, ← PadicInt.coe_natCast, ← PadicInt.coe_mul,
    prime_mul_dworkDash, PadicInt.coe_add, PadicInt.coe_natCast]

/-- Shifting `x` by `p * k` (`k : ℕ`) shifts `dworkDash p x` by `k`:
`dworkDash p (x + p * k) = dworkDash p x + k`. -/
theorem dworkDash_add_prime_mul_natCast (p : ℕ) [Fact p.Prime] (x : ℤ_[p]) (k : ℕ) :
    dworkDash p (x + (p : ℤ_[p]) * (k : ℤ_[p])) = dworkDash p x + (k : ℤ_[p]) := by
  have happr : (-(x + (p : ℤ_[p]) * (k : ℤ_[p]))).appr 1 = (-x).appr 1 := by
    apply appr_eq_of_dvd_sub
    · simpa using (-x).appr_lt 1
    · have hdvd1 : (p : ℤ_[p]) ∣ (-x) - ((-x).appr 1 : ℤ_[p]) := by
        simpa using Ideal.mem_span_singleton.mp (PadicInt.appr_spec 1 (-x))
      have hrew : -(x + (p : ℤ_[p]) * (k : ℤ_[p])) - ((-x).appr 1 : ℤ_[p]) =
          ((-x) - ((-x).appr 1 : ℤ_[p])) - (p : ℤ_[p]) * (k : ℤ_[p]) := by ring
      rw [hrew, pow_one]
      exact dvd_sub hdvd1 (dvd_mul_right _ _)
  apply dworkDash_eq_of_prime_mul_eq
  rw [mul_add, prime_mul_dworkDash, happr]
  ring

/-- Fixed points of `dworkDash`: `dworkDash p 0 = 0`. -/
@[simp, grind =]
theorem dworkDash_zero (p : ℕ) [hp : Fact p.Prime] : dworkDash p 0 = 0 := by
  have happr : (0 : ℤ_[p]).appr 1 = 0 := by
    apply appr_eq_of_dvd_sub
    · rw [pow_one]; exact hp.out.pos
    · simp
  apply dworkDash_eq_of_prime_mul_eq
  simp [happr]

/-- Fixed points of `dworkDash`: `dworkDash p 1 = 1` for every prime `p`. -/
@[simp, grind =]
theorem dworkDash_one (p : ℕ) [hp : Fact p.Prime] : dworkDash p 1 = 1 := by
  have happr : (-1 : ℤ_[p]).appr 1 = p - 1 := by
    apply appr_eq_of_dvd_sub
    · rw [pow_one]; have := hp.out.pos; omega
    · refine ⟨-1, ?_⟩
      rw [pow_one, Nat.cast_sub hp.out.pos, Nat.cast_one]
      ring
  apply dworkDash_eq_of_prime_mul_eq
  rw [happr, Nat.cast_sub hp.out.pos, Nat.cast_one]
  ring

/-- The $n$-fold iterate $x^{*_n}$ of Dwork's dash operation on $x \in \mathbb{Z}_p$. -/
@[expose] noncomputable def dworkDashIter (p n : ℕ) [Fact p.Prime] (x : ℤ_[p]) : ℤ_[p] :=
  (dworkDash p)^[n] x

/-- Definitional unfolding of `dworkDashIter`. -/
theorem dworkDashIter_def (p n : ℕ) [Fact p.Prime] (x : ℤ_[p]) :
    dworkDashIter p n x = (dworkDash p)^[n] x :=
  rfl

/-- `dworkDashIter p 0 x = x`. -/
@[simp, grind =]
theorem dworkDashIter_zero (p : ℕ) [Fact p.Prime] (x : ℤ_[p]) : dworkDashIter p 0 x = x :=
  rfl

/-- `dworkDashIter p 1 x = dworkDash p x`. -/
@[simp, grind =]
theorem dworkDashIter_one (p : ℕ) [Fact p.Prime] (x : ℤ_[p]) :
    dworkDashIter p 1 x = dworkDash p x :=
  rfl

/-- Step recurrence `dworkDashIter p (n + 1) x = dworkDash p (dworkDashIter p n x)`. -/
@[simp, grind =]
theorem dworkDashIter_succ (p n : ℕ) [Fact p.Prime] (x : ℤ_[p]) :
    dworkDashIter p (n + 1) x = dworkDash p (dworkDashIter p n x) :=
  Function.iterate_succ_apply' (dworkDash p) n x

/-- Rational Dwork dash operation $q^* = (q + \langle -q \rangle_p) / p \in \mathbb{Q}$, where
$\langle -q \rangle_p = (-\mathrm{ofRat}\, p\, q).\mathrm{appr}\, 1$. -/
@[expose] noncomputable def dworkDashRat (p : ℕ) [Fact p.Prime] (q : ℚ) : ℚ :=
  (q + ((-PadicInt.ofRat p q).appr 1 : ℚ)) / (p : ℚ)

/-- Definitional unfolding of `dworkDashRat`. -/
theorem dworkDashRat_def (p : ℕ) [Fact p.Prime] (q : ℚ) :
    dworkDashRat p q = (q + ((-PadicInt.ofRat p q).appr 1 : ℚ)) / (p : ℚ) :=
  rfl

/-- `PadicInt.ofRat p` intertwines `dworkDashRat p` and `dworkDash p` on $p$-integral rationals. -/
theorem ofRat_dworkDashRat (p : ℕ) [hp : Fact p.Prime] {q : ℚ} (hq : ¬ p ∣ q.den) :
    PadicInt.ofRat p (dworkDashRat p q) = dworkDash p (PadicInt.ofRat p q) := by
  have hcoe : ((dworkDash p (PadicInt.ofRat p q) : ℤ_[p]) : ℚ_[p]) =
      ((dworkDashRat p q : ℚ) : ℚ_[p]) := by
    rw [coe_dworkDash, dworkDashRat_def, PadicInt.coe_ofRat hq]
    push_cast
    rfl
  have hnorm : ‖((dworkDashRat p q : ℚ) : ℚ_[p])‖ ≤ 1 := by
    rw [← hcoe, PadicInt.norm_coe]
    exact PadicInt.norm_le_one _
  have hden : ¬ p ∣ (dworkDashRat p q).den :=
    PadicInt.isUnit_natCast_iff.mp (PadicInt.isUnit_den _ hnorm)
  apply PadicInt.ext
  rw [PadicInt.coe_ofRat hden, ← hcoe]

/-- The $n$-fold iterate $q^{*_n}$ of `dworkDashRat p` on $q \in \mathbb{Q}$. -/
@[expose] noncomputable def dworkDashRatIter (p n : ℕ) [Fact p.Prime] (q : ℚ) : ℚ :=
  (dworkDashRat p)^[n] q

/-- Definitional unfolding of `dworkDashRatIter`. -/
theorem dworkDashRatIter_def (p n : ℕ) [Fact p.Prime] (q : ℚ) :
    dworkDashRatIter p n q = (dworkDashRat p)^[n] q :=
  rfl

/-- `dworkDashRatIter p 0 q = q`. -/
@[simp, grind =]
theorem dworkDashRatIter_zero (p : ℕ) [Fact p.Prime] (q : ℚ) : dworkDashRatIter p 0 q = q :=
  rfl

/-- `dworkDashRatIter p 1 q = dworkDashRat p q`. -/
theorem dworkDashRatIter_one (p : ℕ) [Fact p.Prime] (q : ℚ) :
    dworkDashRatIter p 1 q = dworkDashRat p q := by
  simp [dworkDashRatIter]

/-- Step recurrence `dworkDashRatIter p (n + 1) q = dworkDashRat p (dworkDashRatIter p n q)`. -/
@[simp, grind =]
theorem dworkDashRatIter_succ (p n : ℕ) [Fact p.Prime] (q : ℚ) :
    dworkDashRatIter p (n + 1) q = dworkDashRat p (dworkDashRatIter p n q) :=
  Function.iterate_succ_apply' (dworkDashRat p) n q

/-- Additive iterate law
`dworkDashRatIter p (m + n) q = dworkDashRatIter p m (dworkDashRatIter p n q)`. -/
theorem dworkDashRatIter_add (p m n : ℕ) [Fact p.Prime] (q : ℚ) :
    dworkDashRatIter p (m + n) q = dworkDashRatIter p m (dworkDashRatIter p n q) :=
  Function.iterate_add_apply (dworkDashRat p) m n q

/-! ### Exact Closed Forms and Periodicity of Dwork's Dash Operation (Section 2) -/

private lemma coprime_of_mul_coprime {c s d : ℕ} (hcs : Nat.Coprime (c * s) d) :
    Nat.Coprime c d ∧ Nat.Coprime s d :=
  ⟨Nat.Coprime.coprime_mul_right hcs, Nat.Coprime.coprime_mul_left hcs⟩

private lemma not_dvd_den_div_of_coprime {p c d : ℕ} [hp : Fact p.Prime] (hpd : Nat.Coprime p d) :
    ¬ p ∣ ((c : ℚ) / (d : ℚ)).den := by
  intro hdvd
  have hd0 : d ≠ 0 := by
    rintro rfl
    simp only [Nat.coprime_zero_right] at hpd
    exact hp.out.ne_one hpd
  have h1 : (((c : ℚ) / (d : ℚ)).den).Coprime p :=
    (Rat.isModIntegral_and_dvd_num_of_eq_div hd0 hpd.symm rfl).1
  exact hp.out.not_dvd_one (h1.gcd_eq_one ▸ Nat.dvd_gcd hdvd dvd_rfl)

private lemma appr_neg_ofRat_div_prime_pow {c d s p r : ℕ} [hp : Fact p.Prime] (hd : 2 ≤ d)
    (hc1 : 1 ≤ c) (hcd : c ≤ d) (hsd : s ≤ d)
    (hcs : Nat.Coprime (c * s) d) (hps : p ≡ s [MOD d]) :
    (-PadicInt.ofRat p ((c : ℚ) / (d : ℚ))).appr r =
      (leastNonnegRes d (((((s : ZMod d)⁻¹) ^ r).val : ℤ) * (c : ℤ)) * p ^ r - c) / d ∧
    c ≤ leastNonnegRes d (((((s : ZMod d)⁻¹) ^ r).val : ℤ) * (c : ℤ)) * p ^ r := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨hc_cop, hs_cop⟩ := coprime_of_mul_coprime hcs
  have hc_lt : c < d := by
    rcases eq_or_lt_of_le hcd with rfl | hlt
    · simp only [Nat.coprime_self] at hc_cop; omega
    · exact hlt
  have hs_lt : s < d := by
    rcases eq_or_lt_of_le hsd with rfl | hlt
    · simp only [Nat.coprime_self] at hs_cop; omega
    · exact hlt
  have hpd : Nat.Coprime p d := by
    rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, hps, ← Nat.gcd_rec, Nat.gcd_comm]
    exact hs_cop
  have hp_not_dvd_d : ¬ p ∣ d := fun hdvd ↦
    hp.out.not_dvd_one (hpd.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hdvd)
  have hd0_p : (d : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hunit_s : IsUnit (s : ZMod d) := (ZMod.isUnit_iff_coprime s d).mpr hs_cop
  set sInv : ZMod d := (s : ZMod d)⁻¹
  set u : ℕ := leastNonnegRes d (((sInv ^ r).val : ℤ) * (c : ℤ))
  have hu_lt : u < d := leastNonnegRes_lt (by omega) _
  have hu_z : (u : ZMod d) = sInv ^ r * (c : ZMod d) := by
    have h1 := natCast_leastNonnegRes_zmod (n := d) (((sInv ^ r).val : ℤ) * (c : ℤ))
    push_cast [ZMod.natCast_zmod_val] at h1
    exact h1
  have hps_z : (p : ZMod d) = (s : ZMod d) := (ZMod.natCast_eq_natCast_iff p s d).mpr hps
  have hs_mul_sInv : (s : ZMod d) * sInv = 1 := ZMod.mul_inv_of_unit _ hunit_s
  have hsInv_mul_s : sInv * (s : ZMod d) = 1 := ZMod.inv_mul_of_unit _ hunit_s
  have hmod_c : (u * p ^ r) % d = c := by
    have hz : ((u * p ^ r : ℕ) : ZMod d) = (c : ZMod d) := by
      push_cast
      rw [hu_z, hps_z, mul_right_comm, ← mul_pow, hsInv_mul_s, one_pow, one_mul]
    have hnat : (u * p ^ r) ≡ c [MOD d] := (ZMod.natCast_eq_natCast_iff _ _ d).mp hz
    rw [Nat.ModEq, Nat.mod_eq_of_lt hc_lt] at hnat
    exact hnat
  have hle_upr : c ≤ u * p ^ r := hmod_c ▸ Nat.mod_le (u * p ^ r) d
  have hdvd_upr_c : d ∣ u * p ^ r - c := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hle_upr, Nat.cast_mul, Nat.cast_pow,
      hu_z, hps_z, mul_right_comm, ← mul_pow, hsInv_mul_s, one_pow, one_mul, sub_self]
  set m : ℕ := (u * p ^ r - c) / d
  have hm_mul : d * m = u * p ^ r - c := Nat.mul_div_cancel' hdvd_upr_c
  have hm_lt : m < p ^ r := by
    have hmul_lt : d * m < d * p ^ r := by
      have h1 : u * p ^ r ≤ (d - 1) * p ^ r := Nat.mul_le_mul_right (p ^ r) (by omega)
      have h2 : (d - 1) * p ^ r + p ^ r = d * p ^ r := by
        cases d with
        | zero => omega
        | succ d' => simp only [Nat.add_sub_cancel]; ring
      omega
    exact Nat.lt_of_mul_lt_mul_left hmul_lt
  have hq_den : ¬ p ∣ ((c : ℚ) / (d : ℚ)).den := not_dvd_den_div_of_coprime hpd
  have h1d_den : ¬ p ∣ (1 / (d : ℚ)).den := by
    simpa using not_dvd_den_div_of_coprime hpd (c := 1)
  refine ⟨?_, hle_upr⟩
  apply appr_eq_of_dvd_sub hm_lt
  refine ⟨-(u : ℤ_[p]) * PadicInt.ofRat p (1 / (d : ℚ)), ?_⟩
  have hd_unit : IsUnit (d : ℤ_[p]) := PadicInt.isUnit_natCast_iff.mpr hp_not_dvd_d
  apply hd_unit.mul_left_cancel
  have h_cd : (d : ℤ_[p]) * PadicInt.ofRat p ((c : ℚ) / (d : ℚ)) = (c : ℤ_[p]) := by
    apply PadicInt.ext
    rw [PadicInt.coe_mul, PadicInt.coe_natCast, PadicInt.coe_ofRat hq_den]
    push_cast
    exact mul_div_cancel₀ _ hd0_p
  have h_1d : (d : ℤ_[p]) * PadicInt.ofRat p (1 / (d : ℚ)) = 1 := by
    apply PadicInt.ext
    rw [PadicInt.coe_mul, PadicInt.coe_natCast, PadicInt.coe_ofRat h1d_den, PadicInt.coe_one]
    push_cast
    exact mul_div_cancel₀ _ hd0_p
  have hdm_z : (d : ℤ_[p]) * (m : ℤ_[p]) = (u : ℤ_[p]) * (p : ℤ_[p]) ^ r - (c : ℤ_[p]) := by
    have hnat : d * m + c = u * p ^ r := by omega
    have hcast := congrArg (Nat.cast : ℕ → ℤ_[p]) hnat
    push_cast at hcast
    linear_combination hcast
  calc (d : ℤ_[p]) * (-PadicInt.ofRat p ((c : ℚ) / (d : ℚ)) - (m : ℤ_[p]))
      = -((d : ℤ_[p]) * PadicInt.ofRat p ((c : ℚ) / (d : ℚ))) - (d : ℤ_[p]) * (m : ℤ_[p]) := by
          ring
    _ = -(c : ℤ_[p]) - ((u : ℤ_[p]) * (p : ℤ_[p]) ^ r - (c : ℤ_[p])) := by rw [h_cd, hdm_z]
    _ = (p : ℤ_[p]) ^ r * (-(u : ℤ_[p])) := by ring
    _ = (p : ℤ_[p]) ^ r * (-(u : ℤ_[p]) * ((d : ℤ_[p]) *
          PadicInt.ofRat p (1 / (d : ℚ)))) := by
          rw [h_1d, mul_one]
    _ = (d : ℤ_[p]) * ((p : ℤ_[p]) ^ r * (-(u : ℤ_[p]) *
          PadicInt.ofRat p (1 / (d : ℚ)))) := by
          ring

/-- **Lemma 2.1**: for positive integers $c, d, s$ with $d \ge 2$,
$1 \le c, s \le d$, $\gcd(cs, d) = 1$, and any prime $p \equiv s \pmod d$,
$$(c / d)^* = \frac{\langle s^{-1} c \rangle_d}{d},$$
where $s^{-1}$ is the multiplicative inverse of $s$ in $\mathrm{ZMod}\, d$. -/
theorem dworkDashRat_div_eq {c d s p : ℕ} [hp : Fact p.Prime] (hd : 2 ≤ d)
    (hc1 : 1 ≤ c) (hcd : c ≤ d) (_hs1 : 1 ≤ s) (hsd : s ≤ d)
    (hcs : Nat.Coprime (c * s) d) (hps : p ≡ s [MOD d]) :
    dworkDashRat p ((c : ℚ) / (d : ℚ)) =
      (leastNonnegRes d ((((s : ZMod d)⁻¹).val : ℤ) * (c : ℤ)) : ℚ) / (d : ℚ) := by
  have h1 := appr_neg_ofRat_div_prime_pow (p := p) (r := 1) hd hc1 hcd hsd hcs hps
  rw [pow_one, pow_one] at h1
  set u : ℕ := leastNonnegRes d ((((s : ZMod d)⁻¹).val : ℤ) * (c : ℤ))
  set m : ℕ := (u * p - c) / d
  have hm_mul : d * m = u * p - c := by
    have hdvd : d ∣ u * p - c := by
      have : NeZero d := ⟨by omega⟩
      obtain ⟨_, hs_cop⟩ := coprime_of_mul_coprime hcs
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub h1.2, Nat.cast_mul]
      have hps_z : (p : ZMod d) = (s : ZMod d) := (ZMod.natCast_eq_natCast_iff p s d).mpr hps
      have hu_z : (u : ZMod d) = (s : ZMod d)⁻¹ * (c : ZMod d) := by
        have h := natCast_leastNonnegRes_zmod (n := d) ((((s : ZMod d)⁻¹).val : ℤ) * (c : ℤ))
        push_cast [ZMod.natCast_zmod_val] at h
        exact h
      have hunit_s : IsUnit (s : ZMod d) := (ZMod.isUnit_iff_coprime s d).mpr hs_cop
      rw [hu_z, hps_z, mul_right_comm, ZMod.inv_mul_of_unit _ hunit_s, one_mul, sub_self]
    exact Nat.mul_div_cancel' hdvd
  have hdm_q : (d : ℚ) * (m : ℚ) + (c : ℚ) = (u : ℚ) * (p : ℚ) := by
    have hnat : d * m + c = u * p := by omega
    exact_mod_cast hnat
  have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  rw [dworkDashRat_def, h1.1]
  change ((c : ℚ) / (d : ℚ) + (m : ℚ)) / (p : ℚ) = (u : ℚ) / (d : ℚ)
  field_simp [hd0, hp0]
  linarith

/-- **Corollary 2.1**: under the conditions of Lemma 2.1, for every
$r \in \mathbb{N}$,
$$(c / d)^{*_r} = \frac{\langle s^{-r} c \rangle_d}{d}.$$ -/
theorem dworkDashRatIter_div_eq {c d s p : ℕ} [hp : Fact p.Prime] (hd : 2 ≤ d)
    (_hc1 : 1 ≤ c) (hcd : c ≤ d) (hs1 : 1 ≤ s) (hsd : s ≤ d)
    (hcs : Nat.Coprime (c * s) d) (hps : p ≡ s [MOD d]) (r : ℕ) :
    dworkDashRatIter p r ((c : ℚ) / (d : ℚ)) =
      (leastNonnegRes d (((((s : ZMod d)⁻¹) ^ r).val : ℤ) * (c : ℤ)) : ℚ) / (d : ℚ) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨hc_cop, hs_cop⟩ := coprime_of_mul_coprime hcs
  have hc_lt : c < d := by
    rcases eq_or_lt_of_le hcd with rfl | hlt
    · simp only [Nat.coprime_self] at hc_cop; omega
    · exact hlt
  induction r with
  | zero =>
    have hval1 : (1 : ZMod d).val = 1 := ZMod.val_one'' (by omega : d ≠ 1)
    rw [dworkDashRatIter_zero, pow_zero, hval1, Nat.cast_one, one_mul,
      leastNonnegRes_natCast_of_lt hc_lt]
  | succ r ih =>
    rw [dworkDashRatIter_succ, ih]
    set u : ℕ := leastNonnegRes d (((((s : ZMod d)⁻¹) ^ r).val : ℤ) * (c : ℤ))
    have hu_lt : u < d := leastNonnegRes_lt (by omega) _
    have hu_z : (u : ZMod d) = ((s : ZMod d)⁻¹) ^ r * (c : ZMod d) := by
      have h := natCast_leastNonnegRes_zmod (n := d)
        (((((s : ZMod d)⁻¹) ^ r).val : ℤ) * (c : ℤ))
      push_cast [ZMod.natCast_zmod_val] at h
      exact h
    have hu_cop : Nat.Coprime u d := by
      rw [← ZMod.isUnit_iff_coprime, hu_z]
      have hunit_inv : IsUnit ((s : ZMod d)⁻¹) := by
        rw [← ZMod.coe_unitOfCoprime s hs_cop, ZMod.inv_coe_unit]
        exact Units.isUnit _
      exact (hunit_inv.pow r).mul ((ZMod.isUnit_iff_coprime c d).mpr hc_cop)
    have hu_pos : 1 ≤ u := by
      by_contra hu0
      have hu_eq : u = 0 := by omega
      rw [hu_eq, Nat.coprime_zero_left] at hu_cop
      omega
    rw [dworkDashRat_div_eq hd hu_pos (by omega) hs1 hsd
      (Nat.Coprime.mul_left hu_cop hs_cop) hps]
    congr 1
    norm_cast
    rw [leastNonnegRes_eq_iff_modEq (by omega : 0 < d), ← ZMod.intCast_eq_intCast_iff]
    push_cast [natCast_leastNonnegRes_zmod, ZMod.natCast_zmod_val, pow_succ']
    rw [hu_z]
    ring

/-- **Corollary 2.2**: under the conditions of Lemma 2.1, the least positive
period of Dwork's dash operation on $c/d$ equals
$\mathrm{ind}_d s = \mathrm{orderOf}(s \bmod d)$. -/
theorem minimalPeriod_dworkDashRat {c d s p : ℕ} [hp : Fact p.Prime] (hd : 2 ≤ d)
    (hc1 : 1 ≤ c) (hcd : c ≤ d) (hs1 : 1 ≤ s) (hsd : s ≤ d)
    (hcs : Nat.Coprime (c * s) d) (hps : p ≡ s [MOD d]) :
    Function.minimalPeriod (dworkDashRat p) ((c : ℚ) / (d : ℚ)) = orderOf (s : ZMod d) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨hc_cop, hs_cop⟩ := coprime_of_mul_coprime hcs
  have hc_lt : c < d := by
    rcases eq_or_lt_of_le hcd with rfl | hlt
    · simp only [Nat.coprime_self] at hc_cop; omega
    · exact hlt
  have hunit_s : IsUnit (s : ZMod d) := (ZMod.isUnit_iff_coprime s d).mpr hs_cop
  have hunit_c : IsUnit (c : ZMod d) := (ZMod.isUnit_iff_coprime c d).mpr hc_cop
  have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hper_iff (n : ℕ) :
      Function.IsPeriodicPt (dworkDashRat p) n ((c : ℚ) / (d : ℚ)) ↔
        (s : ZMod d) ^ n = 1 := by
    rw [Function.IsPeriodicPt, Function.IsFixedPt, ← dworkDashRatIter_def,
      dworkDashRatIter_div_eq hd hc1 hcd hs1 hsd hcs hps n]
    have hq_iff :
        (leastNonnegRes d (((((s : ZMod d)⁻¹) ^ n).val : ℤ) * (c : ℤ)) : ℚ) / (d : ℚ) =
          (c : ℚ) / (d : ℚ) ↔
        leastNonnegRes d (((((s : ZMod d)⁻¹) ^ n).val : ℤ) * (c : ℤ)) = c := by
      refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
      have hmul : (leastNonnegRes d (((((s : ZMod d)⁻¹) ^ n).val : ℤ) * (c : ℤ)) : ℚ) =
          (c : ℚ) := (div_left_inj₀ hd0).mp h
      exact Nat.cast_injective hmul
    rw [hq_iff]
    nth_rw 2 [← leastNonnegRes_natCast_of_lt hc_lt]
    rw [leastNonnegRes_eq_iff_modEq (by omega : 0 < d), ← ZMod.intCast_eq_intCast_iff]
    push_cast [ZMod.natCast_zmod_val]
    have hs_pow_unit : IsUnit ((s : ZMod d) ^ n) := hunit_s.pow n
    have hinv_pow : (s : ZMod d) ^ n * ((s : ZMod d)⁻¹) ^ n = 1 := by
      rw [← mul_pow, ZMod.mul_inv_of_unit _ hunit_s, one_pow]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h1 : (c : ZMod d) = (s : ZMod d) ^ n * (c : ZMod d) := by
        calc (c : ZMod d) = ((s : ZMod d) ^ n * ((s : ZMod d)⁻¹) ^ n) * (c : ZMod d) := by
              rw [hinv_pow, one_mul]
          _ = (s : ZMod d) ^ n * (((s : ZMod d)⁻¹) ^ n * (c : ZMod d)) := by ring
          _ = (s : ZMod d) ^ n * (c : ZMod d) := by rw [h]
      exact hunit_c.mul_right_cancel (h1.symm.trans (one_mul _).symm)
    · have hinv1 : ((s : ZMod d)⁻¹) ^ n = 1 := by
        apply hs_pow_unit.mul_left_cancel
        rw [hinv_pow, h, one_mul]
      rw [hinv1, one_mul]
  have htot : (s : ZMod d) ^ d.totient = 1 := by
    have h1 := congrArg (fun u : (ZMod d)ˣ ↦ (u : ZMod d)) (ZMod.pow_totient hunit_s.unit)
    simpa only [Units.val_pow_eq_pow_val, IsUnit.unit_spec, Units.val_one] using h1
  have hord_pos : 0 < orderOf (s : ZMod d) :=
    orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨d.totient, Nat.totient_pos.mpr (by omega),
      htot⟩)
  have hper_ord : Function.IsPeriodicPt (dworkDashRat p) (orderOf (s : ZMod d))
      ((c : ℚ) / (d : ℚ)) := (hper_iff _).mpr (pow_orderOf_eq_one _)
  have hmem : ((c : ℚ) / (d : ℚ)) ∈ Function.periodicPts (dworkDashRat p) :=
    ⟨orderOf (s : ZMod d), hord_pos, hper_ord⟩
  have hmin_pos : 0 < Function.minimalPeriod (dworkDashRat p) ((c : ℚ) / (d : ℚ)) :=
    Function.minimalPeriod_pos_of_mem_periodicPts hmem
  have hper_min := Function.isPeriodicPt_minimalPeriod (dworkDashRat p) ((c : ℚ) / (d : ℚ))
  refine le_antisymm ?_ ?_
  · exact Nat.le_of_dvd hord_pos (Function.IsPeriodicPt.minimalPeriod_dvd hper_ord)
  · exact Nat.le_of_dvd hmin_pos (orderOf_dvd_of_pow_eq_one ((hper_iff _).mp hper_min))

/-- **Lemma 2.2**: under the conditions of Lemma 2.1, with
$a = \langle -\alpha \rangle_{p^r} = (-\mathrm{ofRat}\, p\, \alpha).\mathrm{appr}\, r$,
$$\alpha^{*_r} = \frac{\langle s^{-r} c \rangle_d}{d} = \frac{\alpha + a}{p^r}.$$ -/
theorem dworkDashRatIter_eq_add_appr_div_pow {c d s p : ℕ} [hp : Fact p.Prime] (hd : 2 ≤ d)
    (hc1 : 1 ≤ c) (hcd : c ≤ d) (hs1 : 1 ≤ s) (hsd : s ≤ d)
    (hcs : Nat.Coprime (c * s) d) (hps : p ≡ s [MOD d]) {r : ℕ} (_hr : 1 ≤ r) :
    dworkDashRatIter p r ((c : ℚ) / (d : ℚ)) =
      ((c : ℚ) / (d : ℚ) + ((-PadicInt.ofRat p ((c : ℚ) / (d : ℚ))).appr r : ℚ)) /
        (p : ℚ) ^ r := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨_, hs_cop⟩ := coprime_of_mul_coprime hcs
  have h1 := appr_neg_ofRat_div_prime_pow (p := p) (r := r) hd hc1 hcd hsd hcs hps
  rw [dworkDashRatIter_div_eq hd hc1 hcd hs1 hsd hcs hps r, h1.1]
  set u : ℕ := leastNonnegRes d (((((s : ZMod d)⁻¹) ^ r).val : ℤ) * (c : ℤ))
  set m : ℕ := (u * p ^ r - c) / d
  have hdvd : d ∣ u * p ^ r - c := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub h1.2, Nat.cast_mul, Nat.cast_pow]
    have hps_z : (p : ZMod d) = (s : ZMod d) := (ZMod.natCast_eq_natCast_iff p s d).mpr hps
    have hu_z : (u : ZMod d) = ((s : ZMod d)⁻¹) ^ r * (c : ZMod d) := by
      have h := natCast_leastNonnegRes_zmod (n := d)
        (((((s : ZMod d)⁻¹) ^ r).val : ℤ) * (c : ℤ))
      push_cast [ZMod.natCast_zmod_val] at h
      exact h
    have hunit_s : IsUnit (s : ZMod d) := (ZMod.isUnit_iff_coprime s d).mpr hs_cop
    have hinv_pow : ((s : ZMod d)⁻¹) ^ r * (s : ZMod d) ^ r = 1 := by
      rw [← mul_pow, ZMod.inv_mul_of_unit _ hunit_s, one_pow]
    rw [hu_z, hps_z, mul_right_comm, hinv_pow, one_mul, sub_self]
  have hm_mul : d * m = u * p ^ r - c := Nat.mul_div_cancel' hdvd
  have hdm_q : (d : ℚ) * (m : ℚ) + (c : ℚ) = (u : ℚ) * (p : ℚ) ^ r := by
    have hnat : d * m + c = u * p ^ r := by omega
    exact_mod_cast hnat
  have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hp0 : (p : ℚ) ^ r ≠ 0 := pow_ne_zero r (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  field_simp [hd0, hp0]
  linarith

/-- Integer quantity $\alpha^{*_r} p^{r - j} - \alpha^{*_j} \in \mathbb{N}$ appearing in Section 2
and Section 3 ($0 \le j \le r$). -/
@[expose] noncomputable def dashShiftDiff (c d s p r j : ℕ) : ℕ :=
  (leastNonnegRes d (((((s : ZMod d)⁻¹) ^ r).val : ℤ) * (c : ℤ)) * p ^ (r - j) -
    leastNonnegRes d (((((s : ZMod d)⁻¹) ^ j).val : ℤ) * (c : ℤ))) / d

/-- Exact rational relation `(dashShiftDiff c d s p r j : ℚ) = α^{*_r} * p^{r - j} - α^{*_j}`
for $j \le r$. -/
theorem natCast_dashShiftDiff {c d s p r j : ℕ} [hp : Fact p.Prime] (hd : 2 ≤ d)
    (hc1 : 1 ≤ c) (hcd : c ≤ d) (hs1 : 1 ≤ s) (hsd : s ≤ d)
    (hcs : Nat.Coprime (c * s) d) (hps : p ≡ s [MOD d]) (hjr : j ≤ r) :
    (dashShiftDiff c d s p r j : ℚ) =
      dworkDashRatIter p r ((c : ℚ) / (d : ℚ)) * (p : ℚ) ^ (r - j) -
        dworkDashRatIter p j ((c : ℚ) / (d : ℚ)) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨_, hs_cop⟩ := coprime_of_mul_coprime hcs
  set uR : ℕ := leastNonnegRes d (((((s : ZMod d)⁻¹) ^ r).val : ℤ) * (c : ℤ))
  set uJ : ℕ := leastNonnegRes d (((((s : ZMod d)⁻¹) ^ j).val : ℤ) * (c : ℤ))
  have huJ_lt : uJ < d := leastNonnegRes_lt (by omega) _
  have hunit_s : IsUnit (s : ZMod d) := (ZMod.isUnit_iff_coprime s d).mpr hs_cop
  have hps_z : (p : ZMod d) = (s : ZMod d) := (ZMod.natCast_eq_natCast_iff p s d).mpr hps
  have huR_z : (uR : ZMod d) = ((s : ZMod d)⁻¹) ^ r * (c : ZMod d) := by
    have h := natCast_leastNonnegRes_zmod (n := d)
      (((((s : ZMod d)⁻¹) ^ r).val : ℤ) * (c : ℤ))
    push_cast [ZMod.natCast_zmod_val] at h
    exact h
  have huJ_z : (uJ : ZMod d) = ((s : ZMod d)⁻¹) ^ j * (c : ZMod d) := by
    have h := natCast_leastNonnegRes_zmod (n := d)
      (((((s : ZMod d)⁻¹) ^ j).val : ℤ) * (c : ℤ))
    push_cast [ZMod.natCast_zmod_val] at h
    exact h
  have hinv_pow : ((s : ZMod d)⁻¹) ^ r * (s : ZMod d) ^ (r - j) =
      ((s : ZMod d)⁻¹) ^ j := by
    have hsplit : r = (r - j) + j := (Nat.sub_add_cancel hjr).symm
    calc ((s : ZMod d)⁻¹) ^ r * (s : ZMod d) ^ (r - j)
        = ((s : ZMod d)⁻¹) ^ ((r - j) + j) * (s : ZMod d) ^ (r - j) := by
            nth_rw 1 [hsplit]
      _ = (((s : ZMod d)⁻¹) ^ (r - j) * (s : ZMod d) ^ (r - j)) *
            ((s : ZMod d)⁻¹) ^ j := by rw [pow_add]; ring
      _ = ((s : ZMod d)⁻¹) ^ j := by
            rw [← mul_pow, ZMod.inv_mul_of_unit _ hunit_s, one_pow, one_mul]
  have hmod_uJ : (uR * p ^ (r - j)) % d = uJ := by
    have hz : ((uR * p ^ (r - j) : ℕ) : ZMod d) = (uJ : ZMod d) := by
      push_cast
      rw [huR_z, huJ_z, hps_z, mul_right_comm, hinv_pow]
    have hnat : (uR * p ^ (r - j)) ≡ uJ [MOD d] := (ZMod.natCast_eq_natCast_iff _ _ d).mp hz
    rw [Nat.ModEq, Nat.mod_eq_of_lt huJ_lt] at hnat
    exact hnat
  have hle : uJ ≤ uR * p ^ (r - j) := hmod_uJ ▸ Nat.mod_le (uR * p ^ (r - j)) d
  have hdvd : d ∣ uR * p ^ (r - j) - uJ := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hle, Nat.cast_mul, Nat.cast_pow,
      huR_z, huJ_z, hps_z, mul_right_comm, hinv_pow, sub_self]
  have hmul : d * dashShiftDiff c d s p r j = uR * p ^ (r - j) - uJ :=
    Nat.mul_div_cancel' hdvd
  have hq_nat : (d : ℚ) * (dashShiftDiff c d s p r j : ℚ) + (uJ : ℚ) =
      (uR : ℚ) * (p : ℚ) ^ (r - j) := by
    have hnat : d * dashShiftDiff c d s p r j + uJ = uR * p ^ (r - j) := by omega
    exact_mod_cast hnat
  have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [dworkDashRatIter_div_eq hd hc1 hcd hs1 hsd hcs hps r,
    dworkDashRatIter_div_eq hd hc1 hcd hs1 hsd hcs hps j]
  field_simp [hd0]
  linarith

/-- Step difference bound: for $j + 1 \le r$,
`dashShiftDiff c d s p r j - p * dashShiftDiff c d s p r (j + 1) < p`. -/
theorem dashShiftDiff_sub_prime_mul_lt {c d s p r j : ℕ} [hp : Fact p.Prime] (hd : 2 ≤ d)
    (hc1 : 1 ≤ c) (hcd : c ≤ d) (hs1 : 1 ≤ s) (hsd : s ≤ d)
    (hcs : Nat.Coprime (c * s) d) (hps : p ≡ s [MOD d]) (hj1r : j + 1 ≤ r) :
    p * dashShiftDiff c d s p r (j + 1) ≤ dashShiftDiff c d s p r j ∧
    dashShiftDiff c d s p r j - p * dashShiftDiff c d s p r (j + 1) < p := by
  have hjr : j ≤ r := by omega
  have hq0 := natCast_dashShiftDiff (p := p) hd hc1 hcd hs1 hsd hcs hps hjr
  have hq1 := natCast_dashShiftDiff (p := p) hd hc1 hcd hs1 hsd hcs hps hj1r
  have : NeZero d := ⟨by omega⟩
  set uJ : ℕ := leastNonnegRes d (((((s : ZMod d)⁻¹) ^ j).val : ℤ) * (c : ℤ))
  have hdash_j : dworkDashRatIter p (j + 1) ((c : ℚ) / (d : ℚ)) =
      ((uJ : ℚ) / (d : ℚ) + ((-PadicInt.ofRat p ((uJ : ℚ) / (d : ℚ))).appr 1 : ℚ)) /
        (p : ℚ) := by
    rw [dworkDashRatIter_succ, dworkDashRatIter_div_eq hd hc1 hcd hs1 hsd hcs hps j,
      dworkDashRat_def]
  set m : ℕ := (-PadicInt.ofRat p ((uJ : ℚ) / (d : ℚ))).appr 1
  have hm_lt : m < p := by simpa using (-PadicInt.ofRat p ((uJ : ℚ) / (d : ℚ))).appr_lt 1
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hpow_split : (p : ℚ) ^ (r - j) = (p : ℚ) * (p : ℚ) ^ (r - (j + 1)) := by
    have hexp : r - j = (r - (j + 1)) + 1 := by omega
    rw [hexp, pow_succ']
  have hdiff_q : (dashShiftDiff c d s p r j : ℚ) -
      (p : ℚ) * (dashShiftDiff c d s p r (j + 1) : ℚ) = (m : ℚ) := by
    rw [hq0, hq1, hpow_split]
    have hm_q : (p : ℚ) * dworkDashRatIter p (j + 1) ((c : ℚ) / (d : ℚ)) -
        dworkDashRatIter p j ((c : ℚ) / (d : ℚ)) = (m : ℚ) := by
      rw [hdash_j, dworkDashRatIter_div_eq hd hc1 hcd hs1 hsd hcs hps j]
      field_simp [hp0]
      ring
    linarith
  have hdiff_z : (dashShiftDiff c d s p r j : ℤ) -
      (p : ℤ) * (dashShiftDiff c d s p r (j + 1) : ℤ) = (m : ℤ) := by
    exact_mod_cast hdiff_q
  omega

/-- **Unconditional Euclidean Quotient Repair of Lemma 2.3**: for all parameters of Theorem 1.1
with $j + 1 \le r$,
`dashShiftDiff c d s p r j / p = dashShiftDiff c d s p r (j + 1)`. -/
theorem sub_dworkDashRatIter_div_prime {c d s p r j : ℕ} [hp : Fact p.Prime] (hd : 2 ≤ d)
    (hc1 : 1 ≤ c) (hcd : c ≤ d) (hs1 : 1 ≤ s) (hsd : s ≤ d)
    (hcs : Nat.Coprime (c * s) d) (hps : p ≡ s [MOD d]) (hj1r : j + 1 ≤ r) :
    dashShiftDiff c d s p r j / p = dashShiftDiff c d s p r (j + 1) := by
  have ⟨hle, hlt⟩ := dashShiftDiff_sub_prime_mul_lt (p := p) hd hc1 hcd hs1 hsd hcs hps hj1r
  set N := dashShiftDiff c d s p r j
  set M := dashShiftDiff c d s p r (j + 1)
  have hsplit : N = (N - p * M) + p * M := by omega
  rw [hsplit, Nat.add_mul_div_left _ _ hp.out.pos, Nat.div_eq_of_lt hlt, zero_add]

/-- **Sharp Repaired Lemma 2.3**: whenever
$p \le \alpha^{*_r} p^{r-j} - \alpha^{*_j}$, the value
$\alpha^{*_r} p^{r-j} - \alpha^{*_{j+1}} p$ is the greatest element of
$\{l \in \{1, \dots, \alpha^{*_r} p^{r-j} - \alpha^{*_j}\} : p \mid l\}$. -/
theorem isGreatest_filter_dvd_sub_dworkDashRatIter {c d s p r j : ℕ} [hp : Fact p.Prime]
    (hd : 2 ≤ d) (hc1 : 1 ≤ c) (hcd : c ≤ d) (hs1 : 1 ≤ s) (hsd : s ≤ d)
    (hcs : Nat.Coprime (c * s) d) (hps : p ≡ s [MOD d]) (hj1r : j + 1 ≤ r)
    (hp_le : p ≤ dashShiftDiff c d s p r j) :
    IsGreatest
      {l : ℕ | l ∈ Finset.Icc 1 (dashShiftDiff c d s p r j) ∧ p ∣ l}
      (p * dashShiftDiff c d s p r (j + 1)) := by
  have ⟨hle, hlt⟩ := dashShiftDiff_sub_prime_mul_lt (p := p) hd hc1 hcd hs1 hsd hcs hps hj1r
  have hM_pos : 1 ≤ dashShiftDiff c d s p r (j + 1) := by
    by_contra h0
    have hM0 : dashShiftDiff c d s p r (j + 1) = 0 := by omega
    rw [hM0, mul_zero] at hlt
    omega
  refine ⟨⟨Finset.mem_Icc.mpr ⟨by nlinarith [hp.out.pos], hle⟩, dvd_mul_right p _⟩, ?_⟩
  rintro l ⟨hl_mem, k, rfl⟩
  rw [Finset.mem_Icc] at hl_mem
  have hk_le : k ≤ dashShiftDiff c d s p r (j + 1) := by
    by_contra hgt
    have hk_ge : dashShiftDiff c d s p r (j + 1) + 1 ≤ k := by omega
    have hmul : p * (dashShiftDiff c d s p r (j + 1) + 1) ≤ p * k :=
      Nat.mul_le_mul_left p hk_ge
    have hadd : p * dashShiftDiff c d s p r (j + 1) + p ≤ p * k := by linarith
    omega
  exact Nat.mul_le_mul_left p hk_le

private lemma zmod_inv_eq {n a b : ℕ} (ha : Nat.Coprime a n)
    (hab : (a : ZMod n) * (b : ZMod n) = 1) :
    (a : ZMod n)⁻¹ = (b : ZMod n) := by
  have hu : IsUnit (a : ZMod n) := (ZMod.isUnit_iff_coprime a n).mpr ha
  apply hu.mul_left_cancel
  rw [ZMod.mul_inv_of_unit _ hu, hab]

/-- **Counterexample to Unrepaired Lemma 2.3**: for
$(c, d, s, p, r, j) = (4, 21, 5, 5, 2, 0)$, all hypotheses of Theorem 1.1 and Lemma 2.3
hold (including $r = 2 > 1$, $j = 0 \le r - 2$, and
$(1/2 + \alpha)^{*_2}(1/2 + \alpha^{*_2}) \not\equiv 0 \pmod 5$), yet
$\alpha^{*_2} p^2 - \alpha = 1 < 5$, so
$\{l \in \{1, \dots, \alpha^{*_2} p^2 - \alpha\} : 5 \mid l\}$ is empty and has no maximum. -/
theorem not_max_filter_dvd_sub_dworkDashRatIter :
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    let c := 4; let d := 21; let s := 5; let p := 5; let r := 2; let j := 0
    2 ≤ d ∧ 1 ≤ c ∧ c ≤ d ∧ 1 ≤ s ∧ s ≤ d ∧ Nat.Coprime (c * s) d ∧ 5 ≤ p ∧ p ≡ s [MOD d] ∧
    1 < r ∧ j ≤ r - 2 ∧
    ¬ Rat.QModEq p
        (dworkDashRatIter p r (1 / 2 + (c : ℚ) / (d : ℚ)) *
          (1 / 2 + dworkDashRatIter p r ((c : ℚ) / (d : ℚ)))) 0 ∧
    {l : ℕ | l ∈ Finset.Icc 1 (dashShiftDiff c d s p r j) ∧ p ∣ l} = ∅ := by
  let h5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hinv21 : (((5 : ℕ) : ZMod 21)⁻¹) = 17 :=
    zmod_inv_eq (n := 21) (a := 5) (b := 17) (by decide) (by decide)
  have hinv42 : (((5 : ℕ) : ZMod 42)⁻¹) = 17 :=
    zmod_inv_eq (n := 42) (a := 5) (b := 17) (by decide) (by decide)
  have hval21 : (((17 : ZMod 21) ^ 2).val : ℤ) = 16 := by decide
  have hval21_0 : (((17 : ZMod 21) ^ 0).val : ℤ) = 1 := by decide
  have hval42 : (((17 : ZMod 42) ^ 2).val : ℤ) = 37 := by decide
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, ?_, ?_⟩
  · have ha2 : dworkDashRatIter 5 2 ((4 : ℚ) / (21 : ℚ)) = (1 : ℚ) / (21 : ℚ) := by
      have h421 : (4 : ℚ) / (21 : ℚ) = ((4 : ℕ) : ℚ) / ((21 : ℕ) : ℚ) := by norm_num
      rw [h421, dworkDashRatIter_div_eq (c := 4) (d := 21) (s := 5) (p := 5)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) 2,
        hinv21, hval21]
      norm_num [leastNonnegRes, Int.natMod]
    have hhalf2 : dworkDashRatIter 5 2 (1 / 2 + (4 : ℚ) / (21 : ℚ)) = (23 : ℚ) / (42 : ℚ) := by
      have h12 : 1 / 2 + (4 : ℚ) / (21 : ℚ) = ((29 : ℕ) : ℚ) / ((42 : ℕ) : ℚ) := by norm_num
      rw [h12, dworkDashRatIter_div_eq (c := 29) (d := 42) (s := 5) (p := 5)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) 2,
        hinv42, hval42]
      norm_num [leastNonnegRes, Int.natMod]
    change ¬ Rat.QModEq 5
      (dworkDashRatIter 5 2 (1 / 2 + (4 : ℚ) / (21 : ℚ)) *
        (1 / 2 + dworkDashRatIter 5 2 ((4 : ℚ) / (21 : ℚ)))) 0
    rw [ha2, hhalf2]
    norm_num [Rat.qModEq_iff]
  · have hdiff1 : dashShiftDiff 4 21 5 5 2 0 = 1 := by
      change (leastNonnegRes 21 ((((((5 : ℕ) : ZMod 21)⁻¹) ^ 2).val : ℤ) * ((4 : ℕ) : ℤ)) *
        5 ^ (2 - 0) -
        leastNonnegRes 21 ((((((5 : ℕ) : ZMod 21)⁻¹) ^ 0).val : ℤ) * ((4 : ℕ) : ℤ))) / 21 = 1
      rw [hinv21, hval21, hval21_0]
      norm_num [leastNonnegRes, Int.natMod]
    change {l : ℕ | l ∈ Finset.Icc 1 (dashShiftDiff 4 21 5 5 2 0) ∧ 5 ∣ l} = ∅
    rw [hdiff1]
    ext l
    simp only [Finset.mem_Icc, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hl hdvd
    have hl1 : l = 1 := by omega
    rw [hl1] at hdvd
    exact absurd hdvd (by decide)

/-! ### Verification of Table 1 Parameter Examples -/

private lemma zmod_inv_two_mod_three_pow (r : ℕ) :
    (((2 : ℕ) : ZMod 3)⁻¹) ^ r = if Even r then 1 else 2 := by
  have hinv : (((2 : ℕ) : ZMod 3)⁻¹) = 2 :=
    zmod_inv_eq (n := 3) (a := 2) (b := 2) (by decide) (by decide)
  rw [hinv]
  rcases Nat.even_or_odd r with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hev : Even (k + k) := ⟨k, rfl⟩
    simp only [hev, ↓reduceIte]
    rw [← two_mul, pow_mul, show (2 : ZMod 3) ^ 2 = 1 by decide, one_pow]
  · have hodd : ¬ Even (2 * k + 1) := Nat.not_even_iff_odd.mpr ⟨k, rfl⟩
    simp only [hodd, ↓reduceIte]
    rw [pow_succ', pow_mul, show (2 : ZMod 3) ^ 2 = 1 by decide, one_pow, mul_one]

private lemma zmod_inv_five_mod_six_pow (r : ℕ) :
    (((5 : ℕ) : ZMod 6)⁻¹) ^ r = if Even r then 1 else 5 := by
  have hinv : (((5 : ℕ) : ZMod 6)⁻¹) = 5 :=
    zmod_inv_eq (n := 6) (a := 5) (b := 5) (by decide) (by decide)
  rw [hinv]
  rcases Nat.even_or_odd r with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hev : Even (k + k) := ⟨k, rfl⟩
    simp only [hev, ↓reduceIte]
    rw [← two_mul, pow_mul, show (5 : ZMod 6) ^ 2 = 1 by decide, one_pow]
  · have hodd : ¬ Even (2 * k + 1) := Nat.not_even_iff_odd.mpr ⟨k, rfl⟩
    simp only [hodd, ↓reduceIte]
    rw [pow_succ', pow_mul, show (5 : ZMod 6) ^ 2 = 1 by decide, one_pow, mul_one]

private lemma zmod_inv_three_mod_four_pow (r : ℕ) :
    (((3 : ℕ) : ZMod 4)⁻¹) ^ r = if Even r then 1 else 3 := by
  have hinv : (((3 : ℕ) : ZMod 4)⁻¹) = 3 :=
    zmod_inv_eq (n := 4) (a := 3) (b := 3) (by decide) (by decide)
  rw [hinv]
  rcases Nat.even_or_odd r with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hev : Even (k + k) := ⟨k, rfl⟩
    simp only [hev, ↓reduceIte]
    rw [← two_mul, pow_mul, show (3 : ZMod 4) ^ 2 = 1 by decide, one_pow]
  · have hodd : ¬ Even (2 * k + 1) := Nat.not_even_iff_odd.mpr ⟨k, rfl⟩
    simp only [hodd, ↓reduceIte]
    rw [pow_succ', pow_mul, show (3 : ZMod 4) ^ 2 = 1 by decide, one_pow, mul_one]

private lemma dworkDashRatIter_one_add_eq {p r : ℕ} [hp : Fact p.Prime] (hr : 1 ≤ r)
    {q : ℚ} (hq_den : ¬ p ∣ q.den) (hq_lt_mul : q < (p : ℚ) * dworkDashRat p q) :
    dworkDashRatIter p r (1 + q) = dworkDashRatIter p r q := by
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  set a : ℕ := (-PadicInt.ofRat p q).appr 1
  have ha_pos : 0 < a := by
    rw [dworkDashRat_def, mul_div_cancel₀ _ hp0] at hq_lt_mul
    change q < q + (a : ℚ) at hq_lt_mul
    have ha_q : (0 : ℚ) < (a : ℚ) := by linarith
    exact Nat.cast_pos.mp ha_q
  have ha_lt : a < p ^ 1 := by
    simpa using (-PadicInt.ofRat p q).appr_lt 1
  have happr1 : (-PadicInt.ofRat p (1 + q)).appr 1 = a - 1 := by
    apply appr_eq_of_dvd_sub (by omega)
    have hdvd : (p : ℤ_[p]) ^ 1 ∣ (-PadicInt.ofRat p q) - (a : ℤ_[p]) := by
      simpa [a] using Ideal.mem_span_singleton.mp (PadicInt.appr_spec 1 (-PadicInt.ofRat p q))
    have hofRat : PadicInt.ofRat p (1 + q) = 1 + PadicInt.ofRat p q := by
      rw [PadicInt.ofRat_add (by simpa using hp.out.ne_one) hq_den, PadicInt.ofRat_one]
    have hrew : -PadicInt.ofRat p (1 + q) - ((a - 1 : ℕ) : ℤ_[p]) =
        (-PadicInt.ofRat p q) - (a : ℤ_[p]) := by
      rw [hofRat, Nat.cast_sub ha_pos, Nat.cast_one]
      ring
    rw [hrew]
    exact hdvd
  have hstep : dworkDashRat p (1 + q) = dworkDashRat p q := by
    rw [dworkDashRat_def, dworkDashRat_def, happr1, Nat.cast_sub ha_pos, Nat.cast_one]
    change ((1 + q) + ((a : ℚ) - 1)) / (p : ℚ) = (q + (a : ℚ)) / (p : ℚ)
    ring
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  rw [dworkDashRatIter_def, dworkDashRatIter_def, Function.iterate_succ_apply,
    Function.iterate_succ_apply, hstep]

/-- **Table 1**: exact values of $\alpha^{*_r}$ and
$(\frac{1}{2} + \alpha)^{*_r}$ for all 13 parameter triples $(d, s, \alpha)$ listed in Table 1. -/
theorem table_one_examples (p r : ℕ) [hp : Fact p.Prime] (hp5 : 5 ≤ p) (hr : 1 ≤ r) :
    (p ≡ 1 [MOD 2] →
      dworkDashRatIter p r (1 / 2) = 1 / 2 ∧
      dworkDashRatIter p r (1 / 2 + 1 / 2) = 1) ∧
    (p ≡ 1 [MOD 3] →
      (dworkDashRatIter p r (1 / 3) = 1 / 3 ∧
        dworkDashRatIter p r (1 / 2 + 1 / 3) = 5 / 6) ∧
      (dworkDashRatIter p r (2 / 3) = 2 / 3 ∧
        dworkDashRatIter p r (1 / 2 + 2 / 3) = 1 / 6) ∧
      (dworkDashRatIter p r (1 / 6) = 1 / 6 ∧
        dworkDashRatIter p r (1 / 2 + 1 / 6) = 2 / 3) ∧
      (dworkDashRatIter p r (5 / 6) = 5 / 6 ∧
        dworkDashRatIter p r (1 / 2 + 5 / 6) = 1 / 3)) ∧
    (p ≡ 2 [MOD 3] →
      (dworkDashRatIter p r (1 / 3) = (3 - (-1 : ℚ) ^ r) / 6 ∧
        dworkDashRatIter p r (1 / 2 + 1 / 3) = (3 + 2 * (-1 : ℚ) ^ r) / 6) ∧
      (dworkDashRatIter p r (2 / 3) = (3 + (-1 : ℚ) ^ r) / 6 ∧
        dworkDashRatIter p r (1 / 2 + 2 / 3) = (3 - 2 * (-1 : ℚ) ^ r) / 6) ∧
      (dworkDashRatIter p r (1 / 6) = (3 - 2 * (-1 : ℚ) ^ r) / 6 ∧
        dworkDashRatIter p r (1 / 2 + 1 / 6) = (3 + (-1 : ℚ) ^ r) / 6) ∧
      (dworkDashRatIter p r (5 / 6) = (3 + 2 * (-1 : ℚ) ^ r) / 6 ∧
        dworkDashRatIter p r (1 / 2 + 5 / 6) = (3 - (-1 : ℚ) ^ r) / 6)) ∧
    (p ≡ 1 [MOD 4] →
      (dworkDashRatIter p r (1 / 4) = 1 / 4 ∧
        dworkDashRatIter p r (1 / 2 + 1 / 4) = 3 / 4) ∧
      (dworkDashRatIter p r (3 / 4) = 3 / 4 ∧
        dworkDashRatIter p r (1 / 2 + 3 / 4) = 1 / 4)) ∧
    (p ≡ 3 [MOD 4] →
      (dworkDashRatIter p r (1 / 4) = (2 - (-1 : ℚ) ^ r) / 4 ∧
        dworkDashRatIter p r (1 / 2 + 1 / 4) = (2 + (-1 : ℚ) ^ r) / 4) ∧
      (dworkDashRatIter p r (3 / 4) = (2 + (-1 : ℚ) ^ r) / 4 ∧
        dworkDashRatIter p r (1 / 2 + 3 / 4) = (2 - (-1 : ℚ) ^ r) / 4)) := by
  have hp_q : (5 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp5
  have hodd_p : p % 2 = 1 := hp.out.eq_two_or_odd.resolve_left (by omega)
  have hcop2 : Nat.Coprime p 2 :=
    hp.out.coprime_iff_not_dvd.mpr fun h ↦ by have hle := Nat.le_of_dvd (by decide) h; omega
  have hcop3 : Nat.Coprime p 3 :=
    hp.out.coprime_iff_not_dvd.mpr fun h ↦ by have hle := Nat.le_of_dvd (by decide) h; omega
  have hden6 : ¬ p ∣ (1 / 6 : ℚ).den := by
    rw [show (1 / 6 : ℚ) = ((1 : ℕ) : ℚ) / ((6 : ℕ) : ℚ) by norm_num]
    exact not_dvd_den_div_of_coprime (show Nat.Coprime p (2 * 3) from hcop2.mul_right hcop3)
  have hden3 : ¬ p ∣ (1 / 3 : ℚ).den := by
    rw [show (1 / 3 : ℚ) = ((1 : ℕ) : ℚ) / ((3 : ℕ) : ℚ) by norm_num]
    exact not_dvd_den_div_of_coprime hcop3
  have hden4 : ¬ p ∣ (1 / 4 : ℚ).den := by
    rw [show (1 / 4 : ℚ) = ((1 : ℕ) : ℚ) / ((4 : ℕ) : ℚ) by norm_num]
    exact not_dvd_den_div_of_coprime (show Nat.Coprime p (2 ^ 2) from hcop2.pow_right 2)
  have h13_mod3_1 : ∀ k : ℕ, p ≡ 1 [MOD 3] → dworkDashRatIter p k (1 / 3) = 1 / 3 := by
    intro k hp3
    have h := dworkDashRatIter_div_eq (p := p) (c := 1) (d := 3) (s := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hp3 k
    rw [show (((1 : ℕ) : ZMod 3)⁻¹) ^ k = 1 by simp] at h
    norm_num [leastNonnegRes, Int.natMod] at h ⊢; exact h
  have h23_mod3_1 : ∀ k : ℕ, p ≡ 1 [MOD 3] → dworkDashRatIter p k (2 / 3) = 2 / 3 := by
    intro k hp3
    have h := dworkDashRatIter_div_eq (p := p) (c := 2) (d := 3) (s := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hp3 k
    rw [show (((1 : ℕ) : ZMod 3)⁻¹) ^ k = 1 by simp] at h
    norm_num [leastNonnegRes, Int.natMod] at h ⊢; exact h
  have h16_mod3_1 : ∀ k : ℕ, p ≡ 1 [MOD 3] → dworkDashRatIter p k (1 / 6) = 1 / 6 := by
    intro k hp3
    have hp6 : p ≡ 1 [MOD 6] := by rw [Nat.ModEq] at hp3 ⊢; omega
    have h := dworkDashRatIter_div_eq (p := p) (c := 1) (d := 6) (s := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hp6 k
    rw [show (((1 : ℕ) : ZMod 6)⁻¹) ^ k = 1 by simp] at h
    norm_num [leastNonnegRes, Int.natMod] at h ⊢; exact h
  have h56_mod3_1 : ∀ k : ℕ, p ≡ 1 [MOD 3] → dworkDashRatIter p k (5 / 6) = 5 / 6 := by
    intro k hp3
    have hp6 : p ≡ 1 [MOD 6] := by rw [Nat.ModEq] at hp3 ⊢; omega
    have h := dworkDashRatIter_div_eq (p := p) (c := 5) (d := 6) (s := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hp6 k
    rw [show (((1 : ℕ) : ZMod 6)⁻¹) ^ k = 1 by simp] at h
    norm_num [leastNonnegRes, Int.natMod] at h ⊢; exact h
  have h13_mod3_2 : ∀ k : ℕ, p ≡ 2 [MOD 3] →
      dworkDashRatIter p k (1 / 3) = (3 - (-1 : ℚ) ^ k) / 6 := by
    intro k hp3
    have h := dworkDashRatIter_div_eq (p := p) (c := 1) (d := 3) (s := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hp3 k
    rw [zmod_inv_two_mod_three_pow] at h; push_cast at h; rw [h]
    rcases Nat.even_or_odd k with hev | hodd
    · simp only [hev, ↓reduceIte, hev.neg_one_pow]
      norm_num [leastNonnegRes, Int.natMod]; decide
    · have hne : ¬ Even k := Nat.not_even_iff_odd.mpr hodd
      simp only [hne, ↓reduceIte, hodd.neg_one_pow]
      norm_num [leastNonnegRes, Int.natMod]; decide
  have h23_mod3_2 : ∀ k : ℕ, p ≡ 2 [MOD 3] →
      dworkDashRatIter p k (2 / 3) = (3 + (-1 : ℚ) ^ k) / 6 := by
    intro k hp3
    have h := dworkDashRatIter_div_eq (p := p) (c := 2) (d := 3) (s := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hp3 k
    rw [zmod_inv_two_mod_three_pow] at h; push_cast at h; rw [h]
    rcases Nat.even_or_odd k with hev | hodd
    · simp only [hev, ↓reduceIte, hev.neg_one_pow]
      norm_num [leastNonnegRes, Int.natMod]; decide
    · have hne : ¬ Even k := Nat.not_even_iff_odd.mpr hodd
      simp only [hne, ↓reduceIte, hodd.neg_one_pow]
      norm_num [leastNonnegRes, Int.natMod]; decide
  have h16_mod3_2 : ∀ k : ℕ, p ≡ 2 [MOD 3] →
      dworkDashRatIter p k (1 / 6) = (3 - 2 * (-1 : ℚ) ^ k) / 6 := by
    intro k hp3
    have hp6 : p ≡ 5 [MOD 6] := by rw [Nat.ModEq] at hp3 ⊢; omega
    have h := dworkDashRatIter_div_eq (p := p) (c := 1) (d := 6) (s := 5)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hp6 k
    rw [zmod_inv_five_mod_six_pow] at h; push_cast at h; rw [h]
    rcases Nat.even_or_odd k with hev | hodd
    · simp only [hev, ↓reduceIte, hev.neg_one_pow]
      norm_num [leastNonnegRes, Int.natMod]; decide
    · have hne : ¬ Even k := Nat.not_even_iff_odd.mpr hodd
      simp only [hne, ↓reduceIte, hodd.neg_one_pow]
      norm_num [leastNonnegRes, Int.natMod]; decide
  have h56_mod3_2 : ∀ k : ℕ, p ≡ 2 [MOD 3] →
      dworkDashRatIter p k (5 / 6) = (3 + 2 * (-1 : ℚ) ^ k) / 6 := by
    intro k hp3
    have hp6 : p ≡ 5 [MOD 6] := by rw [Nat.ModEq] at hp3 ⊢; omega
    have h := dworkDashRatIter_div_eq (p := p) (c := 5) (d := 6) (s := 5)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hp6 k
    rw [zmod_inv_five_mod_six_pow] at h; push_cast at h; rw [h]
    rcases Nat.even_or_odd k with hev | hodd
    · simp only [hev, ↓reduceIte, hev.neg_one_pow]
      norm_num [leastNonnegRes, Int.natMod]; decide
    · have hne : ¬ Even k := Nat.not_even_iff_odd.mpr hodd
      simp only [hne, ↓reduceIte, hodd.neg_one_pow]
      norm_num [leastNonnegRes, Int.natMod]; decide
  have h14_mod4_1 : ∀ k : ℕ, p ≡ 1 [MOD 4] → dworkDashRatIter p k (1 / 4) = 1 / 4 := by
    intro k hp4
    have h := dworkDashRatIter_div_eq (p := p) (c := 1) (d := 4) (s := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hp4 k
    rw [show (((1 : ℕ) : ZMod 4)⁻¹) ^ k = 1 by simp] at h
    norm_num [leastNonnegRes, Int.natMod] at h ⊢; exact h
  have h34_mod4_1 : ∀ k : ℕ, p ≡ 1 [MOD 4] → dworkDashRatIter p k (3 / 4) = 3 / 4 := by
    intro k hp4
    have h := dworkDashRatIter_div_eq (p := p) (c := 3) (d := 4) (s := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hp4 k
    rw [show (((1 : ℕ) : ZMod 4)⁻¹) ^ k = 1 by simp] at h
    norm_num [leastNonnegRes, Int.natMod] at h ⊢; exact h
  have h14_mod4_3 : ∀ k : ℕ, p ≡ 3 [MOD 4] →
      dworkDashRatIter p k (1 / 4) = (2 - (-1 : ℚ) ^ k) / 4 := by
    intro k hp4
    have h := dworkDashRatIter_div_eq (p := p) (c := 1) (d := 4) (s := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hp4 k
    rw [zmod_inv_three_mod_four_pow] at h; push_cast at h; rw [h]
    rcases Nat.even_or_odd k with hev | hodd
    · simp only [hev, ↓reduceIte, hev.neg_one_pow]
      norm_num [leastNonnegRes, Int.natMod]; decide
    · have hne : ¬ Even k := Nat.not_even_iff_odd.mpr hodd
      simp only [hne, ↓reduceIte, hodd.neg_one_pow]
      norm_num [leastNonnegRes, Int.natMod]; decide
  have h34_mod4_3 : ∀ k : ℕ, p ≡ 3 [MOD 4] →
      dworkDashRatIter p k (3 / 4) = (2 + (-1 : ℚ) ^ k) / 4 := by
    intro k hp4
    have h := dworkDashRatIter_div_eq (p := p) (c := 3) (d := 4) (s := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hp4 k
    rw [zmod_inv_three_mod_four_pow] at h; push_cast at h; rw [h]
    rcases Nat.even_or_odd k with hev | hodd
    · simp only [hev, ↓reduceIte, hev.neg_one_pow]
      norm_num [leastNonnegRes, Int.natMod]; decide
    · have hne : ¬ Even k := Nat.not_even_iff_odd.mpr hodd
      simp only [hne, ↓reduceIte, hodd.neg_one_pow]
      norm_num [leastNonnegRes, Int.natMod]; decide
  refine ⟨fun hp2 ↦ ⟨?_, ?_⟩,
    fun hp3 ↦ ⟨⟨h13_mod3_1 r hp3, ?_⟩, ⟨h23_mod3_1 r hp3, ?_⟩,
      ⟨h16_mod3_1 r hp3, ?_⟩, ⟨h56_mod3_1 r hp3, ?_⟩⟩,
    fun hp3 ↦ ⟨⟨h13_mod3_2 r hp3, ?_⟩, ⟨h23_mod3_2 r hp3, ?_⟩,
      ⟨h16_mod3_2 r hp3, ?_⟩, ⟨h56_mod3_2 r hp3, ?_⟩⟩,
    fun hp4 ↦ ⟨⟨h14_mod4_1 r hp4, ?_⟩, ⟨h34_mod4_1 r hp4, ?_⟩⟩,
    fun hp4 ↦ ⟨⟨h14_mod4_3 r hp4, ?_⟩, ⟨h34_mod4_3 r hp4, ?_⟩⟩⟩
  · have h := dworkDashRatIter_div_eq (p := p) (c := 1) (d := 2) (s := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hp2 r
    rw [show (((1 : ℕ) : ZMod 2)⁻¹) ^ r = 1 by simp] at h
    norm_num [leastNonnegRes, Int.natMod] at h ⊢; exact h
  · rw [show (1 / 2 : ℚ) + 1 / 2 = 1 by norm_num]
    clear hr
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [dworkDashRatIter_succ, ih, dworkDashRat_def, PadicInt.ofRat_one]
      have happr : (-1 : ℤ_[p]).appr 1 = p - 1 := by
        apply appr_eq_of_dvd_sub (by rw [pow_one]; exact Nat.sub_lt hp.out.pos zero_lt_one)
        refine ⟨-1, ?_⟩
        rw [pow_one, Nat.cast_sub hp.out.pos, Nat.cast_one]
        ring
      rw [happr, Nat.cast_sub hp.out.pos, Nat.cast_one]
      have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
      field_simp [hp0]
      ring
  · rw [show (1 / 2 : ℚ) + 1 / 3 = 5 / 6 by norm_num]
    exact h56_mod3_1 r hp3
  · rw [show (1 / 2 : ℚ) + 2 / 3 = 1 + (1 / 6 : ℚ) by norm_num,
      dworkDashRatIter_one_add_eq hr hden6
        (by rw [← dworkDashRatIter_one, h16_mod3_1 1 hp3]; linarith)]
    exact h16_mod3_1 r hp3
  · rw [show (1 / 2 : ℚ) + 1 / 6 = 2 / 3 by norm_num]
    exact h23_mod3_1 r hp3
  · rw [show (1 / 2 : ℚ) + 5 / 6 = 1 + (1 / 3 : ℚ) by norm_num,
      dworkDashRatIter_one_add_eq hr hden3
        (by rw [← dworkDashRatIter_one, h13_mod3_1 1 hp3]; linarith)]
    exact h13_mod3_1 r hp3
  · rw [show (1 / 2 : ℚ) + 1 / 3 = 5 / 6 by norm_num]
    exact h56_mod3_2 r hp3
  · rw [show (1 / 2 : ℚ) + 2 / 3 = 1 + (1 / 6 : ℚ) by norm_num,
      dworkDashRatIter_one_add_eq hr hden6 (by
        have h1 := h16_mod3_2 1 hp3
        rw [dworkDashRatIter_one] at h1
        rw [h1]; norm_num; linarith)]
    exact h16_mod3_2 r hp3
  · rw [show (1 / 2 : ℚ) + 1 / 6 = 2 / 3 by norm_num]
    exact h23_mod3_2 r hp3
  · rw [show (1 / 2 : ℚ) + 5 / 6 = 1 + (1 / 3 : ℚ) by norm_num,
      dworkDashRatIter_one_add_eq hr hden3 (by
        have h1 := h13_mod3_2 1 hp3
        rw [dworkDashRatIter_one] at h1
        rw [h1]; norm_num; linarith)]
    exact h13_mod3_2 r hp3
  · rw [show (1 / 2 : ℚ) + 1 / 4 = 3 / 4 by norm_num]
    exact h34_mod4_1 r hp4
  · rw [show (1 / 2 : ℚ) + 3 / 4 = 1 + (1 / 4 : ℚ) by norm_num,
      dworkDashRatIter_one_add_eq hr hden4
        (by rw [← dworkDashRatIter_one, h14_mod4_1 1 hp4]; linarith)]
    exact h14_mod4_1 r hp4
  · rw [show (1 / 2 : ℚ) + 1 / 4 = 3 / 4 by norm_num]
    exact h34_mod4_3 r hp4
  · rw [show (1 / 2 : ℚ) + 3 / 4 = 1 + (1 / 4 : ℚ) by norm_num,
      dworkDashRatIter_one_add_eq hr hden4 (by
        have h1 := h14_mod4_3 1 hp4
        rw [dworkDashRatIter_one] at h1
        rw [h1]; norm_num; linarith)]
    exact h14_mod4_3 r hp4

end Papers.arxiv_2602_13001
