module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaping Mao, Meiqin Wei, Gang Yang, "A
   complete solution to the biased Alon-Krivelevich-Spencer-Szabó criterion problem for the
   discrepancy game", arXiv:2606.13309, https://arxiv.org/abs/2606.13309. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Normalizing Factors $R^+_{p,q}$ and $R^-_{p,q}$

This module defines the normalizing functions $R^+_{p,q}(t)$ and $R^-_{p,q}(s)$ governing the
multiplicative round potentials in the biased $(p:q)$ discrepancy game, establishes their
positivity, uniqueness, monotonicity comparisons, special values, elementary exponential bounds,
and local cubic and quadratic logarithmic upper estimates near zero.

## Main declarations

* `Papers.arxiv_2606_13309.factorEq`: the normalizing left-hand side
  $p (a / R) + (b / R)^q$.
* `Papers.arxiv_2606_13309.factorRoot`: the unique positive solution $R > 0$ of
  `factorEq p q a b R = p + 1` when $p, q \ge 1$ and $a, b > 0$ (defaulting to $1$ outside that
  domain), with `factorRoot_pos`, `factorRoot_spec`, `factorRoot_eq_of_eq`, `factorRoot_le_iff`,
  `le_factorRoot_iff`, `factorRoot_lt_iff`, and `lt_factorRoot_iff`.
* `Papers.arxiv_2606_13309.rPlus` and `Papers.arxiv_2606_13309.rMinus`: the upper and lower
  normalizing factors $R^+_{p,q}(t)$ and $R^-_{p,q}(s)$, together with `rPlus_pos`, `rMinus_pos`,
  `rPlus_eq`, `rMinus_eq`, `rPlus_zero`, `rMinus_zero`, `rPlus_one_one`, and `rMinus_one_one`.
* `Papers.arxiv_2606_13309.exp_neg_mul_lt_rPlus`, `Papers.arxiv_2606_13309.rPlus_lt_exp_mul`,
  `Papers.arxiv_2606_13309.one_lt_rPlus`, `Papers.arxiv_2606_13309.exp_neg_mul_lt_rMinus`,
  `Papers.arxiv_2606_13309.rMinus_lt_exp_mul`, and `Papers.arxiv_2606_13309.one_lt_rMinus`:
  two-sided exponential bounds and strict exceedance above $1$ for positive arguments.
* `Papers.arxiv_2606_13309.exists_log_rPlus_rMinus_le_cubic` and
  `Papers.arxiv_2606_13309.exists_log_rPlus_rMinus_le_quadratic`: sharp local cubic Taylor
  upper bounds and the resulting local quadratic bound on $\log R^+_{p,q}(x)$ and
  $\log R^-_{p,q}(x)$ for $x \in [0, \tau]$.

## Source correspondence

* Normalizing equations for $R^+_{p,q}(t)$ and $R^-_{p,q}(s)$ (`biased.tex`, lines 259–279):
  `factorEq`, `factorRoot`, `rPlus`, `rMinus`, `rPlus_eq`, `rMinus_eq`.
* Symmetric specialization $R^+_{1,1}(t) = R^-_{1,1}(t) = \cosh t$ (`biased.tex`, lines 308–310,
  982–990): `rPlus_one_one`, `rMinus_one_one`.
* Elementary inequalities for $R^+_{p,q}$ and $R^-_{p,q}$ (`biased.tex`, Lemma 2.3,
  lines 570–628): `exp_neg_mul_lt_rPlus`, `rPlus_lt_exp_mul`, `one_lt_rPlus`,
  `exp_neg_mul_lt_rMinus`, `rMinus_lt_exp_mul`, `one_lt_rMinus`.
* Local cubic and quadratic logarithmic upper bounds (`biased.tex`, lines 1036–1056 and
  Lemma 3.1, lines 1169–1300): `exists_log_rPlus_rMinus_le_cubic`,
  `exists_log_rPlus_rMinus_le_cubic_relaxed`, `exists_log_rPlus_rMinus_le_quadratic`.

## Formalization Notes

None in the scope of this module.
-/

public section

namespace Papers.arxiv_2606_13309

/-! ### Normalizing equation and root API -/

/-- The left-hand side $p (a / R) + (b / R)^q$ of the normalizing equation defining the per-vertex
round factors in the $(p:q)$ game. -/
noncomputable def factorEq (p q : ℕ) (a b R : ℝ) : ℝ :=
  (p : ℝ) * (a / R) + (b / R) ^ q

theorem factorEq_def (p q : ℕ) (a b R : ℝ) :
    factorEq p q a b R = (p : ℝ) * (a / R) + (b / R) ^ q := by
  rfl

@[simp, grind =]
theorem factorEq_apply (p q : ℕ) (a b R : ℝ) :
    factorEq p q a b R = (p : ℝ) * (a / R) + (b / R) ^ q := by
  rfl

private lemma continuousOn_factorEq (p q : ℕ) (a b : ℝ) :
    ContinuousOn (factorEq p q a b) (Set.Ioi 0) := by
  intro R hR
  have hR0 : R ≠ 0 := ne_of_gt hR
  unfold factorEq
  fun_prop (disch := exact hR0)

private lemma strictAntiOn_factorEq {p q : ℕ} {a b : ℝ}
    (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) (hb : 0 < b) :
    StrictAntiOn (factorEq p q a b) (Set.Ioi 0) := by
  intro R₁ hR₁ R₂ hR₂ hlt
  have hR₁_pos : 0 < R₁ := hR₁
  have hR₂_pos : 0 < R₂ := hR₂
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hdiv_a : a / R₂ < a / R₁ := div_lt_div_of_pos_left ha hR₁_pos hlt
  have hdiv_b : b / R₂ < b / R₁ := div_lt_div_of_pos_left hb hR₁_pos hlt
  have hterm1 : (p : ℝ) * (a / R₂) < (p : ℝ) * (a / R₁) :=
    mul_lt_mul_of_pos_left hdiv_a hp_pos
  have hterm2 : (b / R₂) ^ q < (b / R₁) ^ q :=
    pow_lt_pow_left₀ hdiv_b (div_nonneg hb.le hR₂_pos.le) hq.ne'
  exact add_lt_add hterm1 hterm2

private lemma exists_pos_factorEq_eq {p q : ℕ} {a b : ℝ}
    (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) (hb : 0 < b) :
    ∃ R : ℝ, 0 < R ∧ factorEq p q a b R = (p : ℝ) + 1 := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hp1_le : (2 : ℝ) ≤ (p : ℝ) + 1 := by
    have hp1 : (1 : ℝ) ≤ p := Nat.one_le_cast.mpr hp
    linarith
  let R_lo : ℝ := min ((p : ℝ) * a / ((p : ℝ) + 1)) b
  let R_hi : ℝ := 2 * max ((p : ℝ) * a) b
  have hpa_pos : 0 < (p : ℝ) * a := mul_pos hp_pos ha
  have hlo_pos : 0 < R_lo := by
    refine lt_min ?_ hb
    exact div_pos hpa_pos (by positivity)
  have hhi_pos : 0 < R_hi := by
    have hmax_pos : 0 < max ((p : ℝ) * a) b := lt_of_lt_of_le hb (le_max_right _ _)
    linarith
  have hlo_le_hi : R_lo ≤ R_hi := by
    have h1 : R_lo ≤ b := min_le_right _ _
    have h2 : b ≤ max ((p : ℝ) * a) b := le_max_right _ _
    linarith
  have h_at_lo : (p : ℝ) + 1 ≤ factorEq p q a b R_lo := by
    have hR_le : R_lo ≤ (p : ℝ) * a / ((p : ℝ) + 1) := min_le_left _ _
    have h1 : (p : ℝ) + 1 ≤ (p : ℝ) * (a / R_lo) := by
      rw [← mul_div_assoc, le_div_iff₀ hlo_pos]
      have hmul := mul_le_mul_of_nonneg_left hR_le (by positivity : (0 : ℝ) ≤ (p : ℝ) + 1)
      have hcancel : ((p : ℝ) + 1) * ((p : ℝ) * a / ((p : ℝ) + 1)) = (p : ℝ) * a :=
        mul_div_cancel₀ _ (by positivity)
      linarith
    have h2 : 0 ≤ (b / R_lo) ^ q := pow_nonneg (div_nonneg hb.le hlo_pos.le) q
    change (p : ℝ) + 1 ≤ (p : ℝ) * (a / R_lo) + (b / R_lo) ^ q
    linarith
  have h_at_hi : factorEq p q a b R_hi ≤ (p : ℝ) + 1 := by
    have hpa_le : (p : ℝ) * a ≤ max ((p : ℝ) * a) b := le_max_left _ _
    have hb_le : b ≤ max ((p : ℝ) * a) b := le_max_right _ _
    have h1 : (p : ℝ) * (a / R_hi) ≤ 1 / 2 := by
      rw [← mul_div_assoc, div_le_iff₀ hhi_pos]
      change (p : ℝ) * a ≤ 1 / 2 * (2 * max ((p : ℝ) * a) b)
      linarith
    have hb_div : b / R_hi ≤ 1 / 2 := by
      rw [div_le_iff₀ hhi_pos]
      change b ≤ 1 / 2 * (2 * max ((p : ℝ) * a) b)
      linarith
    have h2 : (b / R_hi) ^ q ≤ 1 / 2 := by
      calc
        (b / R_hi) ^ q ≤ (1 / 2 : ℝ) ^ q :=
          pow_le_pow_left₀ (div_nonneg hb.le hhi_pos.le) hb_div q
        _ ≤ (1 / 2 : ℝ) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hq
        _ = 1 / 2 := pow_one _
    change (p : ℝ) * (a / R_hi) + (b / R_hi) ^ q ≤ (p : ℝ) + 1
    linarith
  have hcont : ContinuousOn (factorEq p q a b) (Set.Icc R_lo R_hi) :=
    (continuousOn_factorEq p q a b).mono fun x hx => lt_of_lt_of_le hlo_pos hx.1
  obtain ⟨R, hR_mem, hR_eq⟩ :=
    intermediate_value_Icc' hlo_le_hi hcont ⟨h_at_hi, h_at_lo⟩
  exact ⟨R, lt_of_lt_of_le hlo_pos hR_mem.1, hR_eq⟩

/-- The unique positive solution $R > 0$ of $p (a / R) + (b / R)^q = p + 1$ for $p, q \ge 1$ and
$a, b > 0$, defaulting to $1$ outside that domain. -/
noncomputable def factorRoot (p q : ℕ) (a b : ℝ) : ℝ :=
  if h : 0 < p ∧ 0 < q ∧ 0 < a ∧ 0 < b then
    (exists_pos_factorEq_eq h.1 h.2.1 h.2.2.1 h.2.2.2).choose
  else
    1

/-- `factorRoot p q a b` is strictly positive for all inputs. -/
theorem factorRoot_pos (p q : ℕ) (a b : ℝ) : 0 < factorRoot p q a b := by
  unfold factorRoot
  split_ifs with h
  · exact (exists_pos_factorEq_eq h.1 h.2.1 h.2.2.1 h.2.2.2).choose_spec.1
  · exact zero_lt_one

/-- `factorRoot p q a b` is nonzero for all inputs. -/
theorem factorRoot_ne_zero (p q : ℕ) (a b : ℝ) : factorRoot p q a b ≠ 0 :=
  (factorRoot_pos p q a b).ne'

/-- Defining equation for `factorRoot`: for $p, q \ge 1$ and $a, b > 0$,
`factorEq p q a b (factorRoot p q a b) = p + 1`. -/
theorem factorRoot_spec {p q : ℕ} {a b : ℝ}
    (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) (hb : 0 < b) :
    factorEq p q a b (factorRoot p q a b) = (p : ℝ) + 1 := by
  unfold factorRoot
  split_ifs with h
  · exact (exists_pos_factorEq_eq h.1 h.2.1 h.2.2.1 h.2.2.2).choose_spec.2
  · exact absurd ⟨hp, hq, ha, hb⟩ h

/-- Uniqueness of the positive root: any $R > 0$ solving `factorEq p q a b R = p + 1` equals
`factorRoot p q a b`. -/
theorem factorRoot_eq_of_eq {p q : ℕ} {a b R : ℝ}
    (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) (hb : 0 < b) (hR : 0 < R)
    (heq : factorEq p q a b R = (p : ℝ) + 1) :
    factorRoot p q a b = R := by
  have hanti := strictAntiOn_factorEq hp hq ha hb
  have hroot_pos : factorRoot p q a b ∈ Set.Ioi (0 : ℝ) := factorRoot_pos p q a b
  have hR_mem : R ∈ Set.Ioi (0 : ℝ) := hR
  have hspec := factorRoot_spec hp hq ha hb
  rcases lt_trichotomy (factorRoot p q a b) R with hlt | heq' | hgt
  · have := hanti hroot_pos hR_mem hlt
    linarith
  · exact heq'
  · have := hanti hR_mem hroot_pos hgt
    linarith

/-- Comparison above the root: for $R > 0$, `factorRoot p q a b ≤ R` holds if and only if
`factorEq p q a b R ≤ p + 1`. -/
theorem factorRoot_le_iff {p q : ℕ} {a b R : ℝ}
    (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) (hb : 0 < b) (hR : 0 < R) :
    factorRoot p q a b ≤ R ↔ factorEq p q a b R ≤ (p : ℝ) + 1 := by
  have hanti := strictAntiOn_factorEq hp hq ha hb
  have hroot_mem : factorRoot p q a b ∈ Set.Ioi (0 : ℝ) := factorRoot_pos p q a b
  have hR_mem : R ∈ Set.Ioi (0 : ℝ) := hR
  rw [← factorRoot_spec hp hq ha hb]
  exact ⟨fun hle => hanti.antitoneOn hroot_mem hR_mem hle, fun hle => by
    by_contra! hlt
    have := hanti hR_mem hroot_mem hlt
    linarith⟩

/-- Comparison below the root: for $R > 0$, `R ≤ factorRoot p q a b` holds if and only if
`p + 1 ≤ factorEq p q a b R`. -/
theorem le_factorRoot_iff {p q : ℕ} {a b R : ℝ}
    (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) (hb : 0 < b) (hR : 0 < R) :
    R ≤ factorRoot p q a b ↔ (p : ℝ) + 1 ≤ factorEq p q a b R := by
  have hanti := strictAntiOn_factorEq hp hq ha hb
  have hroot_mem : factorRoot p q a b ∈ Set.Ioi (0 : ℝ) := factorRoot_pos p q a b
  have hR_mem : R ∈ Set.Ioi (0 : ℝ) := hR
  rw [← factorRoot_spec hp hq ha hb]
  exact ⟨fun hle => hanti.antitoneOn hR_mem hroot_mem hle, fun hle => by
    by_contra! hlt
    have := hanti hroot_mem hR_mem hlt
    linarith⟩

/-- Strict comparison above the root: for $R > 0$, `factorRoot p q a b < R` holds if and only if
`factorEq p q a b R < p + 1`. -/
theorem factorRoot_lt_iff {p q : ℕ} {a b R : ℝ}
    (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) (hb : 0 < b) (hR : 0 < R) :
    factorRoot p q a b < R ↔ factorEq p q a b R < (p : ℝ) + 1 := by
  rw [← not_le, ← not_le, le_factorRoot_iff hp hq ha hb hR]

/-- Strict comparison below the root: for $R > 0$, `R < factorRoot p q a b` holds if and only if
`p + 1 < factorEq p q a b R`. -/
theorem lt_factorRoot_iff {p q : ℕ} {a b R : ℝ}
    (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) (hb : 0 < b) (hR : 0 < R) :
    R < factorRoot p q a b ↔ (p : ℝ) + 1 < factorEq p q a b R := by
  rw [← not_le, ← not_le, factorRoot_le_iff hp hq ha hb hR]

/-! ### Normalizing factors $R^+_{p,q}(t)$ and $R^-_{p,q}(s)$ -/

/-- The upper normalizing factor $R^+_{p,q}(t)$, defined as the positive solution $R > 0$ of
$p (e^{qt} / R) + (e^{-pt} / R)^q = p + 1$. -/
noncomputable def rPlus (p q : ℕ) (t : ℝ) : ℝ :=
  factorRoot p q (Real.exp ((q : ℝ) * t)) (Real.exp (-(p : ℝ) * t))

theorem rPlus_def (p q : ℕ) (t : ℝ) :
    rPlus p q t = factorRoot p q (Real.exp ((q : ℝ) * t)) (Real.exp (-(p : ℝ) * t)) := by
  rfl

/-- The lower normalizing factor $R^-_{p,q}(s)$, defined as the positive solution $R > 0$ of
$p (e^{-qs} / R) + (e^{ps} / R)^q = p + 1$. -/
noncomputable def rMinus (p q : ℕ) (s : ℝ) : ℝ :=
  factorRoot p q (Real.exp (-(q : ℝ) * s)) (Real.exp ((p : ℝ) * s))

theorem rMinus_def (p q : ℕ) (s : ℝ) :
    rMinus p q s = factorRoot p q (Real.exp (-(q : ℝ) * s)) (Real.exp ((p : ℝ) * s)) := by
  rfl

/-- Sign-reversal symmetry between the lower and upper normalizing factors:
$R^-_{p,q}(s) = R^+_{p,q}(-s)$. -/
theorem rMinus_eq_rPlus_neg (p q : ℕ) (s : ℝ) : rMinus p q s = rPlus p q (-s) := by
  rw [rMinus_def, rPlus_def]
  congr 2 <;> ring

/-- `rPlus p q t` is strictly positive for all $p, q$ and $t$. -/
theorem rPlus_pos (p q : ℕ) (t : ℝ) : 0 < rPlus p q t :=
  factorRoot_pos p q _ _

/-- `rPlus p q t` is nonzero for all $p, q$ and $t$. -/
theorem rPlus_ne_zero (p q : ℕ) (t : ℝ) : rPlus p q t ≠ 0 :=
  (rPlus_pos p q t).ne'

/-- `rMinus p q s` is strictly positive for all $p, q$ and $s$. -/
theorem rMinus_pos (p q : ℕ) (s : ℝ) : 0 < rMinus p q s :=
  factorRoot_pos p q _ _

/-- `rMinus p q s` is nonzero for all $p, q$ and $s$. -/
theorem rMinus_ne_zero (p q : ℕ) (s : ℝ) : rMinus p q s ≠ 0 :=
  (rMinus_pos p q s).ne'

/-- Defining equation for $R^+_{p,q}(t)$ when $p, q \ge 1$. -/
theorem rPlus_eq {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (t : ℝ) :
    (p : ℝ) * (Real.exp ((q : ℝ) * t) / rPlus p q t) +
        (Real.exp (-(p : ℝ) * t) / rPlus p q t) ^ q = (p : ℝ) + 1 :=
  factorRoot_spec hp hq (Real.exp_pos _) (Real.exp_pos _)

/-- Defining equation for $R^-_{p,q}(s)$ when $p, q \ge 1$. -/
theorem rMinus_eq {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (s : ℝ) :
    (p : ℝ) * (Real.exp (-(q : ℝ) * s) / rMinus p q s) +
        (Real.exp ((p : ℝ) * s) / rMinus p q s) ^ q = (p : ℝ) + 1 :=
  factorRoot_spec hp hq (Real.exp_pos _) (Real.exp_pos _)

/-- Upper comparison characterization of $R^+_{p,q}(t)$. -/
theorem rPlus_le_iff {p q : ℕ} {t R : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hR : 0 < R) :
    rPlus p q t ≤ R ↔
      (p : ℝ) * (Real.exp ((q : ℝ) * t) / R) + (Real.exp (-(p : ℝ) * t) / R) ^ q ≤ (p : ℝ) + 1 :=
  factorRoot_le_iff hp hq (Real.exp_pos _) (Real.exp_pos _) hR

/-- Lower comparison characterization of $R^+_{p,q}(t)$. -/
theorem le_rPlus_iff {p q : ℕ} {t R : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hR : 0 < R) :
    R ≤ rPlus p q t ↔
      (p : ℝ) + 1 ≤ (p : ℝ) * (Real.exp ((q : ℝ) * t) / R) + (Real.exp (-(p : ℝ) * t) / R) ^ q :=
  le_factorRoot_iff hp hq (Real.exp_pos _) (Real.exp_pos _) hR

/-- Strict upper comparison characterization of $R^+_{p,q}(t)$. -/
theorem rPlus_lt_iff {p q : ℕ} {t R : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hR : 0 < R) :
    rPlus p q t < R ↔
      (p : ℝ) * (Real.exp ((q : ℝ) * t) / R) + (Real.exp (-(p : ℝ) * t) / R) ^ q < (p : ℝ) + 1 :=
  factorRoot_lt_iff hp hq (Real.exp_pos _) (Real.exp_pos _) hR

/-- Strict lower comparison characterization of $R^+_{p,q}(t)$. -/
theorem lt_rPlus_iff {p q : ℕ} {t R : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hR : 0 < R) :
    R < rPlus p q t ↔
      (p : ℝ) + 1 < (p : ℝ) * (Real.exp ((q : ℝ) * t) / R) + (Real.exp (-(p : ℝ) * t) / R) ^ q :=
  lt_factorRoot_iff hp hq (Real.exp_pos _) (Real.exp_pos _) hR

/-- Upper comparison characterization of $R^-_{p,q}(s)$. -/
theorem rMinus_le_iff {p q : ℕ} {s R : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hR : 0 < R) :
    rMinus p q s ≤ R ↔
      (p : ℝ) * (Real.exp (-(q : ℝ) * s) / R) + (Real.exp ((p : ℝ) * s) / R) ^ q ≤ (p : ℝ) + 1 :=
  factorRoot_le_iff hp hq (Real.exp_pos _) (Real.exp_pos _) hR

/-- Lower comparison characterization of $R^-_{p,q}(s)$. -/
theorem le_rMinus_iff {p q : ℕ} {s R : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hR : 0 < R) :
    R ≤ rMinus p q s ↔
      (p : ℝ) + 1 ≤ (p : ℝ) * (Real.exp (-(q : ℝ) * s) / R) + (Real.exp ((p : ℝ) * s) / R) ^ q :=
  le_factorRoot_iff hp hq (Real.exp_pos _) (Real.exp_pos _) hR

/-- Strict upper comparison characterization of $R^-_{p,q}(s)$. -/
theorem rMinus_lt_iff {p q : ℕ} {s R : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hR : 0 < R) :
    rMinus p q s < R ↔
      (p : ℝ) * (Real.exp (-(q : ℝ) * s) / R) + (Real.exp ((p : ℝ) * s) / R) ^ q < (p : ℝ) + 1 :=
  factorRoot_lt_iff hp hq (Real.exp_pos _) (Real.exp_pos _) hR

/-- Strict lower comparison characterization of $R^-_{p,q}(s)$. -/
theorem lt_rMinus_iff {p q : ℕ} {s R : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hR : 0 < R) :
    R < rMinus p q s ↔
      (p : ℝ) + 1 < (p : ℝ) * (Real.exp (-(q : ℝ) * s) / R) + (Real.exp ((p : ℝ) * s) / R) ^ q :=
  lt_factorRoot_iff hp hq (Real.exp_pos _) (Real.exp_pos _) hR

/-- At $t = 0$, the upper normalizing factor equals $1$. -/
@[simp, grind =]
theorem rPlus_zero (p q : ℕ) : rPlus p q 0 = 1 := by
  by_cases h : 0 < p ∧ 0 < q
  · refine factorRoot_eq_of_eq h.1 h.2 (Real.exp_pos _) (Real.exp_pos _) zero_lt_one ?_
    simp [factorEq]
  · unfold rPlus factorRoot
    split_ifs with hfull
    · exact absurd ⟨hfull.1, hfull.2.1⟩ h
    · rfl

/-- At $s = 0$, the lower normalizing factor equals $1$. -/
@[simp, grind =]
theorem rMinus_zero (p q : ℕ) : rMinus p q 0 = 1 := by
  by_cases h : 0 < p ∧ 0 < q
  · refine factorRoot_eq_of_eq h.1 h.2 (Real.exp_pos _) (Real.exp_pos _) zero_lt_one ?_
    simp [factorEq]
  · unfold rMinus factorRoot
    split_ifs with hfull
    · exact absurd ⟨hfull.1, hfull.2.1⟩ h
    · rfl

/-- In the fair $(1:1)$ game, $R^+_{1,1}(t) = \cosh t$. -/
@[simp, grind =]
theorem rPlus_one_one (t : ℝ) : rPlus 1 1 t = Real.cosh t := by
  refine factorRoot_eq_of_eq zero_lt_one zero_lt_one (Real.exp_pos _) (Real.exp_pos _)
    (Real.cosh_pos t) ?_
  have hcosh : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
  rw [factorEq_apply]
  simp only [Nat.cast_one, one_mul, pow_one, neg_one_mul]
  rw [← add_div, div_eq_iff hcosh, Real.cosh_eq]
  ring

/-- In the fair $(1:1)$ game, $R^-_{1,1}(s) = \cosh s$. -/
@[simp, grind =]
theorem rMinus_one_one (s : ℝ) : rMinus 1 1 s = Real.cosh s := by
  refine factorRoot_eq_of_eq zero_lt_one zero_lt_one (Real.exp_pos _) (Real.exp_pos _)
    (Real.cosh_pos s) ?_
  have hcosh : Real.cosh s ≠ 0 := (Real.cosh_pos s).ne'
  rw [factorEq_apply]
  simp only [Nat.cast_one, one_mul, pow_one, neg_one_mul]
  rw [← add_div, div_eq_iff hcosh, Real.cosh_eq]
  ring

/-! ### Elementary bounds on $R^+_{p,q}$ and $R^-_{p,q}$ -/

/-- For $p, q \ge 1$ and $t > 0$, $e^{-pt} < R^+_{p,q}(t)$. -/
theorem exp_neg_mul_lt_rPlus {p q : ℕ} {t : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (ht : 0 < t) :
    Real.exp (-(p : ℝ) * t) < rPlus p q t := by
  rw [lt_rPlus_iff hp hq (Real.exp_pos _)]
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  rw [div_self (Real.exp_pos _).ne', one_pow, ← Real.exp_sub]
  have hexp : 1 < Real.exp ((q : ℝ) * t - -(p : ℝ) * t) := by
    rw [Real.one_lt_exp_iff]
    nlinarith
  nlinarith

/-- For $p, q \ge 1$ and $t > 0$, $R^+_{p,q}(t) < e^{qt}$. -/
theorem rPlus_lt_exp_mul {p q : ℕ} {t : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (ht : 0 < t) :
    rPlus p q t < Real.exp ((q : ℝ) * t) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  rw [rPlus_def, factorRoot_lt_iff hp hq (Real.exp_pos _) (Real.exp_pos _) (Real.exp_pos _),
    factorEq_apply, div_self (Real.exp_pos _).ne', mul_one, ← Real.exp_sub]
  have hexp_lt : Real.exp (-(p : ℝ) * t - (q : ℝ) * t) < 1 := by
    rw [Real.exp_lt_one_iff]
    nlinarith
  have hpow_lt : Real.exp (-(p : ℝ) * t - (q : ℝ) * t) ^ q < 1 :=
    pow_lt_one₀ (Real.exp_nonneg _) hexp_lt (Nat.ne_of_gt hq)
  linarith

/-- Weighted exponential convexity at $R = 1$: if $p a + b = 0$ and $a \ne 0$, then
$p + 1 < p e^{a x} + e^{b x}$ for every $x \ne 0$. -/
private lemma weighted_exp_gt_of_ne_zero {p : ℕ} {a b x : ℝ}
    (hp : 1 ≤ p) (hab : (p : ℝ) * a + b = 0) (ha : a ≠ 0) (hx : x ≠ 0) :
    (p : ℝ) + 1 < (p : ℝ) * Real.exp (a * x) + Real.exp (b * x) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hax : a * x ≠ 0 := mul_ne_zero ha hx
  have h1 : a * x + 1 < Real.exp (a * x) := Real.add_one_lt_exp hax
  have h2 : b * x + 1 ≤ Real.exp (b * x) := Real.add_one_le_exp (b * x)
  have h3 : (p : ℝ) * (a * x + 1) < (p : ℝ) * Real.exp (a * x) :=
    mul_lt_mul_of_pos_left h1 hp_pos
  have hsum : (p : ℝ) * (a * x + 1) + (b * x + 1) = (p : ℝ) + 1 := by
    calc
      (p : ℝ) * (a * x + 1) + (b * x + 1) = ((p : ℝ) * a + b) * x + ((p : ℝ) + 1) := by ring
      _ = (p : ℝ) + 1 := by rw [hab, zero_mul, zero_add]
  linarith

/-- For $p, q \ge 1$ and $t > 0$, $1 < R^+_{p,q}(t)$. -/
theorem one_lt_rPlus {p q : ℕ} {t : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (ht : 0 < t) :
    1 < rPlus p q t := by
  rw [lt_rPlus_iff hp hq zero_lt_one, div_one, div_one, ← Real.exp_nat_mul]
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq)
  have hmul : (q : ℝ) * (-(p : ℝ) * t) = (-(p : ℝ) * (q : ℝ)) * t := by ring
  rw [hmul]
  exact weighted_exp_gt_of_ne_zero hp (by ring) hq_ne ht.ne'

/-- For $p, q \ge 1$ and any $x \in \mathbb{R}$, $1 \le R^+_{p,q}(x)$. -/
theorem one_le_rPlus {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (x : ℝ) :
    1 ≤ rPlus p q x := by
  rw [le_rPlus_iff hp hq zero_lt_one, div_one, div_one, ← Real.exp_nat_mul]
  have hp_nonneg : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have h1 : (q : ℝ) * x + 1 ≤ Real.exp ((q : ℝ) * x) := Real.add_one_le_exp _
  have h2 : (q : ℝ) * (-(p : ℝ) * x) + 1 ≤ Real.exp ((q : ℝ) * (-(p : ℝ) * x)) :=
    Real.add_one_le_exp _
  have h3 : (p : ℝ) * ((q : ℝ) * x + 1) ≤ (p : ℝ) * Real.exp ((q : ℝ) * x) :=
    mul_le_mul_of_nonneg_left h1 hp_nonneg
  linarith

/-- For $p, q \ge 1$ and $s > 0$, $e^{-qs} < R^-_{p,q}(s)$. -/
theorem exp_neg_mul_lt_rMinus {p q : ℕ} {s : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hs : 0 < s) :
    Real.exp (-(q : ℝ) * s) < rMinus p q s := by
  rw [lt_rMinus_iff hp hq (Real.exp_pos _)]
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  rw [div_self (Real.exp_pos _).ne', mul_one, ← Real.exp_sub]
  have hexp : 1 < Real.exp ((p : ℝ) * s - -(q : ℝ) * s) := by
    rw [Real.one_lt_exp_iff]
    nlinarith
  have hpow : 1 < Real.exp ((p : ℝ) * s - -(q : ℝ) * s) ^ q :=
    one_lt_pow₀ hexp (Nat.ne_of_gt hq)
  linarith

/-- For $p, q \ge 1$ and $s > 0$, $R^-_{p,q}(s) < e^{ps}$. -/
theorem rMinus_lt_exp_mul {p q : ℕ} {s : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hs : 0 < s) :
    rMinus p q s < Real.exp ((p : ℝ) * s) := by
  rw [rMinus_lt_iff hp hq (Real.exp_pos _)]
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  rw [div_self (Real.exp_pos _).ne', one_pow, ← Real.exp_sub]
  have hexp : Real.exp (-(q : ℝ) * s - (p : ℝ) * s) < 1 := by
    rw [Real.exp_lt_one_iff]
    nlinarith
  nlinarith

/-- For $p, q \ge 1$ and $s > 0$, $1 < R^-_{p,q}(s)$. -/
theorem one_lt_rMinus {p q : ℕ} {s : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hs : 0 < s) :
    1 < rMinus p q s := by
  rw [lt_rMinus_iff hp hq zero_lt_one, div_one, div_one, ← Real.exp_nat_mul]
  have hq_ne : -(q : ℝ) ≠ 0 := neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq))
  have hmul : (q : ℝ) * ((p : ℝ) * s) = ((p : ℝ) * (q : ℝ)) * s := by ring
  rw [hmul]
  exact weighted_exp_gt_of_ne_zero hp (by ring) hq_ne hs.ne'

/-- For $p, q \ge 1$ and any $x \in \mathbb{R}$, $1 \le R^-_{p,q}(x)$. -/
theorem one_le_rMinus {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (x : ℝ) :
    1 ≤ rMinus p q x := by
  rw [le_rMinus_iff hp hq zero_lt_one, div_one, div_one, ← Real.exp_nat_mul]
  have hp_nonneg : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have h1 : -(q : ℝ) * x + 1 ≤ Real.exp (-(q : ℝ) * x) := Real.add_one_le_exp _
  have h2 : (q : ℝ) * ((p : ℝ) * x) + 1 ≤ Real.exp ((q : ℝ) * ((p : ℝ) * x)) :=
    Real.add_one_le_exp _
  have h3 : (p : ℝ) * (-(q : ℝ) * x + 1) ≤ (p : ℝ) * Real.exp (-(q : ℝ) * x) :=
    mul_le_mul_of_nonneg_left h1 hp_nonneg
  linarith

/-! ### Local cubic and quadratic bounds on $\log R^\pm_{p,q}$ -/

private def cubicPhase (c d e x : ℝ) : ℝ :=
  c * x - d * x ^ 2 - e * x ^ 3

private def cubicPhase' (c d e x : ℝ) : ℝ :=
  c - 2 * d * x - 3 * e * x ^ 2

private def cubicPhase'' (d e x : ℝ) : ℝ :=
  -2 * d - 6 * e * x

private lemma hasDerivAt_cubicPhase (c d e x : ℝ) :
    HasDerivAt (cubicPhase c d e) (cubicPhase' c d e x) x := by
  unfold cubicPhase cubicPhase'
  have h1 : HasDerivAt (fun t : ℝ => c * t) (c * 1) x := (hasDerivAt_id x).const_mul c
  have h2 : HasDerivAt (fun t : ℝ => d * t ^ 2) (d * ((2 : ℕ) * x ^ (2 - 1) * 1)) x :=
    ((hasDerivAt_id x).pow 2).const_mul d
  have h3 : HasDerivAt (fun t : ℝ => e * t ^ 3) (e * ((3 : ℕ) * x ^ (3 - 1) * 1)) x :=
    ((hasDerivAt_id x).pow 3).const_mul e
  convert (h1.sub h2).sub h3 using 1
  push_cast
  ring

private lemma hasDerivAt_cubicPhase' (c d e x : ℝ) :
    HasDerivAt (cubicPhase' c d e) (cubicPhase'' d e x) x := by
  unfold cubicPhase' cubicPhase''
  have h1 : HasDerivAt (fun _ : ℝ => c) 0 x := hasDerivAt_const x c
  have h2 : HasDerivAt (fun t : ℝ => 2 * d * t) (2 * d * 1) x :=
    (hasDerivAt_id x).const_mul (2 * d)
  have h3 : HasDerivAt (fun t : ℝ => 3 * e * t ^ 2) (3 * e * ((2 : ℕ) * x ^ (2 - 1) * 1)) x :=
    ((hasDerivAt_id x).pow 2).const_mul (3 * e)
  convert (h1.sub h2).sub h3 using 1
  push_cast
  ring

private lemma hasDerivAt_cubicPhase'' (d e x : ℝ) :
    HasDerivAt (cubicPhase'' d e) (-6 * e) x := by
  unfold cubicPhase''
  have h1 : HasDerivAt (fun _ : ℝ => -2 * d) 0 x := hasDerivAt_const x (-2 * d)
  have h2 : HasDerivAt (fun t : ℝ => 6 * e * t) (6 * e * 1) x :=
    (hasDerivAt_id x).const_mul (6 * e)
  convert h1.sub h2 using 1
  ring

private noncomputable def expCubicTerm (c d e x : ℝ) : ℝ :=
  Real.exp (cubicPhase c d e x)

private noncomputable def expCubicTerm1 (c d e x : ℝ) : ℝ :=
  cubicPhase' c d e x * expCubicTerm c d e x

private noncomputable def expCubicTerm2 (c d e x : ℝ) : ℝ :=
  (cubicPhase'' d e x + cubicPhase' c d e x ^ 2) * expCubicTerm c d e x

private noncomputable def expCubicTerm3 (c d e x : ℝ) : ℝ :=
  (-6 * e + 3 * cubicPhase' c d e x * cubicPhase'' d e x + cubicPhase' c d e x ^ 3) *
    expCubicTerm c d e x

private lemma hasDerivAt_expCubicTerm (c d e x : ℝ) :
    HasDerivAt (expCubicTerm c d e) (expCubicTerm1 c d e x) x := by
  have h : HasDerivAt (fun t => Real.exp (cubicPhase c d e t))
      (Real.exp (cubicPhase c d e x) * cubicPhase' c d e x) x :=
    (hasDerivAt_cubicPhase c d e x).exp
  unfold expCubicTerm expCubicTerm1
  convert h using 1
  unfold expCubicTerm
  ring

private lemma hasDerivAt_expCubicTerm1 (c d e x : ℝ) :
    HasDerivAt (expCubicTerm1 c d e) (expCubicTerm2 c d e x) x := by
  unfold expCubicTerm1 expCubicTerm2
  have h := (hasDerivAt_cubicPhase' c d e x).mul (hasDerivAt_expCubicTerm c d e x)
  convert h using 1
  unfold expCubicTerm1
  ring

private lemma hasDerivAt_expCubicTerm2 (c d e x : ℝ) :
    HasDerivAt (expCubicTerm2 c d e) (expCubicTerm3 c d e x) x := by
  unfold expCubicTerm2 expCubicTerm3
  have hsq : HasDerivAt (fun t => cubicPhase' c d e t ^ 2)
      ((2 : ℕ) * cubicPhase' c d e x ^ (2 - 1) * cubicPhase'' d e x) x :=
    (hasDerivAt_cubicPhase' c d e x).pow 2
  have hsum : HasDerivAt (fun t => cubicPhase'' d e t + cubicPhase' c d e t ^ 2)
      (-6 * e + (2 : ℕ) * cubicPhase' c d e x ^ (2 - 1) * cubicPhase'' d e x) x :=
    (hasDerivAt_cubicPhase'' d e x).add hsq
  have h := hsum.mul (hasDerivAt_expCubicTerm c d e x)
  convert h using 1
  unfold expCubicTerm1
  push_cast
  ring

private lemma continuous_expCubicTerm3 (c d e : ℝ) : Continuous (expCubicTerm3 c d e) := by
  unfold expCubicTerm3 expCubicTerm cubicPhase cubicPhase' cubicPhase''
  fun_prop

private lemma nonpos_of_deriv_nonpos_on_Icc {f f' : ℝ → ℝ} {τ : ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf0 : f 0 ≤ 0)
    (hf' : ∀ x ∈ Set.Icc 0 τ, f' x ≤ 0) :
    ∀ x ∈ Set.Icc 0 τ, f x ≤ 0 := by
  intro x hx
  have hdiff_all : Differentiable ℝ f := fun y => (hf y).differentiableAt
  have hcont : ContinuousOn f (Set.Icc 0 x) := hdiff_all.continuous.continuousOn
  have hdiff : DifferentiableOn ℝ f (interior (Set.Icc 0 x)) := hdiff_all.differentiableOn
  have hderiv_le : ∀ y ∈ interior (Set.Icc 0 x), deriv f y ≤ 0 := by
    intro y hy
    rw [(hf y).deriv]
    have hy_mem : y ∈ Set.Icc 0 x := interior_subset hy
    exact hf' y ⟨hy_mem.1, hy_mem.2.trans hx.2⟩
  have hanti : AntitoneOn f (Set.Icc 0 x) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 x) hcont hdiff hderiv_le
  have hle : f x ≤ f 0 := hanti ⟨le_rfl, hx.1⟩ ⟨hx.1, le_rfl⟩ hx.1
  exact hle.trans hf0

/-- Unified third-order derivative comparison for the normalizing exponential sum: when
$p a + b = 0$ and $p a^2 + b^2 = 2 (p + q) \beta$, choosing $M$ sufficiently large makes
$p e^{a x - \beta x^2 - M x^3} + e^{b x - q \beta x^2 - q M x^3} \le p + 1$ on $[0, \tau]$. -/
private lemma exists_exp_cubic_le {p q : ℕ} {a b β : ℝ}
    (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hlin : (p : ℝ) * a + b = 0)
    (hquad : (p : ℝ) * a ^ 2 + b ^ 2 - 2 * ((p : ℝ) + (q : ℝ)) * β = 0) :
    ∃ M > 0, ∃ τ > 0, ∀ x ∈ Set.Icc 0 τ,
      (p : ℝ) * Real.exp (a * x - β * x ^ 2 - M * x ^ 3) +
        Real.exp (b * x - (q : ℝ) * β * x ^ 2 - (q : ℝ) * M * x ^ 3) ≤ (p : ℝ) + 1 := by
  have hpq_pos : (0 : ℝ) < (p : ℝ) + (q : ℝ) := by
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    linarith
  let c₃ : ℝ := (p : ℝ) * (-6 * a * β + a ^ 3) + (-6 * b * ((q : ℝ) * β) + b ^ 3)
  let M : ℝ := max 1 ((c₃ + 1) / (6 * ((p : ℝ) + (q : ℝ))))
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hM_gt : c₃ - 6 * ((p : ℝ) + (q : ℝ)) * M < 0 := by
    have hle : (c₃ + 1) / (6 * ((p : ℝ) + (q : ℝ))) ≤ M := le_max_right _ _
    have h6_pos : (0 : ℝ) < 6 * ((p : ℝ) + (q : ℝ)) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hle h6_pos.le
    have hcancel :
        6 * ((p : ℝ) + (q : ℝ)) * ((c₃ + 1) / (6 * ((p : ℝ) + (q : ℝ)))) = c₃ + 1 :=
      mul_div_cancel₀ _ h6_pos.ne'
    linarith
  let g₀ : ℝ → ℝ := fun x =>
    (p : ℝ) * expCubicTerm a β M x + expCubicTerm b ((q : ℝ) * β) ((q : ℝ) * M) x - ((p : ℝ) + 1)
  let g₁ : ℝ → ℝ := fun x =>
    (p : ℝ) * expCubicTerm1 a β M x + expCubicTerm1 b ((q : ℝ) * β) ((q : ℝ) * M) x
  let g₂ : ℝ → ℝ := fun x =>
    (p : ℝ) * expCubicTerm2 a β M x + expCubicTerm2 b ((q : ℝ) * β) ((q : ℝ) * M) x
  let g₃ : ℝ → ℝ := fun x =>
    (p : ℝ) * expCubicTerm3 a β M x + expCubicTerm3 b ((q : ℝ) * β) ((q : ℝ) * M) x
  have hg₀_deriv : ∀ x, HasDerivAt g₀ (g₁ x) x := fun x => by
    unfold g₀ g₁
    simpa using (((hasDerivAt_expCubicTerm a β M x).const_mul (p : ℝ)).add
      (hasDerivAt_expCubicTerm b ((q : ℝ) * β) ((q : ℝ) * M) x)).sub_const ((p : ℝ) + 1)
  have hg₁_deriv : ∀ x, HasDerivAt g₁ (g₂ x) x := fun x => by
    unfold g₁ g₂
    exact ((hasDerivAt_expCubicTerm1 a β M x).const_mul (p : ℝ)).add
      (hasDerivAt_expCubicTerm1 b ((q : ℝ) * β) ((q : ℝ) * M) x)
  have hg₂_deriv : ∀ x, HasDerivAt g₂ (g₃ x) x := fun x => by
    unfold g₂ g₃
    exact ((hasDerivAt_expCubicTerm2 a β M x).const_mul (p : ℝ)).add
      (hasDerivAt_expCubicTerm2 b ((q : ℝ) * β) ((q : ℝ) * M) x)
  have hg₀_zero : g₀ 0 ≤ 0 := by
    have : g₀ 0 = 0 := by
      simp [g₀, expCubicTerm, cubicPhase]
    exact this.le
  have hg₁_zero : g₁ 0 ≤ 0 := by
    have : g₁ 0 = 0 := by
      simp only [g₁, expCubicTerm1, expCubicTerm, cubicPhase, cubicPhase', mul_zero,
        zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 3 ≠ 0), sub_zero, Real.exp_zero,
        mul_one]
      exact hlin
    exact this.le
  have hg₂_zero : g₂ 0 ≤ 0 := by
    have : g₂ 0 = 0 := by
      simp only [g₂, expCubicTerm2, expCubicTerm, cubicPhase, cubicPhase', cubicPhase'',
        mul_zero, zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 3 ≠ 0), sub_zero,
        Real.exp_zero, mul_one]
      linarith [hquad]
    exact this.le
  have hg₃_zero : g₃ 0 < 0 := by
    have : g₃ 0 = c₃ - 6 * ((p : ℝ) + (q : ℝ)) * M := by
      simp only [g₃, expCubicTerm3, expCubicTerm, cubicPhase, cubicPhase', cubicPhase'',
        mul_zero, zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 3 ≠ 0), sub_zero,
        Real.exp_zero, mul_one]
      unfold c₃
      ring
    rwa [this]
  have hg₃_cont : Continuous g₃ := by
    unfold g₃
    exact (continuous_const.mul (continuous_expCubicTerm3 a β M)).add
      (continuous_expCubicTerm3 b ((q : ℝ) * β) ((q : ℝ) * M))
  have h_open : IsOpen {x : ℝ | g₃ x < 0} := isOpen_lt hg₃_cont continuous_const
  obtain ⟨τ, hτ_pos, hτ_ball⟩ := Metric.isOpen_iff.mp h_open 0 hg₃_zero
  refine ⟨M, hM_pos, τ / 2, by positivity, fun x hx => ?_⟩
  have hg₃_le : ∀ y ∈ Set.Icc 0 (τ / 2), g₃ y ≤ 0 := by
    intro y hy
    have hy_ball : y ∈ Metric.ball (0 : ℝ) τ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hy.1]
      linarith [hy.2]
    exact (hτ_ball hy_ball).le
  have hg₂_le := nonpos_of_deriv_nonpos_on_Icc hg₂_deriv hg₂_zero hg₃_le
  have hg₁_le := nonpos_of_deriv_nonpos_on_Icc hg₁_deriv hg₁_zero hg₂_le
  have hg₀_le := nonpos_of_deriv_nonpos_on_Icc hg₀_deriv hg₀_zero hg₁_le x hx
  unfold g₀ expCubicTerm cubicPhase at hg₀_le
  linarith

/-- Sharp local cubic upper bound near zero: for $p, q \ge 1$, there exist $M > 0$ and $\tau > 0$
such that both $\log R^+_{p,q}(x)$ and $\log R^-_{p,q}(x)$ are at most
$\frac{p (p + 1) q^2}{2 (p + q)} x^2 + M x^3$ for all $x \in [0, \tau]$. -/
theorem exists_log_rPlus_rMinus_le_cubic {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    ∃ M > 0, ∃ τ > 0, ∀ x ∈ Set.Icc 0 τ,
      Real.log (rPlus p q x) ≤
          ((p : ℝ) * ((p : ℝ) + 1) * (q : ℝ) ^ 2) / (2 * ((p : ℝ) + (q : ℝ))) * x ^ 2 +
            M * x ^ 3 ∧
        Real.log (rMinus p q x) ≤
          ((p : ℝ) * ((p : ℝ) + 1) * (q : ℝ) ^ 2) / (2 * ((p : ℝ) + (q : ℝ))) * x ^ 2 +
            M * x ^ 3 := by
  let β : ℝ := ((p : ℝ) * ((p : ℝ) + 1) * (q : ℝ) ^ 2) / (2 * ((p : ℝ) + (q : ℝ)))
  have hpq_ne : (2 : ℝ) * ((p : ℝ) + (q : ℝ)) ≠ 0 := by
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    positivity
  have hquad_plus :
      (p : ℝ) * (q : ℝ) ^ 2 + (-(p : ℝ) * (q : ℝ)) ^ 2 - 2 * ((p : ℝ) + (q : ℝ)) * β = 0 := by
    have hmul : 2 * ((p : ℝ) + (q : ℝ)) * β = (p : ℝ) * ((p : ℝ) + 1) * (q : ℝ) ^ 2 :=
      mul_div_cancel₀ _ hpq_ne
    rw [hmul]
    ring
  have hquad_minus :
      (p : ℝ) * (-(q : ℝ)) ^ 2 + ((p : ℝ) * (q : ℝ)) ^ 2 - 2 * ((p : ℝ) + (q : ℝ)) * β = 0 := by
    have hmul : 2 * ((p : ℝ) + (q : ℝ)) * β = (p : ℝ) * ((p : ℝ) + 1) * (q : ℝ) ^ 2 :=
      mul_div_cancel₀ _ hpq_ne
    rw [hmul]
    ring
  obtain ⟨M₁, hM₁, τ₁, hτ₁, hbound₁⟩ :=
    exists_exp_cubic_le (p := p) (q := q) (a := (q : ℝ)) (b := -(p : ℝ) * (q : ℝ)) (β := β)
      hp hq (by ring) hquad_plus
  obtain ⟨M₂, hM₂, τ₂, hτ₂, hbound₂⟩ :=
    exists_exp_cubic_le (p := p) (q := q) (a := -(q : ℝ)) (b := (p : ℝ) * (q : ℝ)) (β := β)
      hp hq (by ring) hquad_minus
  refine ⟨max M₁ M₂, lt_of_lt_of_le hM₁ (le_max_left _ _), min τ₁ τ₂, lt_min hτ₁ hτ₂,
    fun x hx => ?_⟩
  have hx₁ : x ∈ Set.Icc 0 τ₁ := ⟨hx.1, hx.2.trans (min_le_left _ _)⟩
  have hx₂ : x ∈ Set.Icc 0 τ₂ := ⟨hx.1, hx.2.trans (min_le_right _ _)⟩
  have hx_pow : 0 ≤ x ^ 3 := pow_nonneg hx.1 3
  constructor
  · have hle_M : β * x ^ 2 + M₁ * x ^ 3 ≤ β * x ^ 2 + max M₁ M₂ * x ^ 3 := by
      gcongr
      exact le_max_left _ _
    refine le_trans ?_ hle_M
    rw [Real.log_le_iff_le_exp (rPlus_pos p q x), rPlus_le_iff hp hq (Real.exp_pos _),
      ← Real.exp_sub, ← Real.exp_sub, ← Real.exp_nat_mul]
    have heq :
        (p : ℝ) * Real.exp ((q : ℝ) * x - (β * x ^ 2 + M₁ * x ^ 3)) +
          Real.exp ((q : ℝ) * (-(p : ℝ) * x - (β * x ^ 2 + M₁ * x ^ 3))) =
        (p : ℝ) * Real.exp ((q : ℝ) * x - β * x ^ 2 - M₁ * x ^ 3) +
          Real.exp (-(p : ℝ) * (q : ℝ) * x - (q : ℝ) * β * x ^ 2 - (q : ℝ) * M₁ * x ^ 3) := by
      congr 2 <;> congr 1 <;> ring
    rw [heq]
    exact hbound₁ x hx₁
  · have hle_M : β * x ^ 2 + M₂ * x ^ 3 ≤ β * x ^ 2 + max M₁ M₂ * x ^ 3 := by
      gcongr
      exact le_max_right _ _
    refine le_trans ?_ hle_M
    rw [Real.log_le_iff_le_exp (rMinus_pos p q x), rMinus_le_iff hp hq (Real.exp_pos _),
      ← Real.exp_sub, ← Real.exp_sub, ← Real.exp_nat_mul]
    have heq :
        (p : ℝ) * Real.exp (-(q : ℝ) * x - (β * x ^ 2 + M₂ * x ^ 3)) +
          Real.exp ((q : ℝ) * ((p : ℝ) * x - (β * x ^ 2 + M₂ * x ^ 3))) =
        (p : ℝ) * Real.exp (-(q : ℝ) * x - β * x ^ 2 - M₂ * x ^ 3) +
          Real.exp ((p : ℝ) * (q : ℝ) * x - (q : ℝ) * β * x ^ 2 - (q : ℝ) * M₂ * x ^ 3) := by
      congr 2 <;> congr 1 <;> ring
    rw [heq]
    exact hbound₂ x hx₂

/-- Relaxed local cubic upper bound used in the uniform Beck specialization: since
$p (p + 1) / 2 \le p^2$ for $p \ge 1$, both $\log R^+_{p,q}(x)$ and $\log R^-_{p,q}(x)$ are at
most $\frac{p^2 q^2}{p + q} x^2 + M x^3$ on $[0, \tau]$. -/
theorem exists_log_rPlus_rMinus_le_cubic_relaxed {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    ∃ M > 0, ∃ τ > 0, ∀ x ∈ Set.Icc 0 τ,
      Real.log (rPlus p q x) ≤
          ((p : ℝ) ^ 2 * (q : ℝ) ^ 2) / ((p : ℝ) + (q : ℝ)) * x ^ 2 + M * x ^ 3 ∧
        Real.log (rMinus p q x) ≤
          ((p : ℝ) ^ 2 * (q : ℝ) ^ 2) / ((p : ℝ) + (q : ℝ)) * x ^ 2 + M * x ^ 3 := by
  obtain ⟨M, hM, τ, hτ, hbound⟩ := exists_log_rPlus_rMinus_le_cubic hp hq
  refine ⟨M, hM, τ, hτ, fun x hx => ?_⟩
  obtain ⟨hplus, hminus⟩ := hbound x hx
  have hp1 : (1 : ℝ) ≤ p := Nat.one_le_cast.mpr hp
  have hpq_pos : (0 : ℝ) < (p : ℝ) + (q : ℝ) := by
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    linarith
  have hcoeff :
      ((p : ℝ) * ((p : ℝ) + 1) * (q : ℝ) ^ 2) / (2 * ((p : ℝ) + (q : ℝ))) ≤
        ((p : ℝ) ^ 2 * (q : ℝ) ^ 2) / ((p : ℝ) + (q : ℝ)) := by
    rw [div_le_div_iff₀ (by positivity) hpq_pos]
    have hpsq : (p : ℝ) * ((p : ℝ) + 1) ≤ 2 * (p : ℝ) ^ 2 := by nlinarith
    have hmul :
        (p : ℝ) * ((p : ℝ) + 1) * ((q : ℝ) ^ 2 * ((p : ℝ) + (q : ℝ))) ≤
          2 * (p : ℝ) ^ 2 * ((q : ℝ) ^ 2 * ((p : ℝ) + (q : ℝ))) :=
      mul_le_mul_of_nonneg_right hpsq (by positivity)
    linarith
  have hterm :
      ((p : ℝ) * ((p : ℝ) + 1) * (q : ℝ) ^ 2) / (2 * ((p : ℝ) + (q : ℝ))) * x ^ 2 + M * x ^ 3 ≤
        ((p : ℝ) ^ 2 * (q : ℝ) ^ 2) / ((p : ℝ) + (q : ℝ)) * x ^ 2 + M * x ^ 3 := by
    gcongr
  exact ⟨hplus.trans hterm, hminus.trans hterm⟩

/-- Local quadratic upper bound near zero: for $p, q \ge 1$, there exist constants $A > 0$ and
$\tau > 0$ such that $\log R^+_{p,q}(x) \le A x^2$ and $\log R^-_{p,q}(x) \le A x^2$ for all
$x \in [0, \tau]$. -/
theorem exists_log_rPlus_rMinus_le_quadratic {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    ∃ A > 0, ∃ τ > 0, ∀ x ∈ Set.Icc 0 τ,
      Real.log (rPlus p q x) ≤ A * x ^ 2 ∧ Real.log (rMinus p q x) ≤ A * x ^ 2 := by
  obtain ⟨M, hM, τ, hτ, hbound⟩ := exists_log_rPlus_rMinus_le_cubic hp hq
  let β : ℝ := ((p : ℝ) * ((p : ℝ) + 1) * (q : ℝ) ^ 2) / (2 * ((p : ℝ) + (q : ℝ)))
  have hβ_pos : 0 < β := by
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    positivity
  refine ⟨β + M * τ, by positivity, τ, hτ, fun x hx => ?_⟩
  obtain ⟨hplus, hminus⟩ := hbound x hx
  have hdom : β * x ^ 2 + M * x ^ 3 ≤ (β + M * τ) * x ^ 2 := by
    have hpow : x ^ 3 ≤ τ * x ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_right hx.2 (sq_nonneg x)
      simpa [pow_succ'] using hmul
    have hMpow : M * x ^ 3 ≤ M * (τ * x ^ 2) := mul_le_mul_of_nonneg_left hpow hM.le
    linarith
  exact ⟨hplus.trans hdom, hminus.trans hdom⟩

end Papers.arxiv_2606_13309
