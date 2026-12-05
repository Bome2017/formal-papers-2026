module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio J. Durán, Mario Pérez, Juan L.
   Varona, "Zeros of GKP sequences of polynomials", arXiv:2607.06578 (v1),
   https://arxiv.org/abs/2607.06578. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_06578.Defs
public import Mathlib.Algebra.Polynomial.RingDivision

import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Real Zeros, Simplicity, and Interlacing for GKP Polynomial Sequences

Formalizes Section 3 and Theorem 1.1 (`\label{ptci}`) of Durán, Pérez, and Varona, establishing
zero-creation and interlacing properties for the differential-difference step operator
`gkpStepOp a b p = (1 - X^2) p'(x) + (a + b x) p(x)` and the normalized GKP sequence `gkpSeq φ ψ`.

## Main declarations

* `Papers.«arxiv-2607.06578».gkpStepOp`: differential-difference step operator
  `p ↦ (1 - X ^ 2) * p.derivative + (C a + C b * X) * p`.
* `Papers.«arxiv-2607.06578».natDegree_gkpStepOp`,
  `Papers.«arxiv-2607.06578».rootMultiplicity_sub_one_le_gkpStepOp`,
  `Papers.«arxiv-2607.06578».rootMultiplicity_le_gkpStepOp_of_eq_pm_one`: degree and root
  multiplicity bounds under `gkpStepOp`.
* `Papers.«arxiv-2607.06578».exists_root_gkpStepOp_Ioo_of_consecutive_in_Ioo`: Lemma 3.1
  (`\label{depaq1}`), existence of at least one zero of `gkpStepOp a b p` between consecutive
  zeros of `p` in `(-1, 1)`.
* `Papers.«arxiv-2607.06578».odd_roots_gkpStepOp_Ioo_of_consecutive`: Lemma 3.2 (`\label{depaq2}`),
  odd root count (with multiplicity) of `gkpStepOp a b p` between consecutive points of
  `realZeroSet p ∪ {-1, 1}` when `|a| + b < 0`.
* `Papers.«arxiv-2607.06578».gkpStepOp_splits_and_multiplicities`: Lemma 3.3, real splitting,
  exact multiplicities, and unique simple zeros in each complementary interval when `p.Splits`
  and `|a| + b < 0`.
* `Papers.«arxiv-2607.06578».gkpStepOp_allRealSimpleZeros_Ioo_interlaces`: Lemma 3.4
  (`\label{depaq}`), preservation of real simple zeros in `(-1, 1)` and interlacing.
* `Papers.«arxiv-2607.06578».gkpSeq_allRealSimpleZeros_Ioo_interlaces`: Theorem 1.1
  (`\label{ptci}`), real simple zeros in `(-1, 1)` and interlacing for `gkpSeq φ ψ`.

## Source correspondence

* `GKP-pol-para-arxiv.tex`:
  - Section 1, Theorem 1.1 (`\label{ptci}`, lines 179–182).
  - Section 3, Lemmas 3.1 (`\label{depaq1}`), 3.2 (`\label{depaq2}`), 3.3, and 3.4
    (`\label{depaq}`, lines 440–617).

## Formalization notes

None (note: Theorem 1.1 in the source text states `|φ_n| + ψ_n < 0` for `n ≥ 0`, where `φ, ψ`
are indexed from `1` in Definition 1.2; the hypothesis is formalized for `n ≥ 1`).
-/

@[expose] public section

noncomputable section

open Polynomial Finset

namespace Papers.arxiv_2607_06578

section StepOperatorBasics

/-- The normalized GKP differential-difference step operator on `ℝ[X]`, sending `p(x)` to
`(1 - x^2) p'(x) + (a + b x) p(x)`. -/
def gkpStepOp (a b : ℝ) (p : ℝ[X]) : ℝ[X] :=
  (1 - X ^ 2) * p.derivative + (C a + C b * X) * p

/-- Definitional unfolding of `gkpStepOp`. -/
theorem gkpStepOp_def (a b : ℝ) (p : ℝ[X]) :
    gkpStepOp a b p = (1 - X ^ 2) * p.derivative + (C a + C b * X) * p := rfl

/-- `gkpSeq φ ψ (n + 1)` is `gkpStepOp (φ (n + 1)) (ψ (n + 1)) (gkpSeq φ ψ n)`. -/
theorem gkpSeq_succ_eq_gkpStepOp (φ ψ : ℕ → ℝ) (n : ℕ) :
    gkpSeq φ ψ (n + 1) = gkpStepOp (φ (n + 1)) (ψ (n + 1)) (gkpSeq φ ψ n) := rfl

/-- Evaluation of `gkpStepOp a b p` at `x : ℝ`. -/
theorem eval_gkpStepOp (a b : ℝ) (p : ℝ[X]) (x : ℝ) :
    (gkpStepOp a b p).eval x = (1 - x ^ 2) * p.derivative.eval x + (a + b * x) * p.eval x := by
  simp [gkpStepOp_def]

/-- The degree of `gkpStepOp a b p` is at most `p.natDegree + 1`. -/
theorem natDegree_gkpStepOp_le (a b : ℝ) (p : ℝ[X]) :
    (gkpStepOp a b p).natDegree ≤ p.natDegree + 1 := by
  rw [gkpStepOp_def]
  refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
  · rcases eq_or_ne p.natDegree 0 with hd0 | hd0
    · obtain ⟨c, hc⟩ := natDegree_eq_zero.mp hd0
      have hp_const : p.derivative = 0 := by rw [← hc]; exact derivative_C
      simp [hp_const]
    · refine natDegree_mul_le.trans ?_
      have h1 : (1 - X ^ 2 : ℝ[X]).natDegree ≤ 2 :=
        (natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
      have h2 : p.derivative.natDegree ≤ p.natDegree - 1 := natDegree_derivative_le p
      omega
  · refine natDegree_mul_le.trans ?_
    have h1 : (C a + C b * X).natDegree ≤ 1 :=
      (natDegree_add_le _ _).trans (max_le (by simp) (natDegree_mul_le.trans (by simp)))
    omega

/-- Coefficient of `X ^ (p.natDegree + 1)` in `gkpStepOp a b p`. -/
theorem coeff_gkpStepOp_succ (a b : ℝ) (p : ℝ[X]) :
    (gkpStepOp a b p).coeff (p.natDegree + 1) =
      (b - (p.natDegree : ℝ)) * p.leadingCoeff := by
  set d := p.natDegree
  rw [gkpStepOp_def, coeff_add]
  have h1 : ((1 - X ^ 2) * p.derivative).coeff (d + 1) =
      -(d : ℝ) * p.leadingCoeff := by
    rcases hd : d with _ | m
    · obtain ⟨c, hc⟩ := natDegree_eq_zero.mp hd
      have hp_const : p.derivative = 0 := by rw [← hc]; exact derivative_C
      simp [hp_const]
    · have hder_gt : p.derivative.coeff (m + 2) = 0 := by
        rw [coeff_derivative, coeff_eq_zero_of_natDegree_lt (by omega)]
        simp
      have hder_m : p.derivative.coeff m = ((m + 1 : ℕ) : ℝ) * p.coeff (m + 1) := by
        rw [coeff_derivative]
        push_cast
        ring
      have hlead : p.leadingCoeff = p.coeff (m + 1) := by
        simp only [leadingCoeff, d, hd]
      simp only [sub_mul, one_mul, coeff_sub, coeff_X_pow_mul]
      rw [hder_gt, hder_m, hlead]
      push_cast
      ring
  have h2 : ((C a + C b * X) * p).coeff (d + 1) = b * p.leadingCoeff := by
    have hp_gt : p.coeff (d + 1) = 0 :=
      coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self d)
    have hlead : p.leadingCoeff = p.coeff d := rfl
    simp only [add_mul, mul_assoc, coeff_add, coeff_C_mul, coeff_X_mul]
    rw [hp_gt, hlead]
    ring
  rw [h1, h2]
  ring

/-- When `p ≠ 0` and `b ≠ p.natDegree`, `(gkpStepOp a b p).natDegree = p.natDegree + 1`. -/
theorem natDegree_gkpStepOp_of_ne {a b : ℝ} {p : ℝ[X]} (hp : p ≠ 0) (hb : b ≠ p.natDegree) :
    (gkpStepOp a b p).natDegree = p.natDegree + 1 := by
  have hcoeff : (gkpStepOp a b p).coeff (p.natDegree + 1) ≠ 0 := by
    rw [coeff_gkpStepOp_succ]
    exact mul_ne_zero (sub_ne_zero.mpr hb) (leadingCoeff_ne_zero.mpr hp)
  exact le_antisymm (natDegree_gkpStepOp_le a b p) (le_natDegree_of_ne_zero hcoeff)

/-- When `|a| + b < 0` and `p ≠ 0`, `(gkpStepOp a b p).natDegree = p.natDegree + 1`. -/
theorem natDegree_gkpStepOp {a b : ℝ} {p : ℝ[X]} (hab : |a| + b < 0) (hp : p ≠ 0) :
    (gkpStepOp a b p).natDegree = p.natDegree + 1 := by
  refine natDegree_gkpStepOp_of_ne hp ?_
  have ha : 0 ≤ |a| := abs_nonneg a
  have hd : (0 : ℝ) ≤ p.natDegree := Nat.cast_nonneg _
  linarith

/-- When `|a| + b < 0` and `p ≠ 0`, `gkpStepOp a b p ≠ 0`. -/
theorem gkpStepOp_ne_zero {a b : ℝ} {p : ℝ[X]} (hab : |a| + b < 0) (hp : p ≠ 0) :
    gkpStepOp a b p ≠ 0 := by
  intro hz
  have hd := natDegree_gkpStepOp hab hp
  rw [hz, natDegree_zero] at hd
  omega

/-- Single-point exact multiplicity factorization: `p = (X - C c) ^ (p.rootMultiplicity c) * r`
with `r.eval c ≠ 0` whenever `p ≠ 0`. -/
private lemma exists_factor_rootMultiplicity {p : ℝ[X]} (hp : p ≠ 0) (c : ℝ) :
    ∃ r : ℝ[X], p = (X - C c) ^ p.rootMultiplicity c * r ∧ r.eval c ≠ 0 := by
  obtain ⟨r, hr⟩ := pow_rootMultiplicity_dvd p c
  refine ⟨r, hr, ?_⟩
  have hr_ne : r ≠ 0 := right_ne_zero_of_mul (hr ▸ hp)
  have hmul := rootMultiplicity_mul (x := c) (hr ▸ hp)
  rw [← hr, rootMultiplicity_X_sub_C_pow] at hmul
  have hrc : r.rootMultiplicity c = 0 := by omega
  intro hev
  exact absurd (rootMultiplicity_eq_zero_iff.mp hrc hev) hr_ne

/-- Two-point exact multiplicity factorization: for `c ≠ d` and `p ≠ 0`,
`p = (X - C c) ^ (p.rootMultiplicity c) * (C d - X) ^ (p.rootMultiplicity d) * r`
with `r.eval c ≠ 0` and `r.eval d ≠ 0`. -/
private lemma exists_factor_two_rootMultiplicity {p : ℝ[X]} (hp : p ≠ 0) {c d : ℝ} (hcd : c ≠ d) :
    ∃ r : ℝ[X],
      p = (X - C c) ^ p.rootMultiplicity c * (C d - X) ^ p.rootMultiplicity d * r ∧
        r.eval c ≠ 0 ∧ r.eval d ≠ 0 := by
  obtain ⟨r₁, hr₁, hrc⟩ := exists_factor_rootMultiplicity hp c
  have hr₁_ne : r₁ ≠ 0 := right_ne_zero_of_mul (hr₁ ▸ hp)
  obtain ⟨r₂, hr₂, hrd⟩ := exists_factor_rootMultiplicity hr₁_ne d
  have hm_eq : r₁.rootMultiplicity d = p.rootMultiplicity d := by
    have hmul : p.rootMultiplicity d =
        ((X - C c) ^ p.rootMultiplicity c).rootMultiplicity d + r₁.rootMultiplicity d := by
      conv_lhs => rw [hr₁]
      exact rootMultiplicity_mul (hr₁ ▸ hp)
    have hcd_rm : ((X - C c) ^ p.rootMultiplicity c).rootMultiplicity d = 0 := by
      refine rootMultiplicity_eq_zero ?_
      simp [sub_ne_zero.mpr hcd.symm]
    omega
  have hsign_pow : (X - C d) ^ p.rootMultiplicity d =
      (-1 : ℝ[X]) ^ p.rootMultiplicity d * (C d - X) ^ p.rootMultiplicity d := by
    rw [← mul_pow]
    congr 1
    ring
  refine ⟨(-1 : ℝ[X]) ^ p.rootMultiplicity d * r₂, ?_, ?_, ?_⟩
  · calc p = (X - C c) ^ p.rootMultiplicity c * r₁ := hr₁
      _ = (X - C c) ^ p.rootMultiplicity c *
            ((X - C d) ^ p.rootMultiplicity d * r₂) := by rw [hr₂, hm_eq]
      _ = (X - C c) ^ p.rootMultiplicity c * (C d - X) ^ p.rootMultiplicity d *
            ((-1 : ℝ[X]) ^ p.rootMultiplicity d * r₂) := by rw [hsign_pow]; ring
  · intro hevc
    apply hrc
    rw [hr₂, hm_eq]
    have hpow_ne : ((X - C d) ^ p.rootMultiplicity d).eval c ≠ 0 := by
      simp [sub_ne_zero.mpr hcd]
    have hr₂_c : r₂.eval c = 0 := by
      simp only [eval_mul, eval_pow, eval_neg, eval_one, mul_eq_zero, pow_eq_zero_iff',
        neg_eq_zero, one_ne_zero, false_and, false_or] at hevc
      exact hevc
    simp [hr₂_c]
  · simp [hrd]

/-- Every root of `p` of multiplicity `k` is a root of `gkpStepOp a b p` of multiplicity at least
`k - 1` (whenever `gkpStepOp a b p ≠ 0`). -/
theorem rootMultiplicity_sub_one_le_gkpStepOp (a b : ℝ) {p : ℝ[X]}
    (hq : gkpStepOp a b p ≠ 0) (c : ℝ) :
    p.rootMultiplicity c - 1 ≤ (gkpStepOp a b p).rootMultiplicity c := by
  by_cases hp : p = 0
  · subst hp; simp
  rcases hmult : p.rootMultiplicity c with _ | k
  · simp
  · obtain ⟨r, hr, _⟩ := exists_factor_rootMultiplicity hp c
    rw [hmult] at hr
    have hdvd : (X - C c) ^ k ∣ gkpStepOp a b p := by
      refine ⟨(1 - X ^ 2) * (C ((k + 1 : ℕ) : ℝ) * r + (X - C c) * r.derivative) +
        (C a + C b * X) * (X - C c) * r, ?_⟩
      rw [gkpStepOp_def, hr, derivative_mul, derivative_pow]
      simp only [derivative_sub, derivative_X, derivative_C, sub_zero, mul_one,
        Nat.add_sub_cancel]
      ring
    have hle := rootMultiplicity_le_rootMultiplicity_of_dvd hq hdvd c
    rwa [rootMultiplicity_X_sub_C_pow] at hle

/-- If `c = -1` or `c = 1`, then `p.rootMultiplicity c ≤ (gkpStepOp a b p).rootMultiplicity c`
whenever `gkpStepOp a b p ≠ 0`. -/
theorem rootMultiplicity_le_gkpStepOp_of_eq_pm_one (a b : ℝ) {p : ℝ[X]}
    (hq : gkpStepOp a b p ≠ 0) {c : ℝ} (hc : c = -1 ∨ c = 1) :
    p.rootMultiplicity c ≤ (gkpStepOp a b p).rootMultiplicity c := by
  by_cases hp : p = 0
  · subst hp; simp
  obtain ⟨r, hr, _⟩ := exists_factor_rootMultiplicity hp c
  set n := p.rootMultiplicity c
  have h1x2 : ∃ u : ℝ[X], 1 - X ^ 2 = (X - C c) * u := by
    rcases hc with rfl | rfl
    · refine ⟨1 - X, ?_⟩; simp; ring
    · refine ⟨-(1 + X), ?_⟩; simp; ring
  obtain ⟨u, hu⟩ := h1x2
  have hdvd : (X - C c) ^ n ∣ gkpStepOp a b p := by
    rcases hn : n with _ | k
    · simp
    · refine ⟨u * (C ((k + 1 : ℕ) : ℝ) * r + (X - C c) * r.derivative) +
        (C a + C b * X) * r, ?_⟩
      have hr' : p = (X - C c) ^ (k + 1) * r := hn ▸ hr
      rw [gkpStepOp_def, hr', hu, derivative_mul, derivative_pow]
      simp only [derivative_sub, derivative_X, derivative_C, sub_zero, mul_one,
        Nat.add_sub_cancel]
      ring
  have hle := rootMultiplicity_le_rootMultiplicity_of_dvd hq hdvd c
  rwa [rootMultiplicity_X_sub_C_pow] at hle

end StepOperatorBasics

section SignChangeAndLemmas

/-- If `s.eval c * s.eval d < 0` with `c < d`, then `s` has a root in `(c, d)`. -/
private lemma exists_root_Ioo_of_eval_mul_lt_zero {s : ℝ[X]} {c d : ℝ} (hcd : c < d)
    (hsign : s.eval c * s.eval d < 0) : ∃ r ∈ Set.Ioo c d, s.eval r = 0 := by
  have hc_ne : s.eval c ≠ 0 := by intro h; simp [h] at hsign
  have hd_ne : s.eval d ≠ 0 := by intro h; simp [h] at hsign
  rcases mul_neg_iff.mp hsign with ⟨hc_pos, hd_neg⟩ | ⟨hc_neg, hd_pos⟩
  · have h0 : (0 : ℝ) ∈ Set.Icc (s.eval d) (s.eval c) := ⟨by linarith, by linarith⟩
    obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc' hcd.le s.continuousOn h0
    refine ⟨r, ⟨?_, ?_⟩, hr_eq⟩
    · exact lt_of_le_of_ne hr_mem.1 (by rintro rfl; exact hc_ne hr_eq)
    · exact lt_of_le_of_ne hr_mem.2 (by rintro rfl; exact hd_ne hr_eq)
  · have h0 : (0 : ℝ) ∈ Set.Icc (s.eval c) (s.eval d) := ⟨by linarith, by linarith⟩
    obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc hcd.le s.continuousOn h0
    refine ⟨r, ⟨?_, ?_⟩, hr_eq⟩
    · exact lt_of_le_of_ne hr_mem.1 (by rintro rfl; exact hc_ne hr_eq)
    · exact lt_of_le_of_ne hr_mem.2 (by rintro rfl; exact hd_ne hr_eq)

/-- If `r : ℝ[X]` has no zeros on `[c, d]` (`c ≤ d`), then `0 < r.eval c * r.eval d`. -/
private lemma eval_mul_pos_of_no_root_Icc {r : ℝ[X]} {c d : ℝ} (hcd : c ≤ d)
    (hr : ∀ x ∈ Set.Icc c d, r.eval x ≠ 0) : 0 < r.eval c * r.eval d := by
  have hc : r.eval c ≠ 0 := hr c ⟨le_rfl, hcd⟩
  have hd : r.eval d ≠ 0 := hr d ⟨hcd, le_rfl⟩
  by_contra hle
  push Not at hle
  have hlt : r.eval c * r.eval d < 0 := lt_of_le_of_ne hle (mul_ne_zero hc hd)
  rcases eq_or_lt_of_le hcd with rfl | hcd_lt
  · exact not_lt_of_ge (mul_self_nonneg (r.eval c)) hlt
  · obtain ⟨x, hx_mem, hx_eq⟩ := exists_root_Ioo_of_eval_mul_lt_zero hcd_lt hlt
    exact hr x ⟨hx_mem.1.le, hx_mem.2.le⟩ hx_eq

private lemma factor_linear_Ioo {s : ℝ[X]} {c d r : ℝ} (hs : s ≠ 0) (hr_mem : r ∈ Set.Ioo c d)
    (hr : s.eval r = 0) :
    ∃ s₁ : ℝ[X], s = (X - C r) * s₁ ∧ s₁.natDegree < s.natDegree ∧
      (s.roots.filter (fun x ↦ c < x ∧ x < d)).card =
        (s₁.roots.filter (fun x ↦ c < x ∧ x < d)).card + 1 ∧
      (s.eval c * s.eval d < 0 → 0 < s₁.eval c * s₁.eval d) ∧
      (0 < s.eval c * s.eval d → s₁.eval c * s₁.eval d < 0) := by
  obtain ⟨s₁, hs₁⟩ := dvd_iff_isRoot.mpr hr
  have hs₁_ne : s₁ ≠ 0 := right_ne_zero_of_mul (hs₁ ▸ hs)
  have hdeg : s₁.natDegree < s.natDegree := by
    rw [hs₁, natDegree_mul (X_sub_C_ne_zero r) hs₁_ne, natDegree_X_sub_C]
    omega
  have hroots : s.roots = r ::ₘ s₁.roots := by
    rw [hs₁, roots_mul (hs₁ ▸ hs), roots_X_sub_C, Multiset.singleton_add]
  have hcard : (s.roots.filter (fun x ↦ c < x ∧ x < d)).card =
      (s₁.roots.filter (fun x ↦ c < x ∧ x < d)).card + 1 := by
    classical
    rw [hroots, Multiset.filter_cons_of_pos (p := fun x ↦ c < x ∧ x < d) _
      (show c < r ∧ r < d from hr_mem), Multiset.card_cons]
  have heval_mul : s.eval c * s.eval d = ((c - r) * (d - r)) * (s₁.eval c * s₁.eval d) := by
    rw [hs₁]
    simp only [eval_mul, eval_sub, eval_X, eval_C]
    ring
  have hquad_neg : (c - r) * (d - r) < 0 :=
    mul_neg_of_neg_of_pos (sub_neg.mpr hr_mem.1) (sub_pos.mpr hr_mem.2)
  refine ⟨s₁, hs₁, hdeg, hcard, ?_, ?_⟩ <;> intro hsign <;> rw [heval_mul] at hsign <;> nlinarith

private lemma parity_roots_Ioo_aux :
    ∀ (k : ℕ) (s : ℝ[X]), s.natDegree = k → ∀ {c d : ℝ}, c < d →
      (s.eval c * s.eval d < 0 → Odd ((s.roots.filter (fun x ↦ c < x ∧ x < d)).card)) ∧
      (0 < s.eval c * s.eval d → Even ((s.roots.filter (fun x ↦ c < x ∧ x < d)).card)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro s hk c d hcd
    constructor
    · intro hneg
      have hs : s ≠ 0 := by intro h; simp [h] at hneg
      obtain ⟨r, hr_mem, hr⟩ := exists_root_Ioo_of_eval_mul_lt_zero hcd hneg
      obtain ⟨s₁, _, hdeg, hcard, hsign₁, _⟩ := factor_linear_Ioo hs hr_mem hr
      have heven := (ih s₁.natDegree (hk ▸ hdeg) s₁ rfl hcd).2 (hsign₁ hneg)
      rw [hcard]
      exact heven.add_one
    · intro hpos
      have hs : s ≠ 0 := by intro h; simp [h] at hpos
      by_cases hex : ∃ r ∈ Set.Ioo c d, s.eval r = 0
      · rcases hex with ⟨r, hr_mem, hr⟩
        obtain ⟨s₁, _, hdeg, hcard, _, hsign₁⟩ := factor_linear_Ioo hs hr_mem hr
        have hodd := (ih s₁.natDegree (hk ▸ hdeg) s₁ rfl hcd).1 (hsign₁ hpos)
        rw [hcard]
        exact hodd.add_one
      · push Not at hex
        have hnil : s.roots.filter (fun x ↦ c < x ∧ x < d) = 0 := by
          rw [Multiset.filter_eq_nil]
          intro x hx hx_mem
          exact hex x hx_mem ((mem_roots hs).mp hx)
        rw [hnil]
        simp

/-- Any polynomial `s : ℝ[X]` satisfying `s.eval c * s.eval d < 0` on `c < d` has an odd number
of roots (counted with multiplicity) in `(c, d)`. -/
theorem odd_roots_Ioo_of_eval_mul_lt_zero {s : ℝ[X]} {c d : ℝ} (hcd : c < d)
    (hsign : s.eval c * s.eval d < 0) :
    Odd ((s.roots.filter (fun x ↦ c < x ∧ x < d)).card) :=
  (parity_roots_Ioo_aux s.natDegree s rfl hcd).1 hsign

private lemma roots_X_sub_C_pow_eq (a : ℝ) (n : ℕ) :
    ((X - C a) ^ n).roots = Multiset.replicate n a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, roots_mul (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero a)) (X_sub_C_ne_zero a)),
      ih, roots_X_sub_C, Multiset.replicate_succ, add_comm, Multiset.singleton_add]

private lemma filter_replicate_of_not {P : ℝ → Prop} [DecidablePred P] (n : ℕ) {a : ℝ}
    (h : ¬P a) : (Multiset.replicate n a).filter P = 0 := by
  rw [Multiset.filter_eq_nil]
  intro x hx
  rw [Multiset.mem_replicate] at hx
  rcases hx with ⟨_, rfl⟩
  exact h

private lemma filter_roots_Ioo_mul_pow_eq {q s : ℝ[X]} {c d : ℝ} {α β : ℕ}
    (hq : q ≠ 0) (heq : q = (X - C c) ^ α * (C d - X) ^ β * s) :
    (q.roots.filter (fun x ↦ c < x ∧ x < d)).card =
      (s.roots.filter (fun x ↦ c < x ∧ x < d)).card := by
  have h1 : (X - C c) ^ α * (C d - X) ^ β ≠ 0 := left_ne_zero_of_mul (heq ▸ hq)
  have hs : s ≠ 0 := right_ne_zero_of_mul (heq ▸ hq)
  have hcd_eq : (C d - X) ^ β = (-1 : ℝ[X]) ^ β * (X - C d) ^ β := by
    rw [← mul_pow]; congr 1; ring
  have hroots : q.roots =
      Multiset.replicate α c + Multiset.replicate β d + s.roots := by
    rw [heq, roots_mul (heq ▸ hq), roots_mul h1, hcd_eq,
      roots_mul (by rw [← hcd_eq]; exact right_ne_zero_of_mul h1),
      roots_X_sub_C_pow_eq, roots_X_sub_C_pow_eq]
    have hunit : ((-1 : ℝ[X]) ^ β).roots = 0 := by
      have : (-1 : ℝ[X]) ^ β = C ((-1 : ℝ) ^ β) := by simp
      rw [this, roots_C]
    rw [hunit, zero_add]
  have hc_not : ¬(c < c ∧ c < d) := by simp
  have hd_not : ¬(c < d ∧ d < d) := by simp
  rw [hroots, Multiset.filter_add, Multiset.filter_add,
    filter_replicate_of_not α hc_not, filter_replicate_of_not β hd_not]
  simp

private lemma step_case_interior {a b c d : ℝ} {p : ℝ[X]} (hp : p ≠ 0) (hcd : c < d)
    (hc_zero : p.eval c = 0) (hd_zero : p.eval d = 0)
    (hno : ∀ x ∈ Set.Ioo c d, p.eval x ≠ 0)
    (h1c : c ≠ -1 ∧ c ≠ 1) (h1d : d ≠ -1 ∧ d ≠ 1)
    (h1x2 : ∀ x ∈ Set.Ioo c d, x ≠ -1 ∧ x ≠ 1) :
    ∃ s : ℝ[X],
      gkpStepOp a b p =
        (X - C c) ^ (p.rootMultiplicity c - 1) * (C d - X) ^ (p.rootMultiplicity d - 1) * s ∧
      s.eval c * s.eval d < 0 := by
  obtain ⟨r, hr, hrc, hrd⟩ := exists_factor_two_rootMultiplicity hp hcd.ne
  have hn_pos : 0 < p.rootMultiplicity c := (rootMultiplicity_pos hp).mpr hc_zero
  have hm_pos : 0 < p.rootMultiplicity d := (rootMultiplicity_pos hp).mpr hd_zero
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'
  obtain ⟨l, hl⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
  have hr_no : ∀ x ∈ Set.Icc c d, r.eval x ≠ 0 := by
    intro x hx hrx
    rcases eq_or_lt_of_le hx.1 with rfl | hxc
    · exact hrc hrx
    · rcases eq_or_lt_of_le hx.2 with rfl | hxd
      · exact hrd hrx
      · apply hno x ⟨hxc, hxd⟩
        rw [hr]
        simp [hrx]
  have hr_prod_pos : 0 < r.eval c * r.eval d := eval_mul_pos_of_no_root_Icc hcd.le hr_no
  set s : ℝ[X] :=
    (1 - X ^ 2) * (C ((k + 1 : ℕ) : ℝ) * (C d - X) * r -
      C ((l + 1 : ℕ) : ℝ) * (X - C c) * r + (X - C c) * (C d - X) * r.derivative) +
    (C a + C b * X) * (X - C c) * (C d - X) * r
  refine ⟨s, ?_, ?_⟩
  · rw [hk, hl, Nat.succ_sub_one, Nat.succ_sub_one]
    have hr' : p = (X - C c) ^ (k + 1) * (C d - X) ^ (l + 1) * r := by
      rwa [hk, hl] at hr
    rw [gkpStepOp_def, hr', derivative_mul, derivative_mul, derivative_pow, derivative_pow]
    simp only [derivative_sub, derivative_X, derivative_C, sub_zero, zero_sub, mul_one, mul_neg,
      Nat.add_sub_cancel, s]
    ring
  · have hsc : s.eval c = (1 - c ^ 2) * ((k + 1 : ℕ) : ℝ) * (d - c) * r.eval c := by
      simp only [s, eval_add, eval_mul, eval_sub, eval_one, eval_pow, eval_X, eval_C]
      ring
    have hsd : s.eval d = -(1 - d ^ 2) * ((l + 1 : ℕ) : ℝ) * (d - c) * r.eval d := by
      simp only [s, eval_add, eval_mul, eval_sub, eval_one, eval_pow, eval_X, eval_C]
      ring
    have h1cd_pos : 0 < (1 - c ^ 2) * (1 - d ^ 2) := by
      have hm1_not : (-1 : ℝ) ∉ Set.Icc c d := by
        rintro ⟨h1, h2⟩
        rcases eq_or_lt_of_le h1 with rfl | h1'
        · exact h1c.1 rfl
        · rcases eq_or_lt_of_le h2 with rfl | h2'
          · exact h1d.1 rfl
          · exact (h1x2 (-1) ⟨h1', h2'⟩).1 rfl
      have hp1_not : (1 : ℝ) ∉ Set.Icc c d := by
        rintro ⟨h1, h2⟩
        rcases eq_or_lt_of_le h1 with rfl | h1'
        · exact h1c.2 rfl
        · rcases eq_or_lt_of_le h2 with rfl | h2'
          · exact h1d.2 rfl
          · exact (h1x2 1 ⟨h1', h2'⟩).2 rfl
      by_cases hd_lt : d < -1
      · have hc_neg : 1 - c ^ 2 < 0 := by nlinarith
        have hd_neg : 1 - d ^ 2 < 0 := by nlinarith
        exact mul_pos_of_neg_of_neg hc_neg hd_neg
      · push Not at hd_lt
        have hc_gt_m1 : -1 < c := by
          by_contra hle; push Not at hle
          exact hm1_not ⟨hle, hd_lt⟩
        by_cases hc_gt_p1 : 1 < c
        · have hc_neg : 1 - c ^ 2 < 0 := by nlinarith
          have hd_neg : 1 - d ^ 2 < 0 := by nlinarith
          exact mul_pos_of_neg_of_neg hc_neg hd_neg
        · push Not at hc_gt_p1
          have hd_lt_p1 : d < 1 := by
            by_contra hle; push Not at hle
            exact hp1_not ⟨hc_gt_p1, hle⟩
          have hc_pos : 0 < 1 - c ^ 2 := by nlinarith
          have hd_pos : 0 < 1 - d ^ 2 := by nlinarith
          exact mul_pos hc_pos hd_pos
    have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hl_pos : (0 : ℝ) < ((l + 1 : ℕ) : ℝ) := by positivity
    have hdc_pos : 0 < (d - c) ^ 2 := sq_pos_of_pos (sub_pos.mpr hcd)
    have hprod : s.eval c * s.eval d =
        -((1 - c ^ 2) * (1 - d ^ 2)) * ((k + 1 : ℕ) : ℝ) * ((l + 1 : ℕ) : ℝ) *
          (d - c) ^ 2 * (r.eval c * r.eval d) := by
      rw [hsc, hsd]
      ring
    rw [hprod]
    have hpos_rest : 0 < ((1 - c ^ 2) * (1 - d ^ 2)) * ((k + 1 : ℕ) : ℝ) *
        ((l + 1 : ℕ) : ℝ) * (d - c) ^ 2 * (r.eval c * r.eval d) := by
      positivity
    linarith

/-- **Lemma 3.1** (`\label{depaq1}`): between any two consecutive zeros `c < d` of `p` in
`(-1, 1)`, there exists at least one zero of `gkpStepOp a b p` in `(c, d)`. -/
theorem exists_root_gkpStepOp_Ioo_of_consecutive_in_Ioo {a b c d : ℝ} {p : ℝ[X]} (hp : p ≠ 0)
    (hc : -1 < c) (hcd : c < d) (hd : d < 1)
    (hc_zero : p.eval c = 0) (hd_zero : p.eval d = 0)
    (hno : ∀ x ∈ Set.Ioo c d, p.eval x ≠ 0) :
    ∃ x ∈ Set.Ioo c d, (gkpStepOp a b p).eval x = 0 := by
  have h1c : c ≠ -1 ∧ c ≠ 1 := ⟨by linarith, by linarith⟩
  have h1d : d ≠ -1 ∧ d ≠ 1 := ⟨by linarith, by linarith⟩
  have h1x2 : ∀ x ∈ Set.Ioo c d, x ≠ -1 ∧ x ≠ 1 := fun x hx ↦
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨s, heq, hsign⟩ := step_case_interior hp hcd hc_zero hd_zero hno h1c h1d h1x2
  obtain ⟨x, hx_mem, hxs⟩ := exists_root_Ioo_of_eval_mul_lt_zero hcd hsign
  refine ⟨x, hx_mem, ?_⟩
  rw [heq]
  simp [hxs]

private lemma step_case_right_neg_one {a b c : ℝ} {p : ℝ[X]} (hab : |a| + b < 0) (hp : p ≠ 0)
    (hc : c < -1) (hc_zero : p.eval c = 0) (hno : ∀ x ∈ Set.Ioo c (-1), p.eval x ≠ 0) :
    ∃ s : ℝ[X],
      gkpStepOp a b p =
        (X - C c) ^ (p.rootMultiplicity c - 1) * (C (-1) - X) ^ p.rootMultiplicity (-1) * s ∧
      s.eval c * s.eval (-1) < 0 := by
  obtain ⟨r, hr, hrc, hrd⟩ := exists_factor_two_rootMultiplicity hp hc.ne
  have hn_pos : 0 < p.rootMultiplicity c := (rootMultiplicity_pos hp).mpr hc_zero
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'
  set m := p.rootMultiplicity (-1)
  have hr_no : ∀ x ∈ Set.Icc c (-1), r.eval x ≠ 0 := by
    intro x hx hrx
    rcases eq_or_lt_of_le hx.1 with rfl | hxc
    · exact hrc hrx
    · rcases eq_or_lt_of_le hx.2 with rfl | hxd
      · exact hrd hrx
      · apply hno x ⟨hxc, hxd⟩; rw [hr]; simp [hrx]
  have hr_prod_pos : 0 < r.eval c * r.eval (-1) := eval_mul_pos_of_no_root_Icc hc.le hr_no
  set s : ℝ[X] :=
    (1 - X ^ 2) * C ((k + 1 : ℕ) : ℝ) * r +
      (1 - X) * C (m : ℝ) * (X - C c) * r +
      (1 - X ^ 2) * (X - C c) * r.derivative +
      (C a + C b * X) * (X - C c) * r
  refine ⟨s, ?_, ?_⟩
  · rw [hk, Nat.succ_sub_one]
    have hr' : p = (X - C c) ^ (k + 1) * (C (-1) - X) ^ m * r := by
      rwa [hk] at hr
    rcases hm : m with _ | l
    · rw [gkpStepOp_def, hr', hm, pow_zero, mul_one, derivative_mul, derivative_pow]
      simp only [derivative_sub, derivative_X, derivative_C, sub_zero,
        Nat.add_sub_cancel, Nat.cast_zero, map_zero, s, hm]
      ring
    · rw [gkpStepOp_def, hr', hm, derivative_mul, derivative_mul, derivative_pow, derivative_pow]
      simp only [derivative_sub, derivative_X, derivative_C, derivative_one,
        sub_zero, mul_one, Nat.add_sub_cancel, map_neg, map_one, s, hm]
      ring
  · have hsc : s.eval c = (1 - c ^ 2) * ((k + 1 : ℕ) : ℝ) * r.eval c := by
      simp only [s, eval_add, eval_mul, eval_sub, eval_one, eval_pow, eval_X, eval_C]
      ring
    have hsd : s.eval (-1) = -(b - a - 2 * (m : ℝ)) * (-1 - c) * r.eval (-1) := by
      simp only [s, eval_add, eval_mul, eval_sub, eval_one, eval_pow, eval_X, eval_C]
      ring
    have hba : 0 < -(b - a - 2 * (m : ℝ)) := by
      have := neg_le_abs a; have : (0 : ℝ) ≤ m := Nat.cast_nonneg _; linarith
    have hc1 : 0 < -1 - c := by linarith
    have h1c2 : 1 - c ^ 2 < 0 := by nlinarith
    have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hprod : s.eval c * s.eval (-1) =
        (-(b - a - 2 * (m : ℝ)) * (-1 - c) * ((k + 1 : ℕ) : ℝ) * (r.eval c * r.eval (-1))) *
          (1 - c ^ 2) := by
      rw [hsc, hsd]; ring
    rw [hprod]
    exact mul_neg_of_pos_of_neg (by positivity) h1c2

private lemma step_case_left_neg_one {a b d : ℝ} {p : ℝ[X]} (hab : |a| + b < 0) (hp : p ≠ 0)
    (hd_gt : -1 < d) (hd_lt : d < 1) (hd_zero : p.eval d = 0)
    (hno : ∀ x ∈ Set.Ioo (-1) d, p.eval x ≠ 0) :
    ∃ s : ℝ[X],
      gkpStepOp a b p =
        (X - C (-1)) ^ p.rootMultiplicity (-1) * (C d - X) ^ (p.rootMultiplicity d - 1) * s ∧
      s.eval (-1) * s.eval d < 0 := by
  obtain ⟨r, hr, hrc, hrd⟩ := exists_factor_two_rootMultiplicity hp hd_gt.ne
  have hm_pos : 0 < p.rootMultiplicity d := (rootMultiplicity_pos hp).mpr hd_zero
  obtain ⟨l, hl⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
  set n := p.rootMultiplicity (-1)
  have hr_no : ∀ x ∈ Set.Icc (-1) d, r.eval x ≠ 0 := by
    intro x hx hrx
    rcases eq_or_lt_of_le hx.1 with rfl | hxc
    · exact hrc hrx
    · rcases eq_or_lt_of_le hx.2 with rfl | hxd
      · exact hrd hrx
      · apply hno x ⟨hxc, hxd⟩; rw [hr]; simp [hrx]
  have hr_prod_pos : 0 < r.eval (-1) * r.eval d := eval_mul_pos_of_no_root_Icc hd_gt.le hr_no
  set s : ℝ[X] :=
    (1 - X) * C (n : ℝ) * (C d - X) * r -
      (1 - X ^ 2) * C ((l + 1 : ℕ) : ℝ) * r +
      (1 - X ^ 2) * (C d - X) * r.derivative +
      (C a + C b * X) * (C d - X) * r
  refine ⟨s, ?_, ?_⟩
  · rw [hl, Nat.succ_sub_one]
    have hr' : p = (X - C (-1)) ^ n * (C d - X) ^ (l + 1) * r := by
      rwa [hl] at hr
    rcases hn : n with _ | k
    · rw [gkpStepOp_def, hr', hn, pow_zero, one_mul, derivative_mul, derivative_pow]
      simp only [derivative_sub, derivative_X, derivative_C, zero_sub,
        Nat.add_sub_cancel, Nat.cast_zero, map_zero, s, hn]
      ring
    · rw [gkpStepOp_def, hr', hn, derivative_mul, derivative_mul, derivative_pow, derivative_pow]
      simp only [derivative_sub, derivative_X, derivative_C, derivative_one,
        zero_sub, mul_one, mul_neg, Nat.add_sub_cancel, map_neg, map_one, s, hn]
      ring
  · have hsc : s.eval (-1) = -(b - a - 2 * (n : ℝ)) * (d - (-1)) * r.eval (-1) := by
      simp only [s, eval_add, eval_sub, eval_mul, eval_one, eval_pow, eval_X, eval_C]
      ring
    have hsd : s.eval d = -(1 - d ^ 2) * ((l + 1 : ℕ) : ℝ) * r.eval d := by
      simp only [s, eval_add, eval_sub, eval_mul, eval_one, eval_pow, eval_X, eval_C]
      ring
    have hba : 0 < -(b - a - 2 * (n : ℝ)) := by
      have := neg_le_abs a; have : (0 : ℝ) ≤ n := Nat.cast_nonneg _; linarith
    have hd1 : 0 < d - (-1) := by linarith
    have h1d2 : 0 < 1 - d ^ 2 := by nlinarith
    have hl_pos : (0 : ℝ) < ((l + 1 : ℕ) : ℝ) := by positivity
    have hprod : s.eval (-1) * s.eval d =
        -(-(b - a - 2 * (n : ℝ)) * (d - (-1)) * (1 - d ^ 2) * ((l + 1 : ℕ) : ℝ) *
          (r.eval (-1) * r.eval d)) := by
      rw [hsc, hsd]; ring
    rw [hprod]
    have hpos_rest : 0 < -(b - a - 2 * (n : ℝ)) * (d - (-1)) * (1 - d ^ 2) *
        ((l + 1 : ℕ) : ℝ) * (r.eval (-1) * r.eval d) := by
      positivity
    linarith

private lemma step_case_neg_one_to_one {a b : ℝ} {p : ℝ[X]} (hab : |a| + b < 0) (hp : p ≠ 0)
    (hno : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, p.eval x ≠ 0) :
    ∃ s : ℝ[X],
      gkpStepOp a b p =
        (X - C (-1)) ^ p.rootMultiplicity (-1) * (C 1 - X) ^ p.rootMultiplicity 1 * s ∧
      s.eval (-1) * s.eval 1 < 0 := by
  obtain ⟨r, hr, hrc, hrd⟩ := exists_factor_two_rootMultiplicity hp (by norm_num : (-1 : ℝ) ≠ 1)
  set n := p.rootMultiplicity (-1)
  set m := p.rootMultiplicity 1
  have hr_no : ∀ x ∈ Set.Icc (-1 : ℝ) 1, r.eval x ≠ 0 := by
    intro x hx hrx
    rcases eq_or_lt_of_le hx.1 with rfl | hxc
    · exact hrc hrx
    · rcases eq_or_lt_of_le hx.2 with rfl | hxd
      · exact hrd hrx
      · apply hno x ⟨hxc, hxd⟩; rw [hr]; simp [hrx]
  have hr_prod_pos : 0 < r.eval (-1) * r.eval 1 :=
    eval_mul_pos_of_no_root_Icc (by norm_num) hr_no
  set s : ℝ[X] :=
    C (n : ℝ) * (C 1 - X) * r -
      C (m : ℝ) * (X - C (-1)) * r +
      (X - C (-1)) * (C 1 - X) * r.derivative +
      (C a + C b * X) * r
  refine ⟨s, ?_, ?_⟩
  · rcases hn : n with _ | k <;> rcases hm : m with _ | l
    · rw [gkpStepOp_def, hr, hn, hm]
      simp only [pow_zero, mul_one, one_mul, Nat.cast_zero, map_zero, map_neg, map_one,
        s, hn, hm]
      ring
    · rw [gkpStepOp_def, hr, hn, hm, pow_zero, one_mul, derivative_mul, derivative_pow]
      simp only [derivative_sub, derivative_X, derivative_one, zero_sub,
        Nat.add_sub_cancel, Nat.cast_zero, map_zero, map_neg, map_one, s, hn, hm]
      push_cast
      simp only [map_add, map_one]
      ring
    · rw [gkpStepOp_def, hr, hn, hm, pow_zero, mul_one, derivative_mul, derivative_pow]
      simp only [derivative_sub, derivative_X, derivative_one,
        Nat.add_sub_cancel, Nat.cast_zero, map_zero, map_neg, map_one, s, hn, hm]
      push_cast
      simp only [map_add, map_one]
      ring
    · rw [gkpStepOp_def, hr, hn, hm, derivative_mul, derivative_mul, derivative_pow, derivative_pow]
      simp only [derivative_sub, derivative_X, derivative_one, zero_sub,
        mul_one, mul_neg, Nat.add_sub_cancel, map_neg, map_one, s, hn, hm]
      push_cast
      simp only [map_add, map_one]
      ring
  · have hsc : s.eval (-1) = -(b - a - 2 * (n : ℝ)) * r.eval (-1) := by
      simp only [s, eval_add, eval_sub, eval_mul, eval_X, eval_C]
      ring
    have hsd : s.eval 1 = (b + a - 2 * (m : ℝ)) * r.eval 1 := by
      simp only [s, eval_add, eval_sub, eval_mul, eval_X, eval_C]
      ring
    have hba1 : 0 < -(b - a - 2 * (n : ℝ)) := by
      have := neg_le_abs a; have : (0 : ℝ) ≤ n := Nat.cast_nonneg _; linarith
    have hba2 : 0 < -(b + a - 2 * (m : ℝ)) := by
      have := le_abs_self a; have : (0 : ℝ) ≤ m := Nat.cast_nonneg _; linarith
    have hprod : s.eval (-1) * s.eval 1 =
        -(-(b - a - 2 * (n : ℝ)) * (-(b + a - 2 * (m : ℝ))) * (r.eval (-1) * r.eval 1)) := by
      rw [hsc, hsd]; ring
    rw [hprod]
    have hpos_rest : 0 < -(b - a - 2 * (n : ℝ)) * (-(b + a - 2 * (m : ℝ))) *
        (r.eval (-1) * r.eval 1) := by
      positivity
    linarith

private lemma step_case_right_one {a b c : ℝ} {p : ℝ[X]} (hab : |a| + b < 0) (hp : p ≠ 0)
    (hc_gt : -1 < c) (hc_lt : c < 1) (hc_zero : p.eval c = 0)
    (hno : ∀ x ∈ Set.Ioo c 1, p.eval x ≠ 0) :
    ∃ s : ℝ[X],
      gkpStepOp a b p =
        (X - C c) ^ (p.rootMultiplicity c - 1) * (C 1 - X) ^ p.rootMultiplicity 1 * s ∧
      s.eval c * s.eval 1 < 0 := by
  obtain ⟨r, hr, hrc, hrd⟩ := exists_factor_two_rootMultiplicity hp hc_lt.ne
  have hn_pos : 0 < p.rootMultiplicity c := (rootMultiplicity_pos hp).mpr hc_zero
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'
  set m := p.rootMultiplicity 1
  have hr_no : ∀ x ∈ Set.Icc c 1, r.eval x ≠ 0 := by
    intro x hx hrx
    rcases eq_or_lt_of_le hx.1 with rfl | hxc
    · exact hrc hrx
    · rcases eq_or_lt_of_le hx.2 with rfl | hxd
      · exact hrd hrx
      · apply hno x ⟨hxc, hxd⟩; rw [hr]; simp [hrx]
  have hr_prod_pos : 0 < r.eval c * r.eval 1 := eval_mul_pos_of_no_root_Icc hc_lt.le hr_no
  set s : ℝ[X] :=
    (1 - X ^ 2) * C ((k + 1 : ℕ) : ℝ) * r -
      (1 + X) * C (m : ℝ) * (X - C c) * r +
      (1 - X ^ 2) * (X - C c) * r.derivative +
      (C a + C b * X) * (X - C c) * r
  refine ⟨s, ?_, ?_⟩
  · rw [hk, Nat.succ_sub_one]
    have hr' : p = (X - C c) ^ (k + 1) * (C 1 - X) ^ m * r := by
      rwa [hk] at hr
    rcases hm : m with _ | l
    · rw [gkpStepOp_def, hr', hm, pow_zero, mul_one, derivative_mul, derivative_pow]
      simp only [derivative_sub, derivative_X, derivative_C, sub_zero,
        Nat.add_sub_cancel, Nat.cast_zero, map_zero, s, hm]
      push_cast
      ring
    · rw [gkpStepOp_def, hr', hm, derivative_mul, derivative_mul, derivative_pow, derivative_pow]
      simp only [derivative_sub, derivative_X, derivative_C, derivative_one, sub_zero, zero_sub,
        mul_one, mul_neg, Nat.add_sub_cancel, s, hm, map_one]
      push_cast
      ring
  · have hsc : s.eval c = (1 - c ^ 2) * ((k + 1 : ℕ) : ℝ) * r.eval c := by
      simp only [s, eval_add, eval_sub, eval_mul, eval_one, eval_pow, eval_X, eval_C]
      ring
    have hsd : s.eval 1 = (b + a - 2 * (m : ℝ)) * (1 - c) * r.eval 1 := by
      simp only [s, eval_add, eval_sub, eval_mul, eval_one, eval_pow, eval_X, eval_C]
      ring
    have hba : 0 < -(b + a - 2 * (m : ℝ)) := by
      have := le_abs_self a; have : (0 : ℝ) ≤ m := Nat.cast_nonneg _; linarith
    have hc1 : 0 < 1 - c := by linarith
    have h1c2 : 0 < 1 - c ^ 2 := by nlinarith
    have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hprod : s.eval c * s.eval 1 =
        -(-(b + a - 2 * (m : ℝ)) * (1 - c) * (1 - c ^ 2) * ((k + 1 : ℕ) : ℝ) *
          (r.eval c * r.eval 1)) := by
      rw [hsc, hsd]; ring
    rw [hprod]
    have hpos_rest : 0 < -(b + a - 2 * (m : ℝ)) * (1 - c) * (1 - c ^ 2) *
        ((k + 1 : ℕ) : ℝ) * (r.eval c * r.eval 1) := by
      positivity
    linarith

private lemma step_case_left_one {a b d : ℝ} {p : ℝ[X]} (hab : |a| + b < 0) (hp : p ≠ 0)
    (hd : 1 < d) (hd_zero : p.eval d = 0) (hno : ∀ x ∈ Set.Ioo 1 d, p.eval x ≠ 0) :
    ∃ s : ℝ[X],
      gkpStepOp a b p =
        (X - C 1) ^ p.rootMultiplicity 1 * (C d - X) ^ (p.rootMultiplicity d - 1) * s ∧
      s.eval 1 * s.eval d < 0 := by
  obtain ⟨r, hr, hrc, hrd⟩ := exists_factor_two_rootMultiplicity hp hd.ne
  have hm_pos : 0 < p.rootMultiplicity d := (rootMultiplicity_pos hp).mpr hd_zero
  obtain ⟨l, hl⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
  set n := p.rootMultiplicity 1
  have hr_no : ∀ x ∈ Set.Icc 1 d, r.eval x ≠ 0 := by
    intro x hx hrx
    rcases eq_or_lt_of_le hx.1 with rfl | hxc
    · exact hrc hrx
    · rcases eq_or_lt_of_le hx.2 with rfl | hxd
      · exact hrd hrx
      · apply hno x ⟨hxc, hxd⟩; rw [hr]; simp [hrx]
  have hr_prod_pos : 0 < r.eval 1 * r.eval d := eval_mul_pos_of_no_root_Icc hd.le hr_no
  set s : ℝ[X] :=
    -(1 + X) * C (n : ℝ) * (C d - X) * r -
      (1 - X ^ 2) * C ((l + 1 : ℕ) : ℝ) * r +
      (1 - X ^ 2) * (C d - X) * r.derivative +
      (C a + C b * X) * (C d - X) * r
  refine ⟨s, ?_, ?_⟩
  · rw [hl, Nat.succ_sub_one]
    have hr' : p = (X - C 1) ^ n * (C d - X) ^ (l + 1) * r := by
      rwa [hl] at hr
    rcases hn : n with _ | k
    · rw [gkpStepOp_def, hr', hn, pow_zero, one_mul, derivative_mul, derivative_pow]
      simp only [derivative_sub, derivative_X, derivative_C, zero_sub,
        Nat.add_sub_cancel, s, hn, Nat.cast_zero, map_zero]
      push_cast
      ring
    · rw [gkpStepOp_def, hr', hn, derivative_mul, derivative_mul, derivative_pow, derivative_pow]
      simp only [derivative_sub, derivative_X, derivative_C, derivative_one, sub_zero, zero_sub,
        mul_one, mul_neg, Nat.add_sub_cancel, s, hn, map_one]
      push_cast
      ring
  · have hsc : s.eval 1 = (b + a - 2 * (n : ℝ)) * (d - 1) * r.eval 1 := by
      simp only [s, eval_add, eval_sub, eval_mul, eval_neg, eval_one, eval_pow, eval_X, eval_C]
      ring
    have hsd : s.eval d = -(1 - d ^ 2) * ((l + 1 : ℕ) : ℝ) * r.eval d := by
      simp only [s, eval_add, eval_sub, eval_mul, eval_neg, eval_one, eval_pow, eval_X, eval_C]
      ring
    have hba : 0 < -(b + a - 2 * (n : ℝ)) := by
      have := le_abs_self a; have : (0 : ℝ) ≤ n := Nat.cast_nonneg _; linarith
    have hd1 : 0 < d - 1 := by linarith
    have h1d2 : 1 - d ^ 2 < 0 := by nlinarith
    have hl_pos : (0 : ℝ) < ((l + 1 : ℕ) : ℝ) := by positivity
    have hprod : s.eval 1 * s.eval d =
        (-(b + a - 2 * (n : ℝ)) * (d - 1) * ((l + 1 : ℕ) : ℝ) * (r.eval 1 * r.eval d)) *
          (1 - d ^ 2) := by
      rw [hsc, hsd]; ring
    rw [hprod]
    exact mul_neg_of_pos_of_neg (by positivity) h1d2

/-- **Lemma 3.2** (`\label{depaq2}`): if `|a| + b < 0` and `c < d` are consecutive elements of
`realZeroSet p ∪ {-1, 1}`, then `gkpStepOp a b p` has an odd number of roots (counted with
multiplicity) in `(c, d)`. -/
theorem odd_roots_gkpStepOp_Ioo_of_consecutive {a b c d : ℝ} {p : ℝ[X]} (hab : |a| + b < 0)
    (hp : p ≠ 0) (hcd : c < d)
    (hc_mem : c ∈ realZeroSet p ∪ {-1, 1}) (hd_mem : d ∈ realZeroSet p ∪ {-1, 1})
    (hno : ∀ x ∈ Set.Ioo c d, x ∉ realZeroSet p ∪ {-1, 1}) :
    Odd (((gkpStepOp a b p).roots.filter (fun x ↦ c < x ∧ x < d)).card) := by
  have hq : gkpStepOp a b p ≠ 0 := gkpStepOp_ne_zero hab hp
  have hno_p : ∀ x ∈ Set.Ioo c d, p.eval x ≠ 0 := fun x hx hpx ↦
    hno x hx (Finset.mem_union_left _ ((mem_realZeroSet_iff hp).mpr hpx))
  have hno_pm1 : ∀ x ∈ Set.Ioo c d, x ≠ -1 ∧ x ≠ 1 := fun x hx ↦
    ⟨fun h ↦ hno x hx (by simp [h]), fun h ↦ hno x hx (by simp [h])⟩
  have hmem_elim : ∀ {z : ℝ}, z ∈ realZeroSet p ∪ {-1, 1} → z = -1 ∨ z = 1 ∨ p.eval z = 0 := by
    intro z hz
    rcases Finset.mem_union.mp hz with hzp | hzpm
    · exact Or.inr (Or.inr ((mem_realZeroSet_iff hp).mp hzp))
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hzpm
      rcases hzpm with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
  have h_extract :
      ∃ s : ℝ[X], (∃ α β : ℕ, gkpStepOp a b p = (X - C c) ^ α * (C d - X) ^ β * s) ∧
        s.eval c * s.eval d < 0 := by
    by_cases hc_m1 : c = -1
    · subst hc_m1
      by_cases hd_p1 : d = 1
      · subst hd_p1
        obtain ⟨s, heq, hsign⟩ := step_case_neg_one_to_one hab hp hno_p
        exact ⟨s, ⟨_, _, heq⟩, hsign⟩
      · have hdp : p.eval d = 0 := by
          rcases hmem_elim hd_mem with h1 | h2 | h3
          · linarith
          · exact absurd h2 hd_p1
          · exact h3
        have hd_lt : d < 1 := by
          by_contra hle; push Not at hle
          exact (hno_pm1 1 ⟨by norm_num, lt_of_le_of_ne hle (Ne.symm hd_p1)⟩).2 rfl
        obtain ⟨s, heq, hsign⟩ := step_case_left_neg_one hab hp hcd hd_lt hdp hno_p
        exact ⟨s, ⟨_, _, heq⟩, hsign⟩
    · by_cases hc_p1 : c = 1
      · subst hc_p1
        have hdp : p.eval d = 0 := by
          rcases hmem_elim hd_mem with h1 | h2 | h3 <;> linarith
        obtain ⟨s, heq, hsign⟩ := step_case_left_one hab hp hcd hdp hno_p
        exact ⟨s, ⟨_, _, heq⟩, hsign⟩
      · have hcp : p.eval c = 0 := by
          rcases hmem_elim hc_mem with h1 | h2 | h3
          · exact absurd h1 hc_m1
          · exact absurd h2 hc_p1
          · exact h3
        by_cases hd_m1 : d = -1
        · subst hd_m1
          obtain ⟨s, heq, hsign⟩ := step_case_right_neg_one hab hp hcd hcp hno_p
          exact ⟨s, ⟨_, _, heq⟩, hsign⟩
        · by_cases hd_p1 : d = 1
          · subst hd_p1
            have hc_gt : -1 < c := by
              by_contra hle; push Not at hle
              exact (hno_pm1 (-1) ⟨lt_of_le_of_ne hle hc_m1, by norm_num⟩).1 rfl
            obtain ⟨s, heq, hsign⟩ := step_case_right_one hab hp hc_gt hcd hcp hno_p
            exact ⟨s, ⟨_, _, heq⟩, hsign⟩
          · have hdp : p.eval d = 0 := by
              rcases hmem_elim hd_mem with h1 | h2 | h3
              · exact absurd h1 hd_m1
              · exact absurd h2 hd_p1
              · exact h3
            obtain ⟨s, heq, hsign⟩ := step_case_interior hp hcd hcp hdp hno_p
              ⟨hc_m1, hc_p1⟩ ⟨hd_m1, hd_p1⟩ hno_pm1
            exact ⟨s, ⟨_, _, heq⟩, hsign⟩
  obtain ⟨s, ⟨α, β, heq⟩, hsign⟩ := h_extract
  rw [filter_roots_Ioo_mul_pow_eq hq heq]
  exact odd_roots_Ioo_of_eval_mul_lt_zero hcd hsign

/-- Corollary of Lemma 3.2: under `|a| + b < 0`, `gkpStepOp a b p` has at least one root in
`(c, d)` for consecutive elements `c < d` of `realZeroSet p ∪ {-1, 1}`. -/
theorem exists_root_gkpStepOp_Ioo_of_consecutive {a b c d : ℝ} {p : ℝ[X]} (hab : |a| + b < 0)
    (hp : p ≠ 0) (hcd : c < d)
    (hc_mem : c ∈ realZeroSet p ∪ {-1, 1}) (hd_mem : d ∈ realZeroSet p ∪ {-1, 1})
    (hno : ∀ x ∈ Set.Ioo c d, x ∉ realZeroSet p ∪ {-1, 1}) :
    ∃ x ∈ Set.Ioo c d, (gkpStepOp a b p).eval x = 0 := by
  have hodd := odd_roots_gkpStepOp_Ioo_of_consecutive hab hp hcd hc_mem hd_mem hno
  have hpos : 0 < ((gkpStepOp a b p).roots.filter (fun x ↦ c < x ∧ x < d)).card := hodd.pos
  obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.mp hpos
  rw [Multiset.mem_filter] at hx
  exact ⟨x, hx.2, (mem_roots (gkpStepOp_ne_zero hab hp)).mp hx.1⟩

end SignChangeAndLemmas

section SplittingAndInterlacing

/-- **Lemma 3.3**: if `p ≠ 0`, `p.Splits`, and `|a| + b < 0`, then `q = gkpStepOp a b p` splits
over `ℝ`, lowers the multiplicity of every zero `c ≠ ±1` of `p` by `1`, preserves the
multiplicities of `-1` and `1`, and has a unique simple zero in `(c, d)` for every pair `c < d` of
consecutive elements of `realZeroSet p ∪ {-1, 1}`. -/
theorem gkpStepOp_splits_and_multiplicities {a b : ℝ} {p : ℝ[X]} (hab : |a| + b < 0)
    (hp : p ≠ 0) (hsp : p.Splits) :
    let q := gkpStepOp a b p
    q.Splits ∧
      (∀ c : ℝ, p.eval c = 0 → c ≠ -1 → c ≠ 1 → q.rootMultiplicity c = p.rootMultiplicity c - 1) ∧
      q.rootMultiplicity (-1) = p.rootMultiplicity (-1) ∧
      q.rootMultiplicity 1 = p.rootMultiplicity 1 ∧
      (∀ c d : ℝ, c < d → c ∈ realZeroSet p ∪ {-1, 1} → d ∈ realZeroSet p ∪ {-1, 1} →
        (∀ x ∈ Set.Ioo c d, x ∉ realZeroSet p ∪ {-1, 1}) →
        (q.roots.filter (fun x ↦ c < x ∧ x < d)).card = 1) := by
  dsimp only
  set q := gkpStepOp a b p
  have hq : q ≠ 0 := gkpStepOp_ne_zero hab hp
  have hq_deg : q.natDegree = p.natDegree + 1 := natDegree_gkpStepOp hab hp
  set S : Finset ℝ := realZeroSet p ∪ {-1, 1}
  set Z₀ : Finset ℝ := realZeroSet p \ {-1, 1}
  have hm1_ne_p1 : (-1 : ℝ) ≠ 1 := by norm_num
  have hS_decomp : S = Z₀ ∪ {-1, 1} := by
    ext x; simp [S, Z₀]
  have hS_disj : Disjoint Z₀ {-1, 1} := disjoint_sdiff_self_left
  have hS_card : S.card = Z₀.card + 2 := by
    rw [hS_decomp, Finset.card_union_of_disjoint hS_disj,
      Finset.card_pair hm1_ne_p1]
  set M := S.card
  set emb : Fin M ↪o ℝ := S.orderEmbOfFin rfl
  let c_i (i : Fin (M - 1)) : ℝ := emb ⟨i.1, by omega⟩
  let d_i (i : Fin (M - 1)) : ℝ := emb ⟨i.1 + 1, by omega⟩
  have hc_lt_d : ∀ i : Fin (M - 1), c_i i < d_i i := fun i ↦
    emb.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.1))
  have hc_mem : ∀ i : Fin (M - 1), c_i i ∈ S := fun i ↦ orderEmbOfFin_mem S rfl _
  have hd_mem : ∀ i : Fin (M - 1), d_i i ∈ S := fun i ↦ orderEmbOfFin_mem S rfl _
  have hno_S : ∀ (i : Fin (M - 1)) (x : ℝ), x ∈ Set.Ioo (c_i i) (d_i i) → x ∉ S := by
    intro i x hx hxS
    have hmem_range : x ∈ Set.range emb := by rw [range_orderEmbOfFin]; exact hxS
    obtain ⟨k, rfl⟩ := hmem_range
    have hk1 : i.1 < k.1 := Fin.mk_lt_mk.mp (emb.lt_iff_lt.mp hx.1)
    have hk2 : k.1 < i.1 + 1 := Fin.mk_lt_mk.mp (emb.lt_iff_lt.mp hx.2)
    omega
  have h_int_ge1 : ∀ i : Fin (M - 1),
      1 ≤ (q.roots.filter (fun x ↦ c_i i < x ∧ x < d_i i)).card := by
    intro i
    exact (odd_roots_gkpStepOp_Ioo_of_consecutive hab hp (hc_lt_d i)
      (hc_mem i) (hd_mem i) (hno_S i)).pos
  -- Bound roots of `q` outside `S` from below by the sum over consecutive intervals
  have h_disj_intervals : ∀ i j : Fin (M - 1), i ≠ j →
      Disjoint (Set.Ioo (c_i i) (d_i i)) (Set.Ioo (c_i j) (d_i j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hxi hxj
    rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
    · have hle : d_i i ≤ c_i j := emb.monotone (Fin.mk_le_mk.mpr (by omega))
      linarith [hxi.2, hxj.1]
    · exact hij (Fin.ext heq)
    · have hle : d_i j ≤ c_i i := emb.monotone (Fin.mk_le_mk.mpr (by omega))
      linarith [hxj.2, hxi.1]
  have h_outside_ge :
      ∑ i : Fin (M - 1), (q.roots.filter (fun x ↦ c_i i < x ∧ x < d_i i)).card ≤
        (q.roots.filter (fun x ↦ x ∉ S)).card := by
    have h_card_aux : ∀ U : Finset (Fin (M - 1)),
        ∑ i ∈ U, (q.roots.filter (fun x ↦ c_i i < x ∧ x < d_i i)).card =
          (q.roots.filter (fun x ↦ ∃ i ∈ U, c_i i < x ∧ x < d_i i)).card := by
      intro U
      induction U using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, ih]
        have hsplit : q.roots.filter (fun x ↦ ∃ i ∈ insert a s, c_i i < x ∧ x < d_i i) =
            q.roots.filter (fun x ↦ c_i a < x ∧ x < d_i a) +
              q.roots.filter (fun x ↦ ∃ i ∈ s, c_i i < x ∧ x < d_i i) := by
          ext x
          simp only [Multiset.count_add, Multiset.count_filter, Finset.mem_insert,
            exists_eq_or_imp]
          by_cases ha_x : c_i a < x ∧ x < d_i a <;> by_cases hs_x : ∃ i ∈ s, c_i i < x ∧ x < d_i i
          · rcases hs_x with ⟨i, his, hxi⟩
            exact False.elim
              (Set.disjoint_left.mp (h_disj_intervals a i (fun h ↦ ha (h ▸ his))) ha_x hxi)
          · simp [ha_x, hs_x]
          · simp [ha_x, hs_x]
          · simp [ha_x, hs_x]
        rw [hsplit, Multiset.card_add]
    rw [h_card_aux Finset.univ]
    refine Multiset.card_le_card (Multiset.le_iff_count.mpr fun x ↦ ?_)
    simp only [Multiset.count_filter]
    by_cases h1 : ∃ i, c_i i < x ∧ x < d_i i <;> by_cases h2 : x ∉ S
    · simp [h1, h2]
    · rcases h1 with ⟨i, hi⟩
      exact False.elim (hno_S i x hi (by simpa using h2))
    · simp [h1, h2]
    · simp [h1, h2]
  -- Lower bounds on `S`
  have hZ₀_ge : ∀ x ∈ Z₀, p.rootMultiplicity x - 1 ≤ q.rootMultiplicity x := fun x _ ↦
    rootMultiplicity_sub_one_le_gkpStepOp a b hq x
  have hm1_ge : p.rootMultiplicity (-1) ≤ q.rootMultiplicity (-1) :=
    rootMultiplicity_le_gkpStepOp_of_eq_pm_one a b hq (Or.inl rfl)
  have hp1_ge : p.rootMultiplicity 1 ≤ q.rootMultiplicity 1 :=
    rootMultiplicity_le_gkpStepOp_of_eq_pm_one a b hq (Or.inr rfl)
  -- Sum identity for `p`
  have hp_sum : ∑ x ∈ S, p.rootMultiplicity x = p.natDegree := by
    have hsub : realZeroSet p ⊆ S := Finset.subset_union_left
    rw [← Finset.sum_subset hsub (fun x _ hx_not ↦ by
      rw [realZeroSet_def, Multiset.mem_toFinset] at hx_not
      simp [← count_roots, Multiset.count_eq_zero.mpr hx_not])]
    have hcount_sum : ∑ x ∈ realZeroSet p, p.rootMultiplicity x = p.roots.card := by
      simp_rw [← count_roots, realZeroSet_def]
      exact Multiset.toFinset_sum_count_eq p.roots
    rw [hcount_sum, ← splits_iff_card_roots]
    exact hsp
  have hS_sum_p : ∑ x ∈ S, p.rootMultiplicity x =
      (∑ x ∈ Z₀, p.rootMultiplicity x) + p.rootMultiplicity (-1) + p.rootMultiplicity 1 := by
    rw [hS_decomp, Finset.sum_union hS_disj, Finset.sum_pair hm1_ne_p1, add_assoc]
  have hS_sum_q : (q.roots.filter (fun x ↦ x ∈ S)).card =
      (∑ x ∈ Z₀, q.rootMultiplicity x) + q.rootMultiplicity (-1) + q.rootMultiplicity 1 := by
    have hcount_sum : (q.roots.filter (fun x ↦ x ∈ S)).card = ∑ x ∈ S, q.rootMultiplicity x := by
      simp_rw [← count_roots]
      induction S using Finset.induction_on with
      | empty => simp
      | @insert y T hy ih =>
        rw [Finset.sum_insert hy, ← ih]
        have hsplit : q.roots.filter (fun x ↦ x ∈ insert y T) =
            Multiset.replicate (q.roots.count y) y + q.roots.filter (fun x ↦ x ∈ T) := by
          ext z
          simp only [Multiset.count_add, Multiset.count_filter, Multiset.count_replicate,
            Finset.mem_insert]
          by_cases hzy : z = y
          · subst hzy; simp [hy]
          · simp [hzy, Ne.symm hzy]
        rw [hsplit, Multiset.card_add, Multiset.card_replicate]
    rw [hcount_sum, hS_decomp, Finset.sum_union hS_disj, Finset.sum_pair hm1_ne_p1, add_assoc]
  have hZ₀_sum_rel :
      (∑ x ∈ Z₀, (p.rootMultiplicity x - 1)) + Z₀.card = ∑ x ∈ Z₀, p.rootMultiplicity x := by
    have h1 : ∀ x ∈ Z₀, (p.rootMultiplicity x - 1) + 1 = p.rootMultiplicity x := by
      intro x hx
      have hx_root : p.eval x = 0 := (mem_realZeroSet_iff hp).mp (Finset.mem_sdiff.mp hx).1
      have hpos : 0 < p.rootMultiplicity x := (rootMultiplicity_pos hp).mpr hx_root
      omega
    calc (∑ x ∈ Z₀, (p.rootMultiplicity x - 1)) + Z₀.card
        = ∑ x ∈ Z₀, ((p.rootMultiplicity x - 1) + 1) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
      _ = ∑ x ∈ Z₀, p.rootMultiplicity x := Finset.sum_congr rfl h1
  -- Combine into pigeonhole equality
  have hq_total : q.roots.card =
      (q.roots.filter (fun x ↦ x ∈ S)).card + (q.roots.filter (fun x ↦ x ∉ S)).card := by
    rw [← Multiset.card_add, Multiset.filter_add_not]
  have h_sum_int_ge : M - 1 ≤ ∑ i : Fin (M - 1),
      (q.roots.filter (fun x ↦ c_i i < x ∧ x < d_i i)).card := by
    calc M - 1 = ∑ _i : Fin (M - 1), 1 := by simp
      _ ≤ _ := Finset.sum_le_sum (fun i _ ↦ h_int_ge1 i)
  have hZ₀_sum_le : ∑ x ∈ Z₀, (p.rootMultiplicity x - 1) ≤ ∑ x ∈ Z₀, q.rootMultiplicity x :=
    Finset.sum_le_sum hZ₀_ge
  have hq_card_le : q.roots.card ≤ q.natDegree := card_roots' q
  have h_pigeonhole : q.roots.card = q.natDegree ∧
      (∑ x ∈ Z₀, q.rootMultiplicity x = ∑ x ∈ Z₀, (p.rootMultiplicity x - 1)) ∧
      q.rootMultiplicity (-1) = p.rootMultiplicity (-1) ∧
      q.rootMultiplicity 1 = p.rootMultiplicity 1 ∧
      (∀ i : Fin (M - 1), (q.roots.filter (fun x ↦ c_i i < x ∧ x < d_i i)).card = 1) := by
    have hall_eq :
        (∑ x ∈ Z₀, q.rootMultiplicity x) + q.rootMultiplicity (-1) + q.rootMultiplicity 1 +
          (∑ i : Fin (M - 1), (q.roots.filter (fun x ↦ c_i i < x ∧ x < d_i i)).card) =
        (∑ x ∈ Z₀, (p.rootMultiplicity x - 1)) + p.rootMultiplicity (-1) + p.rootMultiplicity 1 +
          (M - 1) := by
      omega
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    intro i
    by_contra hne1
    have hgt1 : 2 ≤ (q.roots.filter (fun x ↦ c_i i < x ∧ x < d_i i)).card := by
      have := h_int_ge1 i; omega
    have hsum_gt : M - 1 < ∑ j : Fin (M - 1),
        (q.roots.filter (fun x ↦ c_i j < x ∧ x < d_i j)).card := by
      calc M - 1 = ∑ _j : Fin (M - 1), 1 := by simp
        _ < ∑ j : Fin (M - 1), (q.roots.filter (fun x ↦ c_i j < x ∧ x < d_i j)).card := by
          refine Finset.sum_lt_sum (fun j _ ↦ h_int_ge1 j) ⟨i, Finset.mem_univ i, by omega⟩
    omega
  obtain ⟨hq_card_eq, hZ₀_sum_eq, hm1_eq, hp1_eq, hint_eq1⟩ := h_pigeonhole
  refine ⟨splits_iff_card_roots.mpr hq_card_eq, ?_, hm1_eq, hp1_eq, ?_⟩
  · intro c hcp hcm1 hcp1
    have hcZ₀ : c ∈ Z₀ := Finset.mem_sdiff.mpr
      ⟨(mem_realZeroSet_iff hp).mpr hcp, by simp [hcm1, hcp1]⟩
    by_contra hne
    have hgt : p.rootMultiplicity c - 1 < q.rootMultiplicity c :=
      lt_of_le_of_ne (hZ₀_ge c hcZ₀) (Ne.symm hne)
    have hsum_gt : ∑ x ∈ Z₀, (p.rootMultiplicity x - 1) < ∑ x ∈ Z₀, q.rootMultiplicity x :=
      Finset.sum_lt_sum hZ₀_ge ⟨c, hcZ₀, hgt⟩
    omega
  · intro c d hcd hcS hdS hnoS
    have hrc : c ∈ Set.range emb := by rw [range_orderEmbOfFin]; exact hcS
    have hrd : d ∈ Set.range emb := by rw [range_orderEmbOfFin]; exact hdS
    obtain ⟨i₁, rfl⟩ := hrc
    obtain ⟨i₂, rfl⟩ := hrd
    have hi12 : i₁.1 < i₂.1 := Fin.mk_lt_mk.mp (emb.lt_iff_lt.mp hcd)
    have hi2_eq : i₂.1 = i₁.1 + 1 := by
      by_contra hne
      have hgt : i₁.1 + 1 < i₂.1 := by omega
      let mid := emb ⟨i₁.1 + 1, by omega⟩
      have hmid_gt : emb i₁ < mid := emb.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i₁.1))
      have hmid_lt : mid < emb i₂ := emb.strictMono (Fin.mk_lt_mk.mpr hgt)
      exact hnoS mid ⟨hmid_gt, hmid_lt⟩ (orderEmbOfFin_mem S rfl _)
    let i : Fin (M - 1) := ⟨i₁.1, by omega⟩
    have hc_eq : c_i i = emb i₁ := rfl
    have hd_eq : d_i i = emb i₂ := congrArg emb (Fin.ext hi2_eq.symm)
    rw [← hc_eq, ← hd_eq]
    exact hint_eq1 i

/-- **Lemma 3.4** (`\label{depaq}`): if `|a| + b < 0` and all zeros of `p` are real, simple, and
lie in `(-1, 1)`, then all zeros of `gkpStepOp a b p` are real, simple, lie in `(-1, 1)`, and
interlace the zeros of `p`. -/
theorem gkpStepOp_allRealSimpleZeros_Ioo_interlaces {a b : ℝ} {p : ℝ[X]} (hab : |a| + b < 0)
    (hp_simple : AllRealSimpleZeros p) (hp_Ioo : ∀ x ∈ realZeroSet p, x ∈ Set.Ioo (-1) 1) :
    let q := gkpStepOp a b p
    AllRealSimpleZeros q ∧ (∀ x ∈ realZeroSet q, x ∈ Set.Ioo (-1) 1) ∧
      Interlaces (realZeroSet q) (realZeroSet p) := by
  dsimp only
  set q := gkpStepOp a b p
  have ⟨hp, hsp, _⟩ := hp_simple
  have hq : q ≠ 0 := gkpStepOp_ne_zero hab hp
  have hq_deg : q.natDegree = p.natDegree + 1 := natDegree_gkpStepOp hab hp
  have hp_card : (realZeroSet p).card = p.natDegree :=
    (allRealSimpleZeros_iff_card_eq_natDegree.mp hp_simple).2
  set n := p.natDegree
  set z : Fin n ↪o ℝ := (realZeroSet p).orderEmbOfFin hp_card
  -- Construct the sorted fence `-1 = w_0 < z_0 < z_1 < ... < z_{n-1} < 1 = w_{n+1}`
  let w : Fin (n + 2) → ℝ := fun k ↦
    if hk0 : k.1 = 0 then -1
    else if hkn : k.1 ≤ n then z ⟨k.1 - 1, by omega⟩
    else 1
  have hw_strict : StrictMono w := by
    intro i j hij
    have hij' : i.1 < j.1 := hij
    rcases eq_or_ne i.1 0 with hi0 | hi0
    · simp only [w, hi0, ↓reduceDIte]
      have hj0 : j.1 ≠ 0 := by omega
      simp only [hj0, ↓reduceDIte]
      split_ifs with hjn
      · exact (hp_Ioo _ (orderEmbOfFin_mem _ _ _)).1
      · norm_num
    · have hj0 : j.1 ≠ 0 := by omega
      simp only [w, hi0, hj0, ↓reduceDIte]
      split_ifs with hin hjn hjn
      · exact z.strictMono (Fin.mk_lt_mk.mpr (by omega))
      · exact (hp_Ioo _ (orderEmbOfFin_mem _ _ _)).2
      · omega
      · omega
  have hw_mem_S : ∀ k : Fin (n + 2), w k ∈ realZeroSet p ∪ {-1, 1} := by
    intro k
    dsimp only [w]
    split_ifs
    · simp
    · exact Finset.mem_union_left _ (orderEmbOfFin_mem _ _ _)
    · simp
  have hS_mem_range : ∀ x ∈ realZeroSet p ∪ {-1, 1}, x ∈ Set.range w := by
    intro x hx
    rcases Finset.mem_union.mp hx with hxp | hxpm
    · have hmem : x ∈ Set.range z := by rw [range_orderEmbOfFin]; exact hxp
      obtain ⟨i, rfl⟩ := hmem
      refine ⟨⟨i.1 + 1, by omega⟩, ?_⟩
      simp [w]
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hxpm
      rcases hxpm with rfl | rfl
      · exact ⟨⟨0, by omega⟩, by simp [w]⟩
      · refine ⟨⟨n + 1, by omega⟩, ?_⟩
        have hn2 : ¬(n + 1 ≤ n) := by omega
        simp [w, hn2]
  have hno_w : ∀ (k : Fin (n + 1)) (x : ℝ),
      x ∈ Set.Ioo (w ⟨k.1, by omega⟩) (w ⟨k.1 + 1, by omega⟩) →
      x ∉ realZeroSet p ∪ {-1, 1} := by
    intro k x hx hxS
    obtain ⟨m, rfl⟩ := hS_mem_range x hxS
    have hm1 : k.1 < m.1 := hw_strict.lt_iff_lt.mp hx.1
    have hm2 : m.1 < k.1 + 1 := hw_strict.lt_iff_lt.mp hx.2
    omega
  obtain ⟨_, _, _, _, h_unique⟩ := gkpStepOp_splits_and_multiplicities hab hp hsp
  have h_exists_u : ∀ k : Fin (n + 1),
      ∃ u : ℝ, u ∈ realZeroSet q ∧ w ⟨k.1, by omega⟩ < u ∧ u < w ⟨k.1 + 1, by omega⟩ := by
    intro k
    have hlt : w ⟨k.1, by omega⟩ < w ⟨k.1 + 1, by omega⟩ :=
      hw_strict (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k.1))
    have hcard1 :
        (q.roots.filter (fun x ↦ w ⟨k.1, by omega⟩ < x ∧ x < w ⟨k.1 + 1, by omega⟩)).card = 1 :=
      h_unique (w ⟨k.1, by omega⟩) (w ⟨k.1 + 1, by omega⟩) hlt
        (hw_mem_S _) (hw_mem_S _) (hno_w k)
    have hpos1 :
        0 < (q.roots.filter (fun x ↦ w ⟨k.1, by omega⟩ < x ∧ x < w ⟨k.1 + 1, by omega⟩)).card := by
      rw [hcard1]; exact zero_lt_one
    obtain ⟨u, hu⟩ := Multiset.card_pos_iff_exists_mem.mp hpos1
    rw [Multiset.mem_filter] at hu
    refine ⟨u, ?_, hu.2.1, hu.2.2⟩
    rw [realZeroSet_def, Multiset.mem_toFinset]
    exact hu.1
  choose u hu_mem hu_gt hu_lt using h_exists_u
  have hu_strict : StrictMono u := by
    intro i j hij
    have hij' : i.1 < j.1 := hij
    have hle : w ⟨i.1 + 1, by omega⟩ ≤ w ⟨j.1, by omega⟩ :=
      hw_strict.monotone (Fin.mk_le_mk.mpr (by omega))
    linarith [hu_lt i, hu_gt j]
  let u_emb : Fin (n + 1) ↪o ℝ := OrderEmbedding.ofStrictMono u hu_strict
  have hu_sub : Finset.univ.image u_emb ⊆ realZeroSet q := by
    intro x hx
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
    exact hu_mem k
  have hq_card_ge : n + 1 ≤ (realZeroSet q).card := by
    calc n + 1 = (Finset.univ : Finset (Fin (n + 1))).card := by simp
      _ = (Finset.univ.image u_emb).card := (Finset.card_image_of_injective _ u_emb.injective).symm
      _ ≤ (realZeroSet q).card := Finset.card_le_card hu_sub
  have hq_card_le : (realZeroSet q).card ≤ n + 1 := by
    calc (realZeroSet q).card ≤ q.roots.card := Multiset.toFinset_card_le _
      _ ≤ q.natDegree := card_roots' q
      _ = n + 1 := hq_deg
  have hq_card_eq : (realZeroSet q).card = n + 1 := le_antisymm hq_card_le hq_card_ge
  have hq_eq_image : realZeroSet q = Finset.univ.image u_emb :=
    (Finset.eq_of_subset_of_card_le hu_sub (by
      rw [Finset.card_image_of_injective _ u_emb.injective, Finset.card_univ, Fintype.card_fin]
      omega)).symm
  have hq_simple : AllRealSimpleZeros q :=
    allRealSimpleZeros_iff_card_eq_natDegree.mpr ⟨hq, hq_card_eq.trans hq_deg.symm⟩
  have hq_Ioo : ∀ x ∈ realZeroSet q, x ∈ Set.Ioo (-1) 1 := by
    intro x hx
    rw [hq_eq_image] at hx
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
    have hlow : -1 ≤ w ⟨k.1, by omega⟩ := by
      have : w ⟨0, by omega⟩ ≤ w ⟨k.1, by omega⟩ :=
        hw_strict.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))
      simpa [w] using this
    have hhigh : w ⟨k.1 + 1, by omega⟩ ≤ 1 := by
      have : w ⟨k.1 + 1, by omega⟩ ≤ w ⟨n + 1, by omega⟩ :=
        hw_strict.monotone (Fin.mk_le_mk.mpr (by omega))
      have hn2 : ¬(n + 1 ≤ n) := by omega
      simpa [w, hn2] using this
    exact ⟨lt_of_le_of_lt hlow (hu_gt k), lt_of_lt_of_le (hu_lt k) hhigh⟩
  -- Identify `orderEmbOfFin` of `realZeroSet q` with `u_emb`
  have hq_emb_eq : ∀ k : Fin (realZeroSet q).card,
      (realZeroSet q).orderEmbOfFin rfl k = u_emb ⟨k.1, by omega⟩ := by
    have hfn : (fun k : Fin (realZeroSet q).card ↦ u_emb ⟨k.1, by omega⟩) =
        (realZeroSet q).orderEmbOfFin rfl :=
      Finset.orderEmbOfFin_unique rfl (fun k ↦ hu_mem _)
        (fun i j hij ↦ u_emb.strictMono (Fin.mk_lt_mk.mpr hij))
    exact fun k ↦ (congrFun hfn k).symm
  have hp_emb_eq : ∀ i : Fin (realZeroSet p).card,
      (realZeroSet p).orderEmbOfFin rfl i = z ⟨i.1, by omega⟩ := by
    have hfn : (fun i : Fin (realZeroSet p).card ↦ z ⟨i.1, by omega⟩) =
        (realZeroSet p).orderEmbOfFin rfl :=
      Finset.orderEmbOfFin_unique rfl (fun i ↦ orderEmbOfFin_mem _ _ _)
        (fun i j hij ↦ z.strictMono (Fin.mk_lt_mk.mpr hij))
    exact fun i ↦ (congrFun hfn i).symm
  have hw_succ_eq_z : ∀ (k : ℕ) (hk : k < n), w ⟨k + 1, by omega⟩ = z ⟨k, hk⟩ := by
    intro k hk
    have h1 : k + 1 ≠ 0 := by omega
    have h2 : k + 1 ≤ n := by omega
    simp only [w, h1, h2, ↓reduceDIte, Nat.add_sub_cancel]
  have h_interlaces : Interlaces (realZeroSet q) (realZeroSet p) := by
    refine ⟨Or.inr (by omega), ?_, ?_⟩
    · intro i
      rw [hq_emb_eq, hp_emb_eq, ← hw_succ_eq_z i.1 (by omega)]
      exact hu_lt ⟨i.1, by omega⟩
    · intro i
      rw [hp_emb_eq, hq_emb_eq, ← hw_succ_eq_z i.1 (by omega)]
      exact hu_gt ⟨i.1 + 1, by omega⟩
  exact ⟨hq_simple, hq_Ioo, h_interlaces⟩

/-- **Theorem 1.1** (`\label{ptci}`): if `|φ n| + ψ n < 0` for every `n ≥ 1`, then for every
`n ≥ 1` all zeros of `gkpSeq φ ψ n` are real, simple, and lie in `(-1, 1)`, and for every
`n : ℕ` the zeros of `gkpSeq φ ψ (n + 1)` interlace the zeros of `gkpSeq φ ψ n`. -/
theorem gkpSeq_allRealSimpleZeros_Ioo_interlaces {φ ψ : ℕ → ℝ}
    (h : ∀ n ≥ 1, |φ n| + ψ n < 0) :
    (∀ n ≥ 1, AllRealSimpleZeros (gkpSeq φ ψ n) ∧
      ∀ x ∈ realZeroSet (gkpSeq φ ψ n), x ∈ Set.Ioo (-1) 1) ∧
    (∀ n : ℕ, Interlaces (realZeroSet (gkpSeq φ ψ (n + 1))) (realZeroSet (gkpSeq φ ψ n))) := by
  have h1 : AllRealSimpleZeros (gkpSeq φ ψ 1) ∧
      ∀ x ∈ realZeroSet (gkpSeq φ ψ 1), x ∈ Set.Ioo (-1) 1 := by
    have h1_lt : |φ 1| + ψ 1 < 0 := h 1 le_rfl
    have habs : 0 ≤ |φ 1| := abs_nonneg (φ 1)
    have hψ1_neg : ψ 1 < 0 := by linarith
    have hψ1_ne : ψ 1 ≠ 0 := hψ1_neg.ne
    have hs1 : gkpSeq φ ψ 1 = C (ψ 1) * (X - C (-(φ 1 / ψ 1))) := by
      simp only [gkpSeq_succ, gkpSeq_zero, derivative_one, mul_zero, zero_add, mul_one]
      ext k
      rcases k with _ | _ | k
      · simp; field_simp [hψ1_ne]
      · simp
      · simp [coeff_X]
    have hs1_ne : gkpSeq φ ψ 1 ≠ 0 := by
      rw [hs1]
      exact mul_ne_zero (C_ne_zero.mpr hψ1_ne) (X_sub_C_ne_zero _)
    have hroots1 : (gkpSeq φ ψ 1).roots = {-(φ 1 / ψ 1)} := by
      rw [hs1, roots_C_mul _ hψ1_ne, roots_X_sub_C]
    have hset1 : realZeroSet (gkpSeq φ ψ 1) = {-(φ 1 / ψ 1)} := by
      rw [realZeroSet_def, hroots1]
      simp
    have hdeg1 : (gkpSeq φ ψ 1).natDegree = 1 :=
      natDegree_gkpSeq_of_abs_add_lt h 1
    have hsimple1 : AllRealSimpleZeros (gkpSeq φ ψ 1) :=
      allRealSimpleZeros_iff_card_eq_natDegree.mpr
        ⟨hs1_ne, by rw [hset1, hdeg1, Finset.card_singleton]⟩
    have hroot_Ioo : -(φ 1 / ψ 1) ∈ Set.Ioo (-1) 1 := by
      have hle1 : -|φ 1| ≤ φ 1 := neg_abs_le (φ 1)
      have hle2 : φ 1 ≤ |φ 1| := le_abs_self (φ 1)
      have hsum_neg : φ 1 + ψ 1 < 0 := by linarith
      have hdiff_neg : -φ 1 + ψ 1 < 0 := by linarith
      rw [Set.mem_Ioo]
      constructor
      · rw [neg_lt_neg_iff, div_lt_one_of_neg hψ1_neg]
        linarith
      · rw [← neg_div, div_lt_one_of_neg hψ1_neg]
        linarith
    refine ⟨hsimple1, ?_⟩
    intro x hx
    rw [hset1, Finset.mem_singleton] at hx
    rwa [hx]
  have h_ind : ∀ n ≥ 1, (AllRealSimpleZeros (gkpSeq φ ψ n) ∧
      ∀ x ∈ realZeroSet (gkpSeq φ ψ n), x ∈ Set.Ioo (-1) 1) ∧
      Interlaces (realZeroSet (gkpSeq φ ψ (n + 1))) (realZeroSet (gkpSeq φ ψ n)) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      exact ⟨h1, (gkpStepOp_allRealSimpleZeros_Ioo_interlaces (h 2 (by omega)) h1.1 h1.2).2.2⟩
    | succ m hm ih =>
      have hm1 := gkpStepOp_allRealSimpleZeros_Ioo_interlaces (h (m + 1) (by omega)) ih.1.1 ih.1.2
      have hm2 := gkpStepOp_allRealSimpleZeros_Ioo_interlaces (h (m + 2) (by omega)) hm1.1 hm1.2.1
      exact ⟨⟨hm1.1, hm1.2.1⟩, hm2.2.2⟩
  refine ⟨fun n hn ↦ (h_ind n hn).1, ?_⟩
  intro n
  rcases n with _ | m
  · have hset0 : realZeroSet (gkpSeq φ ψ 0) = ∅ := by simp [realZeroSet_def]
    have hcard1 : (realZeroSet (gkpSeq φ ψ 1)).card = 1 := by
      have := (allRealSimpleZeros_iff_card_eq_natDegree.mp h1.1).2
      rw [natDegree_gkpSeq_of_abs_add_lt h 1] at this
      exact this
    obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hcard1
    rw [hset0, hr]
    exact interlaces_singleton_empty r
  · exact (h_ind (m + 1) (by omega)).2

end SplittingAndInterlacing

end Papers.arxiv_2607_06578
