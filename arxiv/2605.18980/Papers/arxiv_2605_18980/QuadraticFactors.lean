module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jose Abel Castellanos-Joo, Deepak Kapur,
   "Computing Certificates in Archimedean Univariate Saturated Quadratic Modules",
   arXiv:2605.18980 (v1), https://arxiv.org/abs/2605.18980. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Order.QuadraticModule.Basic
public import PaperLib.FieldTheory.IsRealClosed.Basic
public import PaperLib.Optimization.SumOfSquares.UnivariateBasicLemma
public import Papers.arxiv_2605_18980.Defs

import PaperLib.FieldTheory.IsRealClosed.Polynomial
import Papers.arxiv_2605_18980.Compactification
import Papers.arxiv_2605_18980.NaturalProducts
import Papers.arxiv_2605_18980.RedundantIntervals
import TauCeti.Algebra.Polynomial.Eval.OneSided
import TauCeti.Algebra.Polynomial.RealClosed.Sign
import TauCeti.FieldTheory.RealClosure.AbstractRolle
import TauCeti.FieldTheory.RealClosure.IVT

/-!
# Quadratic Factor Splitting and Ordered-Root Certificate Lemma (Appendix C and Section 4.5.2)

Formalization of the quadratic factor splitting lemmas from Appendix C and Section 4.5.2 of
`arXiv:2605.18980v1`:

1. `splitting_lemma_convex_sum_sq` (Appendix C, `Lemma sec:splitting-step-7`, `main.tex:2517-2618`):
   convex combination of `(X - a)(X - b)^m` and `(X - c)^m(X - d)` equals `q * (X - a)(X - d) + 1`
   with `IsSumSq q`.
2. `quadratic_factor_crossed_roots_mem` (`Lemma sec:splitting-step-5`,
   `main.tex:1618-1626, 2620-2736`): crossed-root quadratic factor membership in `QM(G_fix)`.
3. `quadratic_factor_ordered_roots_mem_of_disjoint` (Repaired `Lemma sec:cert-quadr-fact`,
   `main.tex:1630-1638, 2738-2769`): ordered-root quadratic factor membership in `QM(G)` when
   `Disjoint (uniBasicClosedSet G) (Set.Ioo b_i a₁)`.
-/

public section

namespace Papers.arxiv_2605_18980

open Polynomial Set

/-! ### Private Algebraic and Order Helpers -/

section Helpers

private lemma qm_le_of_subset {R : Type*} [CommRing R] {G₁ G₂ : Set R}
    (h : G₁ ⊆ (AddSubmonoid.quadraticModuleClosure G₂ : Set R)) :
    AddSubmonoid.quadraticModuleClosure G₁ ≤ AddSubmonoid.quadraticModuleClosure G₂ :=
  (AddSubmonoid.quadraticModuleClosure_le_iff
    (AddSubmonoid.isQuadraticModule_quadraticModuleClosure G₂)).mpr h

private lemma isSumSq_C_of_nonneg {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [IsRealClosed K] {c : K} (hc : 0 ≤ c) : IsSumSq (C c : K[X]) := by
  obtain ⟨r, hr⟩ := IsSquare.of_nonneg hc
  exact (show C c = C r * C r by rw [← C_mul, ← hr]) ▸ IsSquare.isSumSq ⟨C r, rfl⟩

private lemma isSumSq_even_pow {K : Type*} [CommRing K] {n : ℕ} (hn : Even n) (p : K[X]) :
    IsSumSq (p ^ n) := by
  obtain ⟨k, rfl⟩ := hn
  rw [← two_mul, mul_comm 2 k, pow_mul]
  exact (IsSquare.sq (p ^ k)).isSumSq

private lemma odd_pow_neg {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    {n : ℕ} (hn : Odd n) {x : K} (hx : x < 0) : x ^ n < 0 := by
  rw [show x = -(-x) by ring, hn.neg_pow, neg_lt_zero]
  exact pow_pos (neg_pos.mpr hx) n

private lemma eval_nonneg_of_forall_ne_two {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {q : K[X]} {a d : K}
    (hq : ∀ x : K, x ≠ a → x ≠ d → 0 ≤ q.eval x) : ∀ x : K, 0 ≤ q.eval x := by
  intro x
  by_contra! hlt
  obtain ⟨_, u, _, hxu, _, hR⟩ := q.exists_derivSignLeft_derivSignRight x
  have hqx_sign : q.derivSignRight x = -1 := by
    rw [derivSignRight_eq_sign_eval q hlt.ne, sign_neg hlt]
  have hchoose : ∃ y ∈ Set.Ioo x u, y ≠ a ∧ y ≠ d := by
    obtain ⟨y₁, hy₁_l, hy₁_r⟩ := exists_between hxu
    by_cases hy₁a : y₁ = a
    · obtain ⟨y₂, hy₂_l, hy₂_r⟩ := exists_between (show x < y₁ from hy₁_l)
      by_cases hy₂d : y₂ = d
      · obtain ⟨y₃, hy₃_l, hy₃_r⟩ := exists_between hy₂_l
        exact ⟨y₃, ⟨hy₃_l, hy₃_r.trans (hy₂_r.trans hy₁_r)⟩, by linarith, by linarith⟩
      · exact ⟨y₂, ⟨hy₂_l, hy₂_r.trans hy₁_r⟩, by linarith, hy₂d⟩
    · by_cases hy₁d : y₁ = d
      · obtain ⟨y₂, hy₂_l, hy₂_r⟩ := exists_between (show x < y₁ from hy₁_l)
        by_cases hy₂a : y₂ = a
        · obtain ⟨y₃, hy₃_l, hy₃_r⟩ := exists_between hy₂_l
          exact ⟨y₃, ⟨hy₃_l, hy₃_r.trans (hy₂_r.trans hy₁_r)⟩, by linarith, by linarith⟩
        · exact ⟨y₂, ⟨hy₂_l, hy₂_r.trans hy₁_r⟩, hy₂a, by linarith⟩
      · exact ⟨y₁, ⟨hy₁_l, hy₁_r⟩, hy₁a, hy₁d⟩
  obtain ⟨y, hy_mem, hya, hyd⟩ := hchoose
  have hneg : q.eval y < 0 := sign_eq_neg_one_iff.mp ((hR y hy_mem).trans hqx_sign)
  linarith [hq y hya hyd]

private lemma eval_nonneg_of_pos_Ioo_left {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {p : K[X]} {l r : K} (hlr : l < r)
    (hp : ∀ x ∈ Set.Ioo l r, 0 ≤ p.eval x) : 0 ≤ p.eval r := by
  by_contra! hlt
  obtain ⟨l₀, _, hl₀r, _, hL, _⟩ := p.exists_derivSignLeft_derivSignRight r
  have hLr : p.derivSignLeft r = -1 := by
    rw [derivSignLeft_eq_sign_eval p hlt.ne, sign_neg hlt]
  obtain ⟨y, hy1, hy2⟩ := exists_between (max_lt hlr hl₀r)
  have hneg : p.eval y < 0 :=
    sign_eq_neg_one_iff.mp ((hL y ⟨(le_max_right _ _).trans_lt hy1, hy2⟩).trans hLr)
  linarith [hp y ⟨(le_max_left _ _).trans_lt hy1, hy2⟩]

private lemma eval_nonneg_of_pos_Ioo_right {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {p : K[X]} {r u : K} (hru : r < u)
    (hp : ∀ x ∈ Set.Ioo r u, 0 ≤ p.eval x) : 0 ≤ p.eval r := by
  by_contra! hlt
  obtain ⟨_, u₀, _, hru₀, _, hR⟩ := p.exists_derivSignLeft_derivSignRight r
  have hRr : p.derivSignRight r = -1 := by
    rw [derivSignRight_eq_sign_eval p hlt.ne, sign_neg hlt]
  obtain ⟨y, hy1, hy2⟩ := exists_between (lt_min hru hru₀)
  have hneg : p.eval y < 0 :=
    sign_eq_neg_one_iff.mp ((hR y ⟨hy1, hy2.trans_le (min_le_right _ _)⟩).trans hRr)
  linarith [hp y ⟨hy1, hy2.trans_le (min_le_left _ _)⟩]

end Helpers

/-! ### Part 1: Convex Splitting Lemma (Appendix C, `Lemma sec:splitting-step-7`) -/

section SplittingStep7

private lemma deriv_splitting_strictMonoOn {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {a b c d : K} {m : ℕ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hm : Odd m) :
    let α := 1 / ((d - a) * (d - b) ^ m)
    let β := 1 / ((a - c) ^ m * (a - d))
    let p := C α * (X - C a) * (X - C b) ^ m + C β * (X - C c) ^ m * (X - C d)
    StrictMonoOn p.derivative.eval (Set.Icc b c) := by
  dsimp only
  set α := 1 / ((d - a) * (d - b) ^ m)
  set β := 1 / ((a - c) ^ m * (a - d))
  set p := C α * (X - C a) * (X - C b) ^ m + C β * (X - C c) ^ m * (X - C d)
  have hm_pos : 1 ≤ m := by obtain ⟨k, hk⟩ := hm; omega
  have hm1 : (1 : K) ≤ m := by exact_mod_cast hm_pos
  have hm_even : Even (m - 1) := by obtain ⟨k, hk⟩ := hm; exact ⟨k, by omega⟩
  have hα_pos : 0 < α := div_pos one_pos (mul_pos (by linarith) (pow_pos (by linarith) m))
  have hβ_pos : 0 < β :=
    div_pos one_pos (mul_pos_of_neg_of_neg (odd_pow_neg hm (by linarith)) (by linarith))
  have hderiv : p.derivative =
      C α * (X - C b) ^ (m - 1) * (C ((m : K) + 1) * X - C (b + m * a)) +
      C β * (X - C c) ^ (m - 1) * (C ((m : K) + 1) * X - C (c + m * d)) := by
    have hm_eq : m - 1 + 1 = m := Nat.sub_add_cancel hm_pos
    have hpow1 : (X - C b) ^ m = (X - C b) ^ (m - 1) * (X - C b) := by
      conv_lhs => rw [← hm_eq, pow_succ]
    have hpow2 : (X - C c) ^ m = (X - C c) ^ (m - 1) * (X - C c) := by
      conv_lhs => rw [← hm_eq, pow_succ]
    dsimp [p]
    simp only [derivative_add, derivative_mul, derivative_C, zero_mul, zero_add,
      derivative_sub, derivative_X, sub_zero, mul_one, derivative_pow]
    rw [hpow1, hpow2]
    simp only [C_add, C_mul, map_natCast, C_1]
    ring
  intro x hx y hy hxy
  dsimp only
  rw [hderiv, eval_add, eval_add]
  have hq1_lt :
      (α * (x - b) ^ (m - 1) * (((m : K) + 1) * x - (b + m * a))) <
      (α * (y - b) ^ (m - 1) * (((m : K) + 1) * y - (b + m * a))) := by
    have hpow_le : (x - b) ^ (m - 1) ≤ (y - b) ^ (m - 1) :=
      pow_le_pow_left₀ (sub_nonneg.mpr hx.1) (by linarith) (m - 1)
    have hmx : 0 < (m : K) * (x - a) := mul_pos (by linarith) (by linarith [hx.1])
    have hlin_pos : 0 < ((m : K) + 1) * x - (b + m * a) := by
      have h1 : ((m : K) + 1) * x - (b + m * a) = (x - b) + (m : K) * (x - a) := by ring
      linarith [hx.1]
    have hlin_lt : ((m : K) + 1) * x - (b + m * a) < ((m : K) + 1) * y - (b + m * a) := by
      have : ((m : K) + 1) * y - (b + m * a) - (((m : K) + 1) * x - (b + m * a)) =
          ((m : K) + 1) * (y - x) := by ring
      have hpos : 0 < ((m : K) + 1) * (y - x) := mul_pos (by linarith) (sub_pos.mpr hxy)
      linarith
    have hmul : (x - b) ^ (m - 1) * (((m : K) + 1) * x - (b + m * a)) <
        (y - b) ^ (m - 1) * (((m : K) + 1) * y - (b + m * a)) :=
      (mul_le_mul_of_nonneg_right hpow_le hlin_pos.le).trans_lt
        (mul_lt_mul_of_pos_left hlin_lt (pow_pos (by linarith [hx.1]) _))
    rw [mul_assoc, mul_assoc]
    exact mul_lt_mul_of_pos_left hmul hα_pos
  have hq2_lt :
      (β * (x - c) ^ (m - 1) * (((m : K) + 1) * x - (c + m * d))) <
      (β * (y - c) ^ (m - 1) * (((m : K) + 1) * y - (c + m * d))) := by
    have hneg1 : (x - c) ^ (m - 1) = (c - x) ^ (m - 1) := by
      rw [show x - c = -(c - x) by ring, hm_even.neg_pow]
    have hneg2 : (y - c) ^ (m - 1) = (c - y) ^ (m - 1) := by
      rw [show y - c = -(c - y) by ring, hm_even.neg_pow]
    have hpow_le : (c - y) ^ (m - 1) ≤ (c - x) ^ (m - 1) :=
      pow_le_pow_left₀ (sub_nonneg.mpr hy.2) (by linarith) (m - 1)
    have hmdy : 0 < (m : K) * (d - y) := mul_pos (by linarith) (by linarith [hy.2])
    have hlin_pos : 0 < (c + m * d) - ((m : K) + 1) * y := by
      have h1 : (c + m * d) - ((m : K) + 1) * y = (c - y) + (m : K) * (d - y) := by ring
      linarith [hy.2]
    have hlin_lt : (c + m * d) - ((m : K) + 1) * y < (c + m * d) - ((m : K) + 1) * x := by
      have : (c + m * d) - ((m : K) + 1) * x - ((c + m * d) - ((m : K) + 1) * y) =
          ((m : K) + 1) * (y - x) := by ring
      have hpos : 0 < ((m : K) + 1) * (y - x) := mul_pos (by linarith) (sub_pos.mpr hxy)
      linarith
    have hmul : (c - y) ^ (m - 1) * ((c + m * d) - ((m : K) + 1) * y) <
        (c - x) ^ (m - 1) * ((c + m * d) - ((m : K) + 1) * x) :=
      (mul_le_mul_of_nonneg_right hpow_le hlin_pos.le).trans_lt
        (mul_lt_mul_of_pos_left hlin_lt (pow_pos (by linarith [hy.2]) _))
    rw [hneg1, hneg2]
    have hlt := mul_lt_mul_of_pos_left hmul hβ_pos
    linarith
  simpa only [eval_mul, eval_sub, eval_pow, eval_X, eval_C, eval_add] using
    add_lt_add hq1_lt hq2_lt

/-- **Appendix C, Lemma `sec:splitting-step-7`** (`main.tex:2517-2618`):
for `a < d`, `b, c ∈ Set.Ioo a d`, `Odd m`, and
`α := 1 / ((d - a) * (d - b) ^ m)`, `β := 1 / ((a - c) ^ m * (a - d))`, the convex combination
`p = C α * (X - C a) * (X - C b) ^ m + C β * (X - C c) ^ m * (X - C d)` satisfies
`p = q * ((X - C a) * (X - C d)) + 1` for some sum of squares `q : K[X]`. -/
theorem splitting_lemma_convex_sum_sq {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [IsRealClosed K] {a b c d : K} {m : ℕ}
    (had : a < d) (hb : b ∈ Set.Ioo a d) (hc : c ∈ Set.Ioo a d) (hm : Odd m) :
    let α := 1 / ((d - a) * (d - b) ^ m)
    let β := 1 / ((a - c) ^ m * (a - d))
    let p := C α * (X - C a) * (X - C b) ^ m + C β * (X - C c) ^ m * (X - C d)
    ∃ q : K[X], IsSumSq q ∧ p = q * ((X - C a) * (X - C d)) + 1 := by
  dsimp only
  set α := 1 / ((d - a) * (d - b) ^ m)
  set β := 1 / ((a - c) ^ m * (a - d))
  set p := C α * (X - C a) * (X - C b) ^ m + C β * (X - C c) ^ m * (X - C d)
  have hda : 0 < d - a := sub_pos.mpr had
  have hdb : 0 < d - b := sub_pos.mpr hb.2
  have hac_neg : a - c < 0 := sub_neg.mpr hc.1
  have had_neg : a - d < 0 := sub_neg.mpr had
  have hden1 : (d - a) * (d - b) ^ m ≠ 0 := (mul_pos hda (pow_pos hdb m)).ne'
  have hden2 : (a - c) ^ m * (a - d) ≠ 0 :=
    (mul_pos_of_neg_of_neg (odd_pow_neg hm hac_neg) had_neg).ne'
  have hα_pos : 0 < α := div_pos one_pos (mul_pos hda (pow_pos hdb m))
  have hβ_pos : 0 < β :=
    div_pos one_pos (mul_pos_of_neg_of_neg (odd_pow_neg hm hac_neg) had_neg)
  have hm_ne : m ≠ 0 := by obtain ⟨k, hk⟩ := hm; omega
  have hpa : p.eval a = 1 := by
    simp only [p, eval_add, eval_mul, eval_pow, eval_sub, eval_X, eval_C, sub_self, mul_zero,
      zero_mul, zero_add]
    rw [mul_assoc, one_div_mul_cancel hden2]
  have hpd : p.eval d = 1 := by
    simp only [p, eval_add, eval_mul, eval_pow, eval_sub, eval_X, eval_C, sub_self, mul_zero,
      add_zero]
    rw [mul_assoc, one_div_mul_cancel hden1]
  have hcop : IsCoprime (X - C a) (X - C d) := by
    rw [isCoprime_X_sub_C_left_iff]; simpa [eval_sub, eval_X, eval_C] using sub_ne_zero.mpr had.ne
  have hdvd : (X - C a) * (X - C d) ∣ p - 1 := hcop.mul_dvd
    (dvd_iff_isRoot.mpr (by rw [IsRoot.def, eval_sub, eval_one, hpa, sub_self]))
    (dvd_iff_isRoot.mpr (by rw [IsRoot.def, eval_sub, eval_one, hpd, sub_self]))
  obtain ⟨q, hq_eq⟩ := hdvd
  have hp_eq : p = q * ((X - C a) * (X - C d)) + 1 := by
    rw [sub_eq_iff_eq_add.mp hq_eq, mul_comm]
  have hp_gt_right : ∀ x : K, d < x → 1 < p.eval x := fun x hdx ↦ by
    have hmul : (d - a) * (d - b) ^ m < (x - a) * (x - b) ^ m := by
      have h1 : d - a < x - a := by linarith
      have h2 : (d - b) ^ m < (x - b) ^ m := pow_lt_pow_left₀ (by linarith) hdb.le hm_ne
      exact (mul_lt_mul_of_pos_right h1 (pow_pos hdb m)).trans
        (mul_lt_mul_of_pos_left h2 (by linarith))
    have h1 : 1 < α * ((x - a) * (x - b) ^ m) := by
      dsimp [α]; rwa [one_div_mul_eq_div, one_lt_div (mul_pos hda (pow_pos hdb m))]
    have h2 : 0 < β * ((x - c) ^ m * (x - d)) :=
      mul_pos hβ_pos (mul_pos (pow_pos (by linarith [hc.2]) m) (by linarith))
    simp only [p, eval_add, eval_mul, eval_pow, eval_sub, eval_X, eval_C]; linarith
  have hp_gt_left : ∀ x : K, x < a → 1 < p.eval x := fun x hxa ↦ by
    have hneg1 : (x - c) ^ m = -((c - x) ^ m) := by
      rw [show x - c = -(c - x) by ring, hm.neg_pow]
    have hneg2 : (a - c) ^ m = -((c - a) ^ m) := by
      rw [show a - c = -(c - a) by ring, hm.neg_pow]
    have hca : 0 < c - a := sub_pos.mpr hc.1
    have hnum : (c - a) ^ m * (d - a) < (c - x) ^ m * (d - x) := by
      have h1 : (c - a) ^ m < (c - x) ^ m := pow_lt_pow_left₀ (by linarith) hca.le hm_ne
      have h2 : d - a < d - x := by linarith
      exact (mul_lt_mul_of_pos_right h1 hda).trans
        (mul_lt_mul_of_pos_left h2 (pow_pos (by linarith) m))
    have h2_gt : 1 < β * ((x - c) ^ m * (x - d)) := by
      have hβ_eq : β = 1 / ((c - a) ^ m * (d - a)) := by dsimp [β]; rw [hneg2]; ring
      have hprod_eq : (x - c) ^ m * (x - d) = (c - x) ^ m * (d - x) := by rw [hneg1]; ring
      rwa [hβ_eq, hprod_eq, one_div_mul_eq_div, one_lt_div (mul_pos (pow_pos hca m) hda)]
    have h1_pos : 0 < α * ((x - a) * (x - b) ^ m) :=
      mul_pos hα_pos (mul_pos_of_neg_of_neg (by linarith) (odd_pow_neg hm (by linarith [hb.1])))
    simp only [p, eval_add, eval_mul, eval_pow, eval_sub, eval_X, eval_C]; linarith
  have hterm1_lt : ∀ x : K, a ≤ x → x < d → α * ((x - a) * (x - b) ^ m) < 1 := fun x hax hxd ↦ by
    rcases le_or_gt x b with hxb | hbx
    · have h1 : α * ((x - a) * (x - b) ^ m) ≤ 0 := hxb.eq_or_lt.elim
        (fun heq ↦ by simp [heq, zero_pow hm_ne])
        (fun hlt ↦ mul_nonpos_of_nonneg_of_nonpos hα_pos.le
          (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hax)
            (odd_pow_neg hm (sub_neg.mpr hlt)).le))
      linarith
    · have hlt : (x - a) * (x - b) ^ m < (d - a) * (d - b) ^ m :=
        (mul_lt_mul_of_pos_right (by linarith) (pow_pos (sub_pos.mpr hbx) m)).trans
          (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (by linarith) (sub_pos.mpr hbx).le hm_ne) hda)
      dsimp [α]; rwa [one_div_mul_eq_div, div_lt_one (mul_pos hda (pow_pos hdb m))]
  have hterm2_lt : ∀ x : K, a < x → x ≤ d → β * ((x - c) ^ m * (x - d)) < 1 := fun x hax hxd ↦ by
    rcases le_or_gt c x with hcx | hxc
    · have h2 : β * ((x - c) ^ m * (x - d)) ≤ 0 := hcx.eq_or_lt.elim
        (fun heq ↦ by simp [← heq, zero_pow hm_ne])
        (fun hlt ↦ mul_nonpos_of_nonneg_of_nonpos hβ_pos.le
          (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (sub_nonneg.mpr hlt.le) m)
            (sub_nonpos.mpr hxd)))
      linarith
    · have hca : 0 < c - a := sub_pos.mpr hc.1
      have hneg1 : (x - c) ^ m = -((c - x) ^ m) := by
        rw [show x - c = -(c - x) by ring, hm.neg_pow]
      have hneg2 : (a - c) ^ m = -((c - a) ^ m) := by
        rw [show a - c = -(c - a) by ring, hm.neg_pow]
      have hβ_eq : β = 1 / ((c - a) ^ m * (d - a)) := by dsimp [β]; rw [hneg2]; ring
      have hprod_eq : (x - c) ^ m * (x - d) = (c - x) ^ m * (d - x) := by rw [hneg1]; ring
      have hlt : (c - x) ^ m * (d - x) < (c - a) ^ m * (d - a) :=
        (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ (by linarith) (sub_pos.mpr hxc).le hm_ne)
          (sub_pos.mpr (hxc.trans hc.2))).trans
            (mul_lt_mul_of_pos_left (by linarith) (pow_pos hca m))
      rwa [hβ_eq, hprod_eq, one_div_mul_eq_div, div_lt_one (mul_pos (pow_pos hca m) hda)]
  have hp_lt_mid : ∀ x : K, a < x → x < d → p.eval x < 1 := fun x hax hxd ↦ by
    simp only [p, eval_add, eval_mul, eval_pow, eval_sub, eval_X, eval_C]
    have h1_nonpos : ∀ {y : K}, a ≤ y → y ≤ b → α * ((y - a) * (y - b) ^ m) ≤ 0 :=
      fun hay hyb ↦ mul_nonpos_of_nonneg_of_nonpos hα_pos.le (mul_nonpos_of_nonneg_of_nonpos
        (sub_nonneg.mpr hay) (hyb.eq_or_lt.elim (fun h ↦ by simp [h, zero_pow hm_ne])
          fun h ↦ (odd_pow_neg hm (sub_neg.mpr h)).le))
    have h2_nonpos : ∀ {y : K}, c ≤ y → y ≤ d → β * ((y - c) ^ m * (y - d)) ≤ 0 :=
      fun hcy hyd ↦ mul_nonpos_of_nonneg_of_nonpos hβ_pos.le (mul_nonpos_of_nonneg_of_nonpos
        (pow_nonneg (sub_nonneg.mpr hcy) m) (sub_nonpos.mpr hyd))
    rcases le_or_gt c b with hcb | hbc
    · rcases le_or_gt x b with hxb | hbx
      · linarith [h1_nonpos hax.le hxb, hterm2_lt x hax hxd.le]
      · linarith [hterm1_lt x hax.le hxd, h2_nonpos (hcb.trans hbx.le) hxd.le]
    · rcases le_or_gt x b with hxb | hbx
      · linarith [h1_nonpos hax.le hxb, hterm2_lt x hax hxd.le]
      · rcases le_or_gt c x with hcx | hxc
        · linarith [hterm1_lt x hax.le hxd, h2_nonpos hcx hxd.le]
        · by_contra! hge
          have hpb : p.eval b < 1 := by
            simp only [p, eval_add, eval_mul, eval_pow, eval_sub, eval_X, eval_C]
            linarith [h1_nonpos hb.1.le le_rfl, hterm2_lt b hb.1 hb.2.le]
          have hpc : p.eval c < 1 := by
            simp only [p, eval_add, eval_mul, eval_pow, eval_sub, eval_X, eval_C]
            linarith [hterm1_lt c hc.1.le hc.2, h2_nonpos le_rfl hc.2.le]
          have hpb' : p.eval b < p.eval x := by
            simpa only [p, eval_add, eval_mul, eval_pow, eval_sub, eval_X, eval_C] using
              hpb.trans_le hge
          have hpc' : p.eval c < p.eval x := by
            simpa only [p, eval_add, eval_mul, eval_pow, eval_sub, eval_X, eval_C] using
              hpc.trans_le hge
          obtain ⟨ξ₁, hξ₁_mem, hξ₁_eq⟩ := p.exists_eval_sub_eq_derivative_eval_mul hbx
          obtain ⟨ξ₂, hξ₂_mem, hξ₂_eq⟩ := p.exists_eval_sub_eq_derivative_eval_mul hxc
          have hderiv_ξ₁_pos : 0 < p.derivative.eval ξ₁ :=
            pos_of_mul_pos_left (by linarith : 0 < p.derivative.eval ξ₁ * (x - b))
              (sub_pos.mpr hbx).le
          have hderiv_ξ₂_neg : p.derivative.eval ξ₂ < 0 :=
            neg_of_mul_neg_left (by linarith : p.derivative.eval ξ₂ * (c - x) < 0)
              (sub_pos.mpr hxc).le
          have hξ_lt := (deriv_splitting_strictMonoOn hb.1 hbc hc.2 hm)
            ⟨hξ₁_mem.1.le, (hξ₁_mem.2.trans hxc).le⟩ ⟨(hbx.trans hξ₂_mem.1).le, hξ₂_mem.2.le⟩
            (hξ₁_mem.2.trans hξ₂_mem.1)
          linarith
  have hq_nn : ∀ x : K, 0 ≤ q.eval x := eval_nonneg_of_forall_ne_two fun x hxa hxd ↦ by
    have hmul : p.eval x - 1 = q.eval x * ((x - a) * (x - d)) := by
      have h := congrArg (eval x) hp_eq; simp only [eval_add, eval_mul, eval_sub, eval_X,
        eval_C, eval_one] at h; linarith
    rcases lt_trichotomy x a with hx1 | heq | hx1
    · have h1 := hp_gt_left x hx1
      have h2 : 0 < (x - a) * (x - d) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
      exact (pos_of_mul_pos_left (hmul ▸ sub_pos.mpr h1) h2.le).le
    · exact False.elim (hxa heq)
    · rcases lt_trichotomy x d with hx2 | heq | hx2
      · have h1 := hp_lt_mid x hx1 hx2
        have h2 : (x - a) * (x - d) < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
        by_contra! hneg
        exact (mul_nonneg_of_nonpos_of_nonpos hneg.le h2.le).not_gt (hmul ▸ sub_neg.mpr h1)
      · exact False.elim (hxd heq)
      · have h1 := hp_gt_right x hx2
        have h2 : 0 < (x - a) * (x - d) := mul_pos (by linarith) (by linarith)
        exact (pos_of_mul_pos_left (hmul ▸ sub_pos.mpr h1) h2.le).le
  exact ⟨q, ((forall_eval_nonneg_tfae q).out 1 3).mp hq_nn, hp_eq⟩

end SplittingStep7

/-! ### Part 2: Crossed-Root Quadratic Factor Splitting (`Lemma sec:splitting-step-5`) -/

section SplittingStep5

/-- **Appendix C / Section 4.5.2, Lemma `sec:splitting-step-5`**
(`main.tex:1618-1626, 2620-2736`): if `a₀ ≤ b_i < c₂ < c₁ < a₁ ≤ b_k` with `Odd m₁` and
`Odd m₂`, then `(X - C b_i) * (X - C a₁)` belongs to
`QM({X - C a₀, (X - C b_i) * (X - C c₁) ^ m₁, (X - C c₂) ^ m₂ * (X - C a₁), -(X - C b_k)})`. -/
theorem quadratic_factor_crossed_roots_mem {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [IsRealClosed K] [Archimedean K]
    {a₀ b_i c₂ c₁ a₁ b_k : K} {m₁ m₂ : ℕ}
    (ha₀ : a₀ ≤ b_i) (hbc₂ : b_i < c₂) (hc₂₁ : c₂ < c₁) (hc₁a₁ : c₁ < a₁) (ha₁b : a₁ ≤ b_k)
    (hm₁ : Odd m₁) (hm₂ : Odd m₂) :
    (X - C b_i) * (X - C a₁) ∈ AddSubmonoid.quadraticModuleClosure
      ({X - C a₀, (X - C b_i) * (X - C c₁) ^ m₁, (X - C c₂) ^ m₂ * (X - C a₁),
        -(X - C b_k)} : Set K[X]) := by
  let g_nat : K[X] := (X - C b_i) * (X - C a₁)
  let G_fix : Finset K[X] :=
    {X - C a₀, (X - C b_i) * (X - C c₁) ^ m₁, (X - C c₂) ^ m₂ * (X - C a₁), -(X - C b_k)}
  let M : ℕ := max m₁ m₂
  have hM_odd : Odd M := by
    dsimp [M]; rcases max_choice m₁ m₂ with h | h <;> rw [h] <;> assumption
  have hm₁_le : m₁ ≤ M := le_max_left _ _
  have hm₂_le : m₂ ≤ M := le_max_right _ _
  have hm₁_even : Even (M - m₁) := by
    obtain ⟨k₁, hk₁⟩ := hm₁; obtain ⟨kM, hkM⟩ := hM_odd; exact ⟨kM - k₁, by omega⟩
  have hm₂_even : Even (M - m₂) := by
    obtain ⟨k₂, hk₂⟩ := hm₂; obtain ⟨kM, hkM⟩ := hM_odd; exact ⟨kM - k₂, by omega⟩
  have hba : b_i < a₁ := hbc₂.trans (hc₂₁.trans hc₁a₁)
  let α : K := 1 / ((a₁ - b_i) * (a₁ - c₂) ^ M)
  let β : K := 1 / ((b_i - c₁) ^ M * (b_i - a₁))
  have hα_pos : 0 < α := div_pos one_pos (mul_pos (sub_pos.mpr hba)
    (pow_pos (sub_pos.mpr (hc₂₁.trans hc₁a₁)) M))
  have hβ_pos : 0 < β := div_pos one_pos
    (mul_pos_of_neg_of_neg (odd_pow_neg hM_odd (sub_neg.mpr (hbc₂.trans hc₂₁))) (sub_neg.mpr hba))
  obtain ⟨q₂, hq₂_ss, hsplit⟩ := splitting_lemma_convex_sum_sq hba ⟨hbc₂, hc₂₁.trans hc₁a₁⟩
    ⟨hbc₂.trans hc₂₁, hc₁a₁⟩ hM_odd
  let q₃ : K[X] := C (b_k - a₀) + q₂
  have hq₃_ss : IsSumSq q₃ := (isSumSq_C_of_nonneg (sub_nonneg.mpr
    (ha₀.trans (hba.le.trans ha₁b)))).add hq₂_ss
  let q₁ : K[X] := g_nat * (q₃ * g_nat + 1)
  have hq₁_eq : q₁ =
      g_nat ^ 2 * (X - C a₀) +
      (C β * (X - C a₁) ^ 2 * (X - C c₁) ^ (M - m₁)) * ((X - C b_i) * (X - C c₁) ^ m₁) +
      (C α * (X - C b_i) ^ 2 * (X - C c₂) ^ (M - m₂)) * ((X - C c₂) ^ m₂ * (X - C a₁)) +
      g_nat ^ 2 * (-(X - C b_k)) := by
    have hpow1 : (X - C c₁) ^ (M - m₁) * (X - C c₁) ^ m₁ = (X - C c₁) ^ M := by
      rw [← pow_add, Nat.sub_add_cancel hm₁_le]
    have hpow2 : (X - C c₂) ^ (M - m₂) * (X - C c₂) ^ m₂ = (X - C c₂) ^ M := by
      rw [← pow_add, Nat.sub_add_cancel hm₂_le]
    have hlin : (X - C a₀) + (-(X - C b_k)) = C (b_k - a₀) := by rw [C_sub]; ring
    calc q₁ = g_nat * (C (b_k - a₀) * g_nat + (q₂ * ((X - C b_i) * (X - C a₁)) + 1)) := by
          dsimp [q₁, q₃, g_nat]; ring
      _ = g_nat * (C (b_k - a₀) * g_nat +
            (C α * (X - C b_i) * (X - C c₂) ^ M + C β * (X - C c₁) ^ M * (X - C a₁))) := by
          rw [← hsplit]
      _ = g_nat ^ 2 * C (b_k - a₀) +
            C β * (X - C a₁) ^ 2 * (X - C c₁) ^ M * (X - C b_i) +
            C α * (X - C b_i) ^ 2 * (X - C c₂) ^ M * (X - C a₁) := by
          dsimp [g_nat]; ring
      _ = _ := by rw [← hlin, ← hpow1, ← hpow2]; ring
  have hqm := AddSubmonoid.isQuadraticModule_quadraticModuleClosure (G_fix : Set K[X])
  have hq₁_qm : q₁ ∈ AddSubmonoid.quadraticModuleClosure (G_fix : Set K[X]) := by
    rw [hq₁_eq]
    refine (AddSubmonoid.quadraticModuleClosure _).add_mem
      ((AddSubmonoid.quadraticModuleClosure _).add_mem
        ((AddSubmonoid.quadraticModuleClosure _).add_mem ?_ ?_) ?_) ?_
    · exact hqm.sq_mul_mem g_nat (AddSubmonoid.subset_quadraticModuleClosure _ (by simp [G_fix]))
    · exact hqm.isSumSq_mul_mem
        (((isSumSq_C_of_nonneg hβ_pos.le).mul (IsSquare.sq _).isSumSq).mul
          (isSumSq_even_pow hm₁_even _))
        (AddSubmonoid.subset_quadraticModuleClosure _ (by simp [G_fix]))
    · exact hqm.isSumSq_mul_mem
        (((isSumSq_C_of_nonneg hα_pos.le).mul (IsSquare.sq _).isSumSq).mul
          (isSumSq_even_pow hm₂_even _))
        (AddSubmonoid.subset_quadraticModuleClosure _ (by simp [G_fix]))
    · exact hqm.sq_mul_mem g_nat (AddSubmonoid.subset_quadraticModuleClosure _ (by simp [G_fix]))
  have hS_bounds : ∀ x ∈ uniBasicClosedSet (G_fix : Set K[X]),
      a₀ ≤ x ∧ x ≤ b_k ∧ (x ≤ b_i ∨ a₁ ≤ x) := fun x hx ↦ by
    have h1 : 0 ≤ (X - C a₀).eval x := hx _ (by simp [G_fix])
    have h2 : 0 ≤ (-(X - C b_k)).eval x := hx _ (by simp [G_fix])
    have h3 : 0 ≤ ((X - C b_i) * (X - C c₁) ^ m₁).eval x := hx _ (by simp [G_fix])
    have h4 : 0 ≤ ((X - C c₂) ^ m₂ * (X - C a₁)).eval x := hx _ (by simp [G_fix])
    simp only [eval_sub, eval_neg, eval_mul, eval_pow, eval_X, eval_C] at h1 h2 h3 h4
    refine ⟨by linarith, by linarith, ?_⟩
    by_contra! hmid
    rcases le_or_gt x c₂ with hxc₂ | hc₂x
    · have hc₁_neg : (x - c₁) ^ m₁ < 0 := odd_pow_neg hm₁ (sub_neg.mpr (hxc₂.trans_lt hc₂₁))
      linarith [mul_neg_of_pos_of_neg (sub_pos.mpr hmid.1) hc₁_neg]
    · have hc₂_pos : 0 < (x - c₂) ^ m₂ := pow_pos (sub_pos.mpr hc₂x) m₂
      linarith [mul_neg_of_pos_of_neg hc₂_pos (sub_neg.mpr hmid.2)]
  have hbd : ∃ B : K, ∀ x ∈ uniBasicClosedSet (G_fix : Set K[X]), |x| ≤ B := by
    refine ⟨max |a₀| |b_k|, fun x hx ↦ ?_⟩
    obtain ⟨h1, h2, _⟩ := hS_bounds x hx
    rw [abs_le]
    have hl := neg_le_of_abs_le (le_max_left |a₀| |b_k|)
    have hr := (le_abs_self b_k).trans (le_max_right |a₀| |b_k|)
    exact ⟨by linarith, by linarith⟩
  have hgnat_nn : ∀ x ∈ uniBasicClosedSet (G_fix : Set K[X]), 0 ≤ g_nat.eval x := fun x hx ↦ by
    obtain ⟨_, _, hor⟩ := hS_bounds x hx
    simp only [g_nat, eval_mul, eval_sub, eval_X, eval_C]
    rcases hor with hxb | hax
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hxb) (sub_nonpos.mpr (hxb.trans hba.le))
    · exact mul_nonneg (sub_nonneg.mpr (hba.le.trans hax)) (sub_nonneg.mpr hax)
  have hq3g_nn : ∀ x ∈ uniBasicClosedSet (G_fix : Set K[X]),
      0 ≤ (q₃ * g_nat + 1).eval x := fun x hx ↦ by
    have hq3_nn : 0 ≤ q₃.eval x :=
      eval_nonneg_of_mem_quadraticModuleClosure (G := ∅)
        ((AddSubmonoid.isQuadraticModule_quadraticModuleClosure ∅).mem_of_isSumSq hq₃_ss) (by simp)
    rw [eval_add, eval_mul, eval_one]
    linarith [mul_nonneg hq3_nn (hgnat_nn x hx)]
  have hcop : IsCoprime g_nat (q₃ * g_nat + 1) := ⟨-q₃, 1, by ring⟩
  obtain ⟨σ, τ, hσ_pos, hτ_pos, hbez⟩ :=
    exists_pos_bezout_of_bounded_uniBasicClosedSet hbd hcop hgnat_nn hq3g_nn
  have hσ_qm : σ ∈ AddSubmonoid.quadraticModuleClosure (G_fix : Set K[X]) :=
    mem_quadraticModuleClosure_of_forall_eval_pos_of_bounded hbd hσ_pos
  have hτ_qm : τ ∈ AddSubmonoid.quadraticModuleClosure (G_fix : Set K[X]) :=
    mem_quadraticModuleClosure_of_forall_eval_pos_of_bounded hbd hτ_pos
  have hστ_qm : σ * τ ∈ AddSubmonoid.quadraticModuleClosure (G_fix : Set K[X]) :=
    mem_quadraticModuleClosure_of_forall_eval_pos_of_bounded hbd fun x hx ↦ by
      rw [eval_mul]; exact mul_pos (hσ_pos x hx) (hτ_pos x hx)
  have hτg_eq : τ * g_nat = g_nat ^ 2 * (σ * τ) + τ ^ 2 * q₁ := by
    calc τ * g_nat = τ * g_nat * (σ * g_nat + τ * (q₃ * g_nat + 1)) := by rw [hbez, mul_one]
      _ = g_nat ^ 2 * (σ * τ) + τ ^ 2 * (g_nat * (q₃ * g_nat + 1)) := by ring
  have hτg_qm : τ * g_nat ∈ AddSubmonoid.quadraticModuleClosure (G_fix : Set K[X]) := by
    rw [hτg_eq]
    exact (AddSubmonoid.quadraticModuleClosure _).add_mem
      (hqm.sq_mul_mem g_nat hστ_qm) (hqm.sq_mul_mem τ hq₁_qm)
  have hg_eq : g_nat = g_nat ^ 2 * σ + (g_nat ^ 2 * q₃) * τ + τ * g_nat := by
    calc g_nat = g_nat * (σ * g_nat + τ * (q₃ * g_nat + 1)) := by rw [hbez, mul_one]
      _ = g_nat ^ 2 * σ + (g_nat ^ 2 * q₃) * τ + τ * g_nat := by ring
  have hfin : g_nat ∈ AddSubmonoid.quadraticModuleClosure (G_fix : Set K[X]) := by
    rw [hg_eq]
    refine (AddSubmonoid.quadraticModuleClosure _).add_mem
      ((AddSubmonoid.quadraticModuleClosure _).add_mem
        (hqm.sq_mul_mem g_nat hσ_qm)
        (hqm.isSumSq_mul_mem ((IsSquare.sq g_nat).isSumSq.mul hq₃_ss) hτ_qm)) hτg_qm
  simpa only [G_fix, Finset.coe_insert, Finset.coe_singleton] using hfin

end SplittingStep5

/-! ### Part 3: Repaired Ordered-Root Quadratic Factor Lemma (`sec:cert-quadr-fact`) -/

section CertQuadFact

/-- **Section 4.5.2 / Appendix C, Lemma `sec:cert-quadr-fact` (repaired)**
(`main.tex:1630-1638, 2738-2769`):
given `G : Finset K[X]` with bounded `S := uniBasicClosedSet (G : Set K[X])`,
`a₀ ≤ b_i < c₁ ≤ c₂ < a₁ ≤ b_k`, `Odd m₁`, `Odd m₂`, `Disjoint S (Set.Ioo b_i a₁)`, and
`X - C a₀`, `(X - C b_i) * (X - C c₁) ^ m₁`, `(X - C c₂) ^ m₂ * (X - C a₁)`, `-(X - C b_k)` in
`QM(G)`, the quadratic natural generator `(X - C b_i) * (X - C a₁)` belongs to `QM(G)`. -/
theorem quadratic_factor_ordered_roots_mem_of_disjoint {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [IsRealClosed K] [Archimedean K] {G : Finset K[X]}
    (hbd : ∃ B : K, ∀ x ∈ uniBasicClosedSet (G : Set K[X]), |x| ≤ B)
    {a₀ b_i c₁ c₂ a₁ b_k : K} {m₁ m₂ : ℕ}
    (ha₀ : a₀ ≤ b_i) (hbc₁ : b_i < c₁) (hc₁₂ : c₁ ≤ c₂) (hc₂a₁ : c₂ < a₁) (ha₁b : a₁ ≤ b_k)
    (hm₁ : Odd m₁) (hm₂ : Odd m₂)
    (hdisj : Disjoint (uniBasicClosedSet (G : Set K[X])) (Set.Ioo b_i a₁))
    (hL : X - C a₀ ∈ AddSubmonoid.quadraticModuleClosure (G : Set K[X]))
    (h1 : (X - C b_i) * (X - C c₁) ^ m₁ ∈ AddSubmonoid.quadraticModuleClosure (G : Set K[X]))
    (h2 : (X - C c₂) ^ m₂ * (X - C a₁) ∈ AddSubmonoid.quadraticModuleClosure (G : Set K[X]))
    (hR : -(X - C b_k) ∈ AddSubmonoid.quadraticModuleClosure (G : Set K[X])) :
    (X - C b_i) * (X - C a₁) ∈ AddSubmonoid.quadraticModuleClosure (G : Set K[X]) := by
  let f₁ : K[X] := (X - C b_i) * (X - C c₁)
  let f₂ : K[X] := (X - C c₂) * (X - C a₁)
  have hprod_qm : f₁ * f₂ ∈ AddSubmonoid.quadraticModuleClosure
      ({X - C a₀, f₁, f₂, -(X - C b_k)} : Set K[X]) := by
    rcases hc₁₂.eq_or_lt with rfl | hlt
    · exact qm_le_of_subset (by
        intro q hq
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
        rcases hq with rfl | rfl <;>
          exact AddSubmonoid.subset_quadraticModuleClosure _ (by simp [f₁, f₂]))
        (mul_shared_quadratic_quadratic_mem_quadraticModuleClosure hbc₁ hc₂a₁).2
    · exact mul_disjoint_quadratic_quadratic_mem_quadraticModuleClosure
        ha₀ hbc₁ hlt hc₂a₁ ha₁b
  let G₀ : Finset K[X] := {X - C a₀, f₁, f₂, -(X - C b_k)}
  have hprod_qm' : f₁ * f₂ ∈ AddSubmonoid.quadraticModuleClosure (G₀ : Set K[X]) := by
    simpa only [G₀, Finset.coe_insert, Finset.coe_singleton] using hprod_qm
  obtain ⟨σ₀, σ, hσ₀, hσ, heq⟩ := (mem_quadraticModuleClosure_finset_iff G₀ (f₁ * f₂)).mp hprod_qm'
  have hm₁_pos : 1 ≤ m₁ := by obtain ⟨k, hk⟩ := hm₁; omega
  have hm₂_pos : 1 ≤ m₂ := by obtain ⟨k, hk⟩ := hm₂; omega
  have hm₁_even : Even (m₁ - 1) := by obtain ⟨k, hk⟩ := hm₁; exact ⟨k, by omega⟩
  have hm₂_even : Even (m₂ - 1) := by obtain ⟨k, hk⟩ := hm₂; exact ⟨k, by omega⟩
  let E : K[X] := (X - C c₁) ^ (m₁ - 1) * (X - C c₂) ^ (m₂ - 1)
  have hE_ss : IsSumSq E := (isSumSq_even_pow hm₁_even _).mul (isSumSq_even_pow hm₂_even _)
  let p : K[X] := (X - C b_i) * (X - C c₁) ^ m₁ * (X - C c₂) ^ m₂ * (X - C a₁)
  have hp_eq : p = E * (f₁ * f₂) := by
    have hpow1 : (X - C c₁) ^ (m₁ - 1) * (X - C c₁) = (X - C c₁) ^ m₁ := by
      rw [← pow_succ, Nat.sub_add_cancel hm₁_pos]
    have hpow2 : (X - C c₂) ^ (m₂ - 1) * (X - C c₂) = (X - C c₂) ^ m₂ := by
      rw [← pow_succ, Nat.sub_add_cancel hm₂_pos]
    dsimp [p, E, f₁, f₂]
    calc (X - C b_i) * (X - C c₁) ^ m₁ * (X - C c₂) ^ m₂ * (X - C a₁)
        = (X - C b_i) * ((X - C c₁) ^ (m₁ - 1) * (X - C c₁)) *
            ((X - C c₂) ^ (m₂ - 1) * (X - C c₂)) * (X - C a₁) := by rw [hpow1, hpow2]
      _ = _ := by ring
  have hqmG := AddSubmonoid.isQuadraticModule_quadraticModuleClosure (G : Set K[X])
  have hp_qm : p ∈ AddSubmonoid.quadraticModuleClosure (G : Set K[X]) := by
    have hmul_sum : p = E * σ₀ + ∑ g ∈ G₀, (E * σ g) * g := by
      rw [hp_eq, heq, mul_add, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun g _ ↦ by ring
    rw [hmul_sum]
    refine (AddSubmonoid.quadraticModuleClosure _).add_mem
      (hqmG.mem_of_isSumSq (hE_ss.mul hσ₀))
      (AddSubmonoid.sum_mem _ fun g hg ↦ ?_)
    have hg_ss : IsSumSq (σ g) := hσ g hg
    simp only [G₀, Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact hqmG.isSumSq_mul_mem (hE_ss.mul hg_ss) hL
    · have hterm : (E * σ f₁) * f₁ =
          (σ f₁ * (X - C c₂) ^ (m₂ - 1)) * ((X - C b_i) * (X - C c₁) ^ m₁) := by
        have hpow1 : (X - C c₁) ^ (m₁ - 1) * (X - C c₁) = (X - C c₁) ^ m₁ := by
          rw [← pow_succ, Nat.sub_add_cancel hm₁_pos]
        dsimp [E, f₁]
        calc (X - C c₁) ^ (m₁ - 1) * (X - C c₂) ^ (m₂ - 1) * σ f₁ *
              ((X - C b_i) * (X - C c₁))
            = σ f₁ * (X - C c₂) ^ (m₂ - 1) *
                ((X - C b_i) * ((X - C c₁) ^ (m₁ - 1) * (X - C c₁))) := by ring
          _ = _ := by rw [hpow1]
      rw [hterm]
      exact hqmG.isSumSq_mul_mem (hg_ss.mul (isSumSq_even_pow hm₂_even _)) h1
    · have hterm : (E * σ f₂) * f₂ =
          (σ f₂ * (X - C c₁) ^ (m₁ - 1)) * ((X - C c₂) ^ m₂ * (X - C a₁)) := by
        have hpow2 : (X - C c₂) ^ (m₂ - 1) * (X - C c₂) = (X - C c₂) ^ m₂ := by
          rw [← pow_succ, Nat.sub_add_cancel hm₂_pos]
        dsimp [E, f₂]
        calc (X - C c₁) ^ (m₁ - 1) * (X - C c₂) ^ (m₂ - 1) * σ f₂ *
              ((X - C c₂) * (X - C a₁))
            = σ f₂ * (X - C c₁) ^ (m₁ - 1) *
                (((X - C c₂) ^ (m₂ - 1) * (X - C c₂)) * (X - C a₁)) := by ring
          _ = _ := by rw [hpow2]
      rw [hterm]
      exact hqmG.isSumSq_mul_mem (hg_ss.mul (isSumSq_even_pow hm₁_even _)) h2
    · exact hqmG.isSumSq_mul_mem (hE_ss.mul hg_ss) hR
  have hba : b_i < a₁ := hbc₁.trans (hc₁₂.trans_lt hc₂a₁)
  have hp0 : p ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (X_sub_C_ne_zero _)
    (pow_ne_zero _ (X_sub_C_ne_zero _))) (pow_ne_zero _ (X_sub_C_ne_zero _))) (X_sub_C_ne_zero _)
  have hp_rm_bi : p.rootMultiplicity b_i = 1 := by
    have hsplit : p = (X - C b_i) * ((X - C c₁) ^ m₁ * (X - C c₂) ^ m₂ * (X - C a₁)) := by
      dsimp [p]; ring
    have hcof : ((X - C c₁) ^ m₁ * (X - C c₂) ^ m₂ * (X - C a₁)).eval b_i ≠ 0 := by
      simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C]
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr hbc₁.ne))
        (pow_ne_zero _ (sub_ne_zero.mpr (hbc₁.trans_le hc₁₂).ne))) (sub_ne_zero.mpr hba.ne)
    rw [hsplit, rootMultiplicity_mul (by rwa [← hsplit]), rootMultiplicity_X_sub_C,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), rootMultiplicity_eq_zero hcof, add_zero]
  have hp_rm_a₁ : p.rootMultiplicity a₁ = 1 := by
    have hsplit : p = (X - C a₁) * ((X - C b_i) * (X - C c₁) ^ m₁ * (X - C c₂) ^ m₂) := by
      dsimp [p]; ring
    have hcof : ((X - C b_i) * (X - C c₁) ^ m₁ * (X - C c₂) ^ m₂).eval a₁ ≠ 0 := by
      simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C]
      exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hba.ne')
        (pow_ne_zero _ (sub_ne_zero.mpr (hc₁₂.trans_lt hc₂a₁).ne')))
        (pow_ne_zero _ (sub_ne_zero.mpr hc₂a₁.ne'))
    rw [hsplit, rootMultiplicity_mul (by rwa [← hsplit]), rootMultiplicity_X_sub_C,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), rootMultiplicity_eq_zero hcof, add_zero]
  have hG_empty : uniBasicClosedSet (G : Set K[X]) ∩ Set.Ioo b_i a₁ = ∅ :=
    Set.disjoint_iff_inter_eq_empty.mp hdisj
  have hp_Ioo : uniBasicClosedSet ({p} : Set K[X]) ∩ Set.Ioo b_i a₁ =
      unionIcc (fun _ : Fin 1 ↦ c₁) (fun _ : Fin 1 ↦ c₂) := by
    ext x
    simp only [Set.mem_inter_iff, mem_uniBasicClosedSet_iff, Set.mem_singleton_iff, forall_eq,
      Set.mem_Ioo, mem_unionIcc_iff, Fin.exists_fin_one, p, eval_mul, eval_pow, eval_sub,
      eval_X, eval_C]
    constructor
    · rintro ⟨hp_nn, hbx, hxa⟩
      refine ⟨by_contra fun h ↦ ?_, by_contra fun h ↦ ?_⟩
      · have hxc₁ : x < c₁ := not_le.mp h
        linarith [mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg
          (mul_neg_of_pos_of_neg (sub_pos.mpr hbx) (odd_pow_neg hm₁ (sub_neg.mpr hxc₁)))
          (odd_pow_neg hm₂ (sub_neg.mpr (hxc₁.trans_le hc₁₂)))) (sub_neg.mpr hxa)]
      · have hc₂x : c₂ < x := not_le.mp h
        linarith [mul_neg_of_pos_of_neg (mul_pos (mul_pos (sub_pos.mpr hbx)
          (pow_pos (sub_pos.mpr (hc₁₂.trans_lt hc₂x)) m₁)) (pow_pos (sub_pos.mpr hc₂x) m₂))
          (sub_neg.mpr hxa)]
    · rintro ⟨hc₁x, hxc₂⟩
      refine ⟨?_, hbc₁.trans_le hc₁x, hxc₂.trans_lt hc₂a₁⟩
      have h3 : (x - c₂) ^ m₂ ≤ 0 := hxc₂.eq_or_lt.elim
        (fun h ↦ by rw [h, sub_self, zero_pow (by omega : m₂ ≠ 0)])
        (fun hlt ↦ (odd_pow_neg hm₂ (sub_neg.mpr hlt)).le)
      exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (sub_nonneg.mpr (hbc₁.le.trans hc₁x)) (pow_nonneg (sub_nonneg.mpr hc₁x) m₁))
        h3) (sub_nonpos.mpr (hxc₂.trans hc₂a₁.le))
  have ho_single : IsOrderedIntervalFamily (fun _ : Fin 1 ↦ c₁) (fun _ : Fin 1 ↦ c₂) :=
    isOrderedIntervalFamily_iff.mpr ⟨fun _ ↦ hc₁₂, fun i j hij ↦
      False.elim (hij.ne (Subsingleton.elim i j))⟩
  have hInt : uniBasicClosedSet ({p} : Set K[X]) ∩ Set.Ioo b_i a₁ = ∅ ∨
      ∃ (m : ℕ) (c d : Fin (m + 1) → K), IsOrderedIntervalFamily c d ∧ b_i < c 0 ∧
        d (Fin.last m) < a₁ ∧ uniBasicClosedSet ({p} : Set K[X]) ∩ Set.Ioo b_i a₁ = unionIcc c d :=
    Or.inr ⟨0, fun _ ↦ c₁, fun _ ↦ c₂, ho_single, hbc₁, hc₂a₁, hp_Ioo⟩
  obtain ⟨hp'_qm, hp'_neg, _, _, hp'_ne, hp'_rm_b, _, _, hp'_rm_a, _, _, hp'_nn⟩ :=
    algRemoveStrictPosBet_spec hbd hp0 hp_qm hba hG_empty hInt
  set res := algRemoveStrictPosBet p b_i a₁
  set p' := p + res.2 * res.1
  have hp_nonneg_out : ∀ x : K, x ∉ Set.Ioo b_i a₁ → 0 ≤ p.eval x := fun x hx ↦ by
    rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hx
    simp only [p, eval_mul, eval_pow, eval_sub, eval_X, eval_C]
    rcases hx with hxb | hax
    · exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hxb)
          (odd_pow_neg hm₁ (sub_neg.mpr (hxb.trans_lt hbc₁))).le)
        (odd_pow_neg hm₂ (sub_neg.mpr (hxb.trans_lt (hbc₁.trans_le hc₁₂)))).le)
        (sub_nonpos.mpr (hxb.trans hba.le))
    · exact mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr (hba.le.trans hax))
        (pow_nonneg (sub_nonneg.mpr ((hc₁₂.trans_lt hc₂a₁).le.trans hax)) m₁))
        (pow_nonneg (sub_nonneg.mpr (hc₂a₁.le.trans hax)) m₂)) (sub_nonneg.mpr hax)
  have hp'_Sp : ∀ x ∈ uniBasicClosedSet ({p'} : Set K[X]), x ≤ b_i ∨ a₁ ≤ x := fun x hx ↦ by
    by_contra! hmid; exact (hp'_neg x hmid).not_ge (hx p' (Set.mem_singleton p'))
  let t₁ : K[X] := (X - C b_i) * (X - C a₁)
  have hcop_ba : IsCoprime (X - C b_i) (X - C a₁) := by
    rw [isCoprime_X_sub_C_left_iff]; simpa [eval_sub, eval_X, eval_C] using sub_ne_zero.mpr hba.ne
  have ht₁_dvd : t₁ ∣ p' := hcop_ba.mul_dvd
    (dvd_iff_isRoot.mpr (by rw [IsRoot.def]; exact (rootMultiplicity_pos hp'_ne).mp (by omega)))
    (dvd_iff_isRoot.mpr (by rw [IsRoot.def]; exact (rootMultiplicity_pos hp'_ne).mp (by omega)))
  let t₂ : K[X] := p' /ₘ t₁
  have hp'_fac : p' = t₁ * t₂ := by
    have hdiv := modByMonic_add_div p' t₁
    rw [(modByMonic_eq_zero_iff_dvd ((monic_X_sub_C b_i).mul (monic_X_sub_C a₁))).mpr ht₁_dvd,
      zero_add] at hdiv
    exact hdiv.symm
  have ht₂_ne_bi : t₂.eval b_i ≠ 0 := fun hb0 ↦ by
    obtain ⟨q₀, hq₀⟩ := dvd_iff_isRoot.mpr hb0
    have hdvd2 : (X - C b_i) ^ 2 ∣ p' := ⟨(X - C a₁) * q₀, by rw [hp'_fac, hq₀]; dsimp [t₁]; ring⟩
    have hle := (le_rootMultiplicity_iff hp'_ne).mpr hdvd2; omega
  have ht₂_ne_a₁ : t₂.eval a₁ ≠ 0 := fun ha0 ↦ by
    obtain ⟨q₀, hq₀⟩ := dvd_iff_isRoot.mpr ha0
    have hdvd2 : (X - C a₁) ^ 2 ∣ p' := ⟨(X - C b_i) * q₀, by rw [hp'_fac, hq₀]; dsimp [t₁]; ring⟩
    have hle := (le_rootMultiplicity_iff hp'_ne).mpr hdvd2; omega
  have hcop : IsCoprime t₁ t₂ := by
    refine IsCoprime.mul_left ?_ ?_ <;> rw [isCoprime_X_sub_C_left_iff]
    exacts [ht₂_ne_bi, ht₂_ne_a₁]
  have ht₁_pos : t₁ ∈ posSet (uniBasicClosedSet ({p'} : Set K[X])) := by
    rw [mem_posSet_iff]; intro x hx; simp only [t₁, eval_mul, eval_sub, eval_X, eval_C]
    rcases hp'_Sp x hx with hxb | hax
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hxb) (sub_nonpos.mpr (hxb.trans hba.le))
    · exact mul_nonneg (sub_nonneg.mpr (hba.le.trans hax)) (sub_nonneg.mpr hax)
  have ht₁_pos_lt : ∀ y < b_i, 0 < t₁.eval y := fun y hy ↦ by
    simp only [t₁, eval_mul, eval_sub, eval_X, eval_C]
    exact mul_pos_of_neg_of_neg (sub_neg.mpr hy) (sub_neg.mpr (hy.trans hba))
  have ht₁_pos_gt : ∀ y, a₁ < y → 0 < t₁.eval y := fun y hy ↦ by
    simp only [t₁, eval_mul, eval_sub, eval_X, eval_C]
    exact mul_pos (sub_pos.mpr (hba.trans hy)) (sub_pos.mpr hy)
  have ht₂_pos : t₂ ∈ posSet (uniBasicClosedSet ({p'} : Set K[X])) := by
    rw [mem_posSet_iff]; intro x hx
    rcases hp'_Sp x hx with hxb | hax
    · rcases hxb.eq_or_lt with heq | hxb'
      · rw [heq]
        refine eval_nonneg_of_pos_Ioo_left (sub_one_lt b_i) fun y hy ↦ ?_
        have hpy := hp'_nn y (fun h ↦ hy.2.not_ge h.1.le)
          (hp_nonneg_out y (fun h ↦ hy.2.not_ge h.1.le))
        rw [hp'_fac, eval_mul] at hpy
        exact (mul_nonneg_iff_of_pos_left (ht₁_pos_lt y hy.2)).mp hpy
      · have hp'x := hx p' (Set.mem_singleton p')
        rw [hp'_fac, eval_mul] at hp'x
        exact (mul_nonneg_iff_of_pos_left (ht₁_pos_lt x hxb')).mp hp'x
    · rcases hax.eq_or_lt with heq | hax'
      · rw [← heq]
        refine eval_nonneg_of_pos_Ioo_right (lt_add_one a₁) fun y hy ↦ ?_
        have hpy := hp'_nn y (fun h ↦ hy.1.not_ge h.2.le)
          (hp_nonneg_out y (fun h ↦ hy.1.not_ge h.2.le))
        rw [hp'_fac, eval_mul] at hpy
        exact (mul_nonneg_iff_of_pos_left (ht₁_pos_gt y hy.1)).mp hpy
      · have hp'x := hx p' (Set.mem_singleton p')
        rw [hp'_fac, eval_mul] at hp'x
        exact (mul_nonneg_iff_of_pos_left (ht₁_pos_gt x hax')).mp hp'x
  exact factor_mem_quadraticModuleClosure hbd hp'_fac hp'_ne hp'_qm hcop ht₁_pos ht₂_pos

end CertQuadFact

end Papers.arxiv_2605_18980
