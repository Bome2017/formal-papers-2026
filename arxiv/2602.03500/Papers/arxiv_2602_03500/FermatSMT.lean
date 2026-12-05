module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Risto Korhonen, Chengliang Tan, "n-th
   Tropical Nevanlinna Theory", arXiv:2602.03500, https://arxiv.org/abs/2602.03500. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_03500.HolomorphicCurve
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Basic.ENNReal.Inv
public import Mathlib.Order.LiminfLimsup

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Asymptotics.Ring
import Mathlib.Analysis.Convex.Mul
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Topology.Algebra.Polynomial

/-!
# Ordinary Homogeneous Fermat Polynomial Second Main Theorem and Sharpness Examples

Formalization of the second main theorem for ordinary homogeneous Fermat polynomials
`\mathcal{P}(x) = \sum_{i=0}^m \alpha_i x_i^n` (`\alpha_i > 0`) composed with a `1`-st tropical
holomorphic curve satisfying `\limsup_{r \to \infty} r / T_f(r) = 0`, together with the
counterexample showing the growth hypothesis cannot be dropped and the two sharpness examples
achieving the lower bound `\theta T_f(r)` and upper bound `\Theta T_f(r)`.

## Main declarations

* `Papers.arxiv_2602_03500.evalOrdinaryFermatPoly`,
  `Papers.arxiv_2602_03500.isTropicalMeromorphic_pow_one`,
  `Papers.arxiv_2602_03500.evalOrdinaryFermatPoly_meromorphic`,
  `Papers.arxiv_2602_03500.tropJump_pow_one`: ordinary homogeneous Fermat polynomial evaluation,
  meromorphicity, and exact `j`-th multiplicity jump formula for `f ^ n`.
* `Papers.arxiv_2602_03500.sum_tropCounting_pow_isBigO`,
  `Papers.arxiv_2602_03500.isLittleO_id_tropCartanChar_iff_limsup_eq_zero`,
  `Papers.arxiv_2602_03500.isLittleO_id_tropCartanChar_iff_tendsto_div`,
  `Papers.arxiv_2602_03500.sum_tropCounting_evalOrdinaryFermatPoly_isLittleO`: `O(r^n)` pole
  counting estimate for powers of `1`-st tropical entire functions and growth-condition bridges.
* `Papers.arxiv_2602_03500.tropSMT_ordinaryFermat`,
  `Papers.arxiv_2602_03500.tropSMT_ordinaryFermat_of_isLittleO`,
  `Papers.arxiv_2602_03500.tropSMT_ordinaryFermat_eps`: the second main theorem for ordinary
  homogeneous Fermat polynomials.

## Source correspondence

* Section 5 (Theorem , Eqs. , , –
  ) of `tropical_tan.tex` (`arXiv:2602.03500`).

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped Polynomial

namespace Papers.arxiv_2602_03500

/-! ### 1. Ordinary Homogeneous Fermat Polynomials and Jump Formula -/

/-- Evaluation of the degree-`n` ordinary homogeneous Fermat polynomial
`\mathcal{P}(x) = \sum_{i=0}^m \alpha_i x_i^n` on a coordinate tuple `f : Fin (m + 1) → ℝ → ℝ`. -/
def evalOrdinaryFermatPoly {m : ℕ} (n : ℕ) (α : Fin (m + 1) → ℝ)
    (f : Fin (m + 1) → ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ i : Fin (m + 1), α i * (f i x) ^ n

theorem evalOrdinaryFermatPoly_def {m : ℕ} (n : ℕ) (α : Fin (m + 1) → ℝ)
    (f : Fin (m + 1) → ℝ → ℝ) :
    evalOrdinaryFermatPoly n α f = fun x ↦ ∑ i : Fin (m + 1), α i * (f i x) ^ n := by rfl

@[simp, grind =] theorem evalOrdinaryFermatPoly_apply {m : ℕ} (n : ℕ) (α : Fin (m + 1) → ℝ)
    (f : Fin (m + 1) → ℝ → ℝ) (x : ℝ) :
    evalOrdinaryFermatPoly n α f x = ∑ i : Fin (m + 1), α i * (f i x) ^ n := by rfl

private lemma isPiecewisePolyOn_pow_one {f : ℝ → ℝ} {a b : ℝ} (hf : IsPiecewisePolyOn 1 f a b)
    (n : ℕ) : IsPiecewisePolyOn n (fun x ↦ (f x) ^ n) a b := by
  refine ⟨hf.continuousOn.pow n, fun hab ↦ ?_⟩
  obtain ⟨k, pts, polys, h0, hk, hmono, hpolys⟩ := hf.2 hab
  refine ⟨k, pts, fun i ↦ (polys i) ^ n, h0, hk, hmono, fun i ↦ ⟨?_, fun x hx ↦ ?_⟩⟩
  · calc ((polys i) ^ n).natDegree ≤ n * (polys i).natDegree := Polynomial.natDegree_pow_le
      _ ≤ n * 1 := Nat.mul_le_mul_left n (hpolys i).1
      _ = n := mul_one n
  · dsimp only; rw [Polynomial.eval_pow, (hpolys i).2 x hx]

/-- The `n`-th ordinary power of a `1`-st tropical meromorphic function is `n`-th tropical
meromorphic. -/
theorem isTropicalMeromorphic_pow_one {f : ℝ → ℝ} (hf : IsTropicalMeromorphic 1 f) (n : ℕ) :
    IsTropicalMeromorphic n (fun x ↦ (f x) ^ n) :=
  ⟨hf.continuous.pow n, fun _ _ hab ↦ isPiecewisePolyOn_pow_one (hf.isPiecewisePolyOn hab) n⟩

private lemma isTropicalMeromorphic_finset_sum {ι : Type*} {n : ℕ} (s : Finset ι)
    {g : ι → ℝ → ℝ} (hg : ∀ i ∈ s, IsTropicalMeromorphic n (g i)) :
    IsTropicalMeromorphic n (fun x ↦ ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using isTropicalMeromorphic_const n 0
  | insert a t ha ih =>
    have hins : (fun x ↦ ∑ i ∈ insert a t, g i x) = g a + fun x ↦ ∑ i ∈ t, g i x := by
      ext x; simp [Finset.sum_insert ha]
    exact hins ▸ (hg a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

/-- Composing a degree-`n` ordinary homogeneous Fermat polynomial with a `1`-st tropical
holomorphic curve produces an `n`-th tropical meromorphic function. -/
theorem evalOrdinaryFermatPoly_meromorphic {m : ℕ} (n : ℕ) (α : Fin (m + 1) → ℝ)
    {f : Fin (m + 1) → ℝ → ℝ} (hf : IsTropHolomorphicCurve 1 m f) :
    IsTropicalMeromorphic n (evalOrdinaryFermatPoly n α f) := by
  rw [evalOrdinaryFermatPoly_def]
  exact isTropicalMeromorphic_finset_sum Finset.univ fun i _ ↦
    (isTropicalMeromorphic_pow_one (hf.meromorphic i) n).smul (α i)

private lemma rightPoly_pow {d : ℕ} {f : ℝ → ℝ} (hf : IsTropicalMeromorphic d f) (n : ℕ) (x : ℝ) :
    rightPoly (fun t ↦ (f t) ^ n) x = (rightPoly f x) ^ n := by
  obtain ⟨δ, hδ, hEq⟩ := exists_eqOn_rightPoly hf x
  exact rightPoly_eq_of_eqOn hδ fun t ht ↦ by simp [hEq ht]

private lemma leftPoly_pow {d : ℕ} {f : ℝ → ℝ} (hf : IsTropicalMeromorphic d f) (n : ℕ) (x : ℝ) :
    leftPoly (fun t ↦ (f t) ^ n) x = (leftPoly f x) ^ n := by
  obtain ⟨δ, hδ, hEq⟩ := exists_eqOn_leftPoly hf x
  exact leftPoly_eq_of_eqOn hδ fun t ht ↦ by simp [hEq ht]

private lemma iterate_derivative_pow_of_natDegree_le_one {P : ℝ[X]} (hP : P.natDegree ≤ 1)
    (n j : ℕ) :
    Polynomial.derivative^[j] (P ^ n) =
      (Nat.descFactorial n j : ℝ) • (P ^ (n - j) * P.derivative ^ j) := by
  have hQ0 : P.derivative.derivative = 0 := by
    have hd : P.derivative.natDegree = 0 :=
      Nat.eq_zero_of_le_zero ((Polynomial.natDegree_derivative_le P).trans (by omega))
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd, Polynomial.derivative_C]
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, Polynomial.derivative_smul, Polynomial.derivative_mul,
      Polynomial.derivative_pow, Polynomial.derivative_pow, hQ0, mul_zero, mul_zero, add_zero,
      Nat.descFactorial_succ, Nat.cast_mul]
    rw [show n - j - 1 = n - (j + 1) by omega]
    simp only [Polynomial.smul_eq_C_mul, map_mul, pow_succ']
    ring

private lemma eval_iterate_derivative_pow_div_factorial {P : ℝ[X]} (hP : P.natDegree ≤ 1)
    (n j : ℕ) (x : ℝ) :
    (Polynomial.derivative^[j] (P ^ n)).eval x / (j.factorial : ℝ) =
      (Nat.choose n j : ℝ) * (P.eval x) ^ (n - j) * (P.derivative.eval x) ^ j := by
  rw [iterate_derivative_pow_of_natDegree_le_one hP n j, Nat.descFactorial_eq_factorial_mul_choose]
  simp only [Polynomial.eval_smul, Polynomial.eval_mul, Polynomial.eval_pow, smul_eq_mul,
    Nat.cast_mul]
  have hfact : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  field_simp [hfact]

/-- Exact `j`-th multiplicity jump formula for the `n`-th ordinary power of a `1`-st tropical
meromorphic function. -/
theorem tropJump_pow_one {f : ℝ → ℝ} (hf : IsTropicalMeromorphic 1 f) (n j : ℕ) (x : ℝ) :
    tropJump (fun t ↦ (f t) ^ n) j x =
      (Nat.choose n j : ℝ) * (f x) ^ (n - j) *
        (sgnRight x ^ (j + 1) * ((rightPoly f x).derivative.eval x) ^ j -
          sgnLeft x ^ (j + 1) * ((leftPoly f x).derivative.eval x) ^ j) := by
  rw [tropJump_def, rightPoly_pow hf n x, leftPoly_pow hf n x, sub_div, mul_div_assoc,
    mul_div_assoc,
    eval_iterate_derivative_pow_div_factorial (rightPoly_natDegree_le hf x) n j x,
    eval_iterate_derivative_pow_div_factorial (leftPoly_natDegree_le hf x) n j x,
    rightPoly_eval hf x, leftPoly_eval hf x]
  ring

/-! ### 2. Convexity, Slopes, and `O(r^n)` Counting Bound for Powers -/

private def rSlope (g : ℝ → ℝ) (x : ℝ) : ℝ := (rightPoly g x).derivative.eval x

private def lSlope (g : ℝ → ℝ) (x : ℝ) : ℝ := (leftPoly g x).derivative.eval x

private lemma deriv_linear_const {P : ℝ[X]} (hP : P.natDegree ≤ 1) (x y : ℝ) :
    P.derivative.eval x = P.derivative.eval y := by
  have hd : P.derivative.natDegree = 0 :=
    Nat.eq_zero_of_le_zero ((Polynomial.natDegree_derivative_le P).trans (by omega))
  rw [Polynomial.eq_C_of_natDegree_eq_zero hd]; simp

private lemma tropJump_one_eq_sub_slopes (g : ℝ → ℝ) (x : ℝ) :
    tropJump g 1 x = rSlope g x - lSlope g x := by
  rw [tropJump_def, show (1 + 1 : ℕ) = 2 by rfl, sgnRight_sq, sgnLeft_sq]
  simp [rSlope, lSlope]

private lemma lSlope_le_rSlope {g : ℝ → ℝ} (hg : IsTropicalEntire 1 g) (x : ℝ) :
    lSlope g x ≤ rSlope g x := by
  have h := hg.tropJump_nonneg x ⟨le_rfl, le_rfl⟩
  rw [tropJump_one_eq_sub_slopes] at h; linarith

private lemma rSlope_le_lSlope_of_lt {g : ℝ → ℝ} (hg : IsTropicalEntire 1 g) {u v : ℝ}
    (huv : u < v) : rSlope g u ≤ lSlope g v := by
  obtain ⟨k, pts, polys, h0, hk, hmono, hpolys⟩ :=
    (hg.isTropicalMeromorphic.isPiecewisePolyOn huv.le).2 huv
  have hk_pos : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ by
    subst hk0; linarith [h0.symm.trans hk]
  have hstep : ∀ (i : ℕ) (hi : i + 1 < k),
      (polys ⟨i, by omega⟩).derivative.eval 0 ≤ (polys ⟨i + 1, hi⟩).derivative.eval 0 := by
    intro i hi
    let i0 : Fin k := ⟨i, by omega⟩
    let i1 : Fin k := ⟨i + 1, hi⟩
    let x := pts i0.succ
    have hx_eq : i1.castSucc = i0.succ := Fin.ext (by simp [i0, i1])
    have hr : rightPoly g x = polys i1 :=
      rightPoly_eq_of_eqOn (sub_pos.mpr (hmono (show i1.castSucc < i1.succ from
        Fin.castSucc_lt_succ))) fun t ht ↦ (hpolys i1).2 t ⟨hx_eq ▸ ht.1, by
          change t ≤ pts i1.succ; rw [hx_eq] at ht; linarith [ht.2]⟩
    have hl : leftPoly g x = polys i0 :=
      leftPoly_eq_of_eqOn (sub_pos.mpr (hmono (show i0.castSucc < i0.succ from
        Fin.castSucc_lt_succ))) fun t ht ↦ (hpolys i0).2 t ⟨by linarith [ht.1], ht.2⟩
    have hj := lSlope_le_rSlope hg x
    rw [lSlope, rSlope, hl, hr, deriv_linear_const (hpolys i0).1 x 0,
      deriv_linear_const (hpolys i1).1 x 0] at hj
    exact hj
  have hchain : ∀ (i : ℕ) (hi : i < k),
      (polys ⟨0, hk_pos⟩).derivative.eval 0 ≤ (polys ⟨i, hi⟩).derivative.eval 0 := by
    intro i
    induction i with
    | zero => intro _; exact le_rfl
    | succ i ih => intro hi; exact (ih (by omega)).trans (hstep i hi)
  have hru : rightPoly g u = polys ⟨0, hk_pos⟩ :=
    rightPoly_eq_of_eqOn (sub_pos.mpr (h0 ▸ hmono (show (⟨0, hk_pos⟩ : Fin k).castSucc <
        (⟨0, hk_pos⟩ : Fin k).succ from Fin.castSucc_lt_succ))) fun t ht ↦
      (hpolys ⟨0, hk_pos⟩).2 t ⟨h0 ▸ ht.1, by
        change t ≤ pts (⟨0, hk_pos⟩ : Fin k).succ; rw [← h0] at ht; linarith [ht.2]⟩
  let ilast : Fin k := ⟨k - 1, Nat.sub_lt hk_pos Nat.one_pos⟩
  have hlast_succ : ilast.succ = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by simp [ilast]; omega)
  have hlv : leftPoly g v = polys ilast :=
    leftPoly_eq_of_eqOn (sub_pos.mpr (hk ▸ hlast_succ ▸ hmono (show ilast.castSucc < ilast.succ
        from Fin.castSucc_lt_succ))) fun t ht ↦
      (hpolys ilast).2 t ⟨by
        change pts ilast.castSucc ≤ t; rw [← hk, ← hlast_succ] at ht; linarith [ht.1],
        hlast_succ ▸ hk ▸ ht.2⟩
  rw [rSlope, lSlope, hru, hlv, deriv_linear_const (hpolys ⟨0, hk_pos⟩).1 u 0,
    deriv_linear_const (hpolys ilast).1 v 0]
  exact hchain (k - 1) ilast.2

private lemma rightPoly_eval_linear {g : ℝ → ℝ} (hg : IsTropicalMeromorphic 1 g) (x t : ℝ) :
    (rightPoly g x).eval t = g x + rSlope g x * (t - x) := by
  have h := poly_eval_sub_eq_sum_Icc (rightPoly_natDegree_le hg x) x t
  rw [rightPoly_eval hg x, Finset.Icc_self, Finset.sum_singleton] at h
  simp only [Function.iterate_one, Nat.factorial_one, Nat.cast_one, div_one, pow_one] at h
  dsimp [rSlope]; linarith

private lemma leftPoly_eval_linear {g : ℝ → ℝ} (hg : IsTropicalMeromorphic 1 g) (x t : ℝ) :
    (leftPoly g x).eval t = g x + lSlope g x * (t - x) := by
  have h := poly_eval_sub_eq_sum_Icc (leftPoly_natDegree_le hg x) x t
  rw [leftPoly_eval hg x, Finset.Icc_self, Finset.sum_singleton] at h
  simp only [Function.iterate_one, Nat.factorial_one, Nat.cast_one, div_one, pow_one] at h
  dsimp [lSlope]; linarith

private lemma isTropicalEntire_comp_neg {n : ℕ} {g : ℝ → ℝ} (hg : IsTropicalEntire n g) :
    IsTropicalEntire n (fun t ↦ g (-t)) := by
  refine ⟨hg.isTropicalMeromorphic.comp_neg, fun x j hj ↦ ?_⟩
  have h := tropJump_neg_arg g j (-x)
  rw [neg_neg] at h; rw [h]; exact hg.tropJump_nonneg (-x) hj

private lemma lSlope_comp_neg (g : ℝ → ℝ) (x : ℝ) :
    lSlope (fun t ↦ g (-t)) x = -rSlope g (-x) := by
  rw [lSlope, rSlope, leftPoly_comp_neg, Polynomial.derivative_comp, Polynomial.derivative_neg,
    Polynomial.derivative_X]
  simp

private lemma linear_lower_bound_right {g : ℝ → ℝ} (hg : IsTropicalEntire 1 g) {a b : ℝ}
    (hab : a ≤ b) : g a + rSlope g a * (b - a) ≤ g b := by
  classical
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · let S := (finite_rightPoly_ne_leftPoly hg.isTropicalMeromorphic a b).toFinset
    have htel := polyDerivJump_telescoping hg.isTropicalMeromorphic hlt (S := S) fun x hx hne ↦
      (Set.Finite.mem_toFinset _).mpr ⟨⟨hx.1.le, hx.2.le⟩, hne⟩
    rw [rightPoly_eval_linear hg.isTropicalMeromorphic a b] at htel
    have hnn : 0 ≤ ∑ x ∈ S.filter (fun x ↦ a < x ∧ x < b),
        ∑ j ∈ Finset.Icc 1 1, polyDerivJump g j x * (b - x) ^ j := by
      refine Finset.sum_nonneg fun x hx ↦ ?_
      rw [Finset.Icc_self, Finset.sum_singleton, pow_one]
      have hjump : polyDerivJump g 1 x = tropJump g 1 x := by
        rw [tropJump_def, polyDerivJump_def, show (1 + 1 : ℕ) = 2 by rfl, sgnRight_sq, sgnLeft_sq]
        ring
      rw [hjump]
      exact mul_nonneg (hg.tropJump_nonneg x ⟨le_rfl, le_rfl⟩)
        (sub_nonneg.mpr (Finset.mem_filter.mp hx).2.2.le)
    linarith

private lemma linear_lower_bound_left {g : ℝ → ℝ} (hg : IsTropicalEntire 1 g) {a b : ℝ}
    (hab : a ≤ b) : g b + lSlope g b * (a - b) ≤ g a := by
  have h := linear_lower_bound_right (isTropicalEntire_comp_neg hg) (neg_le_neg hab)
  have hneg : rSlope (fun t ↦ g (-t)) (-b) = -lSlope g b := by
    rw [rSlope, lSlope, rightPoly_comp_neg, neg_neg, Polynomial.derivative_comp,
      Polynomial.derivative_neg, Polynomial.derivative_X]
    simp
  rw [hneg] at h
  simp only [neg_neg] at h
  have halg : -lSlope g b * (-a - -b) = lSlope g b * (a - b) := by ring
  rw [halg] at h
  exact h

private lemma affine_lower_bound_one {g : ℝ → ℝ} (hg : IsTropicalEntire 1 g) (x : ℝ) :
    -(max |rSlope g 0| |lSlope g 0| * |x| + |g 0|) ≤ g x := by
  let A := max |rSlope g 0| |lSlope g 0|
  rcases le_total 0 x with hx | hx
  · have h1 := linear_lower_bound_right hg hx
    have h2 : -A ≤ rSlope g 0 := by
      linarith [neg_abs_le (rSlope g 0), le_max_left |rSlope g 0| |lSlope g 0|]
    have h3 : -A * x ≤ rSlope g 0 * x := mul_le_mul_of_nonneg_right h2 hx
    rw [abs_of_nonneg hx]; linarith [neg_abs_le (g 0)]
  · have h1 := linear_lower_bound_left hg hx
    have h2 : lSlope g 0 ≤ A :=
      le_trans (le_abs_self _) (le_max_right |rSlope g 0| |lSlope g 0|)
    have h3 : A * x ≤ lSlope g 0 * x := mul_le_mul_of_nonpos_right h2 hx
    rw [abs_of_nonpos hx]; linarith [neg_abs_le (g 0)]

private lemma tropJump_pow_nonneg_of_pos {g : ℝ → ℝ} (hg : IsTropicalEntire 1 g) (n j : ℕ)
    {x : ℝ} (hx : 0 < x) (hgx : 0 ≤ g x) (hsl : 0 ≤ lSlope g x) :
    0 ≤ tropJump (fun t ↦ (g t) ^ n) j x := by
  rw [tropJump_pow_one hg.isTropicalMeromorphic n j x, sgnRight_pos hx, sgnLeft_pos hx,
    one_pow, one_mul, one_mul]
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hgx _))
    (sub_nonneg.mpr (pow_le_pow_left₀ hsl (lSlope_le_rSlope hg x) j))

private lemma tropJump_pow_nonneg_of_neg {g : ℝ → ℝ} (hg : IsTropicalEntire 1 g) (n j : ℕ)
    {x : ℝ} (hx : x < 0) (hgx : 0 ≤ g x) (hsl : rSlope g x ≤ 0) :
    0 ≤ tropJump (fun t ↦ (g t) ^ n) j x := by
  rw [tropJump_pow_one hg.isTropicalMeromorphic n j x, sgnRight_neg hx, sgnLeft_neg hx]
  have halg : (-1 : ℝ) ^ (j + 1) * (rSlope g x) ^ j - (-1 : ℝ) ^ (j + 1) * (lSlope g x) ^ j =
      (-lSlope g x) ^ j - (-rSlope g x) ^ j := by
    rw [neg_eq_neg_one_mul (lSlope g x), neg_eq_neg_one_mul (rSlope g x), mul_pow, mul_pow]
    have hodd : (-1 : ℝ) ^ (j + 1) = -((-1 : ℝ) ^ j) := by rw [pow_succ]; ring
    rw [hodd]; ring
  rw [show ((rightPoly g x).derivative.eval x) = rSlope g x from rfl,
    show ((leftPoly g x).derivative.eval x) = lSlope g x from rfl, halg]
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hgx _))
    (sub_nonneg.mpr (pow_le_pow_left₀ (neg_nonneg.mpr hsl)
      (neg_le_neg (lSlope_le_rSlope hg x)) j))

private lemma pow_sub_pow_le {a b K : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) (haK : a ≤ K) :
    ∀ {j : ℕ}, 1 ≤ j → a ^ j - b ^ j ≤ (j : ℝ) * K ^ (j - 1) * (a - b)
  | 0, h => by omega
  | 1, _ => by simp
  | j + 2, _ => by
    have ih := pow_sub_pow_le hb hba haK (j := j + 1) (by omega)
    have hK : 0 ≤ K := le_trans (le_trans hb hba) haK
    have hstep : a ^ (j + 2) - b ^ (j + 2) =
        a * (a ^ (j + 1) - b ^ (j + 1)) + (a - b) * b ^ (j + 1) := by ring
    have h1 : a * (a ^ (j + 1) - b ^ (j + 1)) ≤
        K * (((j + 1 : ℕ) : ℝ) * K ^ j * (a - b)) :=
      mul_le_mul haK ih (sub_nonneg.mpr (pow_le_pow_left₀ hb hba _)) hK
    have h2 : (a - b) * b ^ (j + 1) ≤ (a - b) * K ^ (j + 1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb (le_trans hba haK) _) (sub_nonneg.mpr hba)
    rw [hstep, show j + 2 - 1 = j + 1 by omega]
    push_cast at h1 ⊢
    calc a * (a ^ (j + 1) - b ^ (j + 1)) + (a - b) * b ^ (j + 1)
        ≤ K * (((j : ℝ) + 1) * K ^ j * (a - b)) + (a - b) * K ^ (j + 1) := add_le_add h1 h2
      _ = ((j : ℝ) + 2) * K ^ (j + 1) * (a - b) := by rw [pow_succ]; ring

private lemma sum_tropCounting_le_of_compact_poles {n : ℕ} {h : ℝ → ℝ}
    (hh : IsTropicalMeromorphic n h) (_hn : 1 ≤ n) {a b : ℝ} (_hab : a ≤ b)
    (hpoles : ∀ x : ℝ, x ∉ Set.Icc a b → ∀ j ∈ Set.Icc 1 n, 0 ≤ tropJump h j x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r ≥ 1, ∑ j ∈ Finset.Icc 1 n, tropCounting h j r ≤ C * r ^ n := by
  classical
  let S := (finite_tropJump_ne_zero hh a b).toFinset
  let C : ℝ := (∑ j ∈ Finset.Icc 1 n, ∑ x ∈ S, max (-tropJump h j x) 0) / 2
  have hC : 0 ≤ C := div_nonneg
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ le_max_right _ _) (by norm_num)
  refine ⟨C, hC, fun r hr ↦ ?_⟩
  have hterm : ∀ j ∈ Finset.Icc 1 n,
      tropCounting h j r ≤ (∑ x ∈ S, max (-tropJump h j x) 0) / 2 * r ^ n := by
    intro j hj
    have hj' := Finset.mem_Icc.mp hj
    have hS : ∀ x ∈ Set.Ioo (-r) r, tropJump h j x < 0 → x ∈ S := fun x _ hlt ↦ by
      have hxab : x ∈ Set.Icc a b := by
        by_contra hnot; exact (hpoles x hnot j hj').not_gt hlt
      exact (Set.Finite.mem_toFinset _).mpr ⟨hxab, j, hj', hlt.ne⟩
    rw [tropCounting_eq_sum hh hj' r hS, div_mul_eq_mul_div, Finset.sum_mul]
    refine div_le_div_of_nonneg_right ?_ (by norm_num)
    refine (Finset.sum_le_sum fun x hx ↦ ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ S) fun _ _ _ ↦
        mul_nonneg (le_max_right _ _) (by positivity))
    have hx_sub : 0 ≤ r - |x| :=
      sub_nonneg.mpr (le_of_lt (abs_lt.mpr (Finset.mem_filter.mp hx).2))
    have hpow : (r - |x|) ^ j ≤ r ^ n :=
      (pow_le_pow_left₀ hx_sub (sub_le_self r (abs_nonneg x)) j).trans
        (pow_le_pow_right₀ hr hj'.2)
    exact mul_le_mul_of_nonneg_left hpow (le_max_right _ _)
  calc ∑ j ∈ Finset.Icc 1 n, tropCounting h j r
      ≤ ∑ j ∈ Finset.Icc 1 n, (∑ x ∈ S, max (-tropJump h j x) 0) / 2 * r ^ n :=
        Finset.sum_le_sum hterm
    _ = C * r ^ n := by
        dsimp only [C]
        simp_rw [div_eq_mul_inv, ← Finset.sum_mul]

private lemma sum_tropCounting_pow_le_of_nondec {g : ℝ → ℝ} (hg : IsTropicalEntire 1 g) {n : ℕ}
    (hn : 1 ≤ n) (hnd : ∀ x : ℝ, 0 ≤ lSlope g x) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ r ≥ 1, ∑ j ∈ Finset.Icc 1 n, tropCounting (fun t ↦ (g t) ^ n) j r ≤ C * r ^ n := by
  classical
  have hg_mono : Monotone g := fun a b hab ↦ by
    have h1 := linear_lower_bound_right hg hab
    have h2 : 0 ≤ rSlope g a := le_trans (hnd a) (lSlope_le_rSlope hg a)
    nlinarith
  by_cases hpos : ∃ x₀ : ℝ, 0 < rSlope g x₀
  · rcases hpos with ⟨x₀, hx₀⟩
    let R : ℝ := max x₀ 0 + (max (-g x₀) 0) / rSlope g x₀ + 1
    have hR0 : 0 ≤ R := by
      dsimp only [R]
      have : 0 ≤ max (-g x₀) 0 / rSlope g x₀ := div_nonneg (le_max_right _ _) hx₀.le
      linarith [le_max_right x₀ 0]
    have hgtR : ∀ x : ℝ, R < x → ∀ j ∈ Set.Icc 1 n, 0 ≤ tropJump (fun t ↦ (g t) ^ n) j x := by
      intro x hx j _
      have hxpos : 0 < x := lt_of_le_of_lt hR0 hx
      have hgx : 0 ≤ g x := by
        have h1 := linear_lower_bound_right hg (show x₀ ≤ x by
          dsimp only [R] at hx
          have : 0 ≤ max (-g x₀) 0 / rSlope g x₀ := div_nonneg (le_max_right _ _) hx₀.le
          linarith [le_max_left x₀ 0])
        have h2 : max (-g x₀) 0 / rSlope g x₀ ≤ x - x₀ := by
          dsimp only [R] at hx; linarith [le_max_left x₀ 0]
        have h3 : max (-g x₀) 0 ≤ rSlope g x₀ * (x - x₀) := by
          have := mul_le_mul_of_nonneg_left h2 hx₀.le
          rwa [mul_div_cancel₀ _ hx₀.ne'] at this
        linarith [le_max_left (-g x₀) 0]
      exact tropJump_pow_nonneg_of_pos hg n j hxpos hgx (hnd x)
    have hmer : IsTropicalMeromorphic n (fun t ↦ (g t) ^ n) :=
      isTropicalMeromorphic_pow_one hg.isTropicalMeromorphic n
    let S₀ := (finite_tropJump_ne_zero hmer 0 R).toFinset
    let K : ℝ := lSlope g 0
    have hK : 0 ≤ K := hnd 0
    let B : ℝ := |g 0|
    have hB : 0 ≤ B := abs_nonneg _
    let C₁ : ℝ := (∑ j ∈ Finset.Icc 1 n, ∑ x ∈ S₀, max (-tropJump (fun t ↦ (g t) ^ n) j x) 0) / 2
    let C₂ : ℝ := (∑ j ∈ Finset.Icc 1 n,
      (Nat.choose n j : ℝ) * (B + K) ^ (n - j) * (j : ℝ) * K ^ (j - 1) * K) / 2
    have hC1 : 0 ≤ C₁ := div_nonneg
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ le_max_right _ _) (by norm_num)
    have hC2 : 0 ≤ C₂ := div_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) (by norm_num)
    refine ⟨C₁ + C₂, add_nonneg hC1 hC2, fun r hr ↦ ?_⟩
    have hrpos : 0 < r := lt_of_lt_of_le zero_lt_one hr
    let S_neg := ((finite_tropJump_ne_zero hmer (-r) 0).union
      (finite_rightPoly_ne_leftPoly hg.isTropicalMeromorphic (-r) 0)).toFinset
    let S := S_neg ∪ S₀
    have htel_neg : ∑ x ∈ S.filter (fun x ↦ -r < x ∧ x < 0),
        tropJump g 1 x * (r - |x|) ≤ K * r := by
      have htel := left_telescoping hg.isTropicalMeromorphic (neg_lt_zero.mpr hrpos) le_rfl (S := S)
        fun x hx hne ↦ Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).mpr
          (Or.inr ⟨⟨hx.1.le, hx.2.le⟩, hne⟩))
      rw [leftPoly_eval_linear hg.isTropicalMeromorphic 0 (-r)] at htel
      have hsum_eq : ∑ x ∈ S.filter (fun x ↦ -r < x ∧ x < 0), tropJump g 1 x * (r - |x|) =
          ∑ x ∈ S.filter (fun x ↦ -r < x ∧ x < 0),
            ∑ j ∈ Finset.Icc 1 1, tropJump g j x * (x - (-r)) ^ j := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [Finset.Icc_self, Finset.sum_singleton, pow_one,
          abs_of_neg (Finset.mem_filter.mp hx).2.2]
        ring
      rw [hsum_eq, ← htel]
      have hle0 : g (-r) ≤ g 0 := hg_mono (by linarith)
      dsimp only [K]; linarith
    have hterm : ∀ j ∈ Finset.Icc 1 n,
        tropCounting (fun t ↦ (g t) ^ n) j r ≤
          ((∑ x ∈ S₀, max (-tropJump (fun t ↦ (g t) ^ n) j x) 0) / 2 +
            ((Nat.choose n j : ℝ) * (B + K) ^ (n - j) * (j : ℝ) * K ^ (j - 1) * K) / 2) *
              r ^ n := by
      intro j hj
      have hj' := Finset.mem_Icc.mp hj
      have hS_cov : ∀ x ∈ Set.Ioo (-r) r, tropJump (fun t ↦ (g t) ^ n) j x < 0 → x ∈ S := by
        intro x hx hlt
        rcases lt_or_ge x 0 with hx0 | hx0
        · exact Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).mpr
            (Or.inl ⟨⟨hx.1.le, hx0.le⟩, j, hj', hlt.ne⟩))
        · have hxR : x ≤ R := by
            by_contra hgt; exact (hgtR x (not_le.mp hgt) j hj').not_gt hlt
          exact Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).mpr
            ⟨⟨hx0, hxR⟩, j, hj', hlt.ne⟩)
      rw [tropCounting_eq_sum hmer hj' r hS_cov]
      let A := S.filter (fun x ↦ -r < x ∧ x < r)
      have hsplit := (Finset.sum_filter_add_sum_filter_not A (fun x ↦ x < 0)
        fun x ↦ max (-tropJump (fun t ↦ (g t) ^ n) j x) 0 * (r - |x|) ^ j).symm
      have hA_neg : A.filter (fun x ↦ x < 0) = S.filter (fun x ↦ -r < x ∧ x < 0) := by
        ext x; simp only [A, Finset.mem_filter]; constructor
        · rintro ⟨⟨h1, h2, _⟩, h4⟩; exact ⟨h1, h2, h4⟩
        · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2, lt_trans h3 hrpos⟩, h3⟩
      have hpart_neg : ∑ x ∈ A.filter (fun x ↦ x < 0),
          max (-tropJump (fun t ↦ (g t) ^ n) j x) 0 * (r - |x|) ^ j ≤
          (Nat.choose n j : ℝ) * (B + K) ^ (n - j) * (j : ℝ) * K ^ (j - 1) * K * r ^ n := by
        rw [hA_neg]
        have hpt : ∀ x ∈ S.filter (fun x ↦ -r < x ∧ x < 0),
            max (-tropJump (fun t ↦ (g t) ^ n) j x) 0 * (r - |x|) ^ j ≤
              (Nat.choose n j : ℝ) * (B + K) ^ (n - j) * (j : ℝ) * K ^ (j - 1) *
                r ^ (n - 1) * (tropJump g 1 x * (r - |x|)) := by
          intro x hx
          have hxneg : x < 0 := (Finset.mem_filter.mp hx).2.2
          have hxgt : -r < x := (Finset.mem_filter.mp hx).2.1
          have hax : |x| = -x := abs_of_neg hxneg
          have hsub_nn : 0 ≤ r - |x| := by linarith
          have hsub_le : r - |x| ≤ r := sub_le_self r (abs_nonneg x)
          have hgx_abs : |g x| ≤ (B + K) * r := by
            have hhi : g x ≤ g 0 := hg_mono hxneg.le
            have hlo : g 0 + K * x ≤ g x := by
              have := linear_lower_bound_left hg hxneg.le; dsimp only [K]; linarith
            have habs : |g x| ≤ B + K * r := by
              rw [abs_le]; constructor <;>
                [linarith [neg_abs_le (g 0), mul_le_mul_of_nonneg_left hxgt.le hK];
                 linarith [le_abs_self (g 0), mul_nonneg hK hrpos.le]]
            calc |g x| ≤ B + K * r := habs
              _ ≤ B * r + K * r := by nlinarith
              _ = (B + K) * r := by ring
          have hrK : rSlope g x ≤ K := rSlope_le_lSlope_of_lt hg hxneg
          have hpow_diff : (rSlope g x) ^ j - (lSlope g x) ^ j ≤
              (j : ℝ) * K ^ (j - 1) * tropJump g 1 x := by
            rw [tropJump_one_eq_sub_slopes]
            exact pow_sub_pow_le (hnd x) (lSlope_le_rSlope hg x) hrK hj'.1
          have habs_jump : max (-tropJump (fun t ↦ (g t) ^ n) j x) 0 ≤
              (Nat.choose n j : ℝ) * ((B + K) * r) ^ (n - j) *
                ((j : ℝ) * K ^ (j - 1) * tropJump g 1 x) := by
            refine le_trans (max_le (neg_le_abs _) (abs_nonneg _)) ?_
            rw [tropJump_pow_one hg.isTropicalMeromorphic n j x, sgnRight_neg hxneg,
              sgnLeft_neg hxneg,
              show ((rightPoly g x).derivative.eval x) = rSlope g x from rfl,
              show ((leftPoly g x).derivative.eval x) = lSlope g x from rfl,
              ← mul_sub, abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
              abs_pow, abs_pow, abs_neg, abs_one, one_pow, one_mul,
              abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (hnd x) (lSlope_le_rSlope hg x) j))]
            exact mul_le_mul
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hgx_abs _)
                (Nat.cast_nonneg _))
              hpow_diff
              (sub_nonneg.mpr (pow_le_pow_left₀ (hnd x) (lSlope_le_rSlope hg x) j))
              (by positivity)
          have hpow_r : (r - |x|) ^ j ≤ r ^ (j - 1) * (r - |x|) := by
            have hj_eq : j = (j - 1) + 1 := by omega
            conv_lhs => rw [hj_eq, pow_succ]
            exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hsub_nn hsub_le _) hsub_nn
          have hr_exp : r ^ (n - j) * r ^ (j - 1) = r ^ (n - 1) := by
            rw [← pow_add, show n - j + (j - 1) = n - 1 by have := hj'.1; have := hj'.2; omega]
          calc max (-tropJump (fun t ↦ (g t) ^ n) j x) 0 * (r - |x|) ^ j
              ≤ ((Nat.choose n j : ℝ) * ((B + K) * r) ^ (n - j) *
                  ((j : ℝ) * K ^ (j - 1) * tropJump g 1 x)) * (r ^ (j - 1) * (r - |x|)) :=
                mul_le_mul habs_jump hpow_r (pow_nonneg hsub_nn j) (by
                  have := hg.tropJump_nonneg x ⟨le_rfl, le_rfl⟩; positivity)
            _ = (Nat.choose n j : ℝ) * (B + K) ^ (n - j) * (j : ℝ) * K ^ (j - 1) *
                  (r ^ (n - j) * r ^ (j - 1)) * (tropJump g 1 x * (r - |x|)) := by
                rw [mul_pow]; ring
            _ = _ := by rw [hr_exp]
        calc ∑ x ∈ S.filter (fun x ↦ -r < x ∧ x < 0),
              max (-tropJump (fun t ↦ (g t) ^ n) j x) 0 * (r - |x|) ^ j
            ≤ ∑ x ∈ S.filter (fun x ↦ -r < x ∧ x < 0),
                (Nat.choose n j : ℝ) * (B + K) ^ (n - j) * (j : ℝ) * K ^ (j - 1) *
                  r ^ (n - 1) * (tropJump g 1 x * (r - |x|)) := Finset.sum_le_sum hpt
          _ = (Nat.choose n j : ℝ) * (B + K) ^ (n - j) * (j : ℝ) * K ^ (j - 1) *
                r ^ (n - 1) * ∑ x ∈ S.filter (fun x ↦ -r < x ∧ x < 0),
                  tropJump g 1 x * (r - |x|) := (Finset.mul_sum ..).symm
          _ ≤ (Nat.choose n j : ℝ) * (B + K) ^ (n - j) * (j : ℝ) * K ^ (j - 1) *
                r ^ (n - 1) * (K * r) :=
              mul_le_mul_of_nonneg_left htel_neg (by positivity)
          _ = (Nat.choose n j : ℝ) * (B + K) ^ (n - j) * (j : ℝ) * K ^ (j - 1) * K * r ^ n := by
              have hn_eq : r ^ (n - 1) * r = r ^ n := by
                rw [← pow_succ, Nat.sub_add_cancel hn]
              calc (Nat.choose n j : ℝ) * (B + K) ^ (n - j) * (j : ℝ) * K ^ (j - 1) *
                    r ^ (n - 1) * (K * r)
                  = (Nat.choose n j : ℝ) * (B + K) ^ (n - j) * (j : ℝ) * K ^ (j - 1) * K *
                      (r ^ (n - 1) * r) := by ring
                _ = _ := by rw [hn_eq]
      have hpart_nn : ∑ x ∈ A.filter (fun x ↦ ¬ x < 0),
          max (-tropJump (fun t ↦ (g t) ^ n) j x) 0 * (r - |x|) ^ j ≤
          (∑ x ∈ S₀, max (-tropJump (fun t ↦ (g t) ^ n) j x) 0) * r ^ n := by
        have hzero_out : ∀ x ∈ A.filter (fun x ↦ ¬ x < 0), x ∉ S₀ →
            max (-tropJump (fun t ↦ (g t) ^ n) j x) 0 * (r - |x|) ^ j = 0 := by
          intro x hx hxS0
          have hx0 : 0 ≤ x := not_lt.mp (Finset.mem_filter.mp hx).2
          have hj_nn : 0 ≤ tropJump (fun t ↦ (g t) ^ n) j x := by
            rcases le_or_gt x R with hxR | hxR
            · by_contra hlt
              exact hxS0 ((Set.Finite.mem_toFinset _).mpr ⟨⟨hx0, hxR⟩, j, hj', (not_le.mp hlt).ne⟩)
            · exact hgtR x hxR j hj'
          rw [max_eq_right (neg_nonpos.mpr hj_nn), zero_mul]
        have hsub : ∑ x ∈ A.filter (fun x ↦ ¬ x < 0),
              max (-tropJump (fun t ↦ (g t) ^ n) j x) 0 * (r - |x|) ^ j =
            ∑ x ∈ (A.filter (fun x ↦ ¬ x < 0)) ∩ S₀,
              max (-tropJump (fun t ↦ (g t) ^ n) j x) 0 * (r - |x|) ^ j :=
          (Finset.sum_subset Finset.inter_subset_left fun x hx hxnot ↦
            hzero_out x hx fun hxS0 ↦ hxnot (Finset.mem_inter.mpr ⟨hx, hxS0⟩)).symm
        rw [hsub, Finset.sum_mul]
        refine (Finset.sum_le_sum fun x hx ↦ ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun _ _ _ ↦
            mul_nonneg (le_max_right _ _) (by positivity))
        have hxA := (Finset.mem_filter.mp (Finset.mem_inter.mp hx).1).1
        have hsub_nn : 0 ≤ r - |x| :=
          sub_nonneg.mpr (le_of_lt (abs_lt.mpr (Finset.mem_filter.mp hxA).2))
        exact mul_le_mul_of_nonneg_left
          ((pow_le_pow_left₀ hsub_nn (sub_le_self r (abs_nonneg x)) j).trans
            (pow_le_pow_right₀ hr hj'.2)) (le_max_right _ _)
      rw [hsplit]
      linarith
    calc ∑ j ∈ Finset.Icc 1 n, tropCounting (fun t ↦ (g t) ^ n) j r
        ≤ ∑ j ∈ Finset.Icc 1 n,
            ((∑ x ∈ S₀, max (-tropJump (fun t ↦ (g t) ^ n) j x) 0) / 2 +
              ((Nat.choose n j : ℝ) * (B + K) ^ (n - j) * (j : ℝ) * K ^ (j - 1) * K) / 2) *
                r ^ n := Finset.sum_le_sum hterm
      _ = (C₁ + C₂) * r ^ n := by
          dsimp only [C₁, C₂]
          simp_rw [← Finset.sum_mul, Finset.sum_add_distrib, div_eq_mul_inv, ← Finset.sum_mul]
  · push Not at hpos
    have hconst : ∀ x : ℝ, g x = g 0 := fun x ↦ by
      have h0 : ∀ y : ℝ, rSlope g y = 0 ∧ lSlope g y = 0 := fun y ↦
        ⟨le_antisymm (hpos y) (le_trans (hnd y) (lSlope_le_rSlope hg y)),
         le_antisymm (le_trans (lSlope_le_rSlope hg y) (hpos y)) (hnd y)⟩
      rcases le_total 0 x with hx | hx
      · have h1 := linear_lower_bound_right hg hx
        have h2 := linear_lower_bound_left hg hx
        rw [(h0 0).1] at h1
        rw [(h0 x).2] at h2
        linarith
      · have h1 := linear_lower_bound_right hg hx
        have h2 := linear_lower_bound_left hg hx
        rw [(h0 x).1] at h1
        rw [(h0 0).2] at h2
        linarith
    refine ⟨0, le_rfl, fun r _ ↦ ?_⟩
    have heq : (fun t ↦ (g t) ^ n) = fun _ ↦ (g 0) ^ n := by ext t; rw [hconst t]
    rw [heq, Finset.sum_eq_zero fun j hj ↦
      tropCounting_eq_zero_of_entire (isTropicalEntire_const n ((g 0) ^ n))
        (Finset.mem_Icc.mp hj) r]
    simp

/-- For any `1`-st tropical entire function `g` and `n ≥ 1`, the total pole counting function of
`g ^ n` satisfies `\sum_{j=1}^n N^{(j)}(r, g^n) = O(r^n)` as `r → ∞`. -/
theorem sum_tropCounting_pow_isBigO {g : ℝ → ℝ} (hg : IsTropicalEntire 1 g) {n : ℕ} (hn : 1 ≤ n) :
    (fun r ↦ ∑ j ∈ Finset.Icc 1 n, tropCounting (fun x ↦ (g x) ^ n) j r) =O[Filter.atTop]
      (fun r ↦ r ^ n) := by
  have hbound : ∃ C : ℝ, 0 ≤ C ∧
      ∀ r ≥ 1, ∑ j ∈ Finset.Icc 1 n, tropCounting (fun x ↦ (g x) ^ n) j r ≤ C * r ^ n := by
    by_cases h1 : (∃ x₁ : ℝ, 0 < rSlope g x₁) ∧ (∃ x₂ : ℝ, lSlope g x₂ < 0)
    · rcases h1 with ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩
      let R₁ : ℝ := max x₁ 0 + max (-g x₁) 0 / rSlope g x₁ + 1
      let R₂ : ℝ := max (-x₂) 0 + max (-g x₂) 0 / (-lSlope g x₂) + 1
      let R : ℝ := max R₁ R₂
      have hR1_nn : 0 ≤ R₁ := by
        dsimp only [R₁]
        have : 0 ≤ max (-g x₁) 0 / rSlope g x₁ := div_nonneg (le_max_right _ _) hx₁.le
        linarith [le_max_right x₁ 0]
      have hR2_nn : 0 ≤ R₂ := by
        dsimp only [R₂]
        have : 0 ≤ max (-g x₂) 0 / (-lSlope g x₂) :=
          div_nonneg (le_max_right _ _) (neg_nonneg.mpr hx₂.le)
        linarith [le_max_right (-x₂) 0]
      have hR_nn : 0 ≤ R := le_trans hR1_nn (le_max_left R₁ R₂)
      refine sum_tropCounting_le_of_compact_poles
        (isTropicalMeromorphic_pow_one hg.isTropicalMeromorphic n) hn (a := -R) (b := R)
        (by linarith) fun x hx j _ ↦ ?_
      have hnot : x < -R ∨ R < x := by
        simp only [Set.mem_Icc, not_and_or, not_le] at hx; exact hx
      rcases hnot with hlt | hgt
      · have hxneg : x < 0 := by linarith
        have hxx2 : x < x₂ := by
          have : R₂ ≤ R := le_max_right R₁ R₂
          dsimp only [R₂] at this
          have : 0 ≤ max (-g x₂) 0 / (-lSlope g x₂) :=
            div_nonneg (le_max_right _ _) (neg_nonneg.mpr hx₂.le)
          linarith [le_max_left (-x₂) 0]
        have hsl : rSlope g x ≤ 0 := (rSlope_le_lSlope_of_lt hg hxx2).trans hx₂.le
        have hgx : 0 ≤ g x := by
          have h1 := linear_lower_bound_left hg hxx2.le
          have h2 : max (-g x₂) 0 / (-lSlope g x₂) ≤ x₂ - x := by
            have : R₂ ≤ R := le_max_right R₁ R₂
            dsimp only [R₂] at this; linarith [le_max_left (-x₂) 0]
          have h3 : max (-g x₂) 0 ≤ (-lSlope g x₂) * (x₂ - x) := by
            have := mul_le_mul_of_nonneg_left h2 (neg_pos.mpr hx₂).le
            rwa [mul_div_cancel₀ _ (neg_pos.mpr hx₂).ne'] at this
          linarith [le_max_left (-g x₂) 0]
        exact tropJump_pow_nonneg_of_neg hg n j hxneg hgx hsl
      · have hxpos : 0 < x := by linarith
        have hx1x : x₁ < x := by
          have : R₁ ≤ R := le_max_left R₁ R₂
          dsimp only [R₁] at this
          have : 0 ≤ max (-g x₁) 0 / rSlope g x₁ := div_nonneg (le_max_right _ _) hx₁.le
          linarith [le_max_left x₁ 0]
        have hsl : 0 ≤ lSlope g x := hx₁.le.trans (rSlope_le_lSlope_of_lt hg hx1x)
        have hgx : 0 ≤ g x := by
          have h1 := linear_lower_bound_right hg hx1x.le
          have h2 : max (-g x₁) 0 / rSlope g x₁ ≤ x - x₁ := by
            have : R₁ ≤ R := le_max_left R₁ R₂
            dsimp only [R₁] at this; linarith [le_max_left x₁ 0]
          have h3 : max (-g x₁) 0 ≤ rSlope g x₁ * (x - x₁) := by
            have := mul_le_mul_of_nonneg_left h2 hx₁.le
            rwa [mul_div_cancel₀ _ hx₁.ne'] at this
          linarith [le_max_left (-g x₁) 0]
        exact tropJump_pow_nonneg_of_pos hg n j hxpos hgx hsl
    · rw [not_and_or] at h1
      push Not at h1
      rcases h1 with hnoninc | hnondec
      · have hg_neg : IsTropicalEntire 1 (fun t ↦ g (-t)) := isTropicalEntire_comp_neg hg
        have hnd : ∀ x : ℝ, 0 ≤ lSlope (fun t ↦ g (-t)) x := fun x ↦ by
          rw [lSlope_comp_neg]; linarith [hnoninc (-x)]
        obtain ⟨C, hC, hle⟩ := sum_tropCounting_pow_le_of_nondec hg_neg hn hnd
        refine ⟨C, hC, fun r hr ↦ ?_⟩
        have hmer := isTropicalMeromorphic_pow_one hg.isTropicalMeromorphic n
        have heq : ∑ j ∈ Finset.Icc 1 n, tropCounting (fun x ↦ (g x) ^ n) j r =
            ∑ j ∈ Finset.Icc 1 n, tropCounting (fun x ↦ (g (-x)) ^ n) j r :=
          Finset.sum_congr rfl fun j hj ↦ (tropCounting_neg_arg hmer (Finset.mem_Icc.mp hj) r).symm
        rw [heq]; exact hle r hr
      · exact sum_tropCounting_pow_le_of_nondec hg hn hnondec
  rcases hbound with ⟨C, hC, hle⟩
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with r hr
  have hmer := isTropicalMeromorphic_pow_one hg.isTropicalMeromorphic n
  have hnn : 0 ≤ ∑ j ∈ Finset.Icc 1 n, tropCounting (fun x ↦ (g x) ^ n) j r :=
    Finset.sum_nonneg fun j hj ↦ tropCounting_nonneg hmer (Finset.mem_Icc.mp hj) r
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnn, abs_of_nonneg (by positivity)]
  exact hle r hr

/-! ### 3. Growth Condition Equivalences and Ordinary Fermat Second Main Theorem -/

/-- For a `1`-st tropical holomorphic curve `f`, the condition `r = o(T_f(r))` is equivalent to
`\limsup_{r \to \infty} r / T_f(r) = 0` in `ENNReal` (where `r / 0 = ∞` for `r > 0`). -/
theorem isLittleO_id_tropCartanChar_iff_limsup_eq_zero {m : ℕ} {f : Fin (m + 1) → ℝ → ℝ}
    (hf : IsTropHolomorphicCurve 1 m f) :
    (fun r ↦ r) =o[Filter.atTop] tropCartanChar f ↔
      Filter.limsup (fun r ↦ ENNReal.ofReal r / ENNReal.ofReal (tropCartanChar f r))
        Filter.atTop = 0 := by
  constructor
  · intro ho
    refine le_antisymm ?_ bot_le
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    rw [zero_add]
    have hε' : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
    refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [Asymptotics.isLittleO_iff.mp ho hε', Filter.eventually_gt_atTop (0 : ℝ)]
      with r hr hpos
    have hTnn : 0 ≤ tropCartanChar f r := tropCartanChar_nonneg hf hpos.le
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hpos, abs_of_nonneg hTnn] at hr
    have hTpos : 0 < tropCartanChar f r := by nlinarith
    rw [← ENNReal.ofReal_div_of_pos hTpos, show (ε : ENNReal) = ENNReal.ofReal (ε : ℝ) by
      exact (ENNReal.ofReal_coe_nnreal).symm]
    exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hTpos).mpr hr)
  · intro hlim
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hlt : Filter.limsup (fun r ↦ ENNReal.ofReal r / ENNReal.ofReal (tropCartanChar f r))
        Filter.atTop < ENNReal.ofReal c := by
      rw [hlim]; exact ENNReal.ofReal_pos.mpr hc
    have hev := Filter.eventually_lt_of_limsup_lt hlt (by isBoundedDefault)
    filter_upwards [hev, Filter.eventually_gt_atTop (0 : ℝ)] with r hr hpos
    have hTnn : 0 ≤ tropCartanChar f r := tropCartanChar_nonneg hf hpos.le
    have hTpos : 0 < tropCartanChar f r := by
      rcases eq_or_lt_of_le hTnn with h0 | hgt
      · rw [← h0, ENNReal.ofReal_zero, ENNReal.div_zero (ENNReal.ofReal_pos.mpr hpos).ne'] at hr
        exact absurd hr (not_lt.mpr le_top)
      · exact hgt
    rw [← ENNReal.ofReal_div_of_pos hTpos, ENNReal.ofReal_lt_ofReal_iff hc] at hr
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hpos, abs_of_nonneg hTnn]
    exact ((div_le_iff₀ hTpos).mp hr.le)

/-- For a `1`-st tropical holomorphic curve `f`, `r = o(T_f(r))` is equivalent to `T_f(r) > 0`
eventually and `r / T_f(r) → 0`. -/
theorem isLittleO_id_tropCartanChar_iff_tendsto_div {m : ℕ} {f : Fin (m + 1) → ℝ → ℝ}
    (hf : IsTropHolomorphicCurve 1 m f) :
    (fun r ↦ r) =o[Filter.atTop] tropCartanChar f ↔
      (∀ᶠ r in Filter.atTop, 0 < tropCartanChar f r) ∧
        Filter.Tendsto (fun r ↦ r / tropCartanChar f r) Filter.atTop (nhds 0) := by
  constructor
  · intro ho
    have hposT : ∀ᶠ r in Filter.atTop, 0 < tropCartanChar f r := by
      filter_upwards [Asymptotics.isLittleO_iff.mp ho zero_lt_one,
        Filter.eventually_gt_atTop (0 : ℝ)] with r hr hpos
      have hTnn := tropCartanChar_nonneg hf hpos.le
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hpos, abs_of_nonneg hTnn, one_mul] at hr
      linarith
    refine ⟨hposT, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    have hev : ∀ᶠ r in Filter.atTop, dist (r / tropCartanChar f r) 0 < ε := by
      filter_upwards [Asymptotics.isLittleO_iff.mp ho (half_pos hε),
        Filter.eventually_gt_atTop (0 : ℝ), hposT] with r hr hpos hTp
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hpos, abs_of_pos hTp] at hr
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hpos.le hTp.le)]
      exact lt_of_le_of_lt ((div_le_iff₀ hTp).mpr hr) (half_lt_self hε)
    exact Filter.eventually_atTop.mp hev
  · rintro ⟨hposT, htend⟩
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨R, hR⟩ := Metric.tendsto_atTop.mp htend c hc
    filter_upwards [Filter.eventually_ge_atTop (max R 1), hposT] with r hr hTp
    have hpos : 0 < r := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right R 1) hr)
    have hlt := hR r (le_trans (le_max_left R 1) hr)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hpos.le hTp.le)] at hlt
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hpos, abs_of_pos hTp]
    exact (div_le_iff₀ hTp).mp hlt.le

private lemma tropCounting_smul_of_nonneg {n : ℕ} {c : ℝ} (hc : 0 ≤ c) {f : ℝ → ℝ}
    (hf : IsTropicalMeromorphic n f) {j : ℕ} (hj : j ∈ Set.Icc 1 n) (r : ℝ) :
    tropCounting (c • f) j r = c * tropCounting f j r := by
  classical
  let S := ((finite_tropJump_ne_zero hf (-r) r).union
    (finite_tropJump_ne_zero (hf.smul c) (-r) r)).toFinset
  have hS1 : ∀ x ∈ Set.Ioo (-r) r, tropJump f j x < 0 → x ∈ S := fun x hx hlt ↦
    (Set.Finite.mem_toFinset _).mpr <| Or.inl ⟨⟨hx.1.le, hx.2.le⟩, j, hj, hlt.ne⟩
  have hS2 : ∀ x ∈ Set.Ioo (-r) r, tropJump (c • f) j x < 0 → x ∈ S := fun x hx hlt ↦
    (Set.Finite.mem_toFinset _).mpr <| Or.inr ⟨⟨hx.1.le, hx.2.le⟩, j, hj, hlt.ne⟩
  rw [tropCounting_eq_sum (hf.smul c) hj r hS2, tropCounting_eq_sum hf hj r hS1,
    mul_div_assoc', Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [tropJump_smul, ← mul_neg, ← mul_zero c, ← mul_max_of_nonneg _ _ hc, mul_zero, mul_assoc]

private lemma tropCounting_finset_sum_le {ι : Type*} {n : ℕ} (s : Finset ι) {g : ι → ℝ → ℝ}
    (hg : ∀ i ∈ s, IsTropicalMeromorphic n (g i)) {j : ℕ} (hj : j ∈ Set.Icc 1 n) (r : ℝ) :
    tropCounting (fun x ↦ ∑ i ∈ s, g i x) j r ≤ ∑ i ∈ s, tropCounting (g i) j r := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rw [tropCounting_eq_zero_of_entire (isTropicalEntire_const n 0) hj r]
  | insert a t ha ih =>
    have hins : (fun x ↦ ∑ i ∈ insert a t, g i x) = g a + fun x ↦ ∑ i ∈ t, g i x := by
      ext x; simp [Finset.sum_insert ha]
    rw [hins, Finset.sum_insert ha]
    have hta : IsTropicalMeromorphic n (g a) := hg a (Finset.mem_insert_self a t)
    have htt : IsTropicalMeromorphic n (fun x ↦ ∑ i ∈ t, g i x) :=
      isTropicalMeromorphic_finset_sum t fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    exact (tropCounting_add_le hta htt hj r).trans
      (add_le_add le_rfl (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)))

/-- Pole counting of an ordinary homogeneous Fermat polynomial with positive coefficients composed
with a `1`-st tropical holomorphic curve satisfies `\sum_{j=1}^n N^{(j)}(r, \mathcal{P} \circ f)
= o(T_f(r)^n)` whenever `r = o(T_f(r))`. -/
theorem sum_tropCounting_evalOrdinaryFermatPoly_isLittleO {m n : ℕ} (hn : 1 ≤ n)
    {f : Fin (m + 1) → ℝ → ℝ} (hf : IsTropHolomorphicCurve 1 m f) {α : Fin (m + 1) → ℝ}
    (hα : ∀ i, 0 < α i) (hgrowth : (fun r ↦ r) =o[Filter.atTop] tropCartanChar f) :
    (fun r ↦ ∑ j ∈ Finset.Icc 1 n, tropCounting (evalOrdinaryFermatPoly n α f) j r)
      =o[Filter.atTop] (fun r ↦ (tropCartanChar f r) ^ n) := by
  have hpow_o : (fun r ↦ r ^ n) =o[Filter.atTop] (fun r ↦ (tropCartanChar f r) ^ n) :=
    hgrowth.pow (by omega)
  have hsum_O : (fun r ↦ ∑ i : Fin (m + 1), α i *
        ∑ j ∈ Finset.Icc 1 n, tropCounting (fun x ↦ (f i x) ^ n) j r)
      =O[Filter.atTop] (fun r ↦ r ^ n) := by
    have hsum_gen : ∀ s : Finset (Fin (m + 1)),
        (fun r ↦ ∑ i ∈ s, α i *
          ∑ j ∈ Finset.Icc 1 n, tropCounting (fun x ↦ (f i x) ^ n) j r)
        =O[Filter.atTop] (fun r ↦ r ^ n) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp [Asymptotics.isBigO_zero]
      | insert a t ha ih =>
        have hins : (fun r ↦ ∑ i ∈ insert a t, α i *
              ∑ j ∈ Finset.Icc 1 n, tropCounting (fun x ↦ (f i x) ^ n) j r) =
            (fun r ↦ α a * ∑ j ∈ Finset.Icc 1 n, tropCounting (fun x ↦ (f a x) ^ n) j r +
              ∑ i ∈ t, α i * ∑ j ∈ Finset.Icc 1 n, tropCounting (fun x ↦ (f i x) ^ n) j r) := by
          ext r; rw [Finset.sum_insert ha]
        rw [hins]
        exact ((sum_tropCounting_pow_isBigO (hf a) hn).const_mul_left (α a)).add ih
    exact hsum_gen Finset.univ
  have hle : ∀ r : ℝ,
      ‖∑ j ∈ Finset.Icc 1 n, tropCounting (evalOrdinaryFermatPoly n α f) j r‖ ≤
        ‖∑ i : Fin (m + 1), α i *
          ∑ j ∈ Finset.Icc 1 n, tropCounting (fun x ↦ (f i x) ^ n) j r‖ := by
    intro r
    have hPmer := evalOrdinaryFermatPoly_meromorphic n α hf
    have hnnL : 0 ≤ ∑ j ∈ Finset.Icc 1 n, tropCounting (evalOrdinaryFermatPoly n α f) j r :=
      Finset.sum_nonneg fun j hj ↦ tropCounting_nonneg hPmer (Finset.mem_Icc.mp hj) r
    have hnnR : 0 ≤ ∑ i : Fin (m + 1), α i *
        ∑ j ∈ Finset.Icc 1 n, tropCounting (fun x ↦ (f i x) ^ n) j r :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hα i).le <|
        Finset.sum_nonneg fun j hj ↦
          tropCounting_nonneg (isTropicalMeromorphic_pow_one (hf.meromorphic i) n)
            (Finset.mem_Icc.mp hj) r
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnnL, abs_of_nonneg hnnR]
    calc ∑ j ∈ Finset.Icc 1 n, tropCounting (evalOrdinaryFermatPoly n α f) j r
        ≤ ∑ j ∈ Finset.Icc 1 n,
            ∑ i : Fin (m + 1), tropCounting (α i • fun x ↦ (f i x) ^ n) j r :=
          Finset.sum_le_sum fun j hj ↦ by
            rw [evalOrdinaryFermatPoly_def]
            exact tropCounting_finset_sum_le Finset.univ
              (fun i _ ↦ (isTropicalMeromorphic_pow_one (hf.meromorphic i) n).smul (α i))
              (Finset.mem_Icc.mp hj) r
      _ = ∑ i : Fin (m + 1), ∑ j ∈ Finset.Icc 1 n,
            α i * tropCounting (fun x ↦ (f i x) ^ n) j r := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
          exact tropCounting_smul_of_nonneg (hα i).le
            (isTropicalMeromorphic_pow_one (hf.meromorphic i) n) (Finset.mem_Icc.mp hj) r
      _ = _ := Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum ..).symm
  exact (Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun r ↦ by
    simpa using hle r)).trans (hsum_O) |>.trans_isLittleO hpow_o

private lemma pow_add_pow_le_add_pow {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ∀ {n : ℕ}, 1 ≤ n → u ^ n + v ^ n ≤ (u + v) ^ n
  | 0, h => by omega
  | 1, _ => by simp
  | n + 2, _ => by
    have ih := pow_add_pow_le_add_pow hu hv (n := n + 1) (by omega)
    have h1 : 0 ≤ u * v ^ (n + 1) := by positivity
    have h2 : 0 ≤ v * u ^ (n + 1) := by positivity
    have h3 : (u + v) * (u ^ (n + 1) + v ^ (n + 1)) ≤ (u + v) * (u + v) ^ (n + 1) :=
      mul_le_mul_of_nonneg_left ih (add_nonneg hu hv)
    have h4 : u ^ (n + 2) + v ^ (n + 2) ≤ (u + v) * (u ^ (n + 1) + v ^ (n + 1)) := by
      have hexp : (u + v) * (u ^ (n + 1) + v ^ (n + 1)) =
          u ^ (n + 2) + v ^ (n + 2) + (u * v ^ (n + 1) + v * u ^ (n + 1)) := by
        rw [pow_succ', pow_succ']; ring
      linarith
    calc u ^ (n + 2) + v ^ (n + 2)
        ≤ (u + v) * (u ^ (n + 1) + v ^ (n + 1)) := h4
      _ ≤ (u + v) * (u + v) ^ (n + 1) := h3
      _ = (u + v) ^ (n + 2) := (pow_succ' (u + v) (n + 1)).symm

private lemma power_mean_bounds {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) {n : ℕ} (hn : 1 ≤ n) :
    ((u + v) / 2) ^ n ≤ (u ^ n + v ^ n) / 2 ∧
      (u ^ n + v ^ n) / 2 ≤ (2 : ℝ) ^ (n - 1) * ((u + v) / 2) ^ n := by
  constructor
  · have hconv := (convexOn_pow (𝕜 := ℝ) n).2 hu hv (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hconv
    convert hconv using 1 <;> ring
  · have hpow : (2 : ℝ) ^ (n - 1) * ((u + v) / 2) ^ n = (u + v) ^ n / 2 := by
      rw [div_pow, mul_div_assoc', show (2 : ℝ) ^ n = (2 : ℝ) ^ (n - 1) * 2 by
        rw [← pow_succ, Nat.sub_add_cancel hn]]
      have hne : (2 : ℝ) ^ (n - 1) ≠ 0 := by positivity
      field_simp [hne]
    rw [hpow]
    exact div_le_div_of_nonneg_right (pow_add_pow_le_add_pow hu hv hn) (by norm_num)

/-- Second main theorem for an ordinary homogeneous Fermat polynomial composed with a `1`-st
tropical holomorphic curve, assuming `r = o(T_f(r))`. -/
theorem tropSMT_ordinaryFermat_of_isLittleO {m n : ℕ} (hn : 1 ≤ n)
    {f : Fin (m + 1) → ℝ → ℝ} (hf : IsTropHolomorphicCurve 1 m f)
    {α : Fin (m + 1) → ℝ} (hα : ∀ i, 0 < α i)
    (hgrowth : (fun r ↦ r) =o[Filter.atTop] tropCartanChar f) :
    ∃ E : ℝ → ℝ, E =o[Filter.atTop] (fun r ↦ (tropCartanChar f r) ^ n) ∧
      ∀ᶠ r in Filter.atTop,
        Finset.univ.inf' Finset.univ_nonempty α * (tropCartanChar f r) ^ n ≤
          (∑ j ∈ Finset.Icc 1 n,
            tropCounting (tropInv (evalOrdinaryFermatPoly n α f)) j r) + E r ∧
        (∑ j ∈ Finset.Icc 1 n,
            tropCounting (tropInv (evalOrdinaryFermatPoly n α f)) j r) + E r ≤
          (2 : ℝ) ^ (n - 1) * (∑ i : Fin (m + 1), α i) * (tropCartanChar f r) ^ n := by
  let P := evalOrdinaryFermatPoly n α f
  let F := curveMax f
  let T := tropCartanChar f
  let S : ℝ → ℝ := fun r ↦ ∑ j ∈ Finset.Icc 1 n, tropCounting (tropInv P) j r
  let Np : ℝ → ℝ := fun r ↦ ∑ j ∈ Finset.Icc 1 n, tropCounting P j r
  let θ : ℝ := Finset.univ.inf' Finset.univ_nonempty α
  let sumAlpha : ℝ := ∑ i : Fin (m + 1), α i
  let Θ : ℝ := (2 : ℝ) ^ (n - 1) * sumAlpha
  have hθ_pos : 0 < θ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hα i
  have hsumAlpha_pos : 0 < sumAlpha :=
    Finset.sum_pos (fun i _ ↦ hα i) Finset.univ_nonempty
  have hθ_le_Θ : θ ≤ Θ := by
    have h1 : θ ≤ α 0 := Finset.inf'_le α (Finset.mem_univ 0)
    have h2 : α 0 ≤ sumAlpha := Finset.single_le_sum (fun i _ ↦ (hα i).le) (Finset.mem_univ 0)
    have h3 : (1 : ℝ) ≤ (2 : ℝ) ^ (n - 1) := one_le_pow₀ (by norm_num)
    dsimp only [Θ]; nlinarith
  -- Uniform affine lower bound for all coordinate functions `f i`
  let A : ℝ := Finset.univ.sup' Finset.univ_nonempty
    (fun i : Fin (m + 1) ↦ max |rSlope (f i) 0| |lSlope (f i) 0|)
  let B : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (m + 1) ↦ |f i 0|)
  have hA_nn : 0 ≤ A := le_trans (le_trans (abs_nonneg _) (le_max_left _ _))
    (Finset.le_sup' (fun i : Fin (m + 1) ↦ max |rSlope (f i) 0| |lSlope (f i) 0|)
      (Finset.mem_univ 0))
  have hB_nn : 0 ≤ B := le_trans (abs_nonneg _)
    (Finset.le_sup' (fun i : Fin (m + 1) ↦ |f i 0|) (Finset.mem_univ 0))
  have hf_lo : ∀ (i : Fin (m + 1)) (x : ℝ), -(A * |x| + B) ≤ f i x := fun i x ↦ by
    have h1 := affine_lower_bound_one (hf i) x
    have hAi : max |rSlope (f i) 0| |lSlope (f i) 0| ≤ A :=
      Finset.le_sup' (fun k : Fin (m + 1) ↦ max |rSlope (f k) 0| |lSlope (f k) 0|)
        (Finset.mem_univ i)
    have hBi : |f i 0| ≤ B :=
      Finset.le_sup' (fun k : Fin (m + 1) ↦ |f k 0|) (Finset.mem_univ i)
    nlinarith [abs_nonneg x]
  have hF_lo : ∀ x : ℝ, -(A * |x| + B) ≤ F x := fun x ↦
    (hf_lo 0 x).trans (le_curveMax f 0 x)
  -- Pointwise sandwich for `P x` in terms of `(max (F x) 0) ^ n`
  have hP_hi : ∀ x : ℝ, P x ≤ sumAlpha * (max (F x) 0) ^ n + sumAlpha * (A * |x| + B) ^ n :=
    fun x ↦ by
      have hterm : ∀ i : Fin (m + 1),
          α i * (f i x) ^ n ≤ α i * ((max (F x) 0) ^ n + (A * |x| + B) ^ n) := fun i ↦ by
        refine mul_le_mul_of_nonneg_left ?_ (hα i).le
        rcases le_or_gt 0 (f i x) with hnn | hneg
        · have hle : (f i x) ^ n ≤ (max (F x) 0) ^ n :=
            pow_le_pow_left₀ hnn ((le_curveMax f i x).trans (le_max_left _ _)) n
          have : 0 ≤ (A * |x| + B) ^ n := pow_nonneg (by positivity) n
          linarith
        · have habs : |f i x| ≤ A * |x| + B := by
            rw [abs_of_neg hneg]; linarith [hf_lo i x]
          have h1 : (f i x) ^ n ≤ (A * |x| + B) ^ n :=
            (le_abs_self _).trans (by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) habs n)
          have : 0 ≤ (max (F x) 0) ^ n := pow_nonneg (le_max_right _ _) n
          linarith
      calc P x = ∑ i : Fin (m + 1), α i * (f i x) ^ n := by rfl
        _ ≤ ∑ i : Fin (m + 1), α i * ((max (F x) 0) ^ n + (A * |x| + B) ^ n) :=
            Finset.sum_le_sum fun i _ ↦ hterm i
        _ = sumAlpha * ((max (F x) 0) ^ n + (A * |x| + B) ^ n) := (Finset.sum_mul ..).symm
        _ = _ := by ring
  have hP_lo : ∀ x : ℝ, θ * (max (F x) 0) ^ n - sumAlpha * (A * |x| + B) ^ n ≤ P x :=
    fun x ↦ by
      have hneg_i : ∀ i : Fin (m + 1), -(α i * (A * |x| + B) ^ n) ≤ α i * (f i x) ^ n :=
        fun i ↦ by
          rcases le_or_gt 0 (f i x) with hnn | hneg
          · have : 0 ≤ α i * (f i x) ^ n := mul_nonneg (hα i).le (pow_nonneg hnn n)
            have : 0 ≤ α i * (A * |x| + B) ^ n :=
              mul_nonneg (hα i).le (pow_nonneg (by positivity) n)
            linarith
          · have habs : |f i x| ≤ A * |x| + B := by
              rw [abs_of_neg hneg]; linarith [hf_lo i x]
            have h1 : -(A * |x| + B) ^ n ≤ (f i x) ^ n := by
              have := neg_abs_le ((f i x) ^ n)
              rw [abs_pow] at this
              linarith [pow_le_pow_left₀ (abs_nonneg _) habs n]
            nlinarith [hα i]
      rcases le_or_gt 0 (F x) with hFnn | hFneg
      · obtain ⟨i₀, hi₀⟩ := exists_curveMax_eq f x
        have hi₀_ge : θ * (max (F x) 0) ^ n - α i₀ * (A * |x| + B) ^ n ≤ α i₀ * (f i₀ x) ^ n := by
          rw [max_eq_left hFnn]
          change θ * (curveMax f x) ^ n - α i₀ * (A * |x| + B) ^ n ≤ α i₀ * (f i₀ x) ^ n
          rw [hi₀]
          have h1 : θ * (f i₀ x) ^ n ≤ α i₀ * (f i₀ x) ^ n :=
            mul_le_mul_of_nonneg_right (Finset.inf'_le α (Finset.mem_univ i₀))
              (pow_nonneg (hi₀ ▸ hFnn) n)
          have h2 : 0 ≤ α i₀ * (A * |x| + B) ^ n :=
            mul_nonneg (hα i₀).le (pow_nonneg (by positivity) n)
          linarith
        have hsplit : ∑ i : Fin (m + 1), α i * (f i x) ^ n =
            α i₀ * (f i₀ x) ^ n + ∑ i ∈ Finset.univ.erase i₀, α i * (f i x) ^ n :=
          (Finset.add_sum_erase _ _ (Finset.mem_univ i₀)).symm
        have hsplit_a : sumAlpha = α i₀ + ∑ i ∈ Finset.univ.erase i₀, α i :=
          (Finset.add_sum_erase _ _ (Finset.mem_univ i₀)).symm
        have hrest : -(∑ i ∈ Finset.univ.erase i₀, α i) * (A * |x| + B) ^ n ≤
            ∑ i ∈ Finset.univ.erase i₀, α i * (f i x) ^ n := by
          rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
          exact Finset.sum_le_sum fun i _ ↦ hneg_i i
        change θ * (max (F x) 0) ^ n - sumAlpha * (A * |x| + B) ^ n ≤ ∑ i, α i * (f i x) ^ n
        rw [hsplit, hsplit_a]; linarith
      · rw [max_eq_right hFneg.le, zero_pow (by omega), mul_zero, zero_sub]
        change -(sumAlpha * (A * |x| + B) ^ n) ≤ ∑ i, α i * (f i x) ^ n
        dsimp only [sumAlpha]
        rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
        exact Finset.sum_le_sum fun i _ ↦ hneg_i i
  -- Asymptotics of `u(r) = max (F r) 0`, `v(r) = max (F (-r)) 0`, and error terms
  let u : ℝ → ℝ := fun r ↦ max (F r) 0
  let v : ℝ → ℝ := fun r ↦ max (F (-r)) 0
  let M : ℝ → ℝ := fun r ↦ (u r + v r) / 2
  have h1_o_T : (fun _ : ℝ ↦ (1 : ℝ)) =o[Filter.atTop] T :=
    (Asymptotics.isBigO_iff.mpr ⟨1, by
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with r hr
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, abs_of_pos (by linarith), one_mul]
      exact hr⟩).trans_isLittleO hgrowth
  have hM_sub_T : (fun r ↦ M r - T r) =o[Filter.atTop] T := by
    have hO : (fun r ↦ M r - T r) =O[Filter.atTop] (fun r ↦ (A + B + |F 0|) * r) := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨1, ?_⟩
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with r hr
      have hu_diff : 0 ≤ u r - F r ∧ u r - F r ≤ A * r + B := by
        refine ⟨sub_nonneg.mpr (le_max_left _ _), ?_⟩
        dsimp only [u]
        rcases le_total 0 (F r) with h | h
        · rw [max_eq_left h, sub_self]; positivity
        · rw [max_eq_right h, zero_sub]
          have := hF_lo r; rw [abs_of_pos (by linarith)] at this; linarith
      have hv_diff : 0 ≤ v r - F (-r) ∧ v r - F (-r) ≤ A * r + B := by
        refine ⟨sub_nonneg.mpr (le_max_left _ _), ?_⟩
        dsimp only [v]
        rcases le_total 0 (F (-r)) with h | h
        · rw [max_eq_left h, sub_self]; positivity
        · rw [max_eq_right h, zero_sub]
          have := hF_lo (-r); rw [abs_neg, abs_of_pos (by linarith)] at this; linarith
      have hdiff_eq : M r - T r = ((u r - F r) + (v r - F (-r))) / 2 + F 0 := by
        dsimp only [M, T]; rw [tropCartanChar_def]; ring
      rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, hdiff_eq,
        abs_of_nonneg (by positivity : 0 ≤ (A + B + |F 0|) * r), abs_le]
      constructor
      · linarith [neg_abs_le (F 0), show B ≤ B * r by nlinarith,
          show |F 0| ≤ |F 0| * r by nlinarith [abs_nonneg (F 0)]]
      · linarith [le_abs_self (F 0), show B ≤ B * r by nlinarith,
          show |F 0| ≤ |F 0| * r by nlinarith [abs_nonneg (F 0)]]
    exact hO.trans_isLittleO (hgrowth.const_mul_left (A + B + |F 0|))
  have hT_pos : ∀ᶠ r in Filter.atTop, 0 < T r :=
    ((isLittleO_id_tropCartanChar_iff_tendsto_div hf).mp hgrowth).1
  have herr_pow : (fun r ↦ (M r) ^ n - (T r) ^ n) =o[Filter.atTop] (fun r ↦ (T r) ^ n) := by
    have hq_sub : Filter.Tendsto (fun r ↦ M r / T r - 1) Filter.atTop (nhds 0) := by
      have hdiv := hM_sub_T.tendsto_div_nhds_zero
      refine hdiv.congr' ?_
      filter_upwards [hT_pos] with r hTp
      field_simp [hTp.ne']
    have hq : Filter.Tendsto (fun r ↦ M r / T r) Filter.atTop (nhds 1) := by
      simpa using hq_sub.add_const (1 : ℝ)
    have hqn : Filter.Tendsto (fun r ↦ (M r / T r) ^ n - 1) Filter.atTop (nhds 0) := by
      simpa [one_pow] using (hq.pow n).sub_const (1 : ℝ)
    have hdiv_n : Filter.Tendsto (fun r ↦ ((M r) ^ n - (T r) ^ n) / (T r) ^ n)
        Filter.atTop (nhds 0) := by
      refine hqn.congr' ?_
      filter_upwards [hT_pos] with r hTp
      have hTpn : (T r) ^ n ≠ 0 := pow_ne_zero n hTp.ne'
      rw [div_pow]; field_simp [hTpn]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨R, hR⟩ := Metric.tendsto_atTop.mp hdiv_n c hc
    filter_upwards [Filter.eventually_ge_atTop R, hT_pos] with r hr hTp
    have hlt := hR r hr
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (pow_pos hTp n)] at hlt
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hTp n)]
    exact (div_le_iff₀ (pow_pos hTp n)).mp hlt.le
  have herr_lin : (fun r ↦ sumAlpha * (A * r + B) ^ n) =o[Filter.atTop] (fun r ↦ (T r) ^ n) := by
    have hB_o : (fun _ : ℝ ↦ B) =o[Filter.atTop] T := by
      simpa only [mul_one] using h1_o_T.const_mul_left B
    have hAB : (fun r ↦ A * r + B) =o[Filter.atTop] T :=
      (hgrowth.const_mul_left A).add hB_o
    exact (hAB.pow (by omega)).const_mul_left sumAlpha
  have hconst_o : (fun _ : ℝ ↦ P 0) =o[Filter.atTop] (fun r ↦ (T r) ^ n) := by
    have h1n : (fun _ : ℝ ↦ (1 : ℝ)) =o[Filter.atTop] (fun r ↦ (T r) ^ n) := by
      simpa [one_pow] using h1_o_T.pow (by omega : 0 < n)
    simpa using h1n.const_mul_left (P 0)
  have hNp_o : Np =o[Filter.atTop] (fun r ↦ (T r) ^ n) :=
    sum_tropCounting_evalOrdinaryFermatPoly_isLittleO hn hf hα hgrowth
  -- Define the clamped correction `E r` and verify both sandwich bounds and `E = o(T^n)`
  let eLo : ℝ → ℝ :=
    fun r ↦ -(θ * ((M r) ^ n - (T r) ^ n)) + sumAlpha * (A * r + B) ^ n + P 0 - Np r
  let eHi : ℝ → ℝ :=
    fun r ↦ Θ * ((M r) ^ n - (T r) ^ n) + sumAlpha * (A * r + B) ^ n - P 0 + Np r
  have heLo : eLo =o[Filter.atTop] (fun r ↦ (T r) ^ n) :=
    (((herr_pow.const_mul_left θ).neg_left.add herr_lin).add hconst_o).sub hNp_o
  have heHi : eHi =o[Filter.atTop] (fun r ↦ (T r) ^ n) :=
    (((herr_pow.const_mul_left Θ).add herr_lin).sub hconst_o).add hNp_o
  let E : ℝ → ℝ := fun r ↦ max (θ * (T r) ^ n - S r) 0 - max (S r - Θ * (T r) ^ n) 0
  have hS_bounds : ∀ r > 0,
      θ * (T r) ^ n - S r ≤ eLo r ∧ S r - Θ * (T r) ^ n ≤ eHi r := by
    intro r hr
    have hjen := sum_tropCounting_tropInv_sub_sum_tropCounting
      (evalOrdinaryFermatPoly_meromorphic n α hf) hr
    have hS_eq : S r = (P r + P (-r)) / 2 - P 0 + Np r := by
      dsimp only [S, Np]; linarith
    have hpm := power_mean_bounds (le_max_right (F r) 0) (le_max_right (F (-r)) 0) hn
    have h1 := hP_lo r; have h2 := hP_lo (-r)
    have h3 := hP_hi r; have h4 := hP_hi (-r)
    rw [abs_of_pos hr] at h1 h3
    rw [abs_neg, abs_of_pos hr] at h2 h4
    constructor
    · have hpm1 : θ * (M r) ^ n ≤ θ * ((u r) ^ n + (v r) ^ n) / 2 := by
        dsimp only [M, u, v]; nlinarith [hpm.1]
      dsimp only [eLo, u, v] at hpm1 ⊢; linarith
    · have hpm2 : sumAlpha * ((u r) ^ n + (v r) ^ n) / 2 ≤ Θ * (M r) ^ n := by
        dsimp only [M, u, v, Θ]
        have := mul_le_mul_of_nonneg_left hpm.2 hsumAlpha_pos.le
        linarith
      dsimp only [eHi, u, v] at hpm2 ⊢; linarith
  have hE_o : E =o[Filter.atTop] (fun r ↦ (T r) ^ n) := by
    have hle_abs : ∀ᶠ r in Filter.atTop, ‖E r‖ ≤ ‖eLo r‖ + ‖eHi r‖ := by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ), hT_pos] with r hr hTp
      have hord : θ * (T r) ^ n ≤ Θ * (T r) ^ n :=
        mul_le_mul_of_nonneg_right hθ_le_Θ (pow_nonneg hTp.le n)
      obtain ⟨hL, hH⟩ := hS_bounds r hr
      rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
      dsimp only [E]
      rcases lt_or_ge (S r) (θ * (T r) ^ n) with h1 | h1
      · rw [max_eq_left (by linarith), max_eq_right (by linarith), sub_zero,
          abs_of_nonneg (by linarith)]
        linarith [le_abs_self (eLo r), abs_nonneg (eHi r)]
      · rcases lt_or_ge (Θ * (T r) ^ n) (S r) with h2 | h2
        · rw [max_eq_right (by linarith), max_eq_left (by linarith), zero_sub, abs_neg,
            abs_of_nonneg (by linarith)]
          linarith [le_abs_self (eHi r), abs_nonneg (eLo r)]
        · rw [max_eq_right (by linarith), max_eq_right (by linarith), sub_self, abs_zero]
          positivity
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [hle_abs, Asymptotics.isLittleO_iff.mp heLo (half_pos hc),
      Asymptotics.isLittleO_iff.mp heHi (half_pos hc)] with r hr h1 h2
    linarith
  refine ⟨E, hE_o, ?_⟩
  filter_upwards [hT_pos] with r hTp
  have hord : θ * (T r) ^ n ≤ Θ * (T r) ^ n :=
    mul_le_mul_of_nonneg_right hθ_le_Θ (pow_nonneg hTp.le n)
  change θ * (T r) ^ n ≤ S r + E r ∧ S r + E r ≤ Θ * (T r) ^ n
  dsimp only [E]
  rcases lt_or_ge (S r) (θ * (T r) ^ n) with h1 | h1
  · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; constructor <;> linarith
  · rcases lt_or_ge (Θ * (T r) ^ n) (S r) with h2 | h2
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; constructor <;> linarith
    · rw [max_eq_right (by linarith), max_eq_right (by linarith)]; constructor <;> linarith

/-- Second main theorem for an ordinary homogeneous Fermat polynomial with positive coefficients
composed with a `1`-st tropical holomorphic curve satisfying
`\limsup_{r \to \infty} r / T_f(r) = 0`. -/
theorem tropSMT_ordinaryFermat {m n : ℕ} (hn : 1 ≤ n)
    {f : Fin (m + 1) → ℝ → ℝ} (hf : IsTropHolomorphicCurve 1 m f)
    {α : Fin (m + 1) → ℝ} (hα : ∀ i, 0 < α i)
    (hgrowth : Filter.limsup (fun r ↦ ENNReal.ofReal r / ENNReal.ofReal (tropCartanChar f r))
      Filter.atTop = 0) :
    ∃ E : ℝ → ℝ, E =o[Filter.atTop] (fun r ↦ (tropCartanChar f r) ^ n) ∧
      ∀ᶠ r in Filter.atTop,
        Finset.univ.inf' Finset.univ_nonempty α * (tropCartanChar f r) ^ n ≤
          (∑ j ∈ Finset.Icc 1 n,
            tropCounting (tropInv (evalOrdinaryFermatPoly n α f)) j r) + E r ∧
        (∑ j ∈ Finset.Icc 1 n,
            tropCounting (tropInv (evalOrdinaryFermatPoly n α f)) j r) + E r ≤
          (2 : ℝ) ^ (n - 1) * (∑ i : Fin (m + 1), α i) * (tropCartanChar f r) ^ n :=
  tropSMT_ordinaryFermat_of_isLittleO hn hf hα
    ((isLittleO_id_tropCartanChar_iff_limsup_eq_zero hf).mpr hgrowth)

/-- Epsilon-form of the second main theorem for an ordinary homogeneous Fermat polynomial. -/
theorem tropSMT_ordinaryFermat_eps {m n : ℕ} (hn : 1 ≤ n)
    {f : Fin (m + 1) → ℝ → ℝ} (hf : IsTropHolomorphicCurve 1 m f)
    {α : Fin (m + 1) → ℝ} (hα : ∀ i, 0 < α i)
    (hgrowth : Filter.limsup (fun r ↦ ENNReal.ofReal r / ENNReal.ofReal (tropCartanChar f r))
      Filter.atTop = 0) :
    ∀ ε > 0, ∀ᶠ r in Filter.atTop,
      (Finset.univ.inf' Finset.univ_nonempty α - ε) * (tropCartanChar f r) ^ n ≤
        (∑ j ∈ Finset.Icc 1 n,
          tropCounting (tropInv (evalOrdinaryFermatPoly n α f)) j r) ∧
      (∑ j ∈ Finset.Icc 1 n,
          tropCounting (tropInv (evalOrdinaryFermatPoly n α f)) j r) ≤
        ((2 : ℝ) ^ (n - 1) * (∑ i : Fin (m + 1), α i) + ε) * (tropCartanChar f r) ^ n := by
  obtain ⟨E, hE, hEv⟩ := tropSMT_ordinaryFermat hn hf hα hgrowth
  intro ε hε
  filter_upwards [hEv, Asymptotics.isLittleO_iff.mp hE hε, Filter.eventually_ge_atTop (0 : ℝ)]
    with r ⟨hlo, hhi⟩ hEr hr0
  have hTnn : 0 ≤ (tropCartanChar f r) ^ n := pow_nonneg (tropCartanChar_nonneg hf hr0) n
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hTnn, abs_le] at hEr
  constructor <;> linarith

end Papers.arxiv_2602_03500
