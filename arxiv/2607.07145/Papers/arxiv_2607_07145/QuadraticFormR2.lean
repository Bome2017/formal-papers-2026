module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric H. Liu, Ernest X. W. Xia, "A proof of
   Andrews-El Bachraoui's conjecture on the parity of coefficients of a $q$-series",
   arXiv:2607.07145v2, https://arxiv.org/abs/2607.07145. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Int.Interval
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# The Classical Representation Function $r_2(n)$ for $x^2 + 2y^2$

Formalization of the classical representation-count formula for $r_2(n) =
\#\{(x, y) \in \mathbb{Z}^2 \mid x^2 + 2y^2 = n\}$ used in Section 2 of Liu and Xia,
*A proof of Andrews-El Bachraoui's conjecture on the parity of coefficients of a $q$-series*
(`arXiv:2607.07145v2`, under standard Lean axioms).

## Main declarations

* `r2`, `r2_def`, `r2_pos_iff_exists`, `r2_eq_zero_iff_not_exists`
* `r2_eq_formula`
* `r2_eq_zero_iff`
* `r2_three_mul_eq_zero_of_r2_eq_zero`

## Source correspondence

* Section 2: the classical $r_2(n)$ prime-factorization formula and its consequence
  `r2 n = 0 → r2 (3 * n) = 0`.
-/

@[expose] public section

namespace Papers.arxiv_2607_07145

section QuadraticFormR2

private structure ZSqrtNegTwo where
  re : ℤ
  im : ℤ
  deriving DecidableEq

@[ext]
private lemma ZSqrtNegTwo.ext {a b : ZSqrtNegTwo} (hre : a.re = b.re) (him : a.im = b.im) :
    a = b := by
  cases a; cases b; simp_all

private instance : Zero ZSqrtNegTwo := ⟨⟨0, 0⟩⟩
private instance : One ZSqrtNegTwo := ⟨⟨1, 0⟩⟩
private instance : Add ZSqrtNegTwo := ⟨fun a b ↦ ⟨a.re + b.re, a.im + b.im⟩⟩
private instance : Neg ZSqrtNegTwo := ⟨fun a ↦ ⟨-a.re, -a.im⟩⟩
private instance : Sub ZSqrtNegTwo := ⟨fun a b ↦ ⟨a.re - b.re, a.im - b.im⟩⟩
private instance : Mul ZSqrtNegTwo :=
  ⟨fun a b ↦ ⟨a.re * b.re - 2 * a.im * b.im, a.re * b.im + a.im * b.re⟩⟩
private instance : Star ZSqrtNegTwo := ⟨fun a ↦ ⟨a.re, -a.im⟩⟩

private lemma ZSqrtNegTwo.zero_re : (0 : ZSqrtNegTwo).re = 0 := rfl
private lemma ZSqrtNegTwo.zero_im : (0 : ZSqrtNegTwo).im = 0 := rfl
private lemma ZSqrtNegTwo.one_re : (1 : ZSqrtNegTwo).re = 1 := rfl
private lemma ZSqrtNegTwo.one_im : (1 : ZSqrtNegTwo).im = 0 := rfl
private lemma ZSqrtNegTwo.add_re (a b : ZSqrtNegTwo) : (a + b).re = a.re + b.re := rfl
private lemma ZSqrtNegTwo.add_im (a b : ZSqrtNegTwo) : (a + b).im = a.im + b.im := rfl
private lemma ZSqrtNegTwo.neg_re (a : ZSqrtNegTwo) : (-a).re = -a.re := rfl
private lemma ZSqrtNegTwo.neg_im (a : ZSqrtNegTwo) : (-a).im = -a.im := rfl
private lemma ZSqrtNegTwo.sub_re (a b : ZSqrtNegTwo) : (a - b).re = a.re - b.re := rfl
private lemma ZSqrtNegTwo.sub_im (a b : ZSqrtNegTwo) : (a - b).im = a.im - b.im := rfl
private lemma ZSqrtNegTwo.mul_re (a b : ZSqrtNegTwo) :
    (a * b).re = a.re * b.re - 2 * a.im * b.im := rfl
private lemma ZSqrtNegTwo.mul_im (a b : ZSqrtNegTwo) :
    (a * b).im = a.re * b.im + a.im * b.re := rfl
private lemma ZSqrtNegTwo.star_re (a : ZSqrtNegTwo) : (star a).re = a.re := rfl
private lemma ZSqrtNegTwo.star_im (a : ZSqrtNegTwo) : (star a).im = -a.im := rfl

private instance : CommRing ZSqrtNegTwo where
  add := (· + ·)
  add_assoc a b c := by
    ext <;> simp only [ZSqrtNegTwo.add_re, ZSqrtNegTwo.add_im] <;> ring
  zero := 0
  zero_add a := by
    ext <;> simp only [ZSqrtNegTwo.add_re, ZSqrtNegTwo.add_im, ZSqrtNegTwo.zero_re,
      ZSqrtNegTwo.zero_im, zero_add]
  add_zero a := by
    ext <;> simp only [ZSqrtNegTwo.add_re, ZSqrtNegTwo.add_im, ZSqrtNegTwo.zero_re,
      ZSqrtNegTwo.zero_im, add_zero]
  nsmul := nsmulRec
  neg := (-·)
  sub := (· - ·)
  sub_eq_add_neg a b := by
    ext <;> simp only [ZSqrtNegTwo.sub_re, ZSqrtNegTwo.sub_im, ZSqrtNegTwo.add_re,
      ZSqrtNegTwo.add_im, ZSqrtNegTwo.neg_re, ZSqrtNegTwo.neg_im, sub_eq_add_neg]
  zsmul := zsmulRec
  neg_add_cancel a := by
    ext <;> simp only [ZSqrtNegTwo.add_re, ZSqrtNegTwo.add_im, ZSqrtNegTwo.neg_re,
      ZSqrtNegTwo.neg_im, ZSqrtNegTwo.zero_re, ZSqrtNegTwo.zero_im, neg_add_cancel]
  add_comm a b := by
    ext <;> simp only [ZSqrtNegTwo.add_re, ZSqrtNegTwo.add_im] <;> ring
  mul := (· * ·)
  mul_assoc a b c := by
    ext <;> simp only [ZSqrtNegTwo.mul_re, ZSqrtNegTwo.mul_im] <;> ring
  one := 1
  one_mul a := by
    ext <;> simp only [ZSqrtNegTwo.mul_re, ZSqrtNegTwo.mul_im, ZSqrtNegTwo.one_re,
      ZSqrtNegTwo.one_im] <;> ring
  mul_one a := by
    ext <;> simp only [ZSqrtNegTwo.mul_re, ZSqrtNegTwo.mul_im, ZSqrtNegTwo.one_re,
      ZSqrtNegTwo.one_im] <;> ring
  left_distrib a b c := by
    ext <;> simp only [ZSqrtNegTwo.mul_re, ZSqrtNegTwo.mul_im, ZSqrtNegTwo.add_re,
      ZSqrtNegTwo.add_im] <;> ring
  right_distrib a b c := by
    ext <;> simp only [ZSqrtNegTwo.mul_re, ZSqrtNegTwo.mul_im, ZSqrtNegTwo.add_re,
      ZSqrtNegTwo.add_im] <;> ring
  zero_mul a := by
    ext <;> simp only [ZSqrtNegTwo.mul_re, ZSqrtNegTwo.mul_im, ZSqrtNegTwo.zero_re,
      ZSqrtNegTwo.zero_im] <;> ring
  mul_zero a := by
    ext <;> simp only [ZSqrtNegTwo.mul_re, ZSqrtNegTwo.mul_im, ZSqrtNegTwo.zero_re,
      ZSqrtNegTwo.zero_im] <;> ring
  mul_comm a b := by
    ext <;> simp only [ZSqrtNegTwo.mul_re, ZSqrtNegTwo.mul_im] <;> ring
  natCast n := ⟨n, 0⟩
  natCast_zero := rfl
  natCast_succ n := by
    ext <;> simp [ZSqrtNegTwo.add_re, ZSqrtNegTwo.add_im, ZSqrtNegTwo.one_re, ZSqrtNegTwo.one_im]
  intCast k := ⟨k, 0⟩
  intCast_ofNat n := rfl
  intCast_negSucc n := by
    ext
    · change -(n + 1 : ℤ) = -((⟨((n + 1 : ℕ) : ℤ), 0⟩ : ZSqrtNegTwo).re)
      simp
    · change (0 : ℤ) = -((⟨((n + 1 : ℕ) : ℤ), 0⟩ : ZSqrtNegTwo).im)
      simp

private lemma ZSqrtNegTwo.natCast_re (n : ℕ) : (n : ZSqrtNegTwo).re = n := rfl
private lemma ZSqrtNegTwo.natCast_im (n : ℕ) : (n : ZSqrtNegTwo).im = 0 := rfl
private lemma ZSqrtNegTwo.intCast_re (k : ℤ) : (k : ZSqrtNegTwo).re = k := rfl
private lemma ZSqrtNegTwo.intCast_im (k : ℤ) : (k : ZSqrtNegTwo).im = 0 := rfl

private lemma ZSqrtNegTwo.star_star (a : ZSqrtNegTwo) : star (star a) = a := by
  ext <;> simp [ZSqrtNegTwo.star_re, ZSqrtNegTwo.star_im]

private lemma ZSqrtNegTwo.star_mul (a b : ZSqrtNegTwo) :
    star (a * b) = star a * star b := by
  ext <;> simp only [ZSqrtNegTwo.star_re, ZSqrtNegTwo.star_im, ZSqrtNegTwo.mul_re,
    ZSqrtNegTwo.mul_im] <;> ring

private def ZSqrtNegTwo.norm (a : ZSqrtNegTwo) : ℤ := a.re ^ 2 + 2 * a.im ^ 2

private lemma ZSqrtNegTwo.norm_def (a : ZSqrtNegTwo) : a.norm = a.re ^ 2 + 2 * a.im ^ 2 := rfl

private lemma ZSqrtNegTwo.norm_nonneg (a : ZSqrtNegTwo) : 0 ≤ a.norm := by
  rw [ZSqrtNegTwo.norm_def]; positivity

private lemma ZSqrtNegTwo.norm_star (a : ZSqrtNegTwo) : (star a).norm = a.norm := by
  simp [ZSqrtNegTwo.norm_def, ZSqrtNegTwo.star_re, ZSqrtNegTwo.star_im]

private lemma ZSqrtNegTwo.norm_mul (a b : ZSqrtNegTwo) : (a * b).norm = a.norm * b.norm := by
  simp only [ZSqrtNegTwo.norm_def, ZSqrtNegTwo.mul_re, ZSqrtNegTwo.mul_im]; ring

private lemma ZSqrtNegTwo.norm_pow (a : ZSqrtNegTwo) (k : ℕ) : (a ^ k).norm = a.norm ^ k := by
  induction k with
  | zero => simp [ZSqrtNegTwo.norm_def, ZSqrtNegTwo.one_re, ZSqrtNegTwo.one_im]
  | succ k ih => rw [pow_succ, ZSqrtNegTwo.norm_mul, ih, pow_succ]

private lemma ZSqrtNegTwo.mul_star (a : ZSqrtNegTwo) : a * star a = (a.norm : ZSqrtNegTwo) := by
  ext
  · simp only [ZSqrtNegTwo.mul_re, ZSqrtNegTwo.star_re, ZSqrtNegTwo.star_im,
      ZSqrtNegTwo.intCast_re, ZSqrtNegTwo.norm_def]
    ring
  · simp only [ZSqrtNegTwo.mul_im, ZSqrtNegTwo.star_re, ZSqrtNegTwo.star_im,
      ZSqrtNegTwo.intCast_im]
    ring

private lemma ZSqrtNegTwo.norm_eq_zero {a : ZSqrtNegTwo} : a.norm = 0 ↔ a = 0 := by
  constructor
  · intro h
    rw [ZSqrtNegTwo.norm_def] at h
    have hre : a.re = 0 := by nlinarith [sq_nonneg a.im]
    have him : a.im = 0 := by nlinarith [sq_nonneg a.re]
    exact ZSqrtNegTwo.ext hre him
  · rintro rfl; simp [ZSqrtNegTwo.norm_def, ZSqrtNegTwo.zero_re, ZSqrtNegTwo.zero_im]

private lemma ZSqrtNegTwo.norm_natCast (n : ℕ) : (n : ZSqrtNegTwo).norm = (n : ℤ) ^ 2 := by
  simp [ZSqrtNegTwo.norm_def, ZSqrtNegTwo.natCast_re, ZSqrtNegTwo.natCast_im]

private lemma ZSqrtNegTwo.isUnit_iff {a : ZSqrtNegTwo} : IsUnit a ↔ a.norm = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have h1 : (u.val : ZSqrtNegTwo).norm * u.inv.norm = 1 := by
      rw [← ZSqrtNegTwo.norm_mul, u.val_inv]
      simp [ZSqrtNegTwo.norm_def, ZSqrtNegTwo.one_re, ZSqrtNegTwo.one_im]
    exact Int.eq_one_of_mul_eq_one_right u.val.norm_nonneg h1
  · intro h
    refine ⟨⟨a, star a, ?_, ?_⟩, rfl⟩
    · rw [ZSqrtNegTwo.mul_star, h]; rfl
    · rw [mul_comm, ZSqrtNegTwo.mul_star, h]; rfl

private lemma ZSqrtNegTwo.isUnit_iff_eq_one_or_neg_one {a : ZSqrtNegTwo} :
    IsUnit a ↔ a = 1 ∨ a = -1 := by
  rw [ZSqrtNegTwo.isUnit_iff, ZSqrtNegTwo.norm_def]
  constructor
  · intro h
    have him : a.im = 0 := by nlinarith [sq_nonneg a.re, sq_nonneg a.im]
    have hre_sq : a.re ^ 2 = 1 := by nlinarith
    have hre : a.re = 1 ∨ a.re = -1 := sq_eq_one_iff.mp hre_sq
    rcases hre with hr | hr <;> [left; right] <;>
      ext <;> simp [hr, him, ZSqrtNegTwo.one_re, ZSqrtNegTwo.one_im,
        ZSqrtNegTwo.neg_re, ZSqrtNegTwo.neg_im]
  · rintro (rfl | rfl) <;>
      simp [ZSqrtNegTwo.one_re, ZSqrtNegTwo.one_im, ZSqrtNegTwo.neg_re, ZSqrtNegTwo.neg_im]

private noncomputable def ZSqrtNegTwo.div (x y : ZSqrtNegTwo) : ZSqrtNegTwo :=
  let n : ℚ := y.norm
  ⟨round ((x * star y).re / n), round ((x * star y).im / n)⟩

private noncomputable def ZSqrtNegTwo.mod (x y : ZSqrtNegTwo) : ZSqrtNegTwo :=
  x - y * ZSqrtNegTwo.div x y

private lemma ZSqrtNegTwo.norm_mod_lt (x : ZSqrtNegTwo) {y : ZSqrtNegTwo} (hy : y ≠ 0) :
    (ZSqrtNegTwo.mod x y).norm < y.norm := by
  have hy_pos : (0 : ℚ) < (y.norm : ℚ) := by
    have h1 := y.norm_nonneg
    have h2 : y.norm ≠ 0 := mt ZSqrtNegTwo.norm_eq_zero.mp hy
    exact_mod_cast lt_of_le_of_ne h1 h2.symm
  let r := ZSqrtNegTwo.mod x y
  let q := ZSqrtNegTwo.div x y
  have hrs : r * star y = x * star y - (y.norm : ZSqrtNegTwo) * q := by
    dsimp only [r, ZSqrtNegTwo.mod]
    calc (x - y * q) * star y = x * star y - (y * star y) * q := by ring
      _ = x * star y - (y.norm : ZSqrtNegTwo) * q := by rw [ZSqrtNegTwo.mul_star]
  have hre : ((r * star y).re : ℚ) / y.norm =
      ((x * star y).re : ℚ) / y.norm - (q.re : ℚ) := by
    have h := congrArg ZSqrtNegTwo.re hrs
    simp only [ZSqrtNegTwo.sub_re, ZSqrtNegTwo.mul_re, ZSqrtNegTwo.intCast_re,
      ZSqrtNegTwo.intCast_im] at h
    have hq : (r * star y).re = (x * star y).re - y.norm * q.re := by
      simp only [ZSqrtNegTwo.mul_re]; linarith
    rw [hq]; push_cast; field_simp [hy_pos.ne']
  have him : ((r * star y).im : ℚ) / y.norm =
      ((x * star y).im : ℚ) / y.norm - (q.im : ℚ) := by
    have h := congrArg ZSqrtNegTwo.im hrs
    simp only [ZSqrtNegTwo.sub_im, ZSqrtNegTwo.mul_im, ZSqrtNegTwo.intCast_re,
      ZSqrtNegTwo.intCast_im] at h
    have hq : (r * star y).im = (x * star y).im - y.norm * q.im := by
      simp only [ZSqrtNegTwo.mul_im]; linarith
    rw [hq]; push_cast; field_simp [hy_pos.ne']
  have hre_bd : |((r * star y).re : ℚ) / y.norm| ≤ 1 / 2 := by
    rw [hre]; exact abs_sub_round _
  have him_bd : |((r * star y).im : ℚ) / y.norm| ≤ 1 / 2 := by
    rw [him]; exact abs_sub_round _
  have hsq1 : (((r * star y).re : ℚ) / y.norm) ^ 2 ≤ 1 / 4 := by nlinarith [abs_le.mp hre_bd]
  have hsq2 : (((r * star y).im : ℚ) / y.norm) ^ 2 ≤ 1 / 4 := by nlinarith [abs_le.mp him_bd]
  have hnorm_rs : (r * star y).norm = r.norm * y.norm := by
    rw [ZSqrtNegTwo.norm_mul, ZSqrtNegTwo.norm_star]
  have hrat : (r.norm : ℚ) / y.norm < 1 := by
    have hdiv : (r.norm : ℚ) / y.norm =
        (((r * star y).re : ℚ) / y.norm) ^ 2 + 2 * (((r * star y).im : ℚ) / y.norm) ^ 2 := by
      have h1 : ((r * star y).norm : ℚ) = (r.norm : ℚ) * (y.norm : ℚ) := by
        exact_mod_cast hnorm_rs
      have h2 : ((r * star y).norm : ℚ) =
          ((r * star y).re : ℚ) ^ 2 + 2 * ((r * star y).im : ℚ) ^ 2 := by
        rw [ZSqrtNegTwo.norm_def]; push_cast; rfl
      field_simp [hy_pos.ne']; linarith
    linarith
  have hlt : (r.norm : ℚ) < (y.norm : ℚ) := (div_lt_one hy_pos).mp hrat
  exact_mod_cast hlt

private noncomputable instance : EuclideanDomain ZSqrtNegTwo where
  quotient := ZSqrtNegTwo.div
  remainder := ZSqrtNegTwo.mod
  quotient_zero x := by
    dsimp only [ZSqrtNegTwo.div]
    have h0 : (0 : ZSqrtNegTwo).norm = 0 := by
      simp [ZSqrtNegTwo.norm_def, ZSqrtNegTwo.zero_re, ZSqrtNegTwo.zero_im]
    rw [h0]; simp; rfl
  quotient_mul_add_remainder_eq x y := by dsimp only [ZSqrtNegTwo.mod]; ring
  r a b := a.norm.natAbs < b.norm.natAbs
  r_wellFounded := (measure (Int.natAbs ∘ ZSqrtNegTwo.norm)).wf
  remainder_lt x y hy := by
    have hlt := ZSqrtNegTwo.norm_mod_lt x hy
    have h1 := (ZSqrtNegTwo.mod x y).norm_nonneg
    have h2 := y.norm_nonneg
    exact Int.ofNat_lt.mp (by rwa [Int.natAbs_of_nonneg h1, Int.natAbs_of_nonneg h2])
  mul_left_not_lt a b hb := by
    refine not_lt_of_ge ?_
    rw [ZSqrtNegTwo.norm_mul, Int.natAbs_mul]
    have hpos : 0 < b.norm :=
      lt_of_le_of_ne b.norm_nonneg (Ne.symm (mt ZSqrtNegTwo.norm_eq_zero.mp hb))
    have h1 : 1 ≤ b.norm.natAbs := by omega
    exact Nat.le_mul_of_pos_right _ h1
  exists_pair_ne := ⟨0, 1, fun h ↦ by have := congrArg ZSqrtNegTwo.re h; revert this; decide⟩

/-- The representation count $r_2(n) = \#\{(x, y) \in \mathbb{Z}^2 \mid x^2 + 2y^2 = n\}$. -/
def r2 (n : ℕ) : ℕ :=
  ((Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n).filter fun xy : ℤ × ℤ ↦
    xy.1 ^ 2 + 2 * xy.2 ^ 2 = (n : ℤ)).card

/-- Defining formula for `r2`. -/
theorem r2_def (n : ℕ) :
    r2 n = ((Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n).filter fun xy : ℤ × ℤ ↦
      xy.1 ^ 2 + 2 * xy.2 ^ 2 = (n : ℤ)).card := rfl

private lemma r2_eq_card_ZSqrtNegTwo (n : ℕ) :
    r2 n = Nat.card { z : ZSqrtNegTwo // z.norm = n } := by
  rw [r2_def, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr ?_
  refine
    { toFun := fun ⟨xy, hxy⟩ ↦ ⟨⟨xy.1, xy.2⟩, by
        simp only [Finset.mem_filter] at hxy
        exact hxy.2⟩
      invFun := fun ⟨z, hz⟩ ↦ ⟨(z.re, z.im), by
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        rw [ZSqrtNegTwo.norm_def] at hz
        refine ⟨⟨⟨by nlinarith [sq_nonneg z.im], by nlinarith [sq_nonneg z.im]⟩,
          ⟨by nlinarith [sq_nonneg z.re], by nlinarith [sq_nonneg z.re]⟩⟩, hz⟩⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }

/-- Positivity of $r_2(n)$ is equivalent to $n$ being represented by $x^2 + 2y^2$. -/
theorem r2_pos_iff_exists (n : ℕ) :
    0 < r2 n ↔ ∃ x y : ℤ, x ^ 2 + 2 * y ^ 2 = (n : ℤ) := by
  rw [r2_def, Finset.card_pos]
  constructor
  · rintro ⟨⟨x, y⟩, hxy⟩
    exact ⟨x, y, (Finset.mem_filter.mp hxy).2⟩
  · rintro ⟨x, y, hxy⟩
    refine ⟨(x, y), Finset.mem_filter.mpr ?_⟩
    simp only [Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨⟨by nlinarith [sq_nonneg y], by nlinarith [sq_nonneg y]⟩,
      ⟨by nlinarith [sq_nonneg x], by nlinarith [sq_nonneg x]⟩⟩, hxy⟩

/-- Vanishing of $r_2(n)$ is equivalent to $n$ not being represented by $x^2 + 2y^2$. -/
theorem r2_eq_zero_iff_not_exists (n : ℕ) :
    r2 n = 0 ↔ ∀ x y : ℤ, x ^ 2 + 2 * y ^ 2 ≠ (n : ℤ) := by
  rw [← not_iff_not]
  push Not
  have h0 : r2 n ≠ 0 ↔ 0 < r2 n := Nat.pos_iff_ne_zero.symm
  exact h0.trans (r2_pos_iff_exists n)

private lemma r2_one : r2 1 = 2 := by
  rw [r2_def]
  have hf : (Finset.Icc (-1 : ℤ) 1 ×ˢ Finset.Icc (-1 : ℤ) 1).filter
      (fun xy : ℤ × ℤ ↦ xy.1 ^ 2 + 2 * xy.2 ^ 2 = ((1 : ℕ) : ℤ)) = {(1, 0), (-1, 0)} := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq, Nat.cast_one]
    constructor
    · rintro ⟨_, h⟩
      have hy : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
      rw [hy] at h
      have hx_sq : x ^ 2 = 1 := by linarith
      have hx : x = 1 ∨ x = -1 := sq_eq_one_iff.mp hx_sq
      rcases hx with rfl | rfl <;> [left; right] <;> simp [hy]
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num
  simpa using congrArg Finset.card hf

private lemma r2_two_mul (n : ℕ) : r2 (2 * n) = r2 n := by
  rw [r2_eq_card_ZSqrtNegTwo, r2_eq_card_ZSqrtNegTwo]
  refine Nat.card_congr ?_
  refine
    { toFun := fun ⟨z, hz⟩ ↦ ⟨⟨z.im, z.re / 2⟩, by
        rw [ZSqrtNegTwo.norm_def] at hz ⊢
        have h2 : 2 ∣ z.re := by
          have : (2 : ℤ) ∣ z.re ^ 2 := ⟨(n : ℤ) - z.im ^ 2, by push_cast at hz; linarith⟩
          exact Int.prime_two.dvd_of_dvd_pow (n := 2) this
        obtain ⟨k, hk⟩ := h2
        rw [hk, Int.mul_ediv_cancel_left k (by decide)]
        push_cast at hz; rw [hk] at hz; nlinarith⟩
      invFun := fun ⟨w, hw⟩ ↦ ⟨⟨2 * w.im, w.re⟩, by
        rw [ZSqrtNegTwo.norm_def] at hw ⊢
        push_cast; nlinarith⟩
      left_inv := fun ⟨z, hz⟩ ↦ by
        ext
        · dsimp
          rw [ZSqrtNegTwo.norm_def] at hz
          have h2 : 2 ∣ z.re :=
            Int.prime_two.dvd_of_dvd_pow (n := 2) ⟨(n : ℤ) - z.im ^ 2, by
              push_cast at hz; linarith⟩
          obtain ⟨k, hk⟩ := h2
          rw [hk, Int.mul_ediv_cancel_left k (by decide)]
        · rfl
      right_inv := fun ⟨w, _⟩ ↦ by
        ext
        · rfl
        · exact Int.mul_ediv_cancel_left w.im (by decide) }

private lemma sq_add_two_sq_dvd_of_inert {p : ℕ} (hp : p.Prime) (hp57 : p % 8 = 5 ∨ p % 8 = 7)
    {x y : ℤ} (hd : (p : ℤ) ∣ x ^ 2 + 2 * y ^ 2) : (p : ℤ) ∣ x ∧ (p : ℤ) ∣ y := by
  have hp2 : p ≠ 2 := by omega
  have : Fact p.Prime := ⟨hp⟩
  have hns : ¬ IsSquare (-2 : ZMod p) := by
    rw [ZMod.exists_sq_eq_neg_two_iff hp2]; omega
  by_cases hy : (p : ℤ) ∣ y
  · have hx2 : (p : ℤ) ∣ x ^ 2 := by
      have : (p : ℤ) ∣ 2 * y ^ 2 := dvd_mul_of_dvd_right (dvd_pow hy two_ne_zero) 2
      exact (dvd_add_left this).mp hd
    exact ⟨Int.Prime.dvd_pow' hp hx2, hy⟩
  · exfalso
    have hy0 : (y : ZMod p) ≠ 0 := by rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h0 : ((x : ZMod p) ^ 2 + 2 * (y : ZMod p) ^ 2) = 0 := by
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hd
      simpa using this
    apply hns
    refine ⟨(x : ZMod p) * (y : ZMod p)⁻¹, ?_⟩
    rw [eq_comm, ← sq]
    have hy2 : (y : ZMod p) ^ 2 ≠ 0 := pow_ne_zero 2 hy0
    calc ((x : ZMod p) * (y : ZMod p)⁻¹) ^ 2
        = (x : ZMod p) ^ 2 * ((y : ZMod p) ^ 2)⁻¹ := by rw [mul_pow, inv_pow]
      _ = (-2 * (y : ZMod p) ^ 2) * ((y : ZMod p) ^ 2)⁻¹ := by
          rw [show (x : ZMod p) ^ 2 = -2 * (y : ZMod p) ^ 2 by linear_combination h0]
      _ = -2 := by rw [mul_assoc, mul_inv_cancel₀ hy2, mul_one]

private lemma r2_eq_zero_of_inert_odd {p : ℕ} (hp : p.Prime) (hp57 : p % 8 = 5 ∨ p % 8 = 7)
    {n : ℕ} (hn : 0 < n) (hodd : Odd (multiplicity p n)) : r2 n = 0 := by
  rw [r2_eq_zero_iff_not_exists]
  intro x y hxy
  have hrec : ∀ m : ℕ, 0 < m → ∀ a b : ℤ, a ^ 2 + 2 * b ^ 2 = m →
      Even (multiplicity p m) := by
    intro m hm
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro a b hab
      by_cases hp_dvd : p ∣ m
      · have hdz : (p : ℤ) ∣ a ^ 2 + 2 * b ^ 2 := by
          rw [hab]; exact Int.natCast_dvd_natCast.mpr hp_dvd
        obtain ⟨⟨a', rfl⟩, ⟨b', rfl⟩⟩ := sq_add_two_sq_dvd_of_inert hp hp57 hdz
        have hm2 : p ^ 2 ∣ m := by
          refine Int.natCast_dvd_natCast.mp ?_
          rw [← hab]; exact ⟨a' ^ 2 + 2 * b' ^ 2, by push_cast; ring⟩
        obtain ⟨m', rfl⟩ := hm2
        have hm'pos : 0 < m' := Nat.pos_of_mul_pos_left hm
        have hm'lt : m' < p ^ 2 * m' :=
          lt_mul_of_one_lt_left hm'pos (Nat.one_lt_pow two_ne_zero hp.one_lt)
        have hsub : a' ^ 2 + 2 * b' ^ 2 = m' := by
          have hpz : (p : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 (Int.natCast_ne_zero.mpr hp.ne_zero)
          have h1 : (p : ℤ) ^ 2 * (a' ^ 2 + 2 * b' ^ 2) = (p : ℤ) ^ 2 * m' := by
            push_cast at hab ⊢; linarith
          exact mul_left_cancel₀ hpz h1
        have hev := ih m' hm'lt hm'pos a' b' hsub
        have hmult : multiplicity p (p ^ 2 * m') = 2 + multiplicity p m' := by
          have : Fact p.Prime := ⟨hp⟩
          rw [Nat.multiplicity_mul (pow_ne_zero 2 hp.ne_zero) hm'pos.ne',
            Nat.multiplicity_pow p 2, Nat.Prime.multiplicity_self, mul_one]
        rw [hmult]
        exact even_two.add hev
      · rw [multiplicity_eq_zero_of_not_dvd hp_dvd]; exact Even.zero
  exact Nat.not_even_iff_odd.mpr hodd (hrec n hn x y hxy)

private lemma r2_inert_sq_mul {p : ℕ} (hp : p.Prime) (hp57 : p % 8 = 5 ∨ p % 8 = 7) (n : ℕ) :
    r2 (p ^ 2 * n) = r2 n := by
  rw [r2_eq_card_ZSqrtNegTwo, r2_eq_card_ZSqrtNegTwo]
  refine Nat.card_congr ?_
  refine
    { toFun := fun ⟨z, hz⟩ ↦ ⟨⟨z.re / p, z.im / p⟩, by
        have hdz : (p : ℤ) ∣ z.re ^ 2 + 2 * z.im ^ 2 := by
          rw [← ZSqrtNegTwo.norm_def z, hz]
          exact Int.natCast_dvd_natCast.mpr (dvd_mul_of_dvd_left (dvd_pow_self p two_ne_zero) n)
        obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := sq_add_two_sq_dvd_of_inert hp hp57 hdz
        have hpz : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
        rw [ha, hb, Int.mul_ediv_cancel_left _ hpz, Int.mul_ediv_cancel_left _ hpz]
        rw [ZSqrtNegTwo.norm_def] at hz ⊢
        rw [ha, hb] at hz
        have hp2 : (p : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 hpz
        exact mul_left_cancel₀ hp2 (by push_cast at hz ⊢; nlinarith)⟩
      invFun := fun ⟨w, hw⟩ ↦ ⟨⟨p * w.re, p * w.im⟩, by
        rw [ZSqrtNegTwo.norm_def] at hw ⊢; push_cast; nlinarith⟩
      left_inv := fun ⟨z, hz⟩ ↦ by
        have hdz : (p : ℤ) ∣ z.re ^ 2 + 2 * z.im ^ 2 := by
          rw [← ZSqrtNegTwo.norm_def z, hz]
          exact Int.natCast_dvd_natCast.mpr (dvd_mul_of_dvd_left (dvd_pow_self p two_ne_zero) n)
        obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := sq_add_two_sq_dvd_of_inert hp hp57 hdz
        have hpz : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
        ext <;> dsimp <;> [rw [ha, Int.mul_ediv_cancel_left _ hpz];
          rw [hb, Int.mul_ediv_cancel_left _ hpz]]
      right_inv := fun ⟨w, _⟩ ↦ by
        have hpz : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
        ext <;> dsimp <;> exact Int.mul_ediv_cancel_left _ hpz }

private lemma exists_norm_eq_of_split {p : ℕ} (hp : p.Prime) (hp13 : p % 8 = 1 ∨ p % 8 = 3) :
    ∃ π : ZSqrtNegTwo, π.norm = p := by
  have hp2 : p ≠ 2 := by omega
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨c, hc⟩ := (ZMod.exists_sq_eq_neg_two_iff hp2).mpr hp13
  have hd_prod : (p : ZSqrtNegTwo) ∣
      (⟨(c.val : ℤ), 1⟩ : ZSqrtNegTwo) * (⟨(c.val : ℤ), -1⟩ : ZSqrtNegTwo) := by
    have hmul : (⟨(c.val : ℤ), 1⟩ : ZSqrtNegTwo) * (⟨(c.val : ℤ), -1⟩ : ZSqrtNegTwo) =
        (((c.val : ℤ) ^ 2 + 2 : ℤ) : ZSqrtNegTwo) := by
      ext
      · simp only [ZSqrtNegTwo.mul_re, ZSqrtNegTwo.intCast_re]; ring
      · simp only [ZSqrtNegTwo.mul_im, ZSqrtNegTwo.intCast_im]; ring
    have hpc : (p : ℤ) ∣ (c.val : ℤ) ^ 2 + 2 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast; rw [ZMod.natCast_zmod_val, sq, ← hc]; ring
    obtain ⟨k, hk⟩ := hpc
    refine ⟨(k : ZSqrtNegTwo), ?_⟩
    rw [hmul, hk, Int.cast_mul, Int.cast_natCast]
  have hnd1 : ¬ (p : ZSqrtNegTwo) ∣ ⟨(c.val : ℤ), 1⟩ := by
    rintro ⟨w, hw⟩
    have him := congrArg ZSqrtNegTwo.im hw
    rw [ZSqrtNegTwo.mul_im, ZSqrtNegTwo.natCast_re, ZSqrtNegTwo.natCast_im] at him
    have : (p : ℤ) ∣ 1 := ⟨w.im, by linarith⟩
    exact absurd (Int.natCast_dvd_natCast.mp this) hp.not_dvd_one
  have hnd2 : ¬ (p : ZSqrtNegTwo) ∣ ⟨(c.val : ℤ), -1⟩ := by
    rintro ⟨w, hw⟩
    have him := congrArg ZSqrtNegTwo.im hw
    rw [ZSqrtNegTwo.mul_im, ZSqrtNegTwo.natCast_re, ZSqrtNegTwo.natCast_im] at him
    have : (p : ℤ) ∣ 1 := ⟨-w.im, by linarith⟩
    exact absurd (Int.natCast_dvd_natCast.mp this) hp.not_dvd_one
  have hnirr : ¬ Irreducible (p : ZSqrtNegTwo) := fun hirr ↦ by
    have hpr : Prime (p : ZSqrtNegTwo) := _root_.irreducible_iff_prime.mp hirr
    rcases hpr.dvd_or_dvd hd_prod with h | h
    · exact hnd1 h
    · exact hnd2 h
  have hnu : ¬ IsUnit (p : ZSqrtNegTwo) := by
    rw [ZSqrtNegTwo.isUnit_iff, ZSqrtNegTwo.norm_natCast]
    have : 2 ≤ p := hp.two_le; nlinarith
  rw [irreducible_iff] at hnirr
  push Not at hnirr
  rcases hnirr hnu with ⟨a, b, hpab, ha, hb⟩
  have hmul : a.norm * b.norm = (p : ℤ) ^ 2 := by
    rw [← ZSqrtNegTwo.norm_mul, ← hpab, ZSqrtNegTwo.norm_natCast]
  have hna : a.norm.natAbs = p := by
    have ha' : a.norm.natAbs ≠ 1 := fun h1 ↦ ha (ZSqrtNegTwo.isUnit_iff.mpr (by
      have := a.norm_nonneg; omega))
    have hb' : b.norm.natAbs ≠ 1 := fun h1 ↦ hb (ZSqrtNegTwo.isUnit_iff.mpr (by
      have := b.norm_nonneg; omega))
    have hnat : a.norm.natAbs * b.norm.natAbs = p ^ 2 := by
      zify
      rw [abs_of_nonneg a.norm_nonneg, abs_of_nonneg b.norm_nonneg]
      exact hmul
    exact ((hp.mul_eq_prime_sq_iff ha' hb').mp hnat).1
  refine ⟨a, ?_⟩
  have := a.norm_nonneg; omega

private lemma split_extract {p : ℕ} (hp : p.Prime) (π : ZSqrtNegTwo) (hπ : π.norm = p)
    (hπ_prime : Prime π) (m : ℕ) :
    ∀ (k : ℕ) (w : ZSqrtNegTwo), w.norm = ((p ^ k * m : ℕ) : ℤ) →
      ∃ (i : Fin (k + 1)) (u : ZSqrtNegTwo), u.norm = m ∧
        π ^ i.1 * star π ^ (k - i.1) * u = w := by
  have hpi_prod : π * star π = (p : ZSqrtNegTwo) := by
    rw [ZSqrtNegTwo.mul_star, hπ]; rfl
  intro k
  induction k with
  | zero =>
    intro w hw
    rw [pow_zero, one_mul] at hw
    exact ⟨0, w, hw, by simp⟩
  | succ k ih =>
    intro w hw
    have hpd : (p : ZSqrtNegTwo) ∣ w * star w := by
      rw [ZSqrtNegTwo.mul_star, hw]
      exact ⟨((p ^ k * m : ℕ) : ZSqrtNegTwo), by push_cast [pow_succ']; ring⟩
    have hπd : π ∣ w * star w := dvd_trans ⟨star π, hpi_prod.symm⟩ hpd
    by_cases hπw : π ∣ w
    · obtain ⟨w', hw'⟩ := hπw
      have hw'n : w'.norm = ((p ^ k * m : ℕ) : ℤ) := by
        have h1 : π.norm * w'.norm = (p : ℤ) * ((p ^ k * m : ℕ) : ℤ) := by
          rw [← ZSqrtNegTwo.norm_mul, ← hw', hw]; push_cast [pow_succ']; ring
        rw [hπ] at h1
        exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr hp.ne_zero) h1
      obtain ⟨i, u, hu, hwu⟩ := ih w' hw'n
      refine ⟨⟨i.1 + 1, by omega⟩, u, hu, ?_⟩
      rw [hw', ← hwu, show (k + 1) - (i.1 + 1) = k - i.1 by omega, pow_succ']
      ring
    · have hπsw : π ∣ star w := (hπ_prime.dvd_or_dvd hπd).resolve_left hπw
      have hsπw : star π ∣ w := by
        obtain ⟨t, ht⟩ := hπsw
        refine ⟨star t, ?_⟩
        have := congrArg star ht
        rwa [ZSqrtNegTwo.star_mul, ZSqrtNegTwo.star_star] at this
      obtain ⟨w', hw'⟩ := hsπw
      have hw'n : w'.norm = ((p ^ k * m : ℕ) : ℤ) := by
        have h1 : (star π).norm * w'.norm = (p : ℤ) * ((p ^ k * m : ℕ) : ℤ) := by
          rw [← ZSqrtNegTwo.norm_mul, ← hw', hw]; push_cast [pow_succ']; ring
        rw [ZSqrtNegTwo.norm_star, hπ] at h1
        exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr hp.ne_zero) h1
      obtain ⟨i, u, hu, hwu⟩ := ih w' hw'n
      refine ⟨⟨i.1, by omega⟩, u, hu, ?_⟩
      rw [hw', ← hwu]
      have hki : i.1 ≤ k := Nat.le_of_lt_succ i.2
      rw [show (k + 1) - i.1 = (k - i.1) + 1 by omega, pow_succ']
      ring

private lemma split_decomp_inj {p : ℕ} (_hp : p.Prime) (π : ZSqrtNegTwo) (hπ : π.norm = p)
    (hπ_prime : Prime π) (hπ_ndvd_sπ : ¬ π ∣ star π) (hsπ_prime : Prime (star π))
    (α m : ℕ) (hpm : ¬ p ∣ m) (i j : Fin (α + 1)) (u v : ZSqrtNegTwo)
    (hu : u.norm = m) (hv : v.norm = m)
    (heq : π ^ i.1 * star π ^ (α - i.1) * u = π ^ j.1 * star π ^ (α - j.1) * v) :
    i = j ∧ u = v := by
  have hπ_ndvd_u : ¬ π ∣ u := by
    rintro ⟨t, ht⟩
    have : p ∣ m := by
      zify; rw [← hu, ht, ZSqrtNegTwo.norm_mul, hπ]; exact ⟨t.norm, rfl⟩
    exact hpm this
  have hπ_ndvd_v : ¬ π ∣ v := by
    rintro ⟨t, ht⟩
    have : p ∣ m := by
      zify; rw [← hv, ht, ZSqrtNegTwo.norm_mul, hπ]; exact ⟨t.norm, rfl⟩
    exact hpm this
  have hij : i.1 = j.1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have heq' : π ^ i.1 * (star π ^ (α - i.1) * u) =
          π ^ i.1 * (π ^ (j.1 - i.1) * (star π ^ (α - j.1) * v)) := by
        rw [← mul_assoc, ← mul_assoc _ (π ^ (j.1 - i.1)), ← pow_add,
          show i.1 + (j.1 - i.1) = j.1 by omega]
        simpa [mul_assoc] using heq
      have hnz : π ^ i.1 ≠ 0 := pow_ne_zero _ hπ_prime.ne_zero
      have hcancel := mul_left_cancel₀ hnz heq'
      have hji : π ^ (j.1 - i.1) = π * π ^ (j.1 - i.1 - 1) := by
        rw [← pow_succ', show j.1 - i.1 - 1 + 1 = j.1 - i.1 by omega]
      have hπd : π ∣ star π ^ (α - i.1) * u := by
        refine ⟨π ^ (j.1 - i.1 - 1) * (star π ^ (α - j.1) * v), ?_⟩
        rw [hcancel, hji]; ring
      rcases hπ_prime.dvd_or_dvd hπd with h1 | h1
      · exact hπ_ndvd_sπ (hπ_prime.dvd_of_dvd_pow h1)
      · exact hπ_ndvd_u h1
    · have heq' : π ^ j.1 * (π ^ (i.1 - j.1) * (star π ^ (α - i.1) * u)) =
          π ^ j.1 * (star π ^ (α - j.1) * v) := by
        rw [← mul_assoc _ (π ^ (i.1 - j.1)), ← pow_add,
          show j.1 + (i.1 - j.1) = i.1 by omega]
        simpa [mul_assoc] using heq
      have hnz : π ^ j.1 ≠ 0 := pow_ne_zero _ hπ_prime.ne_zero
      have hcancel := mul_left_cancel₀ hnz heq'
      have hij_sub : π ^ (i.1 - j.1) = π * π ^ (i.1 - j.1 - 1) := by
        rw [← pow_succ', show i.1 - j.1 - 1 + 1 = i.1 - j.1 by omega]
      have hπd : π ∣ star π ^ (α - j.1) * v := by
        refine ⟨π ^ (i.1 - j.1 - 1) * (star π ^ (α - i.1) * u), ?_⟩
        rw [← hcancel, hij_sub]; ring
      rcases hπ_prime.dvd_or_dvd hπd with h1 | h1
      · exact hπ_ndvd_sπ (hπ_prime.dvd_of_dvd_pow h1)
      · exact hπ_ndvd_v h1
  have hij_fin : i = j := Fin.ext hij
  subst hij_fin
  have hnz : π ^ i.1 * star π ^ (α - i.1) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hπ_prime.ne_zero) (pow_ne_zero _ hsπ_prime.ne_zero)
  exact ⟨rfl, mul_left_cancel₀ hnz heq⟩

private lemma r2_split_prime_pow_mul {p : ℕ} (hp : p.Prime) (hp13 : p % 8 = 1 ∨ p % 8 = 3)
    (α m : ℕ) (hpm : ¬ p ∣ m) :
    r2 (p ^ α * m) = (α + 1) * r2 m := by
  obtain ⟨π, hπ⟩ := exists_norm_eq_of_split hp hp13
  have hπ_irr : Irreducible π := by
    refine ⟨mt ZSqrtNegTwo.isUnit_iff.mp (by rw [hπ]; exact_mod_cast hp.ne_one), fun a b hab ↦ ?_⟩
    have hnab : a.norm.natAbs * b.norm.natAbs = p := by
      zify; rw [abs_of_nonneg a.norm_nonneg, abs_of_nonneg b.norm_nonneg,
        ← ZSqrtNegTwo.norm_mul, ← hab, hπ]
    rcases (Nat.dvd_prime hp).mp ⟨b.norm.natAbs, hnab.symm⟩ with ha1 | hap
    · left; exact ZSqrtNegTwo.isUnit_iff.mpr (by have := a.norm_nonneg; omega)
    · right; rw [hap] at hnab
      have hb1 : b.norm.natAbs = 1 := mul_left_cancel₀ hp.ne_zero (by linarith)
      exact ZSqrtNegTwo.isUnit_iff.mpr (by have := b.norm_nonneg; omega)
  have hπ_prime : Prime π := _root_.irreducible_iff_prime.mp hπ_irr
  have hsπ_prime : Prime (star π) := by
    refine _root_.irreducible_iff_prime.mp ?_
    refine ⟨mt ZSqrtNegTwo.isUnit_iff.mp (by
      rw [ZSqrtNegTwo.norm_star, hπ]; exact_mod_cast hp.ne_one), fun a b hab ↦ ?_⟩
    have hab' : π = star a * star b := by
      have := congrArg star hab
      rwa [ZSqrtNegTwo.star_mul, ZSqrtNegTwo.star_star] at this
    rcases hπ_irr.isUnit_or_isUnit hab' with ha | hb
    · left; rw [ZSqrtNegTwo.isUnit_iff] at ha ⊢; rwa [← ZSqrtNegTwo.norm_star a]
    · right; rw [ZSqrtNegTwo.isUnit_iff] at hb ⊢; rwa [← ZSqrtNegTwo.norm_star b]
  have hπ_ndvd_sπ : ¬ π ∣ star π := by
    rintro ⟨u, hu⟩
    have hnu : u.norm = 1 := by
      have h1 : (star π).norm = π.norm * u.norm := by rw [hu, ZSqrtNegTwo.norm_mul]
      rw [ZSqrtNegTwo.norm_star, hπ] at h1
      exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr hp.ne_zero) (by linarith)
    rcases ZSqrtNegTwo.isUnit_iff_eq_one_or_neg_one.mp (ZSqrtNegTwo.isUnit_iff.mpr hnu) with
      rfl | rfl
    · rw [mul_one] at hu
      have him := congrArg ZSqrtNegTwo.im hu
      rw [ZSqrtNegTwo.star_im] at him
      have him0 : π.im = 0 := by omega
      have hnorm : π.re ^ 2 = (p : ℤ) := by
        have := hπ; rw [ZSqrtNegTwo.norm_def, him0] at this; linarith
      have hp_dvd : (p : ℤ) ∣ π.re := Int.Prime.dvd_pow' hp ⟨1, by rw [hnorm, mul_one]⟩
      obtain ⟨k, hk⟩ := hp_dvd
      rw [hk, mul_pow] at hnorm
      have hk1 : (p : ℤ) * k ^ 2 = 1 :=
        mul_left_cancel₀ (Int.natCast_ne_zero.mpr hp.ne_zero) (by nlinarith)
      have : (p : ℤ) ∣ 1 := ⟨k ^ 2, by linarith⟩
      exact absurd (Int.natCast_dvd_natCast.mp this) hp.not_dvd_one
    · rw [mul_neg_one] at hu
      have hre := congrArg ZSqrtNegTwo.re hu
      rw [ZSqrtNegTwo.star_re, ZSqrtNegTwo.neg_re] at hre
      have hre0 : π.re = 0 := by omega
      have hnorm : 2 * π.im ^ 2 = (p : ℤ) := by
        have := hπ; rw [ZSqrtNegTwo.norm_def, hre0] at this; linarith
      have h2 : 2 ∣ p := ⟨π.im.natAbs ^ 2, by zify; rw [sq_abs]; linarith⟩
      have hp2 : p = 2 := ((Nat.dvd_prime hp).mp h2).resolve_left (by decide) |>.symm
      rw [hp2] at hp13; omega
  rw [r2_eq_card_ZSqrtNegTwo, r2_eq_card_ZSqrtNegTwo, ← Nat.card_fin (α + 1), ← Nat.card_prod]
  refine (Nat.card_congr ?_).symm
  have hbuild : ∀ (i : ℕ), i ≤ α → ∀ u : ZSqrtNegTwo, u.norm = m →
      (π ^ i * star π ^ (α - i) * u).norm = ((p ^ α * m : ℕ) : ℤ) := by
    intro i hi u hu
    rw [ZSqrtNegTwo.norm_mul, ZSqrtNegTwo.norm_mul, ZSqrtNegTwo.norm_pow,
      ZSqrtNegTwo.norm_pow, hu, ZSqrtNegTwo.norm_star, hπ, ← pow_add,
      show i + (α - i) = α by omega]
    push_cast; rfl
  let g : Fin (α + 1) × { u : ZSqrtNegTwo // u.norm = m } →
      { z : ZSqrtNegTwo // z.norm = ((p ^ α * m : ℕ) : ℤ) } :=
    fun ⟨i, ⟨u, hu⟩⟩ ↦ ⟨π ^ i.1 * star π ^ (α - i.1) * u,
      hbuild i.1 (Nat.le_of_lt_succ i.2) u hu⟩
  refine Equiv.ofBijective g ⟨?_, ?_⟩
  · rintro ⟨i, ⟨u, hu⟩⟩ ⟨j, ⟨v, hv⟩⟩ hij_eq
    have hz : π ^ i.1 * star π ^ (α - i.1) * u =
        π ^ j.1 * star π ^ (α - j.1) * v := congrArg Subtype.val hij_eq
    obtain ⟨rfl, rfl⟩ := split_decomp_inj hp π hπ hπ_prime hπ_ndvd_sπ hsπ_prime α m hpm
      i j u v hu hv hz
    rfl
  · rintro ⟨z, hz⟩
    obtain ⟨i, u, hu, hzw⟩ := split_extract hp π hπ hπ_prime m α z hz
    exact ⟨(i, ⟨u, hu⟩), Subtype.ext hzw⟩

private lemma r2_two_pow_mul (k m : ℕ) : r2 (2 ^ k * m) = r2 m := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_assoc, r2_two_mul, ih]

private lemma r2_inert_pow_mul {p : ℕ} (hp : p.Prime) (hp57 : p % 8 = 5 ∨ p % 8 = 7)
    (k m : ℕ) : r2 (p ^ (2 * k) * m) = r2 m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 + 2 * k by ring, pow_add, mul_assoc, r2_inert_sq_mul hp hp57, ih]

/-- Prime-factorization formula for $r_2(n)$ ($n \ge 1$):
$r_2(n) = 0$ if any prime $q \equiv 5, 7 \pmod 8$ divides $n$ to an odd exponent, and
$r_2(n) = 2 \prod_{p \mid n,\; p \equiv 1, 3 \pmod 8} (\nu_p(n) + 1)$ otherwise. -/
theorem r2_eq_formula {n : ℕ} (hn : 0 < n) :
    ((∃ q : ℕ, q.Prime ∧ (q % 8 = 5 ∨ q % 8 = 7) ∧ Odd (multiplicity q n)) → r2 n = 0) ∧
      ((∀ q : ℕ, q.Prime → (q % 8 = 5 ∨ q % 8 = 7) → Even (multiplicity q n)) →
        r2 n = 2 * ∏ p ∈ n.primeFactors.filter (fun p ↦ p % 8 = 1 ∨ p % 8 = 3),
          (multiplicity p n + 1)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases eq_or_ne n 1 with rfl | hn1
    · refine ⟨?_, fun _ ↦ ?_⟩
      · rintro ⟨q, hq, _, hodd⟩; simp at hodd
      · simp [r2_one]
    let p := n.minFac
    have hp : p.Prime := Nat.minFac_prime hn1
    have hpn : p ∣ n := Nat.minFac_dvd n
    have : Fact p.Prime := ⟨hp⟩
    let α := multiplicity p n
    have hα : 1 ≤ α := one_le_multiplicity_of_dvd hn.ne' hpn
    have hpa : p ^ α ∣ n := pow_multiplicity_dvd p n
    obtain ⟨m, hm⟩ := hpa
    have hm_pos : 0 < m := Nat.pos_of_mul_pos_left (hm ▸ hn)
    have hpm : ¬ p ∣ m := fun hpm ↦ by
      have hnd := pow_succ_multiplicity_not_dvd (p := p) hn.ne'
      apply hnd
      change p ^ (α + 1) ∣ n
      rw [hm, pow_succ]; exact mul_dvd_mul_left (p ^ α) hpm
    have hm_lt : m < n := by
      have h1 : 1 < p ^ α := one_lt_pow₀ hp.one_lt (by omega)
      calc m < p ^ α * m := lt_mul_of_one_lt_left hm_pos h1
        _ = n := hm.symm
    have hmult_n : ∀ q : ℕ, q.Prime → q ≠ p → multiplicity q n = multiplicity q m :=
      fun q hq hqp ↦ by
        have : Fact q.Prime := ⟨hq⟩
        rw [hm, Nat.multiplicity_mul (pow_ne_zero α hp.ne_zero) hm_pos.ne',
          multiplicity_prime_prime_pow α hqp, zero_add]
    have hp_factors : n.primeFactors = insert p m.primeFactors := by
      rw [hm, Nat.primeFactors_mul (pow_ne_zero α hp.ne_zero) hm_pos.ne',
        Nat.primeFactors_prime_pow (by omega) hp]
      ext q; simp
    have hp_not_mem : p ∉ m.primeFactors := by
      rw [Nat.mem_primeFactors]; intro h; exact hpm h.2.1
    by_cases hp2 : p = 2
    · have h2m : r2 n = r2 m := by rw [hm, hp2, r2_two_pow_mul]
      obtain ⟨ih1, ih2⟩ := ih m hm_lt hm_pos
      refine ⟨fun ⟨q, hq, h57, hodd⟩ ↦ ?_, fun hev ↦ ?_⟩
      · have hq2 : q ≠ p := by omega
        rw [h2m]; exact ih1 ⟨q, hq, h57, by rwa [← hmult_n q hq hq2]⟩
      · have hev_m : ∀ q : ℕ, q.Prime → (q % 8 = 5 ∨ q % 8 = 7) → Even (multiplicity q m) := by
          intro q hq h57
          have hq2 : q ≠ p := by omega
          rw [← hmult_n q hq hq2]; exact hev q hq h57
        rw [h2m, ih2 hev_m]
        congr 1
        have hflt : n.primeFactors.filter (fun q ↦ q % 8 = 1 ∨ q % 8 = 3) =
            m.primeFactors.filter (fun q ↦ q % 8 = 1 ∨ q % 8 = 3) := by
          rw [hp_factors, Finset.filter_insert, ite_eq_right_iff.mpr (by omega)]
        rw [hflt]
        refine Finset.prod_congr rfl fun q hq ↦ ?_
        have hqmem := Finset.mem_filter.mp hq
        have hqp := Nat.prime_of_mem_primeFactors hqmem.1
        have hqp' : q ≠ p := fun heq ↦ hp_not_mem (heq ▸ hqmem.1)
        rw [hmult_n q hqp hqp']
    · have hp_odd : p % 2 = 1 := hp.mod_two_eq_one_iff_ne_two.mpr hp2
      have hp_mod8 : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
      obtain ⟨ih1, ih2⟩ := ih m hm_lt hm_pos
      rcases hp_mod8 with hp13 | hp13 | hp57 | hp57
      · have hsplit := r2_split_prime_pow_mul hp (Or.inl hp13) α m hpm
        rw [← hm] at hsplit
        refine ⟨fun ⟨q, hq, h57, hodd⟩ ↦ ?_, fun hev ↦ ?_⟩
        · have hqp : q ≠ p := by omega
          rw [hsplit, ih1 ⟨q, hq, h57, by rwa [← hmult_n q hq hqp]⟩, mul_zero]
        · have hev_m : ∀ q : ℕ, q.Prime → (q % 8 = 5 ∨ q % 8 = 7) → Even (multiplicity q m) := by
            intro q hq h57
            have hqp : q ≠ p := by omega
            rw [← hmult_n q hq hqp]; exact hev q hq h57
          rw [hsplit, ih2 hev_m]
          have hflt : n.primeFactors.filter (fun q ↦ q % 8 = 1 ∨ q % 8 = 3) =
              insert p (m.primeFactors.filter (fun q ↦ q % 8 = 1 ∨ q % 8 = 3)) := by
            rw [hp_factors, Finset.filter_insert,
              ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl hp13) h]
          have hp_nmem : p ∉ m.primeFactors.filter (fun q ↦ q % 8 = 1 ∨ q % 8 = 3) :=
            fun h ↦ hp_not_mem (Finset.mem_filter.mp h).1
          rw [hflt, Finset.prod_insert hp_nmem]
          have hprod : ∏ q ∈ m.primeFactors.filter (fun q ↦ q % 8 = 1 ∨ q % 8 = 3),
              (multiplicity q m + 1) =
              ∏ q ∈ m.primeFactors.filter (fun q ↦ q % 8 = 1 ∨ q % 8 = 3),
              (multiplicity q n + 1) := by
            refine Finset.prod_congr rfl fun q hq ↦ ?_
            have hqmem := Finset.mem_filter.mp hq
            have hqp : q ≠ p := fun heq ↦ hp_not_mem (heq ▸ hqmem.1)
            rw [hmult_n q (Nat.prime_of_mem_primeFactors hqmem.1) hqp]
          rw [hprod]; ring
      · have hsplit := r2_split_prime_pow_mul hp (Or.inr hp13) α m hpm
        rw [← hm] at hsplit
        refine ⟨fun ⟨q, hq, h57, hodd⟩ ↦ ?_, fun hev ↦ ?_⟩
        · have hqp : q ≠ p := by omega
          rw [hsplit, ih1 ⟨q, hq, h57, by rwa [← hmult_n q hq hqp]⟩, mul_zero]
        · have hev_m : ∀ q : ℕ, q.Prime → (q % 8 = 5 ∨ q % 8 = 7) → Even (multiplicity q m) := by
            intro q hq h57
            have hqp : q ≠ p := by omega
            rw [← hmult_n q hq hqp]; exact hev q hq h57
          rw [hsplit, ih2 hev_m]
          have hflt : n.primeFactors.filter (fun q ↦ q % 8 = 1 ∨ q % 8 = 3) =
              insert p (m.primeFactors.filter (fun q ↦ q % 8 = 1 ∨ q % 8 = 3)) := by
            rw [hp_factors, Finset.filter_insert,
              ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr hp13) h]
          have hp_nmem : p ∉ m.primeFactors.filter (fun q ↦ q % 8 = 1 ∨ q % 8 = 3) :=
            fun h ↦ hp_not_mem (Finset.mem_filter.mp h).1
          rw [hflt, Finset.prod_insert hp_nmem]
          have hprod : ∏ q ∈ m.primeFactors.filter (fun q ↦ q % 8 = 1 ∨ q % 8 = 3),
              (multiplicity q m + 1) =
              ∏ q ∈ m.primeFactors.filter (fun q ↦ q % 8 = 1 ∨ q % 8 = 3),
              (multiplicity q n + 1) := by
            refine Finset.prod_congr rfl fun q hq ↦ ?_
            have hqmem := Finset.mem_filter.mp hq
            have hqp : q ≠ p := fun heq ↦ hp_not_mem (heq ▸ hqmem.1)
            rw [hmult_n q (Nat.prime_of_mem_primeFactors hqmem.1) hqp]
          rw [hprod]; ring
      · refine ⟨fun ⟨q, hq, hq57, hodd⟩ ↦ ?_, fun hev ↦ ?_⟩
        · rcases eq_or_ne q p with rfl | hqp
          · exact r2_eq_zero_of_inert_odd hp (Or.inl hp57) hn hodd
          · rcases Nat.even_or_odd α with ⟨k, hk⟩ | hα_odd
            · have hα_even : α = 2 * k := by omega
              have hr2m : r2 n = r2 m := by rw [hm, hα_even, r2_inert_pow_mul hp (Or.inl hp57)]
              rw [hr2m]; exact ih1 ⟨q, hq, hq57, by rwa [← hmult_n q hq hqp]⟩
            · exact r2_eq_zero_of_inert_odd hp (Or.inl hp57) hn hα_odd
        · obtain ⟨k, hk⟩ := hev p hp (Or.inl hp57)
          have hα_even : α = 2 * k := by omega
          have hr2m : r2 n = r2 m := by rw [hm, hα_even, r2_inert_pow_mul hp (Or.inl hp57)]
          have hev_m : ∀ q : ℕ, q.Prime → (q % 8 = 5 ∨ q % 8 = 7) → Even (multiplicity q m) := by
            intro q hq hq57
            rcases eq_or_ne q p with rfl | hqp
            · rw [multiplicity_eq_zero_of_not_dvd hpm]; exact Even.zero
            · rw [← hmult_n q hq hqp]; exact hev q hq hq57
          rw [hr2m, ih2 hev_m]
          congr 1
          have hflt : n.primeFactors.filter (fun q ↦ q % 8 = 1 ∨ q % 8 = 3) =
              m.primeFactors.filter (fun q ↦ q % 8 = 1 ∨ q % 8 = 3) := by
            rw [hp_factors, Finset.filter_insert, ite_eq_right_iff.mpr (by omega)]
          rw [hflt]
          refine Finset.prod_congr rfl fun q hq ↦ ?_
          have hqmem := Finset.mem_filter.mp hq
          have hqp : q ≠ p := fun heq ↦ hp_not_mem (heq ▸ hqmem.1)
          rw [hmult_n q (Nat.prime_of_mem_primeFactors hqmem.1) hqp]
      · refine ⟨fun ⟨q, hq, hq57, hodd⟩ ↦ ?_, fun hev ↦ ?_⟩
        · rcases eq_or_ne q p with rfl | hqp
          · exact r2_eq_zero_of_inert_odd hp (Or.inr hp57) hn hodd
          · rcases Nat.even_or_odd α with ⟨k, hk⟩ | hα_odd
            · have hα_even : α = 2 * k := by omega
              have hr2m : r2 n = r2 m := by rw [hm, hα_even, r2_inert_pow_mul hp (Or.inr hp57)]
              rw [hr2m]; exact ih1 ⟨q, hq, hq57, by rwa [← hmult_n q hq hqp]⟩
            · exact r2_eq_zero_of_inert_odd hp (Or.inr hp57) hn hα_odd
        · obtain ⟨k, hk⟩ := hev p hp (Or.inr hp57)
          have hα_even : α = 2 * k := by omega
          have hr2m : r2 n = r2 m := by rw [hm, hα_even, r2_inert_pow_mul hp (Or.inr hp57)]
          have hev_m : ∀ q : ℕ, q.Prime → (q % 8 = 5 ∨ q % 8 = 7) → Even (multiplicity q m) := by
            intro q hq hq57
            rcases eq_or_ne q p with rfl | hqp
            · rw [multiplicity_eq_zero_of_not_dvd hpm]; exact Even.zero
            · rw [← hmult_n q hq hqp]; exact hev q hq hq57
          rw [hr2m, ih2 hev_m]
          congr 1
          have hflt : n.primeFactors.filter (fun q ↦ q % 8 = 1 ∨ q % 8 = 3) =
              m.primeFactors.filter (fun q ↦ q % 8 = 1 ∨ q % 8 = 3) := by
            rw [hp_factors, Finset.filter_insert, ite_eq_right_iff.mpr (by omega)]
          rw [hflt]
          refine Finset.prod_congr rfl fun q hq ↦ ?_
          have hqmem := Finset.mem_filter.mp hq
          have hqp : q ≠ p := fun heq ↦ hp_not_mem (heq ▸ hqmem.1)
          rw [hmult_n q (Nat.prime_of_mem_primeFactors hqmem.1) hqp]

/-- Equivalence between $r_2(n) = 0$ and having an inert prime $p \equiv 5, 7 \pmod 8$
with odd $p$-adic valuation ($n \ge 1$). -/
theorem r2_eq_zero_iff {n : ℕ} (hn : 0 < n) :
    r2 n = 0 ↔ ∃ p : ℕ, p.Prime ∧ (p % 8 = 5 ∨ p % 8 = 7) ∧ Odd (multiplicity p n) := by
  obtain ⟨hf1, hf2⟩ := r2_eq_formula hn
  constructor
  · intro hr
    by_contra hno
    push Not at hno
    have hpos : 0 < 2 * ∏ p ∈ n.primeFactors.filter (fun p ↦ p % 8 = 1 ∨ p % 8 = 3),
        (multiplicity p n + 1) :=
      mul_pos two_pos (Finset.prod_pos fun _ _ ↦ Nat.succ_pos _)
    have heq := hf2 hno
    rw [hr] at heq
    exact hpos.ne heq
  · exact hf1

/-- Invariance of $r_2$-vanishing under multiplication by $3$:
if $r_2(n) = 0$, then $r_2(3n) = 0$. -/
theorem r2_three_mul_eq_zero_of_r2_eq_zero {n : ℕ} (hn : 0 < n) (hr : r2 n = 0) :
    r2 (3 * n) = 0 := by
  obtain ⟨p, hp, hp57, hodd⟩ := (r2_eq_zero_iff hn).mp hr
  have hp3 : p ≠ 3 := by omega
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [r2_eq_zero_iff (by omega)]
  refine ⟨p, hp, hp57, ?_⟩
  rw [Nat.multiplicity_mul (by decide) hn.ne', multiplicity_primes hp3, zero_add]
  exact hodd

end QuadraticFormR2

end Papers.arxiv_2607_07145
